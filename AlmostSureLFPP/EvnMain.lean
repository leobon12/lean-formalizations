import AlmostSureLFPP.EvnBound
import AlmostSureLFPP.StpMany

/-!
# Step B1, noise model: the end

* `exists_event`: from a Borel set `A` of good states and a noise-measurable copy of the observable, the local event.
* `lvl_D`, `lvl_T`: the pair of a level in terms of the world in the coordinates of the level.
* `main_one`: B1 for one test, one depth and one level, with explicit conditions on the constants.
* `main_slk`: `v₀` depends on the test only through the loss `δ` which the test allows (`Slk`).
* `main_s`: `v₀` before all tests without `lm`; `main_u : Stp.StB1Nu d`; `main : Skel.StB1N d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (ofCont addFun affineComp restrictTo IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Evn
open Skel
variable {d : ℕ}

/-! ### The event -/

theorem exists_event {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {β : Type} [MeasurableSpace β] [StandardBorelSpace β] {f : St d → β} (hf : Measurable f)
    {Z : Ω → St d} (hZ : AEMeasurable Z P) {Y : Ω → β} (hY : Measurable[m] Y) (h : ∀ᵐ ω ∂P, Y ω = f (Z ω)) {A : Set (St d)} (hA : MeasurableSet A) {G : Ω → Prop} (hG : ∀ᵐ ω ∂P, G ω) :
    ∃ E : Set Ω, DeterminedBy P m E ∧ P Eᶜ ≤ P.map Z Aᶜ ∧ ∀ ω ∈ E, G ω ∧ ∃ s₀ ∈ A, f (Z ω) = f s₀ := by
  have := polish_cont (d := d)
  have hY' : Measurable Y := hY.mono hm le_rfl
  obtain ⟨T, -, hT, hTe⟩ := (LQGMetric.UMeasurableSet.image hf hA (P.map Y) inferInstance).exists_measurable_subset_ae_eq
  refine ⟨{ω | Y ω ∈ f '' A ∧ Y ω = f (Z ω) ∧ G ω}, ⟨Y ⁻¹' T, hY hT, ?_⟩, ?_, ?_⟩
  · filter_upwards [h, hG, ae_of_ae_map hY'.aemeasurable hTe] with ω h1 h2 h3
    exact propext ⟨fun h => (iff_of_eq h3).2 h.1, fun h => ⟨(iff_of_eq h3).1 h, h1, h2⟩⟩
  · rw [Measure.map_apply_of_aemeasurable hZ hA.compl]
    refine measure_mono_ae ?_
    filter_upwards [h, hG] with ω h1 h2 h3 h4
    exact h3 ⟨⟨_, h4, h1.symm⟩, h1, h2⟩
  · rintro ω ⟨⟨s, hs, h1⟩, h2, h3⟩
    exact ⟨h3, s, hs, by rw [← h2, h1]⟩

/-! ### The pair of a level -/

theorem lvl_D {ψ q s k : ℝ} {j : ℕ} {z : Space d} {F F' : ExtMetric (Space d)} (hF' : IsLocallyRegular F')
    (h : ∀ x y, F (z + (rad j : ℝ) • x, z + (rad j : ℝ) • y) = ENNReal.ofReal ((rad j : ℝ) ^ (ψ * q) * Real.exp (ψ * s)) * F' (x, y)) :
    affMet (uD ψ q j (s + k))⁻¹ (rad j) z F = Lcz.W ψ F' (ContinuousMap.const _ (-k)) := by
  have e : Lcz.W ψ F' (ContinuousMap.const _ (-k)) = smulMet ⟨Real.exp (ψ * -k), Real.exp_pos _⟩ F' := Nor.weylMet_const hF' ⟨Real.exp (ψ * -k), Real.exp_pos _⟩
  rw [e]
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  have e2 : (smulMet ⟨Real.exp (ψ * -k), Real.exp_pos _⟩ F') (x, y) = ENNReal.ofReal (Real.exp (ψ * -k)) * F' (x, y) := by
    change ENNReal.ofReal _ * F' (0 + (1 : ℝ) • x, 0 + (1 : ℝ) • y) = _
    simp only [one_smul, zero_add]
  rw [e2]
  change ENNReal.ofReal (uD ψ q j (s + k) : ℝ)⁻¹ * F (z + (rad j : ℝ) • x, z + (rad j : ℝ) • y) = _
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 (uD ψ q j (s + k)).2).le]
  congr 2
  have h1 : (0 : ℝ) < (rad j : ℝ) ^ (ψ * q) := Real.rpow_pos_of_pos (rad j).2 _
  change ((rad j : ℝ) ^ (ψ * q) * Real.exp (ψ * (s + k)))⁻¹ * _ = _
  rw [mul_add, Real.exp_add, mul_neg, Real.exp_neg]
  have h2 := Real.exp_pos (ψ * s)
  have h3 := Real.exp_pos (ψ * k)
  field_simp

theorem lvl_T {ψ : ℝ} (hψ : 0 < ψ) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {v s k : ℝ} {j : ℕ} {z : Space d} {φ c' : C(Space d, ℝ)} (h : ∀ x, φ (z + (rad j : ℝ) • x) = c' x + s) :
    affMet (uT ψ a v j (s + k))⁻¹ (rad j) z (pathMet ψ (nfld ψ (a (dep v)) φ)) = pathMet ψ (nfld ψ (a (dep (v - j))) c' + ContinuousMap.const _ (-k)) := by
  rw [Slf.affMet_uT hψ ha v j z (φ' := c' + ContinuousMap.const _ (-k)) (c := s + k) fun x => by
    rw [h, ContinuousMap.add_apply, ContinuousMap.const_apply]; ring]
  congr 1
  ext x
  simp only [nfld, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

/-! ### Constants -/

theorem nonempty_shell [NeZero d] : Nonempty (Evf.shell d) := by
  refine ⟨⟨WithLp.toLp 2 fun _ => 1, fun i => ?_, fun h => ?_⟩⟩
  · norm_num
  · have := h ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    norm_num at this

/-- every admissible test allows some loss `δ > 0` -/
theorem exists_slk {ψ : ℝ} (hψ : 0 < ψ) : ∀ t : Tst, t.Ok → ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ → Slk t (Real.exp (ψ * δ))
  | .pkg _, _ => ⟨1, one_pos, le_rfl, fun _ _ _ => trivial⟩
  | .tau _ _, _ => ⟨1, one_pos, le_rfl, fun _ _ _ => trivial⟩
  | .root _ _, _ => ⟨1, one_pos, le_rfl, fun _ _ _ => trivial⟩
  | .junc _ _ _, _ => ⟨1, one_pos, le_rfl, fun _ _ _ => trivial⟩
  | .lm _ _ ζ, ht => by
    have hζ : 0 < ζ := ht.2.2
    have h1 : ContinuousAt (fun δ : ℝ => Real.exp (ψ * δ)) 0 := by fun_prop
    have h2 : ContinuousAt (fun δ : ℝ => Real.exp (ψ * δ) ^ 2 * (1 + ζ)) 0 := by fun_prop
    have e1 : ∀ᶠ δ in 𝓝 (0 : ℝ), Real.exp (ψ * δ) < 2 := h1.eventually (gt_mem_nhds (by simp))
    have e2 : ∀ᶠ δ in 𝓝 (0 : ℝ), Real.exp (ψ * δ) ^ 2 * (1 + ζ) < 1 + 2 * ζ := h2.eventually (gt_mem_nhds (by simp; linarith))
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, fun δ h0 h1 => ?_⟩
    have h3 := H (y := δ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith [h1.trans (min_le_left _ _)])
    exact ⟨h3.1, h3.2.le⟩
  | .and t t', ht => by
    obtain ⟨δ, h0, h1, h2⟩ := exists_slk hψ t ht.1
    obtain ⟨δ', h0', h1', h2'⟩ := exists_slk hψ t' ht.2
    exact ⟨min δ δ', lt_min h0 h0', (min_le_left _ _).trans h1, fun x hx hx' => ⟨h2 x hx (hx'.trans (min_le_left _ _)), h2' x hx (hx'.trans (min_le_right _ _))⟩⟩

/-- the depth makes the mollifier small -/
theorem small {ρ₀ w : ℝ} {l n : ℕ} (h : (2 + l + n : ℝ) * vk ρ₀ ≤ w) : (l : ℝ) ≤ w ∧ max ρ₀ 0 * (dep w).1 ≤ 1 / 64 * (2 : ℝ) ^ (-(n : ℝ)) := by
  have h4 := four_le_vk ρ₀
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h5 : vk ρ₀ + 6 + n + l ≤ w + 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have h0 : (0 : ℝ) < 16 * max ρ₀ 0 + 16 := by positivity
  have h1 : (2 : ℝ) ^ vk ρ₀ = 16 * max ρ₀ 0 + 16 := Real.rpow_logb two_pos (by norm_num) h0
  have h2 : (dep w).1 ≤ (2 : ℝ) ^ (-vk ρ₀) * (2 : ℝ) ^ (-(4 : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h3 : max ρ₀ 0 * (2 : ℝ) ^ (-vk ρ₀) ≤ 1 / 16 := by
    rw [Real.rpow_neg two_pos.le, h1, ← div_eq_mul_inv, div_le_div_iff₀ h0 (by norm_num)]
    linarith
  have h6 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg two_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h7 : (0 : ℝ) < 2 ^ (-(n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  calc max ρ₀ 0 * (dep w).1 ≤ max ρ₀ 0 * ((2 : ℝ) ^ (-vk ρ₀) * (2 : ℝ) ^ (-(4 : ℝ)) * (2 : ℝ) ^ (-(n : ℝ))) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    _ = (max ρ₀ 0 * (2 : ℝ) ^ (-vk ρ₀)) * (1 / 16) * (2 : ℝ) ^ (-(n : ℝ)) := by rw [h6]; ring
    _ ≤ _ := by nlinarith

/-! ### One test, one level -/

section
variable [NeZero d]

theorem adm_of {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {W : World (d := d) P} {W' : World (d := d) P'} (hk : W'.ker = W.ker) {o : Option (Mollifier d)} {ρ₀ : ℝ} (h : W.Adm o ρ₀) : W'.Adm o ρ₀ := by
  cases W <;> cases W' <;> cases o <;> first | exact h | cases hk

theorem cut_eq (hd : 3 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (hJ : HasJointSharpField S) (o : Option (Mollifier d)) (ε : Scale) (ω : Ω) :
    (World.noise hd K S hJ).cut o ε ω = cutF o ε (S.ht (cutT ε.1) ω) := by cases o <;> rfl

theorem main_one (hd : 3 ≤ d) {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {l : ℕ} (hl : R * (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 / 32) {ψ p B B' δ : ℝ} (hψ : 0 < ψ) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hbd : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = some K → P {ω | W.cut none (dep l) ω ∉ Wgt d B'} ≤ ENNReal.ofReal p)
    {t : Tst} (ht : t.Ok) (hS : Slk t (Real.exp (ψ * δ))) {q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hJ : HasJointSharpField S)
    {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : (World.noise hd K S hJ).Adm o ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {v : ℝ} {j : ℕ} (z : Space d) (hv : (l : ℝ) ≤ v - j) (hρ : max ρ₀ 0 * (dep (v - j)).1 ≤ 1 / 64) (hρδ : (B + B') * (max ρ₀ 0 * (dep (v - j)).1) ≤ δ) :
    ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ P ((World.noise hd K S hJ).badHyp o ψ a D t (B + B') (v - j)) + ENNReal.ofReal p ∧
      ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (t.loose (2 * (ψ * (B + B' + 1)))).At ψ q a v ((World.noise hd K S hJ).M D ω) ((World.noise hd K S hJ).T o ψ a v ω) z j := by
  have := nonempty_shell (d := d)
  have hd2 : 2 ≤ d := by omega
  have hstr : IsStrongExpMetric ψ q D := by
    cases hD with
    | plane _ _ => omega
    | higher _ _ h => exact h.strong
  set W : World (d := d) P := .noise hd K S hJ with hW
  have hle : ∀ x : ℝ, 0 ≤ x → (2 : ℝ) ^ (-x) ≤ 1 := fun x hx => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hx)
  have hr0 : (0 : ℝ) < rad j := (rad j).2
  have hr1 : (rad j : ℝ) ≤ 1 := hle _ j.cast_nonneg
  have hε1 : (dep (v - j)).1 ≤ 1 := hle _ (l.cast_nonneg.trans hv)
  have hl1 : (dep (l : ℝ)).1 ≤ 1 := hle _ l.cast_nonneg
  -- the world in the coordinates of the level
  obtain ⟨W', hk, g1, g2, g3⟩ := Slf.self_similar hd2 P W z ⟨(rad j : ℝ), hr0⟩
  have g4 := g2 o ρ₀ ho (dep (v - j)) (Or.inr ⟨hε1, (mul_le_of_le_one_left (dep (v - j)).2.le hr1).trans hε1⟩)
  have g5 := g2 none 0 trivial (dep l) (Or.inr ⟨hl1, (mul_le_of_le_one_left (dep (l : ℝ)).2.le hr1).trans hl1⟩)
  replace g3 := g3 ψ q D hD
  simp only at g1 g3 g4 g5
  set cs : Ω → ℝ := fun ω => HigherDimLQGMetric.sphereAvg (W.h ω) (rad j : ℝ) z with hcs
  replace g4 : ∀ᵐ ω ∂P, ∀ x, W.cut o (dep v) ω (z + (rad j : ℝ) • x) = W'.cut o (dep (v - j)) ω x + cs ω := by
    rw [Slf.dep_level v j]; exact g4
  replace g5 : ∀ᵐ ω ∂P, ∀ x, S.ht (j + l : ℕ) ω (z + (rad j : ℝ) • x) = W'.cut none (dep l) ω x + cs ω := by
    have e : (rad j : ℝ) * (dep (l : ℝ)).1 = (2 : ℝ) ^ (-(((j + l : ℕ) : ℝ≥0) : ℝ)) := by
      change (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(l : ℝ)) = _
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    filter_upwards [g5] with ω h x
    rw [← h x, ← S.hcut_sphere (j + l : ℕ) ω, ← e]; rfl
  -- the state and its law
  have hW'K : W'.ker = some K := hk
  have ho' : W'.Adm o ρ₀ := adm_of hk ho
  have m1 := (Slf.main_law d hd2 P P W' W' rfl o ρ₀ ho' (dep (v - j)) (Or.inr hε1)).1
  have m2 := (Slf.main_law d hd2 P P W' W' rfl none 0 (adm_of (W := W) hk trivial) (dep l) (Or.inr hl1)).1
  obtain ⟨m3, m4⟩ := Slf.main_law d hd2 P P W W' hk.symm o ρ₀ ho (dep (v - j)) (Or.inr hε1)
  let Z : Ω → St d := fun ω => (W'.h ω, W'.cut o (dep (v - j)) ω, W'.cut none (dep l) ω)
  have hZ : AEMeasurable Z P := m1.fst.prodMk (m1.snd.prodMk m2.snd)
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have hν : IsNormalizedLGF (fun s : St d => s.1) (P.map Z) := HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq measurable_fst W'.isNormalizedLGF (by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZ]; rfl)
  obtain ⟨X, hXm, hX0, hX⟩ := exists_goodS hD hstr (P.map Z) hν
  -- the hypothesis of the test at the scale one
  let π : St d → Distribution d × C(Space d, ℝ) := fun s => (s.1, s.2.1)
  have hπ : Measurable π := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have eπ : (P.map Z).map π = P.map fun ω => (W.h ω, W.cut o (dep (v - j)) ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hZ, m4]; rfl
  let H : Set (Distribution d × C(Space d, ℝ)) := {p | HypW t (B + B') (v - j) (fun g => Lcz.W ψ (D p.1).toExtMetric g) fun g => pathMet ψ (nfld ψ (a (dep (v - j))) p.2 + g)}
  have : IsProbabilityMeasure ((P.map Z).map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hH : NullMeasurableSet H ((P.map Z).map π) := nullMeasurable_hyp (Lim.measurable_D hD) t _ _ _ (ae_goodD hD hstr _ (h := Prod.fst) (HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq measurable_fst hν (by
    rw [Measure.map_map measurable_fst hπ]; rfl)))
  obtain ⟨A₀, hA₀, hA₀m, hA₀e⟩ := (hH.preimage ⟨hπ, Measure.AbsolutelyContinuous.rfl⟩).exists_measurable_subset_ae_eq
  have hWm : MeasurableSet {s : St d | s.2.2 ∈ Wgt d B'} := (measurable_snd.comp measurable_snd) (isClosed_wgt B').measurableSet
  have hA : MeasurableSet (X ∩ (A₀ ∩ {s : St d | s.2.2 ∈ Wgt d B'})) := hXm.inter (hA₀m.inter hWm)
  -- the noise of the level
  obtain ⟨Y, hY, hYe⟩ := obs_block S hd hR hl (sp_of ho) z (v := v) (by push_cast; linarith) hρ g1 (g4.mono fun ω h x => by rw [← h x, hW, cut_eq]) g5
  have hreg := Nog.ae_regular P hD W'.isNormalizedLGF
  obtain ⟨E, h1, h2, h3⟩ := exists_event (P := P) (HigherDimLQGMetric.wnsComplete_le _ _) (measurable_obs o (dep (v - j))) hZ hY hYe hA (G := fun ω => Z ω ∈ X ∧ _) ((ae_of_ae_map hZ (ae_iff.2 hX0)).and (hreg.and (g3.and (g4.and g5))))
  refine ⟨E, h1, h2.trans ?_, fun ω hω hco => ?_⟩
  · rw [compl_inter, compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [hX0, zero_add]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [measure_congr hA₀e.compl, ← preimage_compl, ← Measure.map_apply₀ hπ.aemeasurable hH.compl]
      rw [eπ] at hH ⊢
      rw [Measure.map_apply₀ m3 hH.compl]
      refine measure_mono_ae ?_
      filter_upwards [Nog.ae_regular P hD W.isNormalizedLGF] with ω h4 h5 h6
      exact h5 (hypW_of h4 h6)
    · rw [Measure.map_apply_of_aemeasurable hZ hWm.compl]
      exact hbd P W' hW'K
  · obtain ⟨⟨hs, i1, i2, i3, i4⟩, s₀, ⟨hs₀, hs₁, hs₂⟩, he⟩ := h3 ω hω
    have i5 : S.ht (j + l : ℕ) ω z = W'.cut none (dep l) ω 0 + cs ω := by simpa using i4 0
    have e : coarse S l z j ω = W'.cut none (dep l) ω - ContinuousMap.const _ (W'.cut none (dep l) ω 0) := ContinuousMap.ext fun x => by
      change S.ht (j + l : ℕ) ω (z + (rad j : ℝ) • x) - S.ht (j + l : ℕ) ω z = W'.cut none (dep l) ω x - W'.cut none (dep l) ω 0
      rw [i4, i5]; ring
    rw [e] at hco
    have key := core_det (α := a (dep (v - j))) hψ hB hB' hδ hδ1 hX (sp_of ho) hρ hρδ hs hs₀ he hco hs₂ ht hS (hA₀ hs₁)
    refine ⟨cs ω + W'.cut none (dep l) ω 0, ?_⟩
    change (t.loose _).On (v - j) (affMet (uD ψ q j _)⁻¹ (rad j) z (D (W.h ω)).toExtMetric) (affMet (uT ψ a v j _)⁻¹ (rad j) z (pathMet ψ (nfld ψ (a (dep v)) (W.cut o (dep v) ω))))
    rw [lvl_D i1 i2, lvl_T hψ ha i3]
    exact key

/-- **B1, noise model: `v₀` depends on the test only through the loss `δ` which it allows.** -/
theorem main_slk (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ l : ℕ, ∀ ψ p B : ℝ, 0 < ψ → 0 < p → 0 ≤ B → ∃ B₁ b : ℝ, 0 ≤ B₁ ∧ 0 ≤ b ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ v₀ : ℝ, 1 ≤ v₀ ∧ ∀ t : Tst, t.Ok → Slk t (Real.exp (ψ * δ)) → ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.noise hd K S hS).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
      ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ P ((World.noise hd K S hS).badHyp o ψ a D t B₁ (v - j)) + ENNReal.ofReal p ∧
        ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (t.loose b).At ψ q a v ((World.noise hd K S hS).M D ω) ((World.noise hd K S hS).T o ψ a v ω) z j := by
  have hlim : ∀ (x : ℝ) {η : ℝ}, 0 < η → ∃ n : ℕ, x * (2 : ℝ) ^ (-(n : ℝ)) ≤ η := fun x η hη => by
    have h1 : Tendsto (fun n : ℕ => x * (1 / 2 : ℝ) ^ n) atTop (𝓝 (x * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul x
    rw [mul_zero] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds hη)).exists
    exact ⟨n, by rwa [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow, ← one_div]⟩
  obtain ⟨R, hR⟩ := NonposCharge.exists_isKernelRadius K
  obtain ⟨l, hl⟩ := hlim R (η := 1 / 32) (by norm_num)
  refine ⟨l, fun ψ p B hψ hp hB => ?_⟩
  obtain ⟨B', hB', hbd⟩ := exists_bound hd K l hp
  refine ⟨B + B', 2 * (ψ * (B + B' + 1)), by positivity, by positivity, fun δ hδ hδ1 => ?_⟩
  obtain ⟨n, hn⟩ := hlim (B + B') hδ
  refine ⟨2 + l + n, by have := l.cast_nonneg (α := ℝ); have := n.cast_nonneg (α := ℝ); linarith, fun t ht hS q D hD Ω _ P _ S hJ o ρ₀ ho a ha v j z hv => ?_⟩
  obtain ⟨h1, h2⟩ := small hv
  have h3 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 n.cast_nonneg)
  have h4 : (0 : ℝ) < 2 ^ (-(n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  exact main_one hd hR hl hψ hB hB' hδ.le hδ1 hbd ht hS hD P S hJ ho ha z h1 (h2.trans (by linarith)) ((mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)).trans hn)

/-! ### The final theorems -/

/-- tests without a part `lm` -/
def NoLm : Tst → Prop
  | .lm _ _ _ => False
  | .and t t' => NoLm t ∧ NoLm t'
  | _ => True

theorem NoLm.slk {μ : ℝ} : ∀ {t : Tst}, NoLm t → Slk t μ
  | .pkg _, _ => trivial
  | .tau _ _, _ => trivial
  | .root _ _, _ => trivial
  | .junc _ _ _, _ => trivial
  | .lm _ _ _, h => h.elim
  | .and _ _, h => ⟨NoLm.slk h.1, NoLm.slk h.2⟩

/-- **B1, noise model, `v₀` before the test, for all tests without `lm`**; otherwise `Skel.StB1N`. -/
theorem main_s (d : ℕ) [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ l : ℕ, ∀ ψ p B : ℝ, 0 < ψ → 0 < p → 0 ≤ B → ∃ B₁ b v₀ : ℝ, 0 ≤ B₁ ∧ 0 ≤ b ∧ 1 ≤ v₀ ∧ ∀ t : Tst, t.Ok → NoLm t → ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.noise hd K S hS).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
      ∃ E : Set Ω, DeterminedBy P (noiseBlockSigma P S.W (noiseReg (1 / 8) 80 l z j)) E ∧ P Eᶜ ≤ P ((World.noise hd K S hS).badHyp o ψ a D t B₁ (v - j)) + ENNReal.ofReal p ∧
        ∀ ω ∈ E, coarse S l z j ω ∈ Wgt d B → (t.loose b).At ψ q a v ((World.noise hd K S hS).M D ω) ((World.noise hd K S hS).T o ψ a v ω) z j := by
  obtain ⟨l, H⟩ := main_slk hd K
  refine ⟨l, fun ψ p B hψ hp hB => ?_⟩
  obtain ⟨B₁, b, h1, h2, H⟩ := H ψ p B hψ hp hB
  obtain ⟨v₀, h3, H⟩ := H 1 one_pos le_rfl
  exact ⟨B₁, b, v₀, h1, h2, h3, fun t ht hn => H t ht hn.slk⟩

/-- **B1 for the package, noise model, `v₀` before `Λ`.** -/
theorem main_u (d : ℕ) [NeZero d] : Stp.StB1Nu d := fun hd K => by
  obtain ⟨l, H⟩ := main_s d hd K
  refine ⟨l, fun ψ p B hψ hp hB => ?_⟩
  obtain ⟨B₁, b, v₀, h1, h2, h3, H⟩ := H ψ p B hψ hp hB
  exact ⟨B₁, b, v₀, h1, h2, h3, fun Λ hΛ => H (.pkg Λ) hΛ trivial⟩

/-- **Step B1, noise model.** -/
theorem main (d : ℕ) [NeZero d] : Skel.StB1N d := fun hd K => by
  obtain ⟨l, H⟩ := main_slk hd K
  refine ⟨l, fun ψ p B hψ hp hB => ?_⟩
  obtain ⟨B₁, b, h1, h2, H⟩ := H ψ p B hψ hp hB
  refine ⟨B₁, b, h1, h2, fun t ht => ?_⟩
  obtain ⟨δ, h3, h4, h5⟩ := exists_slk hψ t ht
  obtain ⟨v₀, h6, H⟩ := H δ h3 h4
  exact ⟨v₀, h6, H t ht (h5 δ h3.le le_rfl)⟩

end

end AlmostSureLFPP.Evn
