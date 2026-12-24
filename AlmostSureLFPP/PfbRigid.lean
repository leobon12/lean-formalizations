import AlmostSureLFPP.PfbWorld
import AlmostSureLFPP.SlfLevel

/-!
# C3 (`d = 2`), part 6: depths above `k`; rigidity and one exact scaling step

`rigid_good`: let `k_n → ∞`, `v_n ≥ k_n`, and let `κ_{k_n}` have the package with one `Λ` at all depths `≤ v_n - 1`. Then RIGID gives convergence at the depths `v_n - j`, `j ≥ 1`; scaling by `1/2` gives it at `v_n`, in the unit `2^{-(1-ψq)} a(v_n - 1)` (`conv_scale`). So `Near`, B2 and `Cmp` give `Good` at `v_n`, although nothing is assumed there.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw sphereAvg)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pfb

variable {d : ℕ}

/-! ### Exact scaling -/

theorem epi_homeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {F : ℕ → β → ℝ≥0∞} {E : β → ℝ≥0∞} (h : Assembly.EpiConverges F E) (e : α ≃ₜ β) : Assembly.EpiConverges (fun n p => F n (e p)) fun p => E (e p) := by
  refine ⟨fun z x hz => h.1 (fun n => e (z n)) (e x) ((e.continuous.tendsto x).comp hz), fun x => ?_⟩
  obtain ⟨z, hz, hl⟩ := h.2 (e x)
  refine ⟨fun n => e.symm (z n), ?_, ?_⟩
  · have h1 := (e.symm.continuous.tendsto (e x)).comp hz
    rwa [e.symm_apply_apply] at h1
  · simpa only [e.apply_symm_apply] using hl

theorem conv_scale {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {κ : ℕ → Mollifier 2} {ρ v : ℕ → ℝ} {a : ℕ → Scale → ℝ} (hκ : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) (ha : ∀ n ε, 0 < a n ε)
    (hk : ∀ n, kap ψ q (a n) (v n) 1 = 1) (H : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P), W.ker = none → ConvSeq P ψ (fun n => W.φ (some (κ n)) ψ (a n) (v n - (1 : ℕ))) fun ω => D (W.h ω))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P) (hW : W.ker = none) : ConvSeq P ψ (fun n => W.φ (some (κ n)) ψ (a n) (v n)) fun ω => D (W.h ω) := by
  intro s hs
  obtain ⟨W', hk', hlev⟩ := Slf.exists_level le_rfl P W 0 1
  obtain ⟨t, ht, h1⟩ := H P W' (hk'.trans hW) s hs
  have hadm : ∀ n, W.Adm (some (κ n)) (ρ n) := fun n => by cases W <;> exact hκ n
  refine ⟨t, ht, ?_⟩
  filter_upwards [h1, ae_all_iff.2 fun n => hlev ψ q D hD (some (κ n)) (ρ n) (hadm n) (a n) (ha n) (v n) (.inl hW)] with ω h2 h3
  set u : ℝ := (uD ψ q 1 (sphereAvg (W.h ω) (rad 1) 0) : ℝ) with hu
  have hu0 : 0 < u := (uD ψ q 1 (sphereAvg (W.h ω) (rad 1) 0)).2
  have hr : (0 : ℝ) < rad 1 := (rad 1).2
  have e1 : ∀ x y : Space 2, W.M D ω (x, y) = ENNReal.ofReal u * W'.M D ω ((rad 1 : ℝ)⁻¹ • x, (rad 1 : ℝ)⁻¹ • y) := fun x y => by
    have h := Kap.smul_of_aff (congrArg Prod.fst (h3 0)) ((rad 1 : ℝ)⁻¹ • x) ((rad 1 : ℝ)⁻¹ • y)
    rwa [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne'] at h
  have e2 : ∀ (n : ℕ) (x y : Space 2), W.T (some (κ n)) ψ (a n) (v n) ω (x, y) = ENNReal.ofReal u * W'.T (some (κ n)) ψ (a n) (v n - (1 : ℕ)) ω ((rad 1 : ℝ)⁻¹ • x, (rad 1 : ℝ)⁻¹ • y) := fun n x y => by
    have h := Kap.smul_of_aff (congrArg Prod.snd (h3 n)) ((rad 1 : ℝ)⁻¹ • x) ((rad 1 : ℝ)⁻¹ • y)
    have h4 := uT_div_uD (ψ := ψ) (q := q) (v := v n) (c := sphereAvg (W.h ω) (rad 1) 0) (ha n) 1
    rw [hk n, div_eq_one_iff_eq hu0.ne'] at h4
    rwa [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne', h4] at h
  let e₁ : Space 2 ≃ₜ Space 2 := Homeomorph.smulOfNeZero (rad 1 : ℝ)⁻¹ (inv_pos.2 hr).ne'
  have h5 := epi_const_mul (epi_homeo h2 (e₁.prodCongr e₁)) (k := ENNReal.ofReal u) ENNReal.ofReal_ne_top
  have e3 : (fun p : Space 2 × Space 2 => ENNReal.ofReal u * D (W'.h ω) ((e₁.prodCongr e₁) p)) = D (W.h ω) := funext fun p => (e1 p.1 p.2).symm
  have e4 : (fun (n : ℕ) (p : Space 2 × Space 2) => ENNReal.ofReal u * lfppDist ψ (W'.φ (some (κ (s (t n)))) ψ (a (s (t n))) (v (s (t n)) - (1 : ℕ)) ω) ((e₁.prodCongr e₁) p)) = fun n p => lfppDist ψ (W.φ (some (κ (s (t n)))) ψ (a (s (t n))) (v (s (t n))) ω) p := by
    funext n p
    have h := e2 (s (t n)) p.1 p.2
    rw [World.T, World.T, pathMet_apply, pathMet_apply] at h
    exact h.symm
  rw [e3, e4] at h5
  exact h5

/-! ### Radii which grow slowly -/

theorem rad_shift {ρ v : ℕ → ℝ} (hv : Tendsto v atTop atTop) (h : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) (j : ℕ) : Tendsto (fun n => vk (ρ n) / (v n - j)) atTop (𝓝 0) := by
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [hv.eventually_ge_atTop (j : ℝ)] with n hn
    exact div_nonneg (by linarith [four_le_vk (ρ n)]) (sub_nonneg.2 hn)
  · filter_upwards [hv.eventually_ge_atTop (2 * j + 1 : ℝ)] with n hn
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have h4 := four_le_vk (ρ n)
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem small_rad {ρ v : ℕ → ℝ} (hρ : ∀ n, 0 ≤ ρ n) (hv : Tendsto v atTop atTop) (h : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0)) : Tendsto (fun n => (dep (v n)).1 * (1 + ρ n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => v n * (1 - vk (ρ n) / v n)) atTop atTop := hv.atTop_mul_pos one_pos (by simpa using h.const_sub 1)
  have h2 := (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp h1)
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (dep (v n)).2.le (by linarith [hρ n])) ?_ h2
  filter_upwards [hv.eventually_gt_atTop 0] with n hn
  have e : (2 : ℝ) ^ vk (ρ n) = 16 * max (ρ n) 0 + 16 := Real.rpow_logb two_pos (by norm_num) (by positivity)
  have e2 : -(v n * (1 - vk (ρ n) / v n)) = -v n + vk (ρ n) := by field_simp; ring
  simp only [Function.comp_apply]
  rw [e2, Real.rpow_add two_pos, e, max_eq_left (hρ n)]
  exact mul_le_mul_of_nonneg_left (by linarith [hρ n]) (dep (v n)).2.le

theorem vk_nat {C₀ : ℝ} (hC : 0 < C₀) : Tendsto (fun k : ℕ => vk (C₀ * (k + 1)) / k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ => 16 * (C₀ * ((k : ℝ) + 1)) + 16) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hC)).const_mul_atTop (by norm_num))
  have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp h0
  have h2 : Tendsto (fun k : ℕ => 16 * C₀ + (16 * C₀ + 16) / (k : ℝ)) atTop (𝓝 (16 * C₀ + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h3 := (h1.mul h2).div_const (Real.log 2)
  rw [zero_mul, zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : 0 < 16 * (C₀ * ((k : ℝ) + 1)) + 16 := by positivity
  simp only [Function.comp_apply, id]
  rw [vk, max_eq_left (by positivity), Real.logb]
  have h5 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  field_simp
  ring

/-! ### Rigidity -/

/-- the body of `Rig 2` for the field model -/
def RigP (p₀ : ℝ) : Prop := ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (s : ℝ), 0 < ψ → IsCh 2 ψ q → (2 = 2 ∨ q ≤ 0) → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √(2 : ℕ)) → IsNormalized s D →
  ∀ Λ : ℝ, 1 ≤ Λ → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P), W.ker = none → ∀ (o : ℕ → Option (Mollifier 2)) (ρ v : ℕ → ℝ), W.Seq o ψ (fun n => W.med (o n) ψ s) D Λ p₀ ρ v →
    ConvSeq P ψ (fun n => W.φ (o n) ψ (W.med (o n) ψ s) (v n)) fun ω => D (W.h ω)

theorem rigP (h : StC2) : ∃ p₀ : ℝ, 0 < p₀ ∧ RigP p₀ := h le_rfl none

/-- RIGID for kernels with packages in the canonical world -/
theorem conv_of_pkg {p₀ : ℝ} (hR : RigP p₀) {ψ q s : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hq : IsCh 2 ψ q) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs1 : s < 1 / (100 * √(2 : ℕ))) (hN : IsNormalized s D) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {κ : ℕ → Mollifier 2} {ρ v : ℕ → ℝ} (hκ : ∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) (hv : Tendsto v atTop atTop) (hr : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0))
    (H : ∀ n w, 0 ≤ w → w ≤ v n → W₀.Pkg (some (κ n)) ψ (md ψ s (κ n)) D Λ p₀ w) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P) (hW : W.ker = none) :
    ConvSeq P ψ (fun n => W.φ (some (κ n)) ψ (md ψ s (κ n)) (v n)) fun ω => D (W.h ω) := by
  have h1 := hR ψ q D s (Dir.pos_of_isLQGMetric hD) hq (.inl rfl) hD hs hs1 hN Λ hΛ P W hW (fun n => some (κ n)) ρ v
  simp only [med_eq W hW] at h1
  exact h1 ⟨hv, hr, fun n => ⟨by cases W <;> exact hκ n, md_pos hs _, fun w hw => pkg_all (H n w (by linarith [hw.1, four_le_vk (ρ n)]) hw.2) W hW⟩⟩

theorem rigid_good (h2 : StB2 2) {p₀ : ℝ} (hR : RigP p₀) {κ : ℕ → Mollifier 2} (hκ : NearHeat κ) {ψ q s : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hq : IsCh 2 ψ q) (hD : IsLQGMetric ψ q D) (hs : 0 < s) (hs1 : s < 1 / (100 * √(2 : ℕ))) (hN : IsNormalized s D)
    {p : ℝ} (hp : 0 < p) : ∃ B C₁ : ℝ, 0 ≤ B ∧ 1 ≤ C₁ ∧ ∀ (J : ℕ) (δ Λ : ℝ), 0 < δ → 1 ≤ Λ → ∀ (k : ℕ → ℕ) (v : ℕ → ℝ), Tendsto k atTop atTop → (∀ n, (k n : ℝ) ≤ v n) →
      (∀ n w, 0 ≤ w → w ≤ v n - 1 → W₀.Pkg (some (κ (k n))) ψ (md ψ s (κ (k n))) D Λ p₀ w) → ∀ᶠ n in atTop, Good ψ q D (κ (k n)) (md ψ s (κ (k n))) B J C₁ δ p (v n) := by
  have hψ := Dir.pos_of_isLQGMetric hD
  obtain ⟨f, hf⟩ := Dir.main_g 2 le_rfl none
  obtain ⟨C, hC, h2⟩ := h2 le_rfl ψ q D hD f hf.dir 1 p le_rfl hp
  obtain ⟨K, hK, H⟩ := good_of hD hs
  obtain ⟨C₀, hC₀, hsupp⟩ := hκ.supp
  refine ⟨1 + 2 * Real.log K, K ^ 2 * C, by have := Real.log_nonneg hK; positivity, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hC, fun J δ Λ hδ hΛ k v hk hkv hpkg => ?_⟩
  have hkt : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hv : Tendsto v atTop atTop := tendsto_atTop_mono hkv hkt
  set ρ : ℕ → ℝ := fun n => C₀ * (k n + 1) with hρ
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => by positivity
  have hrad : Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((vk_nat hC₀).comp hk) ?_ ?_
    · filter_upwards [hv.eventually_gt_atTop 0] with n hn
      exact div_nonneg (by linarith [four_le_vk (ρ n)]) hn.le
    · filter_upwards [hkt.eventually_gt_atTop 0] with n hn
      exact div_le_div_of_nonneg_left (by linarith [four_le_vk (ρ n)]) hn (hkv n)
  have hvj : ∀ j : ℕ, Tendsto (fun n => v n - j) atTop atTop := fun j => tendsto_atTop_add_const_right _ _ hv
  -- the unit at the depth `v_n` comes from the depth `v_n - 1`
  have hne : ∀ (n j : ℕ), 1 ≤ j → dep (v n - j) ≠ dep (v n) := fun n j hj h => by
    have h1 := congrArg dpt h
    rw [dpt_dep, dpt_dep] at h1
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hr0 : (0 : ℝ) < (rad 1 : ℝ) ^ (1 - ψ * q) := Real.rpow_pos_of_pos (rad 1).2 _
  set a : ℕ → Scale → ℝ := fun n => Function.update (md ψ s (κ (k n))) (dep (v n)) ((rad 1 : ℝ) ^ (1 - ψ * q) * md ψ s (κ (k n)) (dep (v n - (1 : ℕ)))) with had
  have haj : ∀ (n j : ℕ), 1 ≤ j → a n (dep (v n - j)) = md ψ s (κ (k n)) (dep (v n - j)) := fun n j hj => Function.update_of_ne (hne n j hj) _ _
  have ha0 : ∀ n, a n (dep (v n)) = (rad 1 : ℝ) ^ (1 - ψ * q) * md ψ s (κ (k n)) (dep (v n - (1 : ℕ))) := fun n => Function.update_self _ _ _
  have ha : ∀ n ε, 0 < a n ε := fun n ε => by
    by_cases h : ε = dep (v n)
    · rw [h, ha0]; exact mul_pos hr0 (md_pos hs _ _)
    · rw [had]; simp only [Function.update_of_ne h]; exact md_pos hs _ _
  have hkap : ∀ n, kap ψ q (a n) (v n) 1 = 1 := fun n => by
    rw [kap, ha0, haj n 1 le_rfl, ← mul_div_assoc]
    exact div_self (mul_pos hr0 (md_pos hs _ _)).ne'
  -- convergence at the depths `v_n - j`, `j ≥ 1`, and then `j = 0`
  have hconv1 : ∀ j : ℕ, 1 ≤ j → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P), W.ker = none → ConvSeq P ψ (fun n => W.φ (some (κ (k n))) ψ (a n) (v n - j)) fun ω => D (W.h ω) := fun j hj {Ω} _ P _ W hW => by
    have h3 := conv_of_pkg hR hq hD hs hs1 hN hΛ (κ := fun n => κ (k n)) (ρ := ρ) (v := fun n => v n - j) (fun n => hsupp (k n)) (hvj j) (rad_shift hv hrad j) (fun n w h0 h1 => hpkg n w h0 (h1.trans (sub_le_sub_left (by exact_mod_cast hj) _))) P W hW
    have e : (fun n => W.φ (some (κ (k n))) ψ (a n) (v n - j)) = fun n => W.φ (some (κ (k n))) ψ (md ψ s (κ (k n))) (v n - j) := funext fun n => by unfold World.φ; rw [haj n j hj]
    rw [e]; exact h3
  have hconv : ∀ j : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P), W.ker = none → ConvSeq P ψ (fun n => W.φ (some (κ (k n))) ψ (a n) (v n - j)) fun ω => D (W.h ω) := fun j {Ω} _ P _ W hW => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Nat.cast_zero, sub_zero]
      exact conv_scale hD (ρ := ρ) (fun n => hsupp (k n)) ha hkap (hconv1 1 le_rfl) P W hW
    · exact hconv1 j hj P W hW
  have hnear : ∀ j : ℕ, Near (normLGFLaw 2) ψ 1 f (fun ω => D (W₀.h ω)) fun n => W₀.φ (some (κ (k n))) ψ (a n) (v n - j) := fun j =>
    near_seq hf hD (a := fun n => a n (dep (v n - j))) (hvj j) hρ0 (fun n => hsupp (k n)) (small_rad hρ0 (hvj j) (rad_shift hv hrad j)) (hconv j) _ W₀ rfl
  have hnear0 := hnear 0
  simp only [Nat.cast_zero, sub_zero] at hnear0
  exact H (fun n => κ (k n)) ρ a v (fun n => hsupp (k n)) ha hv (fun j => cmp2_of_near hD hf.dir Exq.isNormalizedLGF_id (hnear j)) J C δ p hC (h2 δ hδ (normLGFLaw 2) id Exq.isNormalizedLGF_id _ hnear0)

end AlmostSureLFPP.Pfb
