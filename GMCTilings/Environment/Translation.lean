import GMCTilings.Environment.TransAbstract
import GMCTilings.Environment.LocalApprox
import GMCTilings.Environment.Stationary
import GMCTilings.Clock.JointMeasurable

/-!
# T5 Theorem 6.5 from the stationarity of the environment seen from the LBM and the exterior averages

* `shiftEnv z p`: the translation `θ_z p = S_{z,1} p`, computed on the locally finite parts, so that it is jointly measurable;
* `envOf`, `lbmOf`, `envLBM t`: the environment `(ν_h, 𝒫)`, the LBM `X` of `ν_h` along the Wiener path, and the environment seen from
  `X_t`; `blockAvg G x j = ∫_j^{j+1} G(θ_{X_t} ω) dt`;
* `extSigmaU R h N`: the exterior σ-algebra `σ(h|_{U_R}, 𝒫|_{U_R})` of the unmarked process;
* `LBMStationarity`: (a) at every fixed time `t`, `θ_{X_t} ω` has the law of `ω` on dilation-invariant functions; (b) the integer-time
  blocks of a dilation-invariant `G` form a stationary sequence (T5 Lemma 6.0, as used in Step 2);
* `ExteriorAverages`: the Cesàro averages of the blocks of `g ∘ locs k` are asymptotically `L¹`-close to `𝒜_R ⊗ σ(W)`-measurable
  variables, for every `R ≥ 1` (T5 Theorem 6.5, Steps 4 and 5, with Lemma 6.4 and Lemma 6.N);
* `translationTriviality_of_lbm`: **Theorem 6.5** for a cone with its process, from these two properties and the triviality of the
  exterior tail.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Finset
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric ParameterizedWalk

variable {d : ℕ}

/-! ### Translations through the locally finite parts -/

/-- `θ_z p = S_{z,1} p`, on the locally finite parts. -/
noncomputable def shiftEnv (z : Euc d) (p : EnvPair d) : EnvPair d := simPair z 1 (locPart p.1, locPart p.2)

lemma shiftEnv_eq {p : EnvPair d} (h1 : LocFinite p.1) (h2 : LocFinite p.2) (z : Euc d) : shiftEnv z p = simPair z 1 p := by
  rw [shiftEnv, h1.locPart_eq, h2.locPart_eq]

lemma measurable_shiftEnv : Measurable fun q : Euc d × EnvPair d => shiftEnv q.1 q.2 := by
  refine Measurable.prodMk ?_ ?_
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h := measurable_simMeasure_locPart_apply (Y := Euc d × EnvPair d) (F := fun q => q.2.1)
      (measurable_fst.comp measurable_snd) measurable_fst (R := fun _ => 1) measurable_const (S := Set.univ ×ˢ A)
      (MeasurableSet.univ.prod hA)
    have e' : ∀ q : Euc d × EnvPair d, Prod.mk q ⁻¹' ((Set.univ : Set (Euc d × EnvPair d)) ×ˢ A) = A := fun q => by ext; simp
    simp only [e'] at h
    exact h
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h := measurable_map_simPt_locPart_apply (Y := Euc d × EnvPair d) (F := fun q => q.2.2)
      (measurable_snd.comp measurable_snd) measurable_fst (R := fun _ => 1) measurable_const (S := Set.univ ×ˢ A)
      (MeasurableSet.univ.prod hA)
    have e' : ∀ q : Euc d × EnvPair d, Prod.mk q ⁻¹' ((Set.univ : Set (Euc d × EnvPair d)) ×ˢ A) = A := fun q => by ext; simp
    simp only [e'] at h
    exact h

/-- Invariance under the dilations about `0`, on regular environments. -/
def DilInv {β : Type*} (Φ : EnvPair d → β) : Prop :=
  ∀ p, RegPair p → ∀ r : ℝ, 0 < r → Φ (simPair 0 r p) = Φ p

lemma simPair_zero_one (p : EnvPair d) : simPair 0 1 p = p := by
  have h1 : simPt (0 : Euc d) 1 = id := funext simPt_zero_one
  have h2 : simFactor d 1 = 1 := by simp [simFactor]
  simp only [simPair, simMeasure, h1, Measure.map_id, h2, one_smul]

lemma mem_goodPair_simPair_zero_iff (hd : 1 ≤ d) (p : EnvPair d) {r : ℝ} (hr : 0 < r) :
    simPair 0 r p ∈ goodPair d ↔ p ∈ goodPair d := by
  refine ⟨fun h => ?_, fun h => simPair_zero_mem_goodPair hd h hr⟩
  have := simPair_zero_mem_goodPair hd h (inv_pos.2 hr)
  rwa [simPair_simPair 0 0 hr (inv_pos.2 hr), smul_zero, add_zero, mul_inv_cancel₀ hr.ne', simPair_zero_one] at this

lemma dilInv_indicator_goodPair (hd : 1 ≤ d) {β : Type*} [Zero β] (Φ : EnvPair d → β) (hΦ : DilInv Φ) :
    DilInv ((goodPair d).indicator Φ) := by
  intro p hp r hr
  by_cases hg : p ∈ goodPair d
  · rw [indicator_of_mem ((mem_goodPair_simPair_zero_iff hd p hr).2 hg), indicator_of_mem hg, hΦ p hp r hr]
  · rw [indicator_of_notMem (fun h => hg ((mem_goodPair_simPair_zero_iff hd p hr).1 h)), indicator_of_notMem hg]

/-! ### The cone, its LBM, and the environment seen from the LBM -/

section Setting

variable {Ω : Type} [MeasurableSpace Ω]

/-- The environment `(ν_h, 𝒫)`. -/
noncomputable def envOf (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (ω : Ω) : EnvPair d :=
  (gmc (alpha d γ) (h ω), N ω)

/-- The LBM of `ν_h` along the Wiener path. -/
noncomputable def lbmOf (γ : ℝ) (h : Ω → DistRd d) (x : Ω × BrownianPath d) : PathSpace d :=
  lbmPath (gmc (alpha d γ) (h x.1)) x.2

/-- The environment seen from the LBM at time `t`: `θ_{X_t} ω`. -/
noncomputable def envLBM (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (t : ℝ≥0) (x : Ω × BrownianPath d) : EnvPair d :=
  shiftEnv ((lbmOf γ h x).path t) (envOf γ h N x.1)

/-- The block `∫_j^{j+1} G(θ_{X_t} ω) dt`. -/
noncomputable def blockAvg (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (G : EnvPair d → ℝ)
    (x : Ω × BrownianPath d) (j : ℕ) : ℝ :=
  ∫ t in (j : ℝ)..((j : ℝ) + 1), G (envLBM γ h N t.toNNReal x)

/-- The exterior σ-algebra `σ(h|_{U_R}, 𝒫|_{U_R})` of the unmarked process. -/
@[instance_reducible] noncomputable def extSigmaU (R : ℕ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : MeasurableSpace Ω :=
  (⨆ φ : {φ : TestRd d // tsupport φ ⊆ exteriorSet R}, MeasurableSpace.comap (fun ω => h ω φ.1) inferInstance) ⊔
    ⨆ A : {A : Set (Euc d) // MeasurableSet A ∧ A ⊆ exteriorSet R}, MeasurableSpace.comap (fun ω => N ω A.1) inferInstance

lemma extSigmaU_le {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hh : Measurable h) (hN : Measurable N) (R : ℕ) :
    extSigmaU R h N ≤ (inferInstance : MeasurableSpace Ω) := by
  refine sup_le (iSup_le fun φ => ?_) (iSup_le fun A => ?_)
  · exact ((measurable_distOn_apply φ.1).comp hh).comap_le
  · exact ((Measure.measurable_coe A.2.1).comp hN).comap_le

/-- **The stationarity of the environment seen from the LBM** (T5 Lemma 6.0, as used in Theorem 6.5). -/
def LBMStationarity (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : Prop :=
  (∀ (t : ℝ≥0) (Φ : EnvPair d → ℝ≥0∞), Measurable Φ → DilInv Φ →
    ∫⁻ x, Φ (envLBM γ h N t x) ∂(P.prod (euclideanWienerLaw d)) = ∫⁻ ω, Φ (envOf γ h N ω) ∂P) ∧
  ∀ G : EnvPair d → ℝ, Measurable G → (∃ C, ∀ p, |G p| ≤ C) → DilInv G →
    ((P.prod (euclideanWienerLaw d)).map (blockAvg γ h N G)).map seqShift = (P.prod (euclideanWienerLaw d)).map (blockAvg γ h N G)

/-- **The exterior averages** (T5 Theorem 6.5, Steps 4 and 5). -/
def ExteriorAverages (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, 2 ≤ k → ∀ g : (Fin (k + 1) → EnvPair d) → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
    ∃ B : ℕ → Ω × BrownianPath d → ℝ, (∀ n, Measurable[(extSigmaU R h N).prod inferInstance] (B n)) ∧
      Tendsto (fun n : ℕ => ∫⁻ x, ‖(n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N (g ∘ locs k) x j - B n x‖ₑ
        ∂(P.prod (euclideanWienerLaw d))) atTop (𝓝 0)

variable {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)}

lemma measurable_envOf (hh : Measurable h) (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hN : Measurable N) : Measurable (envOf γ h N) :=
  (hg.comp hh).prodMk hN

lemma measurable_lbmOf (hh : Measurable h) : Measurable (lbmOf (d := d) γ h) := by
  have h1 : Measurable fun p : DistRd d × BrownianPath d => lbmPath (gmc (alpha d γ) p.1) p.2 := measurable_lbmPath_gmc _
  have h2 : Measurable fun x : Ω × BrownianPath d => (h x.1, x.2) := (hh.comp measurable_fst).prodMk measurable_snd
  unfold lbmOf
  exact Measurable.comp (g := fun p : DistRd d × BrownianPath d => lbmPath (gmc (alpha d γ) p.1) p.2)
    (f := fun x : Ω × BrownianPath d => (h x.1, x.2)) h1 h2

lemma measurable_envAt_uncurry (hh : Measurable h) (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hN : Measurable N) : Measurable fun q : ℝ≥0 × (Ω × BrownianPath d) => envLBM γ h N q.1 q.2 := by
  have hX : Measurable fun q : ℝ≥0 × (Ω × BrownianPath d) => (lbmOf γ h q.2).path q.1 := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (x : Ω × BrownianPath d) => (lbmOf γ h x).path t)
      (fun x => (lbmOf γ h x).path.continuous) fun t => (PathSpace.measurable_eval t).comp (measurable_lbmOf hh)
    exact this
  have hE : Measurable fun q : ℝ≥0 × (Ω × BrownianPath d) => envOf γ h N q.2.1 :=
    (measurable_envOf hh hg hN).comp (measurable_fst.comp measurable_snd)
  unfold envLBM
  exact Measurable.comp (g := fun q : Euc d × EnvPair d => shiftEnv q.1 q.2)
    (f := fun q : ℝ≥0 × (Ω × BrownianPath d) => ((lbmOf γ h q.2).path q.1, envOf γ h N q.2.1)) measurable_shiftEnv
    (hX.prodMk hE)

lemma measurable_blockAvg (hh : Measurable h) (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hN : Measurable N) {G : EnvPair d → ℝ} (hG : Measurable G) (j : ℕ) : Measurable fun x => blockAvg γ h N G x j := by
  have h1 := measurable_envAt_uncurry hh hg hN
  have h2 : Measurable fun q : (Ω × BrownianPath d) × ℝ => (q.2.toNNReal, q.1) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have hm : Measurable fun q : (Ω × BrownianPath d) × ℝ => G (envLBM γ h N q.2.toNNReal q.1) :=
    hG.comp (Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => envLBM γ h N q.1 q.2)
      (f := fun q : (Ω × BrownianPath d) × ℝ => (q.2.toNNReal, q.1)) h1 h2)
  have e : ∀ x, blockAvg γ h N G x j = ∫ t in Ioc (j : ℝ) ((j : ℝ) + 1), G (envLBM γ h N t.toNNReal x) := fun x =>
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [e]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (j : ℝ) ((j : ℝ) + 1)))).measurable

lemma abs_blockAvg_le {G : EnvPair d → ℝ} {C : ℝ} (hC : ∀ p, |G p| ≤ C) (x : Ω × BrownianPath d) (j : ℕ) :
    |blockAvg γ h N G x j| ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ)) (b := (j : ℝ) + 1) (C := C)
    (f := fun t => G (envLBM γ h N t.toNNReal x)) fun t _ => by rw [Real.norm_eq_abs]; exact hC _
  rw [Real.norm_eq_abs, show |(j : ℝ) + 1 - j| = 1 by norm_num, mul_one] at this
  exact this

end Setting

/-! ### Step 3 at a fixed time -/

section Main

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {N : Ω → Config (Euc d)}

lemma measurable_envLBM (hh : Measurable h) (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hN : Measurable N) (t : ℝ≥0) : Measurable (envLBM γ h N t) :=
  Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => envLBM γ h N q.1 q.2)
    (f := fun x : Ω × BrownianPath d => (t, x)) (measurable_envAt_uncurry hh hg hN) (measurable_const.prodMk measurable_id)

/-- At every fixed time, the environment seen from the LBM is good, almost surely. -/
lemma ae_envLBM_mem_goodPair (hd : 1 ≤ d) (hh : Measurable h) (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hN : Measurable N) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d) (hS : LBMStationarity γ P h N) (t : ℝ≥0) :
    ∀ᵐ x ∂(P.prod (euclideanWienerLaw d)), envLBM γ h N t x ∈ goodPair d := by
  have hm : Measurable ((goodPair d).indicator (1 : EnvPair d → ℝ≥0∞)) := measurable_one.indicator measurableSet_goodPair
  have h1 := hS.1 t _ hm (dilInv_indicator_goodPair hd 1 fun _ _ _ _ => rfl)
  have h2 : ∫⁻ ω, (goodPair d).indicator (1 : EnvPair d → ℝ≥0∞) (envOf γ h N ω) ∂P = 1 := by
    rw [lintegral_congr_ae (hgood.mono fun ω hω => indicator_of_mem hω (1 : EnvPair d → ℝ≥0∞))]
    simp
  rw [h2] at h1
  have hAt := measurable_envLBM hh hg hN t
  have h3 : (P.prod (euclideanWienerLaw d)) (envLBM γ h N t ⁻¹' goodPair d) = 1 := by
    rw [← h1, ← lintegral_indicator_one (hAt measurableSet_goodPair)]
    rfl
  have h4 : (P.prod (euclideanWienerLaw d)) (envLBM γ h N t ⁻¹' goodPair d)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (hAt measurableSet_goodPair)]
    exact h3
  exact measure_eq_zero_iff_ae_notMem.1 h4 |>.mono fun x hx => by simpa using hx

/-- **Step 3 at time `t`**: `E|F(ω) - G(θ_{X_t} ω)| = E|F - G|`. -/
lemma lintegral_sub_envLBM_eq (hd : 1 ≤ d) (hh : Measurable h)
    (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d) (hS : LBMStationarity γ P h N) {F G : EnvPair d → ℝ} (hF : Measurable F)
    (hinv : IsInvariantEnv F) (hG : Measurable G) (hGinv : DilInv G) (t : ℝ≥0) :
    ∫⁻ x, ‖F (envOf γ h N x.1) - G (envLBM γ h N t x)‖ₑ ∂(P.prod (euclideanWienerLaw d)) =
      ∫⁻ ω, ‖F (envOf γ h N ω) - G (envOf γ h N ω)‖ₑ ∂P := by
  set Ψ : EnvPair d → ℝ≥0∞ := (goodPair d).indicator fun p => ‖F p - G p‖ₑ with hΨdef
  have hΨm : Measurable Ψ := ((hF.sub hG).enorm).indicator measurableSet_goodPair
  have hΨ : DilInv Ψ := by
    intro p hp r hr
    by_cases hgp : p ∈ goodPair d
    · have hgp' := simPair_zero_mem_goodPair hd hgp hr
      rw [hΨdef, indicator_of_mem hgp', indicator_of_mem hgp, hinv p hgp 0 r hr hgp', hGinv p hp r hr]
    · rw [hΨdef, indicator_of_notMem (fun hh' => hgp ((mem_goodPair_simPair_zero_iff hd p hr).1 hh')),
        indicator_of_notMem hgp]
  have hgood1 : ∀ᵐ x ∂(P.prod (euclideanWienerLaw d)), envOf γ h N x.1 ∈ goodPair d :=
    Measure.quasiMeasurePreserving_fst.ae hgood
  have hgoodt := ae_envLBM_mem_goodPair hd hh hg hN hgood hS t
  calc ∫⁻ x, ‖F (envOf γ h N x.1) - G (envLBM γ h N t x)‖ₑ ∂(P.prod (euclideanWienerLaw d))
      = ∫⁻ x, Ψ (envLBM γ h N t x) ∂(P.prod (euclideanWienerLaw d)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgood1, hgoodt] with x hx1 hxt
        have hreg := regPair_of_mem_goodPair hd hx1
        have he : envLBM γ h N t x = simPair ((lbmOf γ h x).path t) 1 (envOf γ h N x.1) :=
          shiftEnv_eq hreg.1 hreg.2.1 _
        rw [hΨdef, indicator_of_mem hxt]
        congr 2
        rw [he, hinv _ hx1 _ 1 one_pos (he ▸ hxt)]
    _ = ∫⁻ ω, Ψ (envOf γ h N ω) ∂P := hS.1 t Ψ hΨm hΨ
    _ = ∫⁻ ω, ‖F (envOf γ h N ω) - G (envOf γ h N ω)‖ₑ ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgood] with ω hω
        rw [hΨdef, indicator_of_mem hω]

/-- `F - (1/n) ∫_0^n G` is bounded by `(1/n) ∫_0^n |F - G|`, for the blocks. -/
lemma enorm_sub_avg_le {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)}
    (hh : Measurable h) (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    {G : EnvPair d → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ p, |G p| ≤ C) (c : ℝ) (x : Ω × BrownianPath d) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖c - (n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N G x j‖ₑ ≤
      (n : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) n, ‖c - G (envLBM γ h N t.toNNReal x)‖ₑ := by
  set f : ℝ → ℝ := fun t => G (envLBM γ h N t.toNNReal x) with hf
  have hfm : Measurable f := by
    have h1 := measurable_envAt_uncurry hh hg hN
    exact hG.comp (Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => envLBM γ h N q.1 q.2)
      (f := fun t : ℝ => (t.toNNReal, x)) h1 (measurable_real_toNNReal.prodMk measurable_const))
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := C)).mono_fun hfm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => by
      show ‖f t‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hC _).trans (le_abs_self C)
  have hsum : ∑ j ∈ range n, blockAvg γ h N G x j = ∫ t in (0 : ℝ)..n, f t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := fun j : ℕ => (j : ℝ)) (n := n)
      fun k _ => hint _ _
    simp only [Nat.cast_zero, Nat.cast_succ] at this
    exact this
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : c - (n : ℝ)⁻¹ * ∑ j ∈ range n, blockAvg γ h N G x j = (n : ℝ)⁻¹ * ∫ t in Ioc (0 : ℝ) n, (c - f t) := by
    rw [hsum, intervalIntegral.integral_of_le hn0', integral_sub (integrable_const c) ((hint 0 n).1),
      setIntegral_const, Real.volume_real_Ioc_of_le hn0', sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]
  rw [e, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.2 hn0'), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  gcongr
  exact enorm_integral_le_lintegral_enorm _

/-- **T5 Theorem 6.5** for a cone with its process, from the stationarity of the environment seen from the LBM, the exterior
averages and the triviality of the exterior tail. -/
theorem translationTriviality_of_lbm {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hd : 1 ≤ d) (hh : Measurable h)
    (hg : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d) (htail : TailTrivial (fun R => extSigmaU R h N) P)
    (hS : LBMStationarity γ P h N) (hE : ExteriorAverages γ P h N) : TranslationTriviality γ P h N := by
  intro F hF ⟨C, hC⟩ hinv
  set μW := euclideanWienerLaw d with hμW
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  have henv := measurable_envOf hh hg hN
  set μ := P.map (envOf γ h N) with hμ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff henv.aemeasurable).2 inferInstance
  have hgoodμ : ∀ᵐ p ∂μ, p ∈ goodPair d := (ae_map_iff henv.aemeasurable measurableSet_goodPair).2 hgood
  set Fω : Ω → ℝ := fun ω => F (envOf γ h N ω) with hFω
  have hFωm : Measurable Fω := hF.comp henv
  have hFωi : Integrable Fω P :=
    Integrable.of_bound hFωm.aestronglyMeasurable C (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have key : ∀ η : ℝ≥0∞, 0 < η → ∫⁻ ω, ‖Fω ω - ∫ x, Fω x ∂P‖ₑ ∂P ≤ 2 * η := by
    intro η hη
    obtain ⟨k, hk2, g, hgm, hgC, hFg⟩ := exists_locs_approx hd hgoodμ hF hC hinv hη
    have hGm : Measurable (g ∘ locs k) := hgm.comp (measurable_locs k)
    have hGC : ∀ p, |(g ∘ locs k) p| ≤ C := fun p => hgC _
    have hGinv : DilInv (g ∘ locs k) := fun p hp r hr => by simp only [Function.comp, locs_simPair_zero hp hr]
    have hFG : ∫⁻ ω, ‖F (envOf γ h N ω) - (g ∘ locs k) (envOf γ h N ω)‖ₑ ∂P < η := by
      have hm : Measurable fun p : EnvPair d => ‖F p - g (locs k p)‖ₑ := (hF.sub hGm).enorm
      rw [hμ, lintegral_map hm henv] at hFg
      exact hFg
    -- Step 2: the ergodic averages
    set Y := blockAvg γ h N (g ∘ locs k) with hYdef
    have hYm : Measurable Y := measurable_pi_iff.2 fun j => measurable_blockAvg hh hg hN hGm j
    set νY := (P.prod μW).map Y with hνY
    have : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
    have hbound : ∀ᵐ s ∂νY, |s 0| ≤ C :=
      (ae_map_iff hYm.aemeasurable (measurableSet_le ((measurable_pi_apply 0).abs) measurable_const)).2
        (Eventually.of_forall fun x => abs_blockAvg_le hGC x 0)
    obtain ⟨z, hzsm, -, hz⟩ := exists_tendsto_cesaro_of_stationary (hS.2 _ hGm ⟨C, hGC⟩ hGinv) hbound
    set Av : ℕ → Ω × BrownianPath d → ℝ := fun n x => (n : ℝ)⁻¹ * ∑ j ∈ range n, Y x j with hAv
    have hAvm : ∀ n, Measurable (Av n) := fun n =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp hYm)
    have hZm : Measurable (z ∘ Y) := hzsm.measurable.comp hYm
    have hconv : Tendsto (fun n => ∫⁻ x, ‖Av n x - (z ∘ Y) x‖ₑ ∂(P.prod μW)) atTop (𝓝 0) := by
      have hle : ∀ n : ℕ, ∫⁻ x, ‖Av n x - (z ∘ Y) x‖ₑ ∂(P.prod μW) ≤
          eLpNorm (fun s : ℕ → ℝ => (n : ℝ)⁻¹ * ∑ j ∈ range n, s j - z s) 2 νY := by
        intro n
        have hm : Measurable fun s : ℕ → ℝ => (n : ℝ)⁻¹ * ∑ j ∈ range n, s j - z s :=
          (measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)).sub hzsm.measurable
        calc ∫⁻ x, ‖Av n x - (z ∘ Y) x‖ₑ ∂(P.prod μW)
            = ∫⁻ s, ‖(n : ℝ)⁻¹ * ∑ j ∈ range n, s j - z s‖ₑ ∂νY := by
              rw [hνY, lintegral_map hm.enorm hYm]
              rfl
          _ = eLpNorm (fun s : ℕ → ℝ => (n : ℝ)⁻¹ * ∑ j ∈ range n, s j - z s) 1 νY :=
              (eLpNorm_one_eq_lintegral_enorm).symm
          _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hm.aestronglyMeasurable
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun n => bot_le) hle
    -- Step 3
    set c₀ := ∫⁻ ω, ‖F (envOf γ h N ω) - (g ∘ locs k) (envOf γ h N ω)‖ₑ ∂P with hc₀
    have hclose : ∀ᶠ n in atTop, ∫⁻ x, ‖Fω x.1 - Av n x‖ₑ ∂(P.prod μW) ≤ η := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hjoint : Measurable fun q : (Ω × BrownianPath d) × ℝ =>
          ‖Fω q.1.1 - (g ∘ locs k) (envLBM γ h N q.2.toNNReal q.1)‖ₑ := by
        refine ((hFωm.comp (measurable_fst.comp measurable_fst)).sub (hGm.comp ?_)).enorm
        exact Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => envLBM γ h N q.1 q.2)
          (f := fun q : (Ω × BrownianPath d) × ℝ => (q.2.toNNReal, q.1)) (measurable_envAt_uncurry hh hg hN)
          ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
      calc ∫⁻ x, ‖Fω x.1 - Av n x‖ₑ ∂(P.prod μW)
          ≤ ∫⁻ x, ((n : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) n,
              ‖Fω x.1 - (g ∘ locs k) (envLBM γ h N t.toNNReal x)‖ₑ) ∂(P.prod μW) :=
            lintegral_mono fun x => enorm_sub_avg_le hh hg hN hGm hGC (Fω x.1) x hn
        _ = (n : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ x,
              ‖Fω x.1 - (g ∘ locs k) (envLBM γ h N t.toNNReal x)‖ₑ ∂(P.prod μW) := by
            rw [lintegral_const_mul _ (hjoint.lintegral_prod_right'), lintegral_lintegral_swap hjoint.aemeasurable]
        _ = (n : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioc (0 : ℝ) n, c₀ := by
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
            exact lintegral_sub_envLBM_eq hd hh hg hN hgood hS hF hinv hGm hGinv t.toNNReal
        _ ≤ η := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_natCast, mul_comm c₀, ← mul_assoc,
              ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n), one_mul]
            exact hFG.le
    exact lintegral_sub_integral_le_of_averages (A := fun R => extSigmaU R h N) (μW := μW)
      (fun R => extSigmaU_le hh hN R) htail hFωi hAvm hZm hconv hclose
      (fun R hR => hE R hR k hk2 g hgm ⟨C, hgC⟩)
  exact ⟨_, ae_eq_integral_of_forall_lintegral_le hFωi.aemeasurable key⟩

end Main

end GMCTilings.Environment
