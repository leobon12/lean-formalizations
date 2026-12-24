import OddDimQuantumCones.MmFlow
import LBMHigherDim.Sphere.Markov
import LBMHigherDim.Frozen.CopyQd

/-!
# The version of the memory, its evolution, and the noise filtration

`memVer d ω t` is the profile `M_t(ω)` for `ω` of polynomial growth, and `0` otherwise: continuous in `(t, r)` for every `ω`.
`memState d ω t` is the version computed from the past `pastAt t ω`; it is measurable for `G_t = σ(B_v - B_s : s, v ≤ t)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal

namespace OddDimQuantumCones.Mm

open GMCTilings GMCTilings.Forgetting
open LBMHigherDim (pastAt measurable_pastAt)

variable {d : ℕ}

/-! ### The version -/

open Classical in
/-- The memory profile `r ↦ M_t(ω)(r)`, with the value `0` off the paths of polynomial growth (and for `d < 3`). -/
noncomputable def memVer (d : ℕ) (ω : C(ℝ, ℝ)) (t : ℝ) : C(ℝ≥0, ℝ) :=
  if h : 3 ≤ d ∧ PolyGrowth ω then
    ⟨fun r => Mt d ω t r, (continuous_Mt_joint h.1 ω.continuous h.2).comp
      (f := fun r : ℝ≥0 => (t, r)) (by fun_prop)⟩
  else 0

lemma memVer_apply (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) (r : ℝ≥0) :
    memVer d ω t r = Mt d ω t r := by
  rw [memVer, dite_eq_left ⟨hd, h⟩]; rfl

lemma memVer_of_not (d : ℕ) {ω : C(ℝ, ℝ)} (h : ¬ PolyGrowth ω) (t : ℝ) : memVer d ω t = 0 := by
  rw [memVer, dite_eq_right fun h' => h h'.2]

/-- The version is jointly continuous for every path. -/
theorem continuous_memVer_joint (d : ℕ) (ω : C(ℝ, ℝ)) : Continuous fun p : ℝ × ℝ≥0 => memVer d ω p.1 p.2 := by
  by_cases h : 3 ≤ d ∧ PolyGrowth ω
  · simp only [memVer_apply h.1 h.2]
    exact continuous_Mt_joint h.1 ω.continuous h.2
  · simp only [memVer, dite_eq_right h, ContinuousMap.zero_apply]
    exact continuous_const

theorem measurable_memVer (d : ℕ) (t : ℝ) : Measurable fun ω : C(ℝ, ℝ) => memVer d ω t := by
  classical
  by_cases hd : 3 ≤ d
  · refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
    have e : (fun ω : C(ℝ, ℝ) => memVer d ω t r) = fun ω : C(ℝ, ℝ) => if PolyGrowth ω then Mt d ω t r else 0 := by
      funext ω
      by_cases h : PolyGrowth ω
      · rw [memVer_apply hd h, ite_eq_left h]
      · rw [memVer_of_not d h, ite_eq_right h]; rfl
    rw [e]
    exact Measurable.ite measurableSet_polyGrowth (measurable_Mt_eval t r) measurable_const
  · have e : (fun ω : C(ℝ, ℝ) => memVer d ω t) = fun _ => 0 := by
      funext ω
      rw [memVer, dite_eq_right fun h => hd h.1]
    rw [e]
    exact measurable_const

/-- The profile computed from the past increments. -/
noncomputable def memState (d : ℕ) (ω : C(ℝ, ℝ)) (t : ℝ) : C(ℝ≥0, ℝ) := memVer d (pastAt t ω) t

lemma polyGrowth_pastAt {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) : PolyGrowth (pastAt t ω) :=
  polyGrowth_sub (polyGrowth_stopAt h t) (polyGrowth_const (ω t))

lemma pastAt_apply_of_le {t s : ℝ} (ω : C(ℝ, ℝ)) (hs : s ≤ t) : pastAt t ω s = ω s - ω t := by
  show ω (min s t) - ω t = _
  rw [min_eq_left hs]

/-- `M_t` reads the past increments only. -/
lemma Mt_pastAt (d : ℕ) (ω : C(ℝ, ℝ)) (t r : ℝ) : Mt d (pastAt t ω) t r = Mt d ω t r := by
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  rw [pastAt_apply_of_le ω (by linarith : t - v ≤ t), pastAt_apply_of_le ω le_rfl]
  ring

/-- `S_t` reads the past increments only, for `t ≥ 0`. -/
theorem Sd_eq_Sd_pastAt (d : ℕ) (ω : C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) : Sd d ω t = Sd d (pastAt t ω) t := by
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  rw [pastAt_apply_of_le ω (by linarith : t - v ≤ t), pastAt_apply_of_le ω (by linarith : -v ≤ t)]
  ring

/-- The two versions agree on the paths of polynomial growth. -/
theorem memVer_eq_memState (d : ℕ) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) : memVer d ω t = memState d ω t := by
  by_cases hd : 3 ≤ d
  · ext r
    rw [memState, memVer_apply hd h, memVer_apply hd (polyGrowth_pastAt h t), Mt_pastAt]
  · rw [memState, memVer, memVer, dite_eq_right fun h => hd h.1, dite_eq_right fun h => hd h.1]

/-! ### Evolution of the version -/

/-- (7.7) for the version, `W = θ_t ω`. -/
theorem memVer_sub (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) (u r : ℝ≥0) :
    memVer d ω t (r + u) - memVer d ω (t + u) r = pwzH d r u (pathShift t ω) := by
  rw [memVer_apply hd h, memVer_apply hd h, Mt_add_pathShift hd h t u.coe_nonneg r.coe_nonneg, NNReal.coe_add]
  ring

/-- (7.8) for the version, `W = θ_t ω`, with `S` written as in Theorem 7.3. -/
theorem Sd_sub_memVer (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) (u : ℝ≥0) :
    (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (ω (t + u - x) - ω (-x))) -
      (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (ω (t - x) - ω (-x))) - memVer d ω t u + memVer d ω t 0 =
        Lam d u (pathShift t ω) := by
  change Sd d ω (t + u) - Sd d ω t - _ + _ = _
  rw [memVer_apply hd h, memVer_apply hd h, Sd_add_pathShift hd h t u.coe_nonneg, NNReal.coe_zero]
  ring

/-- **The memory at time `t + u` is the flow from the past state, driven by the increments after `t`.** -/
theorem memVer_add (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) (u : ℝ≥0) :
    memVer d ω (t + u) = memFlow d u (memState d ω t) (futAt t ω) := by
  ext r
  rw [← memVer_eq_memState d h, memFlow_apply hd, memVer_apply hd h, memVer_apply hd h,
    Mt_add hd h t u.coe_nonneg r.coe_nonneg, NNReal.coe_add]

/-- The same for the pair `(S, M)`. -/
theorem pair_add (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) (u : ℝ≥0) :
    (Sd d ω (t + u), memVer d ω (t + u)) = pairFlow d u (Sd d ω t, memState d ω t) (futAt t ω) := by
  refine Prod.ext ?_ (memVer_add hd h t u)
  rw [pairFlow_fst]
  simp only
  rw [← memVer_eq_memState d h, memVer_apply hd h, memVer_apply hd h, Sd_add_futAt hd h t u.coe_nonneg, NNReal.coe_zero]

/-! ### The filtration -/

section Filtration

variable {Ω : Type*}

/-- `σ(pastAt t ∘ B)`. -/
@[reducible] def pastSigma (B : Ω → C(ℝ, ℝ)) (t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => pastAt t (B ω)) inferInstance

/-- `G_t = σ(B_v - B_s : s, v ≤ t)`, written as in Theorem 7.3. -/
@[reducible] def noiseSigma (B : Ω → C(ℝ, ℝ)) (t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (p : Set.Iic t × Set.Iic t) => B ω p.1 - B ω p.2) MeasurableSpace.pi

theorem measurable_pastAt_noiseSigma (B : Ω → C(ℝ, ℝ)) (t : ℝ) :
    Measurable[noiseSigma B t] fun ω => pastAt t (B ω) := by
  let _ := noiseSigma B t
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  exact (measurable_pi_apply ((⟨min s t, min_le_right s t⟩, ⟨t, le_refl t⟩) : Set.Iic t × Set.Iic t)).comp
    (comap_measurable (fun ω (p : Set.Iic t × Set.Iic t) => B ω p.1 - B ω p.2))

/-- The two descriptions of the noise filtration agree. -/
theorem pastSigma_eq_noiseSigma (B : Ω → C(ℝ, ℝ)) (t : ℝ) : pastSigma B t = noiseSigma B t := by
  refine le_antisymm (measurable_pastAt_noiseSigma B t).comap_le ?_
  let _ := pastSigma B t
  have h0 : Measurable fun ω => pastAt t (B ω) := comap_measurable _
  have h1 : Measurable fun ω (p : Set.Iic t × Set.Iic t) => B ω p.1 - B ω p.2 := by
    refine measurable_pi_iff.2 fun p => ?_
    have e : (fun ω => B ω p.1 - B ω p.2) = fun ω => pastAt t (B ω) p.1 - pastAt t (B ω) p.2 := by
      funext ω
      rw [pastAt_apply_of_le _ p.1.2, pastAt_apply_of_le _ p.2.2]
      ring
    rw [e]
    exact ((ContinuousMap.measurable_eval _).comp h0).sub ((ContinuousMap.measurable_eval _).comp h0)
  exact h1.comap_le

theorem noiseSigma_le [mΩ : MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} (hB : Measurable B) (t : ℝ) : noiseSigma B t ≤ mΩ := by
  rw [← pastSigma_eq_noiseSigma]
  exact ((measurable_pastAt t).comp hB).comap_le

theorem measurable_memState (d : ℕ) (B : Ω → C(ℝ, ℝ)) (t : ℝ) :
    Measurable[noiseSigma B t] fun ω => memState d (B ω) t :=
  (measurable_memVer d t).comp (measurable_pastAt_noiseSigma B t)

theorem measurable_Sd_noiseSigma (d : ℕ) (B : Ω → C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[noiseSigma B t] fun ω => Sd d (B ω) t := by
  have e : (fun ω => Sd d (B ω) t) = fun ω => Sd d (pastAt t (B ω)) t := funext fun ω => Sd_eq_Sd_pastAt d (B ω) ht
  rw [e]
  exact (measurable_Sd_eval d t).comp (measurable_pastAt_noiseSigma B t)

theorem measurable_pairState (d : ℕ) (B : Ω → C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[noiseSigma B t] fun ω => (Sd d (B ω) t, memState d (B ω) t) := by
  let _ := noiseSigma B t
  exact (measurable_Sd_noiseSigma d B ht).prodMk (measurable_memState d B t)

end Filtration

/-! ### Almost sure statements for a Brownian motion -/

section Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}

/-- The definition of a two-sided Brownian motion used in the main statements is the one of `GMCTilings`. -/
lemma isBMPath_of_copy (hB : LBMHigherDim.Copy.IsBMPath B P) : IsBMPath B P := ⟨hB.1, hB.2, hB.3, hB.4, hB.5⟩

/-- The increments after `t` are independent of `G_t`. -/
theorem indep_noiseSigma_futAt (hB : IsBMPath B P) (t : ℝ) :
    Indep (noiseSigma B t) (MeasurableSpace.comap (fun ω => futAt t (B ω)) inferInstance) P := by
  rw [← pastSigma_eq_noiseSigma]
  exact (IndepFun_iff_Indep _ _ _).1 (LBMHigherDim.indepFun_pastAt_futAt hB t)

theorem ae_memVer_eq_memState (d : ℕ) (hB : IsBMPath B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, memVer d (B ω) t = memState d (B ω) t := by
  filter_upwards [hB.ae_polyGrowth] with ω hω t using memVer_eq_memState d hω t

theorem ae_memVer_add (hd : 3 ≤ d) (hB : IsBMPath B P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (u : ℝ≥0), memVer d (B ω) (t + u) = memFlow d u (memState d (B ω) t) (futAt t (B ω)) := by
  filter_upwards [hB.ae_polyGrowth] with ω hω t u using memVer_add hd hω t u

theorem ae_pair_add (hd : 3 ≤ d) (hB : IsBMPath B P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (u : ℝ≥0), (Sd d (B ω) (t + u), memVer d (B ω) (t + u)) =
      pairFlow d u (Sd d (B ω) t, memState d (B ω) t) (futAt t (B ω)) := by
  filter_upwards [hB.ae_polyGrowth] with ω hω t u using pair_add hd hω t u

end Brownian

end OddDimQuantumCones.Mm
