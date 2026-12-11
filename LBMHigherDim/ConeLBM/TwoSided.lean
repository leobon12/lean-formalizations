import LBMHigherDim.ConeLBM.Good
import LBMHigherDim.LBM.CoordPath
import LBMHigherDim.Spectral.Basic
import LBMHigherDim.Coupling.Time

/-!
# The two-sided LBM (blueprint L6, Definition 2.12)

`twoSidedLBM ν (B¹, B²)` (prototype `Prototype/ConeLBM.lean`) glues the LBM paths of `B¹` (times `t ≥ 0`) and `B²` (times
`t < 0`); it is the junk `0` unless the two LBM paths start at the same point.

* `continuous_twoSidedFun_iff`, `twoSidedPath_apply`: the gluing is continuous iff `p₁(0) = p₂(0)`; evaluation formula.
* `measurable_twoSidedPath`: `(p₁, p₂) ↦ twoSidedPath p₁ p₂` is measurable.
* `twoSidedLBM_apply_of_mem`: on `Λ* × Λ*` with `B¹_0 = B²_0`, `𝒳_t = B¹_{C¹_t}` (`t ≥ 0`) and `𝒳_t = B²_{C²_{−t}}` (`t < 0`)
  (Definition 2.12 (b) with `B¹ = w⁺`, `B² = w⁻`); `𝒳_0 = B¹_0`.
* `ae_twoSidedLBM_spec`: under Hypothesis L2A.1, `P₀ ⊗ P₀`-a.s. these formulas hold and `𝒳_0 = 0`.
* `aemeasurable_twoSidedLBM_family`: for a measurable family `M` with `M ω` a.s. under Hypothesis L2A.1,
  `(ω, B) ↦ (g ω, twoSidedLBM (M ω) B)` is a.e. measurable under `P ⊗ (P₀ ⊗ P₀)` (the measurability clause of Theorem E).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- The glued function `t ↦ p₁(t)` (`t ≥ 0`), `p₂(−t)` (`t < 0`). -/
noncomputable def twoSidedFun (p₁ p₂ : PathSpace d) (t : ℝ) : Euc d :=
  if 0 ≤ t then p₁.path t.toNNReal else p₂.path (-t).toNNReal

theorem continuous_twoSidedFun_iff (p₁ p₂ : PathSpace d) :
    Continuous (twoSidedFun p₁ p₂) ↔ p₁.path 0 = p₂.path 0 := by
  have hc1 : Continuous fun t : ℝ => p₁.path t.toNNReal := p₁.path.continuous.comp continuous_real_toNNReal
  have hc2 : Continuous fun t : ℝ => p₂.path (-t).toNNReal :=
    p₂.path.continuous.comp (continuous_real_toNNReal.comp continuous_neg)
  constructor
  · intro h
    have hl : Tendsto (twoSidedFun p₁ p₂) (𝓝[<] 0) (𝓝 (twoSidedFun p₁ p₂ 0)) := h.continuousWithinAt.tendsto
    have hl2 : Tendsto (twoSidedFun p₁ p₂) (𝓝[<] 0) (𝓝 (p₂.path 0)) := by
      have : Tendsto (fun t : ℝ => p₂.path (-t).toNNReal) (𝓝[<] 0) (𝓝 (p₂.path 0)) := by
        have := (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
        simpa using this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [twoSidedFun, not_le.2 (show t < 0 from ht)]
    have := tendsto_nhds_unique hl hl2
    simpa [twoSidedFun] using this
  · intro h
    unfold twoSidedFun
    refine Continuous.if_le hc1 hc2 continuous_const continuous_id fun t ht => ?_
    have ht' : t = 0 := ht.symm
    subst ht'
    simpa using h

theorem twoSidedPath_apply (p₁ p₂ : PathSpace d) (t : ℝ) :
    twoSidedPath p₁ p₂ t = if p₁.path 0 = p₂.path 0 then twoSidedFun p₁ p₂ t else 0 := by
  classical
  unfold twoSidedPath
  have e : (fun t : ℝ => if 0 ≤ t then p₁.path t.toNNReal else p₂.path (-t).toNNReal) = twoSidedFun p₁ p₂ := rfl
  simp only [e]
  by_cases h : p₁.path 0 = p₂.path 0
  · rw [dif_pos ((continuous_twoSidedFun_iff p₁ p₂).2 h), if_pos h]; rfl
  · rw [dif_neg (fun hc => h ((continuous_twoSidedFun_iff p₁ p₂).1 hc)), if_neg h]; rfl

theorem twoSidedPath_apply_of_eq {p₁ p₂ : PathSpace d} (h : p₁.path 0 = p₂.path 0) (t : ℝ) :
    twoSidedPath p₁ p₂ t = twoSidedFun p₁ p₂ t := by
  rw [twoSidedPath_apply, if_pos h]

theorem measurable_twoSidedPath :
    Measurable fun p : PathSpace d × PathSpace d => twoSidedPath p.1 p.2 := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [twoSidedPath_apply]
  have hE : MeasurableSet {p : PathSpace d × PathSpace d | p.1.path 0 = p.2.path 0} :=
    measurableSet_eq_fun ((PathSpace.measurable_eval 0).comp measurable_fst)
      ((PathSpace.measurable_eval 0).comp measurable_snd)
  refine Measurable.ite hE ?_ measurable_const
  unfold twoSidedFun
  by_cases ht : 0 ≤ t
  · simp only [ht, if_true]; exact (PathSpace.measurable_eval _).comp measurable_fst
  · simp only [ht, if_false]; exact (PathSpace.measurable_eval _).comp measurable_snd

/-! ### The two-sided LBM on `Λ* × Λ*` -/

theorem invClock_zero_of_mem {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {b : BrownianPath d}
    (h : b ∈ tcGoodSet ν) : invClock (pcafClock ν) b 0 = 0 := by
  rw [invClock_eq_of_mem h]
  have : (isFullClock_clock_of_mem h).inv.symm 0 = 0 := by
    simpa using (isFullClock_clock_of_mem h).inv.symm.map_bot
  rw [this]; rfl

theorem lbmPath_path_zero_of_mem {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {b : BrownianPath d}
    (h : b ∈ tcGoodSet ν) : (GMCTilings.lbmPath ν b).path 0 = b 0 := by
  rw [lbmPath_path_eq_of_mem h, invClock_zero_of_mem h]; rfl

/-- **Definition 2.12 (b)** along `Λ* × Λ*`: `𝒳_t = B¹_{C¹_t}` for `t ≥ 0`, `𝒳_t = B²_{C²_{−t}}` for `t < 0`. -/
theorem twoSidedLBM_apply_of_mem {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {B : BrownianPath d × BrownianPath d}
    (h1 : B.1 ∈ tcGoodSet ν) (h2 : B.2 ∈ tcGoodSet ν) (h0 : B.1 0 = B.2 0) (t : ℝ) :
    twoSidedLBM ν B t = if 0 ≤ t then B.1 (invClock (pcafClock ν) B.1 t.toNNReal).toNNReal
      else B.2 (invClock (pcafClock ν) B.2 (-t).toNNReal).toNNReal := by
  have hz : (GMCTilings.lbmPath ν B.1).path 0 = (GMCTilings.lbmPath ν B.2).path 0 := by
    rw [lbmPath_path_zero_of_mem h1, lbmPath_path_zero_of_mem h2, h0]
  rw [twoSidedLBM, twoSidedPath_apply_of_eq hz, twoSidedFun, lbmPath_path_eq_of_mem h1, lbmPath_path_eq_of_mem h2]

theorem twoSidedLBM_zero_of_mem {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {B : BrownianPath d × BrownianPath d}
    (h1 : B.1 ∈ tcGoodSet ν) (h2 : B.2 ∈ tcGoodSet ν) (h0 : B.1 0 = B.2 0) : twoSidedLBM ν B 0 = B.1 0 := by
  rw [twoSidedLBM_apply_of_mem h1 h2 h0, if_pos le_rfl, Real.toNNReal_zero, invClock_zero_of_mem h1]; rfl

/-- `P₀`-a.s. a Brownian path starts at `0`. -/
theorem ae_euclideanWienerLaw_zero : ∀ᵐ b ∂(euclideanWienerLaw d), b 0 = 0 := by
  have h := ae_bm_eval_zero (d := d) 0
  rwa [bm_zero_eq] at h

/-! ### Joint measurability in (measure parameter, paths) -/

section Family

variable {X : Type*} [MeasurableSpace X]

/-- `(x, ω) ↦ C^{A_x}_t(ω)` is measurable for a jointly measurable family of monotone clocks. -/
theorem measurable_invClock_family {A : X → BrownianPath d → ℝ≥0 → ℝ≥0∞} (hA : ∀ x ω, Monotone (A x ω))
    (hAm : ∀ s, Measurable fun p : X × BrownianPath d => A p.1 p.2 s) (t : ℝ≥0) :
    Measurable fun p : X × BrownianPath d => invClock (A p.1) p.2 t := by
  have hfin : ∀ u : ℝ≥0, MeasurableSet {p : X × BrownianPath d | invClock (A p.1) p.2 t < u} := by
    intro u
    have e : {p : X × BrownianPath d | invClock (A p.1) p.2 t < u} =
        ⋃ q : ℚ, {p : X × BrownianPath d | (q : ℝ).toNNReal < u ∧ (t : ℝ≥0∞) < A p.1 p.2 (q : ℝ).toNNReal} := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion]
      exact invClock_lt_iff_rat (hA p.1 p.2) t u
    rw [e]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : (q : ℝ).toNNReal < u
    · simp only [hq, true_and]
      exact measurableSet_lt measurable_const (hAm _)
    · simp only [hq, false_and]
      exact MeasurableSet.empty
  refine measurable_of_Iio fun u => ?_
  induction u using ENNReal.recTopCoe with
  | top =>
    have e : (fun p : X × BrownianPath d => invClock (A p.1) p.2 t) ⁻¹' Iio ⊤ =
        ⋃ n : ℕ, {p : X × BrownianPath d | invClock (A p.1) p.2 t < ((n : ℝ≥0) : ℝ≥0∞)} := by
      ext p
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
        exact ⟨n, by simpa using hn⟩
      · rintro ⟨n, hn⟩
        exact hn.trans ENNReal.coe_lt_top
    rw [e]
    exact MeasurableSet.iUnion fun n => hfin n
  | coe u => exact hfin u

/-- `(x, ω) ↦ X^{(M x)_cut}(ω)` (the time-changed path of `tcPath`) is jointly measurable. -/
theorem measurable_tcPath_family {M : X → Measure (Euc d)} (hM : Measurable M) :
    Measurable fun p : X × BrownianPath d => tcPath (locFinCut M p.1) p.2 := by
  classical
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  simp only [tcPath_path_apply]
  have hS := measurableSet_tcGoodSet_family (measurable_locFinCut hM) (isLocallyFiniteMeasure_locFinCut M)
  refine Measurable.ite hS ?_ ((continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_snd)
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  refine heval.comp (measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp ?_))
  exact measurable_invClock_family (A := fun x => pcafClock (locFinCut M x)) (fun x ω => PCAF.monotone_pcafClock ω)
    (fun s => measurable_pcafClock_locFinCut hM s) t

end Family

/-- Under Hypothesis L2A.1, `P₀ ⊗ P₀`-a.s. both paths lie in `Λ*` and start at `0`. -/
theorem ae_twoSided_good (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) :
    ∀ᵐ B ∂((euclideanWienerLaw d).prod (euclideanWienerLaw d)),
      B.1 ∈ tcGoodSet ν ∧ B.2 ∈ tcGoodSet ν ∧ B.1 0 = 0 ∧ B.2 0 = 0 := by
  have h0 : ∀ᵐ b ∂(euclideanWienerLaw d), b ∈ tcGoodSet ν ∧ b 0 = 0 := by
    have h := ae_mem_tcGoodSet hd hν.1 hν.2 0
    rw [bm_zero_eq] at h
    filter_upwards [h, ae_euclideanWienerLaw_zero] with b h1 h2 using ⟨h1, h2⟩
  have h1 : ∀ᵐ B ∂((euclideanWienerLaw d).prod (euclideanWienerLaw d)), B.1 ∈ tcGoodSet ν ∧ B.1 0 = 0 :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      rw [Measure.map_fst_prod (μ := euclideanWienerLaw d) (ν := euclideanWienerLaw d), measure_univ, one_smul]
      exact h0)
  have h2 : ∀ᵐ B ∂((euclideanWienerLaw d).prod (euclideanWienerLaw d)), B.2 ∈ tcGoodSet ν ∧ B.2 0 = 0 :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      rw [Measure.map_snd_prod (μ := euclideanWienerLaw d) (ν := euclideanWienerLaw d), measure_univ, one_smul]
      exact h0)
  filter_upwards [h1, h2] with B hB1 hB2 using ⟨hB1.1, hB2.1, hB1.2, hB2.2⟩

/-- **Definition 2.12** (blueprint L6): under Hypothesis L2A.1, `P₀ ⊗ P₀`-a.s. the two-sided LBM starts at `0` and is
`𝒳_t = B¹_{C¹_t}` (`t ≥ 0`), `𝒳_t = B²_{C²_{−t}}` (`t < 0`), with both clocks strictly increasing and divergent. -/
theorem ae_twoSidedLBM_spec (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) :
    ∀ᵐ B ∂((euclideanWienerLaw d).prod (euclideanWienerLaw d)),
      twoSidedLBM ν B 0 = 0 ∧
      (∀ t : ℝ, twoSidedLBM ν B t = if 0 ≤ t then B.1 (invClock (pcafClock ν) B.1 t.toNNReal).toNNReal
        else B.2 (invClock (pcafClock ν) B.2 (-t).toNNReal).toNNReal) ∧
      B.1 ∈ tcGoodSet ν ∧ B.2 ∈ tcGoodSet ν := by
  have := hν.1.1
  filter_upwards [ae_twoSided_good hd hν] with B ⟨h1, h2, z1, z2⟩
  have h0 : B.1 0 = B.2 0 := by rw [z1, z2]
  exact ⟨by rw [twoSidedLBM_zero_of_mem h1 h2 h0, z1], twoSidedLBM_apply_of_mem h1 h2 h0, h1, h2⟩

/-- **The measurability clause of Theorem E**: for a measurable family `M` of measures that a.s. satisfy Hypothesis L2A.1 and
a measurable `g`, `(x, B) ↦ (g x, twoSidedLBM (M x) B)` is a.e. measurable under `P ⊗ (P₀ ⊗ P₀)`. -/
theorem aemeasurable_twoSidedLBM_family (hd : 2 ≤ d) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [SFinite P] {M : X → Measure (Euc d)} (hM : Measurable M) (hTC : ∀ᵐ x ∂P, IsTCMeasure (M x))
    {g : X → Y} (hg : Measurable g) :
    AEMeasurable (fun q : X × (BrownianPath d × BrownianPath d) => (g q.1, twoSidedLBM (M q.1) q.2))
      (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))) := by
  have hT := measurable_tcPath_family hM
  have hG : Measurable fun q : X × (BrownianPath d × BrownianPath d) =>
      (g q.1, twoSidedPath (tcPath (locFinCut M q.1) q.2.1) (tcPath (locFinCut M q.1) q.2.2)) := by
    have hA : Measurable fun q : X × (BrownianPath d × BrownianPath d) => (q.1, q.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hB : Measurable fun q : X × (BrownianPath d × BrownianPath d) => (q.1, q.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h1 : Measurable fun q : X × (BrownianPath d × BrownianPath d) => tcPath (locFinCut M q.1) q.2.1 :=
      hT.comp (g := fun p : X × BrownianPath d => tcPath (locFinCut M p.1) p.2)
        (f := fun q : X × (BrownianPath d × BrownianPath d) => (q.1, q.2.1)) hA
    have h2 : Measurable fun q : X × (BrownianPath d × BrownianPath d) => tcPath (locFinCut M q.1) q.2.2 :=
      hT.comp (g := fun p : X × BrownianPath d => tcPath (locFinCut M p.1) p.2)
        (f := fun q : X × (BrownianPath d × BrownianPath d) => (q.1, q.2.2)) hB
    have h3 : Measurable fun q : X × (BrownianPath d × BrownianPath d) =>
        twoSidedPath (tcPath (locFinCut M q.1) q.2.1) (tcPath (locFinCut M q.1) q.2.2) :=
      measurable_twoSidedPath.comp (g := fun p : PathSpace d × PathSpace d => twoSidedPath p.1 p.2)
        (f := fun q : X × (BrownianPath d × BrownianPath d) =>
          (tcPath (locFinCut M q.1) q.2.1, tcPath (locFinCut M q.1) q.2.2)) (h1.prodMk h2)
    exact (hg.comp measurable_fst).prodMk h3
  refine ⟨_, hG, ?_⟩
  have hae : ∀ᵐ q ∂(P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))),
      IsTCMeasure (M q.1) ∧ q.2.1 ∈ tcGoodSet (locFinCut M q.1) ∧ q.2.2 ∈ tcGoodSet (locFinCut M q.1) := by
    have hS : MeasurableSet {q : X × (BrownianPath d × BrownianPath d) |
        q.2.1 ∈ tcGoodSet (locFinCut M q.1) ∧ q.2.2 ∈ tcGoodSet (locFinCut M q.1)} := by
      have hF := measurableSet_tcGoodSet_family (measurable_locFinCut hM) (isLocallyFiniteMeasure_locFinCut M)
      exact (hF.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        (hF.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have h1 : ∀ᵐ q ∂(P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))),
        q.2.1 ∈ tcGoodSet (locFinCut M q.1) ∧ q.2.2 ∈ tcGoodSet (locFinCut M q.1) := by
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 ?_
      filter_upwards [hTC] with x hx
      have := hx.1.1
      rw [locFinCut_of_isLocallyFinite hx.1.1]
      filter_upwards [ae_twoSided_good hd hx] with B hB using ⟨hB.1, hB.2.1⟩
    have h2 : ∀ᵐ q ∂(P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))), IsTCMeasure (M q.1) :=
      ae_of_ae_map measurable_fst.aemeasurable (by
        rw [Measure.map_fst_prod (μ := P) (ν := (euclideanWienerLaw d).prod (euclideanWienerLaw d)), measure_univ,
          one_smul]
        exact hTC)
    filter_upwards [h1, h2] with q hq hq2
    exact ⟨hq2, hq⟩
  filter_upwards [hae] with q ⟨hq, h1, h2⟩
  have e : GMCTilings.lbmPath (M q.1) = GMCTilings.lbmPath (locFinCut M q.1) := by
    rw [locFinCut_of_isLocallyFinite hq.1.1]
  simp only [Prod.mk.injEq, true_and]
  rw [twoSidedLBM, e, lbmPath_eq_tcPath_of_mem h1, lbmPath_eq_tcPath_of_mem h2]

end LBMHigherDim
