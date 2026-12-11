import LBMHigherDim.Cone.Passage
import LBMHigherDim.Prototype.TierC
import Mathlib

/-!
# Theorem C (blueprint L5, Theorem C, Proposition L5.12 with `m = 0`, `Y = 0`) and the existence of the cone

* `abs_levelAvg_sub_palmLaw_le_uniform` (Lemma L5.11(e)): GMCTilings' level-average bound, made uniform in the level by level
  stationarity (`levelAvg_preimage_recenter`, `map_recenter_palmLaw`).
* `isFirstPassageLimit_coneRadialLaw` (Theorem C, every `d ≥ 2`): `tv_T(R_{b#} L_d, P⋆_{d,κ}) → 0`. Proof of Prop. L5.12: the
  level average `L̄_{b,N}` is the law of `R_b(S + U)`, `U` uniform on `(0, N]` (level shift); on the good event the passage happens
  after `u + max(−T, 0)`, so `{R_b(S + c) ∈ B} = {S + c ∈ E}` for one event `E ∈ σ(S_t : t ≥ u)` (Lemma L5.9(e)); and the height `c`
  is forgotten (`forget_height`).
* `theoremC'`: the prototype `theoremC` (every even `d ≥ 2`), proved.
* `exists_isAlphaQuantumCone_even'`: the prototype `exists_isAlphaQuantumCone_even` (GMCTilings' construction, run for `d ≥ 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open GMCTilings GMCTilings.Cone HigherDimLQGMetric

variable {d : ℕ}

/-- **Lemma L5.11(e)**, uniform in the level `a`. -/
theorem abs_levelAvg_sub_palmLaw_le_uniform {P : Measure C(ℝ, ℝ)} {κ : ℝ} (hP : RecordLaw P κ) {cS : ℝ}
    (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS) (a : ℝ) {N : ℝ} (hN : 0 < N) {B : Set C(ℝ, ℝ)}
    (hB : MeasurableSet B) :
    |(levelAvg P κ a N).real B - (palmLaw P κ).real B| ≤
      ((2 * ∫ S, drawdown κ S 0 ∂P + cS) + √(N / κ)) / N := by
  have hκ := hP.pos
  have hm : Measurable fun S => recenterM κ (a, S) := (measurable_recenterM hκ).comp measurable_prodMk_left
  have h1 : levelAvg P κ a N B = levelAvg P κ 0 N ((fun S => recenterM κ (a, S)) ⁻¹' B) :=
    (hP.levelAvg_preimage_recenter a hB).symm
  have h2 : palmLaw P κ B = palmLaw P κ ((fun S => recenterM κ (a, S)) ⁻¹' B) := by
    have := hP.map_recenter_palmLaw hc a
    have e : (palmLaw P κ).map (recenter κ a) = (palmLaw P κ).map (fun S => recenterM κ (a, S)) :=
      Measure.map_congr (by
        filter_upwards [hP.ae_sublinear_palmLaw] with S hS using (recenterM_of_sublinear hS).symm)
    rw [e] at this
    conv_lhs => rw [← this]
    rw [Measure.map_apply hm hB]
  have := hP.abs_levelAvg_sub_palmLaw_le hc 0 hN (hm hB)
  rw [abs_zero, zero_add] at this
  simpa only [Measure.real, h1, h2] using this

/-- The level average as an integral of the level laws. -/
lemma levelAvg_apply' {P : Measure C(ℝ, ℝ)} [SFinite P] {κ : ℝ} (hκ : 0 < κ) (hP : ∀ᵐ S ∂P, IsSublinear S) (a N : ℝ)
    {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    levelAvg P κ a N B = (ENNReal.ofReal N)⁻¹ * ∫⁻ y in Ioc a (a + N), levelLaw P κ y B := by
  rw [levelAvg, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hB (measurable_levelLaw hκ hP).aemeasurable]

/-- **Theorem C** (blueprint L5; every `d ≥ 2`, `κ > 0`): `coneRadialLaw d κ` is the first-passage limit. -/
theorem isFirstPassageLimit_coneRadialLaw (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    IsFirstPassageLimit d κ (coneRadialLaw d κ) := by
  intro T
  have hA := radialInput_lgfRadialLaw' hd
  have hR := hA.recordLaw hκ
  have hprob : IsProbabilityMeasure (lgfRadialLaw d) := hA.prob
  have := hR.isProbabilityMeasure_palmLaw
  obtain ⟨cS, hc⟩ := exists_abs_bound hA
  set L := lgfRadialLaw d with hL
  set c₀ := 2 * ∫ S, drawdown κ S 0 ∂L + cS with hc₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / 5 with hε'
  have hε'0 : 0 < ε' := by positivity
  -- Step 1: the level-average horizon `N`
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((tendsto_levelBound c₀ hκ).eventually (ge_mem_nhds hε'0))
  set N := max N₁ 1 with hNdef
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNε : (c₀ + √(N / κ)) / N ≤ ε' := hN₁ N (le_max_left _ _)
  -- Step 2: the forgetting time `u`
  obtain ⟨u, hu3, hu⟩ := forget_height hd N hε'0
  -- Step 3: the good event
  set τ' := u + max (-T) 0 with hτ'
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1
    (tendsto_measure_compl_goodSet hA.sublinear κ τ')).2 (ENNReal.ofReal ε') (ENNReal.ofReal_pos.2 hε'0))
  refine ⟨b₀, fun b hb => ?_⟩
  have hG : L (goodSet κ τ' b)ᶜ ≤ ENNReal.ofReal ε' := (hb₀ b hb).le
  have htv0 : 0 ≤ tvOn T (firstPassageLaw d κ b) (coneRadialLaw d κ) :=
    Real.iSup_nonneg fun A => Real.iSup_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htv0]
  suffices hle : tvOn T (firstPassageLaw d κ b) (coneRadialLaw d κ) ≤ 4 * ε' by linarith
  have h4 : 0 ≤ 4 * ε' := by positivity
  refine Real.iSup_le (fun B => Real.iSup_le (fun hB => ?_) h4) h4
  rw [Real.norm_eq_abs]
  have hBb : MeasurableSet B := tailSigma_le_borel T B hB
  -- the event `E ∈ σ(S_t : t ≥ u)`
  obtain ⟨A, hAm, hAE⟩ := measurableSet_recenterM_freezeAt hκ u b hBb
  -- the comparison on the good event, for every height `c ≥ 0`
  have hX : ∀ y : ℝ, b ≤ y →
      ∀ S ∈ goodSet κ τ' b, (recenterM κ (y, S) ∈ B ↔ (fun s : ℝ≥0 => S (u + s) + (y - b)) ∈ A) := by
    intro y hy S hS
    have hS' : IsSublinear (S + ContinuousMap.const ℝ (y - b)) := isSublinear_add_const hS.1 _
    have hGS : ∀ t ≤ u + max (-T) 0, -b < (S + ContinuousMap.const ℝ (y - b)) t - κ * t := fun t ht => by
      have := drift_gt_of_mem_goodSet hκ hS t ht
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith
    rw [recenterM_of_sublinear hS.1, show y = b + (y - b) by ring, ← recenter_add_const,
      mem_iff_recenterM_freezeAt hκ hS' hGS hB]
    have : (S + ContinuousMap.const ℝ (y - b)) ∈ {S : C(ℝ, ℝ) | recenterM κ (b, freezeAt u S) ∈ B} ↔
        (fun s : ℝ≥0 => (S + ContinuousMap.const ℝ (y - b)) (u + s)) ∈ A := by
      rw [← hAE]; rfl
    rw [show (b + (y - b) - b) = y - b by ring]
    exact this
  have hmX : ∀ y : ℝ, MeasurableSet {S : C(ℝ, ℝ) | recenterM κ (y, S) ∈ B} := fun y =>
    ((measurable_recenterM hκ).comp measurable_prodMk_left) hBb
  have hmZ : ∀ c : ℝ, MeasurableSet {S : C(ℝ, ℝ) | (fun s : ℝ≥0 => S (u + s) + c) ∈ A} := fun c =>
    (measurable_pi_iff.2 fun s => (continuous_eval_const _).measurable.add_const c) hAm
  -- two-sided comparison of `{R_y S ∈ B}` with `{(S_{u+s} + c) ∈ A}`
  have hcmp : ∀ y : ℝ, b ≤ y →
      L {S | recenterM κ (y, S) ∈ B} ≤ L {S | (fun s : ℝ≥0 => S (u + s) + (y - b)) ∈ A} + ENNReal.ofReal ε' ∧
      L {S | (fun s : ℝ≥0 => S (u + s) + (y - b)) ∈ A} ≤ L {S | recenterM κ (y, S) ∈ B} + ENNReal.ofReal ε' := by
    intro y hy
    constructor
    · refine (measure_mono fun S hS => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl hG))
      by_cases hg : S ∈ goodSet κ τ' b
      · exact Or.inl ((hX y hy S hg).1 hS)
      · exact Or.inr hg
    · refine (measure_mono fun S hS => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl hG))
      by_cases hg : S ∈ goodSet κ τ' b
      · exact Or.inl ((hX y hy S hg).2 hS)
      · exact Or.inr hg
  -- the forgetting of the height
  have hfg : ∀ y : ℝ, b ≤ y → y ≤ b + N →
      L {S | (fun s : ℝ≥0 => S (u + s) + (y - b)) ∈ A} ≤
        L {S | (fun s : ℝ≥0 => S (u + s) + (b - b)) ∈ A} + ENNReal.ofReal ε' ∧
      L {S | (fun s : ℝ≥0 => S (u + s) + (b - b)) ∈ A} ≤
        L {S | (fun s : ℝ≥0 => S (u + s) + (y - b)) ∈ A} + ENNReal.ofReal ε' := by
    intro y hy hyN
    have hcN : |y - b| ≤ N := by rw [abs_of_nonneg (by linarith)]; linarith
    have h := hu u le_rfl (y - b) hcN hAm
    have e0 : {S : C(ℝ, ℝ) | (fun s : ℝ≥0 => S (u + s) + (b - b)) ∈ A} = {S | (fun s : ℝ≥0 => S (u + s)) ∈ A} := by
      simp only [sub_self, add_zero]
    rw [e0]
    exact ⟨le_add_ofReal_of_abs_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _) h,
      le_add_ofReal_of_abs_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _) (by rwa [abs_sub_comm])⟩
  -- every level `y ∈ (b, b + N]` is within `3ε'` of the level `b`
  have hlev : ∀ y ∈ Ioc b (b + N),
      L {S | recenterM κ (y, S) ∈ B} ≤ L {S | recenterM κ (b, S) ∈ B} + ENNReal.ofReal (3 * ε') ∧
      L {S | recenterM κ (b, S) ∈ B} ≤ L {S | recenterM κ (y, S) ∈ B} + ENNReal.ofReal (3 * ε') := by
    intro y hy
    have e3 : ENNReal.ofReal (3 * ε') = ENNReal.ofReal ε' + ENNReal.ofReal ε' + ENNReal.ofReal ε' := by
      rw [← ENNReal.ofReal_add hε'0.le hε'0.le, ← ENNReal.ofReal_add (by positivity) hε'0.le]; ring_nf
    obtain ⟨a1, a2⟩ := hcmp y hy.1.le
    obtain ⟨b1, b2⟩ := hcmp b le_rfl
    obtain ⟨f1, f2⟩ := hfg y hy.1.le hy.2
    rw [e3]
    constructor
    · calc L {S | recenterM κ (y, S) ∈ B}
          ≤ L {S | (fun s : ℝ≥0 => S (u + s) + (y - b)) ∈ A} + ENNReal.ofReal ε' := a1
        _ ≤ L {S | (fun s : ℝ≥0 => S (u + s) + (b - b)) ∈ A} + ENNReal.ofReal ε' + ENNReal.ofReal ε' := by gcongr
        _ ≤ L {S | recenterM κ (b, S) ∈ B} + ENNReal.ofReal ε' + ENNReal.ofReal ε' + ENNReal.ofReal ε' := by gcongr
        _ = _ := by ring
    · calc L {S | recenterM κ (b, S) ∈ B}
          ≤ L {S | (fun s : ℝ≥0 => S (u + s) + (b - b)) ∈ A} + ENNReal.ofReal ε' := b1
        _ ≤ L {S | (fun s : ℝ≥0 => S (u + s) + (y - b)) ∈ A} + ENNReal.ofReal ε' + ENNReal.ofReal ε' := by gcongr
        _ ≤ L {S | recenterM κ (y, S) ∈ B} + ENNReal.ofReal ε' + ENNReal.ofReal ε' + ENNReal.ofReal ε' := by gcongr
        _ = _ := by ring
  -- the laws
  have hfp : firstPassageLaw d κ b B = L {S | recenterM κ (b, S) ∈ B} := by
    rw [firstPassageLaw_eq, levelLaw_apply hκ hA.sublinear b hBb]; rfl
  have hlaw : ∀ y, levelLaw L κ y B = L {S | recenterM κ (y, S) ∈ B} := fun y => by
    rw [levelLaw_apply hκ hA.sublinear y hBb]; rfl
  have hNtop : ENNReal.ofReal N ≠ 0 := by simpa using hN
  have havg_up : levelAvg L κ b N B ≤ L {S | recenterM κ (b, S) ∈ B} + ENNReal.ofReal (3 * ε') := by
    rw [levelAvg_apply' hκ hA.sublinear b N hBb]
    calc (ENNReal.ofReal N)⁻¹ * ∫⁻ y in Ioc b (b + N), levelLaw L κ y B
        ≤ (ENNReal.ofReal N)⁻¹ * ∫⁻ _ in Ioc b (b + N), (L {S | recenterM κ (b, S) ∈ B} + ENNReal.ofReal (3 * ε')) := by
          refine mul_le_mul_right (setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun y hy => ?_)) _
          rw [hlaw]; exact (hlev y hy).1
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, show b + N - b = N by ring, mul_comm,
            mul_assoc, ENNReal.mul_inv_cancel hNtop ENNReal.ofReal_ne_top, mul_one]
  have havg_lo : L {S | recenterM κ (b, S) ∈ B} ≤ levelAvg L κ b N B + ENNReal.ofReal (3 * ε') := by
    rw [levelAvg_apply' hκ hA.sublinear b N hBb]
    have : ∫⁻ _ in Ioc b (b + N), L {S | recenterM κ (b, S) ∈ B} ≤
        ∫⁻ y in Ioc b (b + N), (levelLaw L κ y B + ENNReal.ofReal (3 * ε')) := by
      refine setLIntegral_mono_ae
        (((Measure.measurable_coe hBb).comp (measurable_levelLaw hκ hA.sublinear)).add_const _).aemeasurable
        (ae_of_all _ fun y hy => ?_)
      rw [hlaw]; exact (hlev y hy).2
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, setLIntegral_const, Real.volume_Ioc,
      show b + N - b = N by ring] at this
    calc L {S | recenterM κ (b, S) ∈ B}
        = (ENNReal.ofReal N)⁻¹ * (L {S | recenterM κ (b, S) ∈ B} * ENNReal.ofReal N) := by
          rw [mul_comm (L _), ← mul_assoc, ENNReal.inv_mul_cancel hNtop ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal N)⁻¹ * ((∫⁻ y in Ioc b (b + N), levelLaw L κ y B) + ENNReal.ofReal (3 * ε') * ENNReal.ofReal N) := by
          gcongr
      _ = _ := by
          rw [mul_add, mul_comm (ENNReal.ofReal (3 * ε')), ← mul_assoc,
            ENNReal.inv_mul_cancel hNtop ENNReal.ofReal_ne_top, one_mul]
  have hfin : levelAvg L κ b N B ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) havg_up
  have hstep1 : |(firstPassageLaw d κ b).real B - (levelAvg L κ b N).real B| ≤ 3 * ε' := by
    simp only [Measure.real]
    rw [hfp]
    exact toReal_abs_sub_le (by positivity) (measure_ne_top _ _) hfin havg_lo havg_up
  have hstep2 := abs_levelAvg_sub_palmLaw_le_uniform hR hc b hN hBb
  rw [← hc₀] at hstep2
  rw [coneRadialLaw_eq_palmLaw]
  calc |(firstPassageLaw d κ b).real B - (palmLaw L κ).real B|
      ≤ |(firstPassageLaw d κ b).real B - (levelAvg L κ b N).real B| +
          |(levelAvg L κ b N).real B - (palmLaw L κ).real B| := abs_sub_le _ _ _
    _ ≤ 3 * ε' + ε' := add_le_add hstep1 (hstep2.trans hNε)
    _ = 4 * ε' := by ring

/-- **Theorem C** (prototype `theoremC`, every even `d ≥ 2`): (C1) a.s. every first passage is attained, and the drift stays above
`−b` before it; `coneRadialLaw d κ` is a probability measure and the first-passage limit (C2)+(C3), `κ = Q − β`. -/
theorem theoremC' (hd : Even d) (hd2 : 2 ≤ d) {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    (∀ᵐ S ∂(GMCTilings.lgfRadialLaw d), ∀ b : ℝ, 0 < b →
      S (GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b) -
          (GMCTilings.coupling d γ - β) * GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b = -b ∧
        ∀ t < GMCTilings.firstPassage (GMCTilings.coupling d γ - β) S b, -b < S t - (GMCTilings.coupling d γ - β) * t) ∧
    IsProbabilityMeasure (GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β)) ∧
    GMCTilings.IsFirstPassageLimit d (GMCTilings.coupling d γ - β)
      (GMCTilings.coneRadialLaw d (GMCTilings.coupling d γ - β)) := by
  have hκ : 0 < GMCTilings.coupling d γ - β := sub_pos.2 hβ
  have hA := radialInput_lgfRadialLaw' hd2
  refine ⟨?_, (hA.recordLaw hκ).isProbabilityMeasure_palmLaw, isFirstPassageLimit_coneRadialLaw hd2 hκ⟩
  filter_upwards [hA.sublinear] with S hS b _
  exact ⟨drift_firstPassage hκ hS b, fun t ht => drift_gt_of_lt_firstPassage hκ hS ht⟩

/-- **Existence of the cone** (Lemma L5.16(a); every `d ≥ 2`, every drift `α`, `κ > 0`): GMCTilings' construction
(`Cone.exists_isAlphaQuantumCone'`, stated there for `d ≥ 3`), which uses only `2 ≤ d` and `RadialInput (lgfRadialLaw d)`. -/
theorem exists_isAlphaQuantumCone_two_le (hd2 : 2 ≤ d) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d α κ h P := by
  have hA := radialInput_lgfRadialLaw' hd2
  have hd1 : 1 ≤ d := by omega
  have hprob1 := hA.isProbabilityMeasure_coneRadialLaw hκ
  have hprob2 := isProbabilityMeasure_normLGFLaw hd2
  set P : Measure (C(ℝ, ℝ) × DistRd d) := (coneRadialLaw d κ).prod (normLGFLaw d) with hPdef
  let h : C(ℝ, ℝ) × DistRd d → DistRd d := fun ω => coneMap α (ω.1, sphericalPart ω.2)
  have hgood : ∀ᵐ ω ∂P, IsSublinear ω.1 ∧ IsRegularField ω.2 ∧ IsSublinear (radialPath ω.2) := by
    have h1 : ∀ᵐ ω ∂P, IsSublinear ω.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hA.ae_sublinear_coneRadialLaw hκ)
    have h2 : ∀ᵐ ω ∂P, IsRegularField ω.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_isRegularField_normLGFLaw hd2)
    have h3 : ∀ᵐ ω ∂P, IsSublinear (radialPath ω.2) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_sublinear_radialPath hd2 hA.sublinear)
    filter_upwards [h1, h2, h3] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hnull : ∀ ω : C(ℝ, ℝ) × DistRd d, IsRegularField ω.2 → IsSublinear (radialPath ω.2) →
      ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (sphericalPart ω.2) r 0) atTop (𝓝 0) := fun ω h2 h3 r hr =>
    tendsto_sphereAvgSeq_sphericalPart hd1 h2 h3 hr
  have hmS : Measurable fun ω : C(ℝ, ℝ) × DistRd d => sphericalPart ω.2 := measurable_sphericalPart.comp measurable_snd
  have hcone : (fun ω => conePath α (h ω)) =ᵐ[P] Prod.fst := by
    filter_upwards [hgood] with ω ⟨h1, h2, h3⟩
    exact conePath_radialDist_add hd1 h1 (hnull ω h2 h3)
  have hsph : (fun ω => sphericalPart (h ω)) =ᵐ[P] fun ω => sphericalPart ω.2 := by
    filter_upwards [hgood] with ω ⟨h1, h2, h3⟩
    exact sphericalPart_radialDist_add hd1 h1 (hnull ω h2 h3)
  refine ⟨_, inferInstance, P, inferInstance, h, ?_⟩
  refine ⟨(measurable_coneMap α).comp (measurable_fst.prodMk hmS), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgood] with ω ⟨h1, h2, h3⟩
    exact continuous_radialProfile_radialDist_add hd1 h1 (hnull ω h2 h3)
  · rw [Measure.map_congr hcone, Measure.map_fst_prod, measure_univ, one_smul]
  · have hcomp : (fun ω : C(ℝ, ℝ) × DistRd d => sphericalPart ω.2) = sphericalPart ∘ Prod.snd := rfl
    rw [Measure.map_congr hsph, hcomp, sphericalLaw, ← Measure.map_map measurable_sphericalPart measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  · exact (indepFun_prod measurable_id measurable_sphericalPart).congr hcone.symm hsph.symm

/-- **Non-vacuity of the `β`-cone** (prototype `exists_isAlphaQuantumCone_even`). -/
theorem exists_isAlphaQuantumCone_even' (hd : Even d) (hd2 : 2 ≤ d) {β κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      GMCTilings.IsAlphaQuantumCone d β κ h P :=
  exists_isAlphaQuantumCone_two_le hd2 β hκ

/-- **Support anchor** (prototype `aemeasurable_firstPassageShift_even`; every `d ≥ 2`). -/
theorem aemeasurable_firstPassageShift_two_le (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => GMCTilings.pathShift (GMCTilings.firstPassage κ S b) S) (GMCTilings.lgfRadialLaw d) :=
  ((radialInput_lgfRadialLaw' hd2).recordLaw hκ).aemeasurable_recenter b

/-- **Support anchor** (prototype `aemeasurable_coneKernel_even`; every `d ≥ 2`). -/
theorem aemeasurable_coneKernel_two_le (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => ((GMCTilings.recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t =>
      GMCTilings.pathShift t S) (GMCTilings.lgfRadialLaw d) :=
  aemeasurable_recKernel hκ (radialInput_lgfRadialLaw' hd2).sublinear

end LBMHigherDim
