import AlmostSureLFPP.StatementCheckField
import AlmostSureLFPP.StatementCheckMetric
import AlmostSureLFPP.ShjMol
import NonposCharge.Proofs.S10LocH
import PositiveQMetric.Lit.CMEquivalence
import PositiveQMetric.S12.PrelimitWeyl
import HigherDimLQGMetric.Thm13.Coupling

/-!
# J20, fourth part: change of measure for the field

* `exists_measure`: if the laws of `X` and `X'` have the same null sets, there is a probability measure `P'` with the same null sets as `P` under which `X'` has the law which `X` has under `P`.
* `law_shift`: for `f ∈ C_c^∞` the laws of `h` and `h + f - ⟨f,σ⟩` have the same null sets (`d ≥ 2`).
* `abs_mollify_sub_self_le`: `|f ∗ κ_ε - f| ≤ η` everywhere, for `ε(1+ρ₀) ≤ δ(f,η)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont addConst unitSphereProb)
open scoped ENNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-- **Change of measure**: equivalence of laws gives an equivalent probability measure under which `X'` is distributed like `X`. -/
theorem exists_measure {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] {X X' : Ω → E} (hX : Measurable X) (hX' : Measurable X') (h1 : P.map X' ≪ P.map X) (h2 : P.map X ≪ P.map X') :
    ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧ P' ≪ P ∧ P ≪ P' ∧ P'.map X' = P.map X := by
  set ρ := (P.map X).rnDeriv (P.map X') with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have e : (P.withDensity fun ω => ρ (X' ω)).map X' = P.map X := by
    rw [NonposCharge.Proofs.S10Loc.map_withDensity_comp P hX' hρm]; exact Measure.withDensity_rnDeriv_eq _ _ h2
  have hpos : ∀ᵐ ω ∂P, ρ (X' ω) ≠ 0 := ae_of_ae_map hX'.aemeasurable ((Measure.rnDeriv_pos' h1).mono fun x hx => hx.ne')
  refine ⟨P.withDensity fun ω => ρ (X' ω), ⟨?_⟩, withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' (hρm.comp hX').aemeasurable hpos, e⟩
  have h3 := congrArg (fun m : Measure E => m univ) e
  beta_reduce at h3
  rwa [Measure.map_apply hX' .univ, Measure.map_apply hX .univ, preimage_univ, preimage_univ, measure_univ (μ := P)] at h3

/-- `⟨f,σ⟩`, the average over the unit sphere -/
def sav (f : C(Space d, ℝ)) : ℝ := ∫ u, f u ∂(unitSphereProb d)

theorem addFun_add (g : Distribution d) (f f' : C(Space d, ℝ)) : addFun (addFun g f) f' = addFun g (f + f') := by
  change g + ofCont f + ofCont f' = g + ofCont (f + f')
  rw [add_assoc, ← HigherDimLQGMetric.ofCont_add]

theorem shiftNorm_eq (g : Distribution d) (f : C(Space d, ℝ)) : HigherDimLQGMetric.shiftNorm g f = addFun g (f - ContinuousMap.const _ (sav f)) := by
  change addFun (addFun g f) (ContinuousMap.const _ (-(sav f))) = _
  rw [addFun_add]; congr 1

/-- **Cameron-Martin for one direction** -/
theorem law_shift (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (f : C(Space d, ℝ)) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    P.map (fun ω => addFun (h ω) (f - ContinuousMap.const _ (sav f))) ≪ P.map h ∧ P.map h ≪ P.map (fun ω => addFun (h ω) (f - ContinuousMap.const _ (sav f))) := by
  have h1 := Lit.cameronMartin_observation_equivalence hd hh f hf hc id measurable_id
  simp only [id, shiftNorm_eq] at h1
  exact ⟨h1.1, h1.2.1⟩

/-- the change of measure for the field -/
theorem exists_field_shift (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (f : C(Space d, ℝ)) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ P' : Measure Ω, IsProbabilityMeasure P' ∧ P' ≪ P ∧ P ≪ P' ∧ IsNormalizedLGF (fun ω => addFun (h ω) (f - ContinuousMap.const _ (sav f))) P' := by
  obtain ⟨h1, h2⟩ := law_shift hd P hh f hf hc
  have hm : Measurable fun ω => addFun (h ω) (f - ContinuousMap.const _ (sav f)) := (HigherDimLQGMetric.measurable_addFun_left _).comp hh.1.measurable
  obtain ⟨P', h3, h4, h5, h6⟩ := exists_measure P hh.1.measurable hm h1 h2
  exact ⟨P', h3, h4, h5, HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq hm hh h6⟩

/-! ### Mollification of the direction -/

theorem mollify_const (κ : Mollifier d) (ε : Scale) (c : ℝ) (x : Space d) : mollify κ ε (ofCont (ContinuousMap.const _ c)) x = c := by
  rw [Shj.mollify_ofCont_eq]
  simp only [ContinuousMap.const_apply]
  rw [integral_mul_const, κ.2.2.2, one_mul]

theorem mollifiedField_addFun (κ : Mollifier d) (ε : Scale) (g : Distribution d) (f : C(Space d, ℝ)) (c : ℝ) :
    mollifiedField κ ε (addFun g (f - ContinuousMap.const _ c)) = mollifiedField κ ε g + (mollifiedField κ ε (ofCont f) - ContinuousMap.const _ c) := by
  ext x
  change mollify κ ε (addFun g (f - ContinuousMap.const _ c)) x = mollify κ ε g x + (mollify κ ε (ofCont f) x - c)
  rw [mollify_addFun, S11.mollify_ofCont_sub, mollify_const]

theorem mollifiedField_ofCont_add (κ : Mollifier d) (ε : Scale) (g f : C(Space d, ℝ)) (c : ℝ) :
    mollifiedField κ ε (ofCont (g + (f - ContinuousMap.const _ c))) = mollifiedField κ ε (ofCont g) + (mollifiedField κ ε (ofCont f) - ContinuousMap.const _ c) := by
  rw [← mollifiedField_addFun]; congr 1; exact HigherDimLQGMetric.ofCont_add _ _

/-- `|f ∗ κ_ε - f'| ≤ η`, if `f` is close to `f'` at the points `x - εw`, `w ∈ supp κ` -/
theorem abs_mollify_sub_le' (κ : Mollifier d) (ε : Scale) (F : C(Space d, ℝ)) (x : Space d) {η : ℝ} (h : ∀ w ∈ tsupport κ.1, |F (x - ε.1 • w) - F x| ≤ η) : |mollify κ ε (ofCont F) x - F x| ≤ η := by
  have h1 := Shj.abs_mollify_sub_le κ ε ε F (ContinuousMap.const _ (F x)) x h
  rwa [mollify_const] at h1

/-- for a continuous function with compact support `f ∗ κ_ε → f` uniformly on `ℝ^d`, at a rate which depends only on `ε(1+ρ₀)` -/
theorem exists_rate {f : C(Space d, ℝ)} (hc : HasCompactSupport f) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ (κ : Mollifier d) (ρ₀ : ℝ), 0 ≤ ρ₀ → tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ → ∀ ε : Scale, ε.1 * (1 + ρ₀) ≤ δ →
    ∀ x, |mollify κ ε (ofCont f) x - f x| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous f.continuous) η hη
  refine ⟨δ, hδ, fun κ ρ₀ h0 hκ ε hε x => abs_mollify_sub_le' κ ε f x fun w hw => (show dist (f (x - ε.1 • w)) (f x) < η from h ?_).le⟩
  have h1 : ‖w‖ ≤ ρ₀ := by simpa using hκ hw
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ε.2.le]
  have h2 : ε.1 * ‖w‖ ≤ ε.1 * ρ₀ := mul_le_mul_of_nonneg_left h1 ε.2.le
  have := ε.2
  have h3 : 0 < ε.1 := ε.2
  nlinarith

end AlmostSureLFPP.Dir
