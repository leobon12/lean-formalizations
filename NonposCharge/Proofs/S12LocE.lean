import NonposCharge.Proofs.S12LocD
import NonposCharge.Proofs.S12All

/-!
# Theorem 12.4 (`thm:localconv`), fifth part: the approximations in new coordinates, for real `s`

* `exists_scaled_real`, `scale_identity`: `d_{t+s}(2^{-s}x,2^{-s}y) = 2^{-s} (a_t/a_{t+s}) (e^{ξf} · d'_t)(x,y)` with `f(x) = H_s(2^{-s}x)`.
* `pair_agree`: for limits of `(W,d_{t_n},d_{s_n})` the two metrics agree, and there are points with positive finite distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Loc12
open S10Lim S10Loc S10Can S10Scl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The noise in the coordinates `x ↦ 2^{-c} x`, for real `c`. -/
theorem exists_scaled_real (S : Setup K P) (c : ℝ) :
    ∃ S' : Setup K P, S'.W = (fun v => S.W (noiseSim c 0 (LinearIsometryEquiv.refl ℝ (Space d)) v)) ∧
      ∀ s t : ℝ, s < t → ∀ᵐ ω ∂P, ∀ y, S.H (c + s) (c + t) (0 + (2 : ℝ) ^ (-c) • y) ω = S'.H s t y ω := by
  obtain ⟨S', hS'⟩ := Setup.exists_setup (S.whiteNoise.comp_linearIsometryEquiv (noiseSim c 0 (LinearIsometryEquiv.refl ℝ (Space d)))) K
  refine ⟨S', hS', fun s t hst => ?_⟩
  have h1 := isBandVersion_sim S c 0 (LinearIsometryEquiv.refl ℝ (Space d)) (show c + s < c + t by linarith)
  have h2 := S'.band s t hst
  rw [show (c + t) - c = t by ring, show (c + s) - c = s by ring] at h1
  rw [hS'] at h2
  filter_upwards [h1.ae_eq_forall h2] with ω h y
  exact h y

/-- `f(x) = H_s(2^{-s} x)`. -/
def fs (S : Setup K P) (s : ℝ≥0) (ω : Ω) : C(Space d, ℝ) := (S.sharp s ω).comp ⟨fun x => 0 + (2 : ℝ) ^ (-(s : ℝ)) • x, by fun_prop⟩

theorem measurable_fs (S : Setup K P) (s : ℝ≥0) : Measurable (fs S s) := measurable_of_values fun _ => S.measurable_H s.2 _

theorem scale_identity (hd : 3 ≤ d) (S S' : Setup K P) (ξ : ℝ) {s : ℝ≥0} (hs : 0 < s)
    (hS' : ∀ u t : ℝ, u < t → ∀ᵐ ω ∂P, ∀ y, S.H (s + u) (s + t) (0 + (2 : ℝ) ^ (-(s : ℝ)) • y) ω = S'.H u t y ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, affMet 1 (twoPow (-(s : ℝ))) 0 (S.dMet ξ (t + s) ω) =
      smulMet (twoPow (-(s : ℝ)) * (toPos (S.a ξ t) * (toPos (S.a ξ (t + s)))⁻¹)) (weylMet (S'.dMet ξ t ω) (ew (ξ • fs S s ω))) := by
  have key : ∀ᵐ ω ∂P, ∀ x, S.sharp (t + s) ω (0 + ((twoPow (-(s : ℝ)) : PosReal) : ℝ) • x) = (S'.sharp t ω + fs S s ω : C(Space d, ℝ)) x := by
    rcases eq_or_ne t 0 with rfl | ht
    · refine Eventually.of_forall fun ω x => ?_
      change S.H 0 ((0 + s : ℝ≥0) : ℝ) (0 + (2 : ℝ) ^ (-(s : ℝ)) • x) ω = S'.H 0 ((0 : ℝ≥0) : ℝ) x ω + S.H 0 s (0 + (2 : ℝ) ^ (-(s : ℝ)) • x) ω
      rw [zero_add s, NNReal.coe_zero, S'.band_self, zero_add (S.H _ _ _ _)]
    · have ht0 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
      filter_upwards [hS' 0 t ht0, (band_field_smooth hd S hs0 (by linarith : (s : ℝ) < s + t)).2.2] with ω h1 h2 x
      have e1 := h1 x
      have e2 := h2 (0 + (2 : ℝ) ^ (-(s : ℝ)) • x)
      rw [add_zero (s : ℝ)] at e1
      change S.H 0 ((t + s : ℝ≥0) : ℝ) (0 + (2 : ℝ) ^ (-(s : ℝ)) • x) ω = S'.H 0 t x ω + S.H 0 s (0 + (2 : ℝ) ^ (-(s : ℝ)) • x) ω
      rw [NNReal.coe_add, add_comm (t : ℝ), e2, ← e1]; ring
  filter_upwards [key] with ω h
  have ha : S'.a ξ t = S.a ξ t := S'.a_eq S ξ _
  have e : ew (ξ • fs S s ω) = fun x => Real.exp (ξ * fs S s ω x) := rfl
  rw [e, Setup.dMet, Nor.affMet_smulMet, Apx.affMet_pathMet ξ _ _ _ _ 0 h, pathMet_add, Setup.dMet, Nor.weylMet_smulMet, Nor.smulMet_smulMet, ha]
  congr 1
  generalize toPos (S.a ξ t) = B; generalize toPos (S.a ξ (t + s)) = C; generalize twoPow (-(s : ℝ)) = R
  calc 1 * C⁻¹ * R = R * C⁻¹ * 1 := by rw [one_mul, mul_one, mul_comm]
    _ = R * C⁻¹ * (B * B⁻¹) := by rw [mul_inv_cancel]
    _ = R * (B * C⁻¹) * B⁻¹ := by ac_rfl

/-- Two limits along the same outcomes agree, and their metric is finite somewhere. -/
theorem pair_agree (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {t s : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    (hs : Tendsto s atTop atTop) {ρ : NoiseLaw d (FamLSC d × FamLSC d)}
    (h : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 ρ)) :
    ∀ᵐ p ∂ρ.toMeasure, famMet p.2.1 = famMet p.2.2 ∧ ∃ x y : Space d, x ≠ y ∧ famMet p.2.1 (x, y) < ∞ := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨φ, hφ, e, he, hlim⟩ := (limitSet_compact hd hξ hq S).2.2.2.2.2 t s ht hs
  have h1 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t (φ n)) ω).fam, (S.dMet ξ (s (φ n)) ω).fam)) atTop (𝓝 (e.2.2 0)) := by
    have h2 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto e).comp hlim
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h2
  have h3 := h.comp hφ.tendsto_atTop
  have hm : ∀ n, S.lawWith (fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) ∈ lawSet (noiseLaw S) (FamLSC d × FamLSC d) := fun n =>
    lawWith_mem S ((measurable_dMet_fam S hξ.le _).prodMk (measurable_dMet_fam S hξ.le _))
  have := isProbabilityMeasure_of_mem (mem_lawSet_of_tendsto hm h)
  have := isProbabilityMeasure_of_mem (mem_lawSet_of_tendsto (fun n => hm (φ n)) h1)
  have e1 : (e.2.2 0).toMeasure = ρ.toMeasure := limit_unique h1 h3
  rw [← e1]
  have h4 := ae_of_ae_map (aemeasurable_canon hd hξ hq S he) (all_limits_agree hd hξ hq S ⟨e, he⟩)
  have h5 := ae_of_ae_map (aemeasurable_canon hd hξ hq S he) (((canonical_scaleFamily hd hξ hq S).2.2 ⟨e, he⟩).2 _ (Or.inl rfl)).1
  filter_upwards [h4, h5] with p hp hp'
  refine ⟨hp, ?_⟩
  have h6 : shellDist (famMet p.2.1) < ∞ := hp'.2
  rw [shellDist, intSetDist] at h6
  obtain ⟨x, h6⟩ := iInf_lt_iff.1 h6
  obtain ⟨hx, h6⟩ := iInf_lt_iff.1 h6
  obtain ⟨y, h6⟩ := iInf_lt_iff.1 h6
  obtain ⟨hy, h6⟩ := iInf_lt_iff.1 h6
  refine ⟨x, y, ?_, (le_intDist _ _ _ _).trans_lt h6⟩
  rintro rfl
  exact hy.2 fun i => (hx.1 i).trans_lt one_lt_two

end NonposCharge.Proofs.Loc12
