import SmallParameterAllDim.F.MedianStability
import SmallParameterAllDim.F.Lp.Prop31
import SmallParameterAllDim.F.Law
import SmallParameterAllDim.F.Assembly.Normalize

/-!
# PF-81: the median expansion (8.1) of F (PLAN-F, Layer C)

F = `source/first-order-every-dimension-2026-10-26.pdf`, §8, p. 19, (8.1):
`med ρ_ξ(0, e₁) = 1 + O(ξ^{1+r})` for every `0 < r < 1/8` (F: `r < 1/24`; the rate `1/8` is PF-31's), uniformly over
strong metrics `D` at small `ξ`. Here `ρ = rho D g` is HDC's mean-log normalization and `med` is F's lower median
`LQGMetric.lowerMedian` (F (1.7)).

## Route (F's)
`Z_ξ := (ρ(0,e₁) − 1)/ξ = H + R_ξ` with `H = segPairing g 0 e₁` a centred nondegenerate Gaussian under `normLGFLaw d`
(PF-LAW `FLaw.hasGaussianLaw_segPairing`, variance `d² · firstOrderVar d > 0` by `FLaw.firstOrderVar_pos`) and
`‖R_ξ‖_q ≤ C_q ξ^{1/8}` for every `q ≥ 1`, uniformly over strong `D` (PF-31 `prop31_unit`). Lemma 8.1 in its uniform
form (PF-L81 `median_stability_uniform`, admissible family = strong metrics at `ξ`) gives `|med Z_ξ| ≤ C ξ^r`. Finally
`ρ = ξ Z_ξ + 1` pointwise, and the lower median commutes with `x ↦ ξ x + 1` (`lowerMedian_const_mul` of PF-NORM and
`lowerMedian_add_const` below), so `|med ρ − 1| = ξ |med Z_ξ| ≤ C ξ^{1+r}`.

## Named hypotheses (carried through from PF-31)
`EuclidGoodEventStmt d`, `MaxDevMomentUniformStmt d` (PG-L42 via PF-RATE, `F/Lp/MaxDevRate.lean`) and
`RemainderLqStmt d` (PG-L43, `F/Lp/Prop31.lean`): the planned statements of the not-yet-landed G packets, exactly as
`prop31_unit` takes them. Once PG-L42/PG-L43 land they are discharged by `G.euclid_good_event hd`,
`G.maxDev_moment_uniform hd`, `G.remainder_Lq hd`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

namespace SmallParameterAllDim.F

variable {d : ℕ}

/-- For an a.e.-measurable `X` on a probability space, `med X ≤ x ↔ P[X ≤ x] ≥ 1/2` (lower median, F (1.7)). -/
theorem lowerMedian_le_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    LQGMetric.lowerMedian P X ≤ x ↔ (2 : ℝ≥0∞)⁻¹ ≤ P {ω | X ω ≤ x} := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  unfold LQGMetric.lowerMedian
  rw [LQGMetric.lowerMedian_eq_lowerMedianLaw hX,
    ← LQGMetric.le_measure_Iic_iff_lowerQuantile_le LQGMetric.inv_two_pos' LQGMetric.inv_two_lt_one',
    Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
  rfl

/-- The lower median commutes with translations (a.e.-measurable `Y`, probability measure). -/
theorem lowerMedian_add_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (a : ℝ) :
    LQGMetric.lowerMedian P (fun ω => Y ω + a) = LQGMetric.lowerMedian P Y + a := by
  have hYa : AEMeasurable (fun ω => Y ω + a) P := hY.add_const a
  apply le_antisymm
  · rw [lowerMedian_le_iff P hYa]
    have h := (lowerMedian_le_iff P hY (LQGMetric.lowerMedian P Y)).1 le_rfl
    convert h using 2
    ext ω
    simp only [mem_ofPred_eq, add_le_add_iff_right]
  · rw [← le_sub_iff_add_le, lowerMedian_le_iff P hY]
    have h := (lowerMedian_le_iff P hYa (LQGMetric.lowerMedian P (fun ω => Y ω + a))).1 le_rfl
    convert h using 2
    ext ω
    simp only [mem_ofPred_eq, le_sub_iff_add_le]

/-- The law of `H = segPairing · 0 e₁` under `normLGFLaw d`: `N(0, v)` with `v = d² · firstOrderVar d ≠ 0`. -/
theorem map_segPairing_normLGFLaw (hd : 2 ≤ d) :
    ∃ v : NNReal, v ≠ 0 ∧ (normLGFLaw d).map (fun g => segPairing g 0 (e₁ d)) = ProbabilityTheory.gaussianReal 0 v := by
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  obtain ⟨hG, hc, hV⟩ := FLaw.hasGaussianLaw_segPairing hd hid
  have hpos := FLaw.firstOrderVar_pos hd
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  refine ⟨((d : ℝ) ^ 2 * firstOrderVar d).toNNReal, ?_, ?_⟩
  · rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  · have hmap := hG.map_eq_gaussianReal
    simp only [id] at hc hV hmap
    rw [hc, hV] at hmap
    exact hmap

/-- **PF-81, F (8.1)** (PLAN-F §3 `median_expansion`): for every `0 < r < 1/8` there are `ξ₄ > 0` and `C` such that for
`0 < ξ ≤ ξ₄` and every strong metric `D` at `(ξ, Q_d(ξ))`, `|med ρ^D(0, e₁) − 1| ≤ C ξ^{1+r}`; given PG-L42's two
planned statements (through PF-RATE) and PG-L43's planned `remainder_Lq`, as in PF-31 `prop31_unit`. -/
theorem median_expansion (hd : 2 ≤ d) (hGood : EuclidGoodEventStmt d) (hMom : MaxDevMomentUniformStmt d)
    (hRem : RemainderLqStmt d) : ∀ r : ℝ, 0 < r → r < 1 / 8 → ∃ ξ₄ C : ℝ, 0 < ξ₄ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₄,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      |LQGMetric.lowerMedian (normLGFLaw d) (fun g => (rho D g).1 (0, e₁ d)) - 1| ≤ C * ξ ^ (1 + r) := by
  intro r hr0 hr
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  obtain ⟨v, hv, hH⟩ := map_segPairing_normLGFLaw hd
  -- Lemma 8.1 (uniform form) applied to `Z_D ξ = (ρ(0,e₁) − 1)/ξ` over strong metrics
  obtain ⟨ξ₄, C', hξ₄, hmed⟩ := median_stability_uniform (normLGFLaw d) hv hH
    (fun ξ (D : DistRd d → ContMetric d) => IsStrongExpMetric d ξ (distExp d ξ) D)
    (fun D ξ g => ((rho D g).1 (0, e₁ d) - 1) / ξ)
    (fun ξ _ D hD => (((p2_measurable_contMetric_apply (measurable_rho hD.measurable) _).sub_const 1).div_const
      ξ).aemeasurable)
    (ν := 1 / 8)
    (fun q hq => by
      obtain ⟨ξ₃, C, hξ₃, h⟩ := prop31_unit hd hGood hMom hRem q hq
      exact ⟨ξ₃, C, hξ₃, fun ξ hξ D hD => (h ξ hξ D hD).2⟩) r hr0 hr
  refine ⟨ξ₄, C', hξ₄, fun ξ hξ D hD => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hZm : AEMeasurable (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ) (normLGFLaw d) :=
    (((p2_measurable_contMetric_apply (measurable_rho hD.measurable) _).sub_const 1).div_const ξ).aemeasurable
  have hfun : (fun g => (rho D g).1 (0, e₁ d)) =
      fun g => ξ * (((rho D g).1 (0, e₁ d) - 1) / ξ) + 1 := by
    funext g; field_simp; ring
  have hmedρ : LQGMetric.lowerMedian (normLGFLaw d) (fun g => (rho D g).1 (0, e₁ d)) =
      ξ * LQGMetric.lowerMedian (normLGFLaw d) (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ) + 1 := by
    rw [hfun, lowerMedian_add_const _ (hZm.const_mul ξ), lowerMedian_const_mul _ _ hξ0]
  rw [hmedρ, add_sub_cancel_right, abs_mul, abs_of_pos hξ0, Real.rpow_add hξ0, Real.rpow_one]
  calc ξ * |LQGMetric.lowerMedian (normLGFLaw d) (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ)|
      ≤ ξ * (C' * ξ ^ r) := mul_le_mul_of_nonneg_left (hmed ξ hξ D hD) hξ0.le
    _ = C' * (ξ * ξ ^ r) := by ring

end SmallParameterAllDim.F

