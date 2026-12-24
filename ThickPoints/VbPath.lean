import ThickPoints.VbMet
import ThickPoints.VbSing
import ThickPoints.StatementCheckField

/-!
# Step S6, part 4: a path at the level `-q`

* `neg_field`: if `h` is a field, then so is `-h`.
* `ae_path`: for `d ≥ 2`, `ξ > 0`, `q` the charge at `ξ`: almost surely a nonconstant path lies in `thick ρ h (-q)`. It is any path of finite length, between two different points, for the metric of `-h`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLQGMetric (IsWholeSpaceLGF TestRd0)
open StrongConfluence
open AlmostSureLFPP.Exp (IsLibCharge)
open scoped unitInterval ENNReal

namespace ThickPoints.Vb

variable {d : ℕ}

/-- `-φ`, as a test function of integral zero. -/
def negTest (φ : TestRd0 d) : TestRd0 d := ⟨-φ.1, by
  change ∫ z, -(φ.1 z) = 0
  rw [integral_neg, φ.2, neg_zero]⟩

/-- **If `h` is a field, so is `-h`.** -/
theorem neg_field {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d} (hh : IsLogField h P) : IsLogField (fun ω => -h ω) P where
  measurable := by
    refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
    exact ((HigherDimLQGMetric.measurable_distOn_iff.1 hh.measurable) φ).neg
  gaussian := by
    have e : (fun (φ : TestRd0 d) (ω : Ω) => (-h ω) φ.1) = (fun (φ : TestRd0 d) (ω : Ω) => h ω φ.1) ∘ negTest := by
      funext φ ω
      change -(h ω φ.1) = h ω (-φ.1)
      rw [map_neg]
    rw [e]
    exact hh.gaussian.comp_right negTest
  centered φ := by
    change ∫ ω, -(h ω φ.1) ∂P = 0
    rw [integral_neg, hh.centered, neg_zero]
  covariance_eq φ ψ := by
    change cov[fun ω => -(h ω φ.1), fun ω => -(h ω ψ.1); P] = _
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg, hh.covariance_eq]

/-- In a length metric two points at finite distance are joined by a path of finite length. -/
theorem exists_curve {M : ExtMetric (Space d)} (hM : M.IsLength) {x y : Space d} (h : M (x, y) < ∞) : ∃ (γ : ℝ → Space d) (a b : ℝ), M.IsCurve γ a b ∧ γ a = x ∧ γ b = y ∧ M.len γ a b ≠ ∞ := by
  have h1 : M.internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩) < ∞ := by rw [M.internal_univ hM]; exact h
  rw [M.internal_eq_iInf_len] at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨γ, a, b, hγ, -, ha, hb, hl⟩ := h1
  exact ⟨γ, a, b, hγ, ha, hb, hl.ne⟩

/-- **A nonconstant path at the level `-q`**, `q` the charge at `ξ`, for every field and every density. -/
theorem ae_path {ξ q : ℝ} (hq : IsLibCharge d ξ q) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsLogField h P) (ρ : SmoothDensity d) :
    ∀ᵐ ω ∂P, HasNonconstantPath (thick ρ (h ω) (-q)) := by
  have hd := two_le hq
  have hξ : 0 < ξ := hq.1
  obtain ⟨ϱ, D, hD⟩ := exists_metric hq
  have hn : AllChargeCovariance.IsWholeSpaceField (fun ω => -h ω) P := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 (neg_field hh)
  filter_upwards [(Nrm.as_good hD).field Nrm.inv_good P _ hn, Me.ae_close hd ρ (refDen d) hh, ae_all_iff.2 fun n : ℕ => ae_lower hd hξ hD hn (η := 1 / ((n : ℝ) + 1)) (by positivity)] with ω hg hc hlow
  obtain ⟨x, y, hxy, hfin⟩ := hg.component.nonempty
  obtain ⟨γ, a, b, hγ, rfl, rfl, hl⟩ := exists_curve hg.length hfin
  have hab : a ≤ b := hγ.1
  have hm : ∀ t : I, a + t * (b - a) ∈ Icc a b := fun t => by
    have := t.2.1; have := t.2.2
    constructor <;> nlinarith
  refine ⟨⟨fun t => γ (a + t * (b - a)), (hg.curves γ a b hγ hl).comp_continuous (by fun_prop) hm⟩, fun t => ?_, 0, 1, fun e => hxy.symm ?_⟩
  · exact slope_ge hξ hc hg.regular hlow hγ hl hxy.symm (hm t)
  · simpa using e

end ThickPoints.Vb
