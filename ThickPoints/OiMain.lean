import ThickPoints.OiSlope
import ThickPoints.PfFinal
import ThickPoints.PgMain
import ThickPoints.PiMain
import ThickPoints.HaField
import ThickPoints.StatementCheckBall

/-! # Step P13: the package for the field

Let `K` be a smooth kernel with support in the unit ball. By P15 it has the slope `a` of the ball kernel, so its bands are good almost surely (E6b), and P5 gives critical curves for them.
P6 bounds their slopes, P8 carries these to the field `h` of Lemma 2.2, and `Ha.ae_every_field` to the law `normLGFLaw d`. The covering dimension is Corollary 3.3 (`X.StS5`).

The hypotheses are steps proved in other files: `X.StS1`, `X.StS5`, `RT3.StE6b`, `RT1.StF8as`, `RT1.StF9b`, `RT6.StL8a`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (normLGFLaw addConst)
open scoped unitInterval

namespace ThickPoints.Oi

variable {d : ℕ}

/-- `RT3.GoodBands` and `RT4.GoodBands` mean the same. -/
theorem goodBands_iff {H : ℕ → Space d → ℝ} {a : ℝ} : RT3.GoodBands H a ↔ RT4.GoodBands H a :=
  ⟨fun h => ⟨h.cont, h.osc, h.routes⟩, fun h => ⟨h.cont, h.osc, h.routes⟩⟩

/-- The first half of the package for a function `ℓ` on the points and a function `ℓ'` on the curves in place of the slopes. -/
def CurvePart (a : ℝ) (ℓ : Space d → EReal) (ℓ' : Curve d → EReal) : Prop :=
  RT4.Approx fun Q => (∀ t ∈ Ioo (0 : I) 1, (a : EReal) ≤ ℓ (Q t)) ∧ min (a : EReal) (min (ℓ (Q 0)) (ℓ (Q 1))) ≤ ℓ' Q

/-- P5 and P6 for good bands. -/
theorem curvePart_bands {H : ℕ → Space d → ℝ} {a : ℝ} (hH : RT4.GoodBands H a) : CurvePart a (RT4.lowSlope H) (RT4.lowCurveSlope H) := fun P δ hδ => by
  obtain ⟨Q, h0, h1, h2, h3⟩ := Pf.main_P5 H a hH P δ hδ
  have h := Pg.main_P6 H a Q h3
  exact ⟨Q, h0, h1, h2, h.1, h.2.1⟩

/-- The error `C √n` is `o(n)`. -/
theorem small_sqrt (C : ℝ) : RT4.Small fun n => C * √n := by
  have h : Tendsto (fun n : ℕ => C / √(n : ℝ)) atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  exact h.congr fun n => by rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]

/-- The first half of the package under the law of the field, from a slope of a smooth kernel. -/
theorem curvePart_law (s1 : X.StS1) (e6b : RT3.StE6b) (f8 : RT1.StF8as) (f9 : RT1.StF9b) (l8a : RT6.StL8a.{0}) (hd : 3 ≤ d) {K₀ : Space d → ℝ} (hK₀ : IsBandKernel K₀) {a : ℝ}
    (ha : RT4.BandSlope d K₀ a) (h0 : 0 < a) (ρ : SmoothDensity d) : ∀ᵐ g ∂normLGFLaw d, CurvePart a (slope ρ g) (curveSlope ρ g) := by
  obtain ⟨K, hK, hKb⟩ := exists_smooth_bandKernel d
  have haK : RT4.BandSlope d K a := P15_of_S1 s1 K₀ K a (by omega) hK₀ hKb @ha
  obtain ⟨W, H, hW, hH⟩ := exists_model hKb
  have : IsProbabilityMeasure LQGDimension.ExistAsm.stdP := hW.isProbabilityMeasure
  obtain ⟨h, hh, hc⟩ := f9 K AffineIsometry.id hKb (by omega) _ W H ⟨hW, hH⟩
  refine (Ha.ae_every_field.{0, 0} (by omega) hh (Φ := fun g => CurvePart a (slope ρ g) (curveSlope ρ g)) (fun g c hg => ?_) ?_).1
  · rwa [show slope ρ (addConst g c) = slope ρ g from funext fun x => ST.slope_addConst ρ g c x,
      show curveSlope ρ (addConst g c) = curveSlope ρ g from funext fun P => ST.curveSlope_addConst ρ g c P] at hg
  · filter_upwards [hc ρ, f8 K hKb _ W H ⟨hW, hH⟩, e6b K hK a hd (fun {_} => slopeBelow s1 l8a hd ⟨K, hK⟩ hKb @haK h0) _ W H hW hH] with ω h1 h2 h3
    have c1 : Pi.Close ρ (h ω) (fun n x => H n x ω) 0 := fun R => by
      obtain ⟨C, hC⟩ := h1 R
      exact ⟨_, small_sqrt C, 1, fun n hn ε e1 e2 x hx => by rw [sub_zero]; exact hC n hn ε e1 e2 x hx⟩
    have c2 : ∀ R : ℝ, ∃ C : ℝ, ∀ n x, ‖x‖ ≤ R → |H n x ω| ≤ C * (n + 1) := fun R => by
      obtain ⟨R', hR'⟩ := exists_nat_ge R
      obtain ⟨C, hC⟩ := h2 R' 0
      exact ⟨C, fun n x hx => (hC n x (hx.trans hR')).1⟩
    rw [show slope ρ (h ω) = RT4.lowSlope fun n x => H n x ω from funext fun x => Pi.slope_eq_lowSlope c1 c2 x,
      show curveSlope ρ (h ω) = RT4.lowCurveSlope fun n x => H n x ω from funext fun P => Pi.curveSlope_eq_lowCurveSlope c1 c2 P]
    exact curvePart_bands (goodBands_iff.1 h3)

/-- **P13 for the slope of any kernel of Section 2.** -/
theorem package_law (s1 : X.StS1) (s5 : X.StS5) (e6b : RT3.StE6b) (f8 : RT1.StF8as) (f9 : RT1.StF9b) (l8a : RT6.StL8a.{0}) (hd : 3 ≤ d) {K₀ : Space d → ℝ} (hK₀ : IsBandKernel K₀) {a : ℝ}
    (ha : RT4.BandSlope d K₀ a) (h0 : 0 < a) (ρ : SmoothDensity d) : ∀ᵐ g ∂normLGFLaw d, RT4.Package ρ g a := by
  filter_upwards [curvePart_law s1 e6b f8 f9 l8a hd hK₀ @ha h0 ρ, (s5 K₀ a (by omega) hK₀ @ha).2 ρ] with g h1 h2
  exact ⟨h1, h2⟩

/-- **Step P13.** -/
theorem main_P13 (s1 : X.StS1) (s5 : X.StS5) (e6b : RT3.StE6b) (f8 : RT1.StF8as) (f9 : RT1.StF9b) (l8a : RT6.StL8a.{0}) : RT4.StP13 := by
  intro d a hd ha h0 ρ
  have : NeZero d := ⟨by omega⟩
  exact package_law s1 s5 e6b f8 f9 l8a hd ST.isBandKernel_ballKernel @ha h0 ρ

end ThickPoints.Oi
