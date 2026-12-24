import ThickPoints.OuChaos
import ThickPoints.StatementCheckBall
import ThickPoints.SkelRT2
import ThickPoints.SkelX
import ThickPoints.PhTopology
import ThickPoints.PjMain
import ThickPoints.StatementCheckThreshold

/-!
# D19: Corollary 9.2, the typical points of the chaos

The steps which are used are hypotheses: D11 (`RT5.StD11`), and for Theorem 1.1 with (1.2) the steps S1, G12, P13. (P14 follows from P13 and P10.)
* `ae_chaos_slope`: from D11, a.s. `M`-almost every point has slope exactly `b`, for every field `h` and every version `M` of the chaos (`d ≥ 2`).
* `StPack`: the package `RT4.Package` for `a = α_c(d)`. `stPack_of`: from S1, G12, P13.
* `typical_points`: for one outcome, from the package: every set of points of slope `≥ b`. Two points of `S` (equal or not) are joined inside every connected open set which contains them, and the interior of the curve is in `T_{α_c(d)}`.
* `main_D19_of_pack`, `main_D19`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw)
open LBMHigherDim (canonGMC)
open scoped unitInterval

namespace ThickPoints.Ou

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem slope_bar (ρ : SmoothDensity d) (g : Distribution d) (x : Space d) : slope ρ (bar g) x = slope ρ g x := ST.slope_addConst ρ g _ x

/-- **Almost every point of the chaos of parameter `b` has slope exactly `b`**, for every field and every version of its chaos. -/
theorem ae_chaos_slope (h11 : RT5.StD11) [IsProbabilityMeasure P] (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) {h : Ω → Distribution d} (hh : IsLogField h P)
    {M : Ω → Measure (Space d)} (hM : IsChaos P b h M) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P, ∀ᵐ x ∂(M ω), slope ρ (h ω) x = (b : EReal) := by
  have hn := isNormalizedLGF_bar hd hh
  have h1 := h11 hd b hb hb' ρ
  rw [← AlmostSureLFPP.ST.map_eq_normLGFLaw hd hn] at h1
  filter_upwards [ae_of_ae_map hn.1.measurable.aemeasurable h1, ae_eq_canonGMC hd hb hb' hh hM, ae_canonGMC_eq_smul hd b hh] with ω h1 h2 h3
  rw [h2, h3]
  refine Measure.ae_smul_measure ?_ _
  simpa only [slope_bar] using h1

/-- The package of Section 7 at the threshold, for almost every pinned field, `d ≥ 3`. -/
def StPack : Prop := ∀ {d : ℕ}, 3 ≤ d → ∀ ρ : SmoothDensity d, ∀ᵐ g ∂normLGFLaw d, RT4.Package ρ g (alphaC d)

theorem stPack_of (hS1 : X.StS1) (hG12 : RT2.StG12) (hP13 : RT4.StP13) : StPack := by
  intro d hd ρ
  have : NeZero d := ⟨by omega⟩
  have hK : IsBandKernel (ballKernel d) := ST.isBandKernel_ballKernel
  obtain ⟨a, ha, -⟩ := hS1 (by omega : 2 ≤ d) (ballKernel d) hK
  have h0 : 0 < a := hG12 d (ballKernel d) a hd hK ha
  have h1 : alphaC d = a := ST.alphaC_eq_of_dichotomy (by omega) fun ρ => (hP13 a hd ha h0 ρ).mono fun _ hg => (Pj.levels (by omega) hg).1
  rw [h1]
  exact hP13 a hd ha h0 ρ

/-- The package does not see the additive constant. -/
theorem package_addConst {ρ : SmoothDensity d} {g : Distribution d} {a c : ℝ} (H : RT4.Package ρ (HigherDimLQGMetric.addConst g c) a) : RT4.Package ρ g a := by
  refine ⟨?_, fun α hα => ST.thick_addConst ρ g c α ▸ H.2 α hα⟩
  simpa only [ST.slope_addConst, ST.thick_addConst, ST.curveSlope_addConst] using H.1

/-- Density and connectivity of the levels below `a`, for one outcome. -/
theorem dense_pathConnected {ρ : SmoothDensity d} {g : Distribution d} {a α : ℝ} (hd : 1 ≤ d) (H : RT4.Package ρ g a) (hα : α ≤ a) :
    Dense (thick ρ g α) ∧ IsPathConnected (thick ρ g α) := by
  have h1 := (Ph.main_P7a hd).2 (thick ρ g a) fun Q δ hδ =>
    let ⟨Q', h1, h2, h3, h4, _⟩ := H.1 Q δ hδ
    ⟨Q', h1, h2, h3, h4⟩
  have h2 : thick ρ g a ⊆ thick ρ g α := ST.thick_antitone ρ g hα
  exact ⟨h1.1.mono h2, (h1.2 _ h2).2.1⟩

/-- **Two points of slope at least `b`** (equal or not) are joined, inside every connected open set which contains them, by a curve of uniform slope at least `min{a,b}`, with interior in `T_a`. -/
theorem typical_points {ρ : SmoothDensity d} {g : Distribution d} {a b : ℝ} (hd : 1 ≤ d) (H : RT4.Package ρ g a) {U : Set (Space d)} (hU : IsOpen U) (hc : IsConnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxb : (b : EReal) ≤ slope ρ g x) (hyb : (b : EReal) ≤ slope ρ g y) :
    ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ g a) ∧ ((min a b : ℝ) : EReal) ≤ curveSlope ρ g γ := by
  obtain ⟨Q, h0, h1, h2, h3, h4⟩ := (Ph.main_P7a hd).1 _ H.1 U hU hc x hx y hy
  refine ⟨Q, h0, h1, h2, h3, le_trans ?_ h4⟩
  rw [h0, h1, EReal.coe_strictMono.monotone.map_min]
  exact min_le_min le_rfl (le_min hxb hyb)

/-- **Corollary 9.2 with more**: `S` is the set of the points of slope exactly `b`; the curves stay in any given connected open set, and their interiors are in `T_{α_c(d)}`. -/
theorem ae_typical (h11 : RT5.StD11) (hp : StPack) [IsProbabilityMeasure P] (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) {h : Ω → Distribution d} (hh : IsLogField h P)
    {M : Ω → Measure (Space d)} (hM : IsChaos P b h M) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
      (Dense (thick ρ (h ω) (min (alphaC d) b)) ∧ IsPathConnected (thick ρ (h ω) (min (alphaC d) b))) ∧ M ω {x | slope ρ (h ω) x = (b : EReal)}ᶜ = 0 ∧
      ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, (b : EReal) ≤ slope ρ (h ω) x → (b : EReal) ≤ slope ρ (h ω) y →
        ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
          ((min (alphaC d) b : ℝ) : EReal) ≤ curveSlope ρ (h ω) γ := by
  filter_upwards [ae_chaos_slope h11 (by omega) hb hb' hh hM ρ, ST.ae_field (by omega) (fun _ _ => package_addConst) (hp hd ρ) hh] with ω h1 h2
  exact ⟨dense_pathConnected (by omega) h2 (min_le_left _ _), ae_iff.1 h1, fun U hU hc x hx y hy hxb hyb => typical_points (by omega) h2 hU hc hx hy hxb hyb⟩

/-- D19 from D11 and the package. -/
theorem main_D19_of_pack.{u} (h11 : RT5.StD11) (hp : StPack) : RT5.StD19.{u} := by
  intro d hd b hb hb' Ω _ P _ h M hh hM ρ
  filter_upwards [ae_typical h11 hp hd hb hb' hh hM ρ] with ω ⟨h1, h2, h3⟩
  have hsub : {x | slope ρ (h ω) x = (b : EReal)} ⊆ thick ρ (h ω) (min (alphaC d) b) := fun x hx =>
    (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans (le_of_eq (Eq.symm hx))
  refine ⟨⟨h1.1, h1.2, measure_mono_null (compl_subset_compl.2 hsub) h2⟩, _, h2, fun x hx y hy => ?_⟩
  obtain ⟨γ, h4, h5, -, -, h6⟩ := h3 univ isOpen_univ isConnected_univ x trivial y trivial (le_of_eq (Eq.symm hx)) (le_of_eq (Eq.symm hy))
  exact ⟨γ, h4, h5, h6⟩

/-- **D19 (Corollary 9.2)**, from the steps D11, S1, G12, P13. -/
theorem main_D19.{u} (h11 : RT5.StD11) (hS1 : X.StS1) (hG12 : RT2.StG12) (hP13 : RT4.StP13) : RT5.StD19.{u} :=
  main_D19_of_pack h11 (stPack_of hS1 hG12 hP13)

end ThickPoints.Ou
