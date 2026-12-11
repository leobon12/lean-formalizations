import PositiveQMetric.S20.B2_PortTree
import PositiveQMetric.S20.B2_09Event

/-!
# SV-20.9 ⇒ SV-20.10 on one full-probability event

Proposition 13.40 (paper p. 90–91, text lines 4796–4844) as stated: under the named inputs, almost
surely, for every nonempty connected open `U`, every finite set of nonsingular ports in `U` and
every `δ > 0`, the protected tree exists (`S20MarkedTree` with tree budget `δ`, through the ports,
with a finite route budget and the tree-side hypotheses of `s20_exists_fixed_choices`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

variable {d : ℕ}

/-- **Proposition 13.40 (SV-20.9 + SV-20.10), almost surely.** -/
theorem s20_ae_protected_trees (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E D : Ω → ExtMetric (Space d)} {c₀ K : ℝ} (hK : 0 ≤ K) {sc : Ω → ℝ → Space d → ℝ}
    (hblock : S20AnnularBlockInput P E D c₀ K sc) (hmom : S20InverseCrossingMomentInput P E sc)
    (hocc : S20GeodesicOccupationInput P E)
    (hsample : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (E ω) ∧
      LowerSemicontinuous (fun p : Space d × Space d => E ω p) ∧
      S16RationalBufferedBoxInput (E ω) ∧ S16LocalRationalDensityInput (E ω)) :
    ∀ᵐ ω ∂P, ∀ (U : Set (Space d)), IsOpen U → IsConnected U →
      ∀ (ports : Finset (Space d)), (∀ x ∈ ports, x ∈ U ∧ (E ω).Nonsingular x) →
      ∀ δ : ℝ, 0 < δ →
      ∃ T : Set (Space d),
        (∀ x ∈ ports, x ∈ T) ∧ IsCompact T ∧ T ⊆ U ∧
        (∃ LT : ℝ, S16CarrierRoutes (E ω) T (ENNReal.ofReal LT)) ∧
        (ports.Nonempty → ∀ x ∈ T, (E ω).Nonsingular x) ∧
        ∀ V : Set (Space d), T ⊆ V → ∃ MT : S20MarkedTree (E ω) (D ω) V T c₀ δ,
        (∀ i, IsCompact (MT.Lu i)) ∧ (∀ i, IsCompact (MT.Ru i)) ∧
        (∀ i, IsCompact (MT.Lv i)) ∧ (∀ i, IsCompact (MT.Rv i)) ∧
        (∀ i, MT.Lu i ∩ MT.Ru i = {MT.u i}) ∧ (∀ i, MT.Lv i ∩ MT.Rv i = {MT.v i}) ∧
        (∀ i, MT.v i ∉ MT.Lu i) ∧ (∀ i, MT.u i ≠ MT.v i) ∧
        (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.u i) θ → MT.dT x (MT.u i) < ε) ∧
        (∀ i ε, 0 < ε → ∃ θ > 0, ∀ x ∈ T, x ∈ obox (MT.v i) θ → MT.dT x (MT.v i) < ε) ∧
      (∀ i, MT.Lu i ∪ MT.Ru i = T) ∧ (∀ i, MT.Lv i ∪ MT.Rv i = T) := by
  filter_upwards [s20_09_ae_smallReplacements hK hblock hmom hocc, hsample] with ω hrep hs
  intro U hU hUc ports hports δ hδ
  exact s20_10_exists_protected_tree hd (E ω) (D ω) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hrep hU hUc
    hports hδ

#print axioms s20_ae_protected_trees

/-- The protected tree of SV-20.10 feeds the depth-independent choices of SV-20.19–.20
(`s20_exists_fixed_choices`) for any region `V ⊇ T` (the path buffer): consumer check. -/
theorem s20_10_fixed_choices (hd : 3 ≤ d) (E D : ExtMetric (Space d)) {c₀ : ℝ}
    (hgeo : S18UnitSpeedGeodesicInput E)
    (hElsc : LowerSemicontinuous fun p : Space d × Space d => E p)
    (hDlsc : LowerSemicontinuous fun p : Space d × Space d => D p)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    (hrep : S20SmallReplacements E D c₀)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    {ports : Finset (Space d)} (hports : ∀ x ∈ ports, x ∈ U ∧ E.Nonsingular x)
    {δ : ℝ} (hδ : 0 < δ) {V : Set (Space d)} (hUV : U ⊆ V)
    (hbarrier : ∀ ε > 0, ∃ b > 0, ∀ x y, x ∈ V → y ∈ V → E (x, y) < ENNReal.ofReal b →
      dist x y < ε)
    {gap : ℝ} (hgap : 0 < gap) :
    ∃ (T : Set (Space d)) (MT : S20MarkedTree E D V T c₀ δ), (∀ x ∈ ports, x ∈ T) ∧
      ∃ (εN εT δsm δbig bar ζ : ℝ) (_Fu : ∀ i, S20CutFixed (MT.u i) (MT.Lu i) (MT.Ru i))
        (_Fv : ∀ i, S20CutFixed (MT.v i) (MT.Lv i) (MT.Rv i)),
        0 ≤ εN ∧ 0 ≤ εT ∧ 0 < ζ ∧ 0 < δsm ∧ 0 ≤ δbig ∧ εT < bar ∧ 2 * (εN + εT) < gap := by
  obtain ⟨T, hports', -, hTU, -, -, hMT⟩ :=
    s20_10_exists_protected_tree hd E D hgeo hElsc hbox hdense hrep hU hUc hports hδ
  obtain ⟨MT, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := hMT V (hTU.trans hUV)
  obtain ⟨εN, εT, δsm, δbig, bar, ζ, Fu, Fv, e1, e2, e3, e4, e5, e6, e7, -⟩ :=
    s20_exists_fixed_choices hDlsc MT h1 h2 h3 h4 (fun i => (h5 i).subset) (fun i => (h6 i).subset)
      h7 h8 h9 h10 hbarrier hgap
  exact ⟨T, MT, hports', εN, εT, δsm, δbig, bar, ζ, Fu, Fv, e1, e2, e3, e4, e5, e6, e7⟩

#print axioms s20_10_fixed_choices

end PositiveQMetric
