import PositiveQMetric.S21.B_16Ledger
import PositiveQMetric.S19.B2_Lemma1337

/-!
# Discharging SV-21.12/16's restoration hypothesis from the proved Lemma 13.37

PR-SV-19-B2 (report `planning/reports/PR-SV-19-B2.md`, flaw 1) proved Lemma 13.37's restoration
(`S19.b2_restoration_input`, `S19.B2RestorationAt`, `S19.lemma13_37_full`,
`S19.lemma13_37_hybrid_restoration`) for hybrids that **visit** the open initial cube, have their
endpoints outside the limiting cube, and are fresh in a working region containing the shells. The
SV-21 phases therefore consume the restated hypothesis `S21BRestorationAvail` (B_16Ledger): only
fresh hybrids with the original endpoints that **still visit the support** need a restoration;
unvisited targets are skipped (`s21B_target_phase`, `s21B_restored_of_avail`).

This file discharges `S21BRestorationAvail` from the landed §19 results:

* `s21B_restorationAvail_mono`: monotonicity in the series value `H` and the unit `s` (to pass to a
  uniform restoration quantile `A∗ = 1 + (1 - q) H∗` and to the label's unit);
* `s21B_restorationAvail_of_B2`: from `B2RestorationAt` at one outcome, for a working region
  containing `{R_0 ≤ |x - z|_∞ < R_∞}`, a support inside `{|x - z|_∞ < R_0}` and original endpoints
  outside the limiting cube (a support visit is a visit of the open initial cube; the endpoints of
  the hybrid are the original ones);
* `s21B_restorationAvail_of_connectors`: the same pathwise from the connector conclusion (13.33)
  (`B2ShellConnectors`) through `b2_lemma13_37_at`;
* `s21B_restorationAvail_family`: the phases' hypothesis for a whole family of targets, each with its
  own shell geometry, at a uniform restoration quantile;
* `s21B_restorationAvail_ae`: almost surely, from the inputs of `lemma13_37_full`, simultaneously
  for every original path, working region and support with the geometric conditions.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open S19

/-- Monotonicity of the restated restoration hypothesis in `H` and `s`. -/
theorem s21B_restorationAvail_mono {X : Type*} [TopologicalSpace X] {D E : ExtMetric X}
    {O : OriginalPath D} {c q H H' s s' : ℝ} {work support : Set X}
    (h : S21BRestorationAvail O E c q H s work support) (hq : q ≤ 1) (hH0 : 0 ≤ H)
    (hHH : H ≤ H') (hs0 : 0 ≤ s) (hss : s ≤ s') :
    S21BRestorationAvail O E c q H' s' work support := by
  intro hy hf hy0 hyT hvis
  obtain ⟨a, b, ha, hab, hb, hcover, γ, hcont, hγ, hγa, hγb, hU, hcost⟩ := h hy hf hy0 hyT hvis
  refine ⟨a, b, ha, hab, hb, hcover, γ, hcont, hγ, hγa, hγb, hU, hcost.trans ?_⟩
  apply add_le_add le_rfl (ENNReal.ofReal_le_ofReal _)
  have h1 : 0 ≤ 1 - q := by linarith
  have h2 : (1 - q) * H ≤ (1 - q) * H' := mul_le_mul_of_nonneg_left hHH h1
  have h3 : 0 ≤ 1 + (1 - q) * H := by nlinarith
  calc (1 + (1 - q) * H) * s ≤ (1 + (1 - q) * H) * s' := mul_le_mul_of_nonneg_left hss h3
    _ ≤ (1 + (1 - q) * H') * s' := mul_le_mul_of_nonneg_right (by linarith) (hs0.trans hss)

variable {d : ℕ}

/-- **From `B2RestorationAt` (Lemma 13.37 at one outcome).** -/
theorem s21B_restorationAvail_of_B2 {D E : ExtMetric (Space d)} (O : OriginalPath D)
    {z : Space d} {R : ℕ → ℝ} {Rinf c ε : ℝ} {H s : ℝ≥0∞}
    (hB2 : B2RestorationAt D E z R Rinf c ε H s) {work support : Set (Space d)}
    (hwork : ∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work)
    (hsupp : ∀ x ∈ support, linfDist z x < R 0)
    (h0 : Rinf < linfDist z (O.curve 0)) (hT : Rinf < linfDist z (O.curve O.duration)) :
    S21BRestorationAvail O E c (ε / (c + ε)) H.toReal s.toReal work support := by
  intro hy hf hy0 hyT hvis
  obtain ⟨t, ht, hts⟩ := hvis
  exact hB2 O hy work support hf hwork hsupp (by rw [hy0]; exact h0) (by rw [hyT]; exact hT)
    ⟨t, ht, hsupp _ hts⟩

/-- **Pathwise, from the connector conclusion (13.33) of Lemma 13.36.** -/
theorem s21B_restorationAvail_of_connectors {D E : ExtMetric (Space d)}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => E p)) (O : OriginalPath D)
    (z : Space d) (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ} (hRinf : ∀ j, R j < Rinf)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {s : ℝ≥0∞} (hs0 : 0 < s) (hstop : s < ∞)
    {H : ℕ → ℝ≥0∞} (hconn : B2ShellConnectors D E z R ε s H)
    (hsum : ∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j < ∞) {work support : Set (Space d)}
    (hwork : ∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work)
    (hsupp : ∀ x ∈ support, linfDist z x < R 0)
    (h0 : Rinf < linfDist z (O.curve 0)) (hT : Rinf < linfDist z (O.curve O.duration)) :
    S21BRestorationAvail O E c (ε / (c + ε))
      (∑' j, ENNReal.ofReal ((ε / (c + ε)) ^ j) * H j).toReal s.toReal work support :=
  s21B_restorationAvail_of_B2 O
    (b2_lemma13_37_at hElsc z R hR hRinf hc hε hs0 hstop hconn hsum).1 hwork hsupp h0 hT

/-- **The hypothesis of the SV-21.12/16 phases for a family of targets.** Each target `j` has its
own shell geometry (centre `z j`, radii `R j`, limiting radius `Rinf j`), its own Lemma 13.37
conclusion at this outcome with series value `H j` and unit `s j`, a working region `U j` containing
its shells, a support in its open initial cube, and the original endpoints outside its limiting cube.
With a uniform restoration quantile `H j ≤ Hr` (the event of `A∗ = 1 + (1-q) H∗`), the phases'
hypothesis `∀ j, S21BRestorationAvail O E c q Hr (s j).toReal (U j) (supp j)` holds. -/
theorem s21B_restorationAvail_family {ι : Type*} {D E : ExtMetric (Space d)}
    (O : OriginalPath D) (Z : Finset ι) (z : ι → Space d) (R : ι → ℕ → ℝ) (Rinf : ι → ℝ)
    {c ε Hr : ℝ} (hc : 0 < c) (hε : 0 < ε) (H s : ι → ℝ≥0∞)
    (hB2 : ∀ j ∈ Z, B2RestorationAt D E (z j) (R j) (Rinf j) c ε (H j) (s j))
    (U supp : ι → Set (Space d))
    (hwork : ∀ j ∈ Z, ∀ x, R j 0 ≤ linfDist (z j) x → linfDist (z j) x < Rinf j → x ∈ U j)
    (hsupp : ∀ j ∈ Z, ∀ x ∈ supp j, linfDist (z j) x < R j 0)
    (h0 : ∀ j ∈ Z, Rinf j < linfDist (z j) (O.curve 0))
    (hT : ∀ j ∈ Z, Rinf j < linfDist (z j) (O.curve O.duration))
    (hHr : ∀ j ∈ Z, (H j).toReal ≤ Hr) :
    ∀ j ∈ Z, S21BRestorationAvail O E c (ε / (c + ε)) Hr (s j).toReal (U j) (supp j) := by
  intro j hj
  have hq : ε / (c + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact s21B_restorationAvail_mono
    (s21B_restorationAvail_of_B2 O (hB2 j hj) (hwork j hj) (hsupp j hj) (h0 j hj) (hT j hj))
    hq ENNReal.toReal_nonneg (hHr j hj) ENNReal.toReal_nonneg le_rfl

/-- **Almost surely, from the inputs of `lemma13_37_full`** (Lemma 13.37 for the actual
canonical metric): there is an arm charge `ε > 0` such that, with `q = ε/(c+ε)`, the discounted
series `H` of the actual shell costs and the working unit `s = fieldUnit ξ Q h ρ z`, on one
full-probability event the restated restoration hypothesis holds for every original path whose
endpoints lie outside the limiting cube, every working region containing the shells and every
support inside the open initial cube. -/
theorem s21B_restorationAvail_ae (hd : 3 ≤ d) {Ω κ L : Type*}
    [MeasurableSpace Ω] [DecidableEq κ] [TopologicalSpace L] [PolishSpace L]
    [MeasurableSpace L] [BorelSpace L] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hU8 : U8ComparisonInput P D E C)
    (loc : Ω → L) (Rl : L → ExtMetric (Space d)) (hU3 : U3LocalReconstructionInput loc Rl E)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (R : ℕ → ℝ) (hR : StrictMono R) {Rinf : ℝ} (hRinf : ∀ j, R j < Rinf)
    (V : ℕ → Finset κ) (u u' : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d))
    (AC : ℕ → κ → Set C(unitInterval, Space d)) (hAC : ∀ j, ∀ v ∈ V j, MeasurableSet (AC j v))
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set (Space d))
    (hgeom : SV19_13ShellGeometryInput (b2Shell z R) (b2ShellArm z R) V u u' buf
      (fun j v => codeArm (AC j v)) G Ed box)
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (hδ : ∀ j i, 0 < δ j i) (xc : ℕ → κ ⊕ Sym2 κ → Space d)
    {lo hi count L' : ℝ}
    (hmesh : SV19_13MeshQuantitiesInput (fun j => (V j).disjSum (Ed j)) δ d lo hi count)
    (hcenters : SV19_13MeshCentersInput (fun j => (V j).disjSum (Ed j)) xc z ρ L')
    (Y : ℕ × κ → ℝ → Ω → ℝ≥0∞)
    (hcore : SV13_2CoreConnectionInput P E V buf (fun j v => codeArm (AC j v))
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) Y)
    (hpt : SV13_3PointMomentInput P E V Ed buf u u' box
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v)))
      (fun j e ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e))))
    {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧
      let q := ε / (c + ε)
      let Hs := b2Discounted q (b2ShellCost E h ξ Q z ρ V Ed u buf AC box δ xc (ε / (2 * C)))
      (∀ᵐ ω ∂P, Hs ω < ∞) ∧
      ∀ᵐ ω ∂P, ∀ (O : OriginalPath (D ω)) (work support : Set (Space d)),
        (∀ x, R 0 ≤ linfDist z x → linfDist z x < Rinf → x ∈ work) →
        (∀ x ∈ support, linfDist z x < R 0) →
        Rinf < linfDist z (O.curve 0) → Rinf < linfDist z (O.curve O.duration) →
        S21BRestorationAvail O (E ω) c q (Hs ω).toReal (fieldUnit ξ Q (h ω) ρ z).toReal
          work support := by
  obtain ⟨p, B, ε, hp, hp1, hB, hε, hsmall, -, -, -, -, hae⟩ :=
    lemma13_37_full hd P hh D E hU8 loc Rl hU3 hξ hQ z hρ R hR hRinf V u u' buf AC hAC G Ed box
      hgeom δ hδ xc hmesh hcenters Y hcore hpt hc
  refine ⟨ε, hε, ?_, ?_⟩
  · filter_upwards [hae] with ω hω
    exact hω.1
  · filter_upwards [hae] with ω hω
    intro O work support hwork hsupp h0 hT
    exact s21B_restorationAvail_of_B2 O hω.2.2.1 hwork hsupp h0 hT

end PositiveQMetric

#print axioms PositiveQMetric.s21B_restorationAvail_mono
#print axioms PositiveQMetric.s21B_restorationAvail_of_B2
#print axioms PositiveQMetric.s21B_restorationAvail_of_connectors
#print axioms PositiveQMetric.s21B_restorationAvail_family
#print axioms PositiveQMetric.s21B_restorationAvail_ae
