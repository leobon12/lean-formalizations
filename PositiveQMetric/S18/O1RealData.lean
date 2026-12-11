import PositiveQMetric.S18.O1RealSplit
import PositiveQMetric.S18.O1Build

/-!
# O1-Real: the per-realization construction, from construction data to the slack form

(a) (`O1PerRealInputAll`, `S18/O1CertSSplit3.lean`) and its faithful form (a♭) (`O1PerRealProbInputAll`,
`S18/O1RealSplit.lean`) ask for a certificate in the slack form at almost every realization of marks ∩ scale, or
outside a small failure. The slack form (`o1slackGood`) is a bounded template, a certificate with slack at `2κ`,
the carrier margin `rκ` and a continuous recentred `D`. This file proves the last step of that construction: O1-Geo's
**construction data** (`O1GeoData`, the input of the landed assembly `o1geo_cert_of_profile`) at a bounded template,
with a strict cutoff reserve and the carrier strictly inside `{q < ρ} ∪ holes`, put the realization in the slack form
for some `κ > 0`.

* `o1real_slack_eventually`: S17's `eventually_perturbedReserves` with an arbitrary weight exponent (the
  placement's `ξ`). A strict cutoff gives `O1RobustSlack` for all small `t`.
* `o1real_cert_of_profile_ext`: the landed assembly, re-proved with the certificate's `C`, `T`, `Lin` and leaf
  holes exposed. The proof is O1-Geo's, unchanged; only the conclusion is longer.
* `o1real_good_of_data`: data ⇒ `∃ κ > 0`, slack-form membership. `κ` is the smaller of the slack window and the
  carrier's Lebesgue number (`IsCompact.exists_cthickening_subset_open`) over `√d·r`.
* `O1RealDataInputAll` / `O1RealDataProbInputAll`: the construction data on marks ∩ scale, almost surely or
  outside failure `η'`. `o1real_holds : O1RealDataInputAll p → O1PerRealInputAll p` gives (a), and
  `o1real_holds_prob : O1RealDataProbInputAll p → O1PerRealProbInputAll p` gives (a♭).

What the data inputs still ask for is the construction of O1-Geo's data from the realization:
* S16's frame through low-ratio marks;
* Lemma 13.12's charts;
* Lemma 13.23's insertion ports for the eligible class;
* the profile with the weight bounds;
* a K₀-admissible template whose placement carries them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Slack from a strict cutoff, at any weight exponent -/

/-- **S17's `eventually_perturbedReserves` at an arbitrary weight exponent `ξ`**: if the cutoff reserve is strict,
the slack `O1RobustSlack cert ξ t` holds for every `t` near `0`. -/
theorem o1real_slack_eventually {X : Type*} [MetricSpace X] (cert : S17.WallCertificate X) (ξ : ℝ)
    (hcut : cert.C * cert.A / cert.lamMinus < cert.T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), O1RobustSlack cert ξ t := by
  have hcont (k : ℝ) : Continuous (fun t : ℝ => Real.exp (k * t)) := by fun_prop
  have hwall : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * cert.A < cert.Bminus * Real.exp (-ξ * t) * cert.aWall :=
    (continuous_const.mul (hcont _) |>.mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (by simpa using cert.reserve_wall)) |>.mono fun t h => h
  have hcw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R s,
      2 * cert.A < cert.Bminus * Real.exp (-ξ * t) * cert.cutWallLow R s :=
    Filter.eventually_all.mpr fun R => Filter.eventually_all.mpr fun s =>
      (continuous_const.mul (hcont _) |>.mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (by simpa using cert.reserve_cutWall R s))
  have hins : ∀ᶠ t in 𝓝 (0 : ℝ), (2 * (cert.η₀ * Real.exp (ξ * t)) +
      cert.lamPlus * Real.exp (ξ * t) * cert.LT) / cert.cstar < cert.a / 2 := by
    have hc : Continuous (fun t : ℝ => (2 * (cert.η₀ * Real.exp (ξ * t)) +
        cert.lamPlus * Real.exp (ξ * t) * cert.LT) / cert.cstar) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using cert.reserve_insertion))
  have hsh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R, 2 * (cert.Bplus * Real.exp (ξ * t)) * cert.δ +
      cert.lamPlus * Real.exp (ξ * t) * (cert.markUpper R + 2 * cert.ηcut) <
      cert.cprime * (cert.lamMinus * Real.exp (-ξ * t)) * cert.cutLow R := by
    refine Filter.eventually_all.mpr fun R => ?_
    have hl : Continuous (fun t : ℝ => 2 * (cert.Bplus * Real.exp (ξ * t)) * cert.δ +
        cert.lamPlus * Real.exp (ξ * t) * (cert.markUpper R + 2 * cert.ηcut)) := by fun_prop
    have hr : Continuous (fun t : ℝ =>
        cert.cprime * (cert.lamMinus * Real.exp (-ξ * t)) * cert.cutLow R) := by fun_prop
    exact hl.continuousAt.eventually_lt hr.continuousAt (by
      simpa [mul_assoc] using (by linarith [cert.reserve_shortcut R] :
        2 * cert.Bplus * cert.δ + cert.lamPlus * (cert.markUpper R + 2 * cert.ηcut) <
          cert.cprime * cert.lamMinus * cert.cutLow R))
  have hth : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R,
      cert.b < cert.lamMinus * Real.exp (-ξ * t) * cert.cutLow R :=
    Filter.eventually_all.mpr fun R =>
      (continuous_const.mul (hcont _) |>.mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (by simpa using cert.reserve_threshold R))
  have hco : ∀ᶠ t in 𝓝 (0 : ℝ),
      cert.C * cert.A / (cert.lamMinus * Real.exp (-ξ * t)) < cert.T := by
    have hc : ContinuousAt (fun t : ℝ =>
        cert.C * cert.A / (cert.lamMinus * Real.exp (-ξ * t))) 0 := by
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      simpa using cert.lamMinus_pos.ne'
    exact hc.eventually (gt_mem_nhds (by simpa using hcut))
  filter_upwards [hwall, hcw, hins, hsh, hth, hco] with t h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6.le⟩

/-! ## §2. The landed assembly with the cutoff, the inner body and the leaf holes exposed -/

section Assembly

variable {d : ℕ}

/-- **O1-Geo's assembly `o1geo_cert_of_profile`, with the certificate's `C`, `T`, `Lin` and leaf holes exposed**
(the same proof; only the conclusion is longer). -/
theorem o1real_cert_of_profile_ext {n : ℕ} (D E : LSCMetric (Space d)) {cstar C ξ : ℝ}
    (hcomp : MetricComparable D.toExtMetric E.toExtMetric cstar C) (hcstar : 0 < cstar)
    {U W : Set (Space d)} {aWall : ℝ} {a' : Fin n → ℝ}
    (Fr : O1GeoFrame D.toExtMetric E.toExtMetric U W aWall a')
    (hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}) (hLUW : {y | Fr.q y ≤ Fr.r₃} ⊆ U ∩ W)
    {δ₀ Tch : ℝ} (Ch : O1GeoCharts Fr δ₀ Tch) {G Net : Set (Space d)}
    (hcut : ∀ R j k, ∃ Q : Path (E.toExtMetric.pt (Fr.cut.xu R j))
      (E.toExtMetric.pt (Fr.cut.xv R k)),
      (∀ t, E.toExtMetric.val (Q t) ∈ G ∩ U) ∧ pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R))
    {LT : ℝ} (hLT : 0 ≤ LT)
    (hNetRoutes : ∀ i j, ∀ x ∈ Fr.stub i, ∀ y ∈ Fr.stub j, ∃ γ : Path (E.toExtMetric.pt x)
      (E.toExtMetric.pt y), (∀ t, E.toExtMetric.val (γ t) ∈ Net) ∧
        pathLength γ ≤ ENNReal.ofReal LT)
    (buf : ℕ → Set (Space d)) (leafIndex : Fin n → ℕ) (genIndex : ℕ)
    (hbufL : ∀ i, o1geoLeafK Fr i ⊆ buf (leafIndex i))
    (hbufG : ∀ i, o1geoLeafK Fr i ⊆ buf genIndex) (hNetG : Net ⊆ buf genIndex)
    (f : Space d → ℝ) (hfc : Continuous f) (Col : Set (Space d)) (hcol : ∀ x, x ∉ Col → f x = 0)
    {Z : Set (Space d)} (hZc : IsCompact Z) (hZpos : ∀ x, 0 < f x → x ∈ Z)
    (hZsub : Z ⊆ {y | Fr.q y ≤ o1geoρ Fr} ∪ ⋃ i, Ch.holeL i)
    {lamM lamP BM BP aW A a ε₀ c1 cprime b rRest δ ηcut η₀ : ℝ}
    (hwlow : ∀ x, lamM ≤ Real.exp (-ξ * f x)) (hwup : ∀ x, Real.exp (-ξ * f x) ≤ BP)
    (hwG : ∀ x ∈ G, Real.exp (-ξ * f x) ≤ lamP)
    (hwOut : ∀ x, Fr.q x ≤ Fr.r₃ → x ∉ ⋃ i, Ch.holeL i → Fr.r₁ ≤ Fr.q x → Fr.q x ≤ Fr.r₂ →
      BM ≤ Real.exp (-ξ * f x))
    (hwCut : ∀ R s x, Fr.q x ≤ Fr.r₃ → x ∉ Ch.holeC R s → x ∈ o1geoSlab Fr R s →
      BM ≤ Real.exp (-ξ * f x))
    (hlamM : 0 < lamM) (hlamP : 0 < lamP) (hBM : 0 < BM) (hBP : 0 ≤ BP)
    (haW : 0 < aW) (haWle : aW ≤ aWall) (hA : 0 ≤ A) (ha : 0 < a)
    (hδ₀ : 0 < δ₀) (hδ₀δ : δ₀ < δ) (hηcut : 0 ≤ ηcut) (hη₀ : 0 ≤ η₀)
    (hcprime : 0 < cprime) (hcprime1 : cprime < c1)
    (hwall : 2 * A < BM * aW)
    (hinsres : (2 * η₀ + lamP * LT) / cstar < a / 2)
    (hshort : ∀ R, 2 * BP * δ + lamP * (Fr.cutLen R + 2 * ηcut) < cprime * lamM * a' R)
    (hthr : ∀ R, b < lamM * a' R)
    (hinact : (∑ i, (2 * δ + Fr.stubLen i)) < ε₀)
    (hgen : 2 * δ + LT < rRest)
    (hcutoff : C * A / lamM ≤ Tch)
    (Ui : Set (Space d)) (eligible : Set (Space d × Space d))
    (hins : ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal LT ∧
      HigherDimLQGMetric.pathWeightedLength ((fun z => Real.exp (-ξ * f z)) ∘ E.toExtMetric.val)
        left ≤ ENNReal.ofReal η₀ ∧
      HigherDimLQGMetric.pathWeightedLength ((fun z => Real.exp (-ξ * f z)) ∘ E.toExtMetric.val)
        right ≤ ENNReal.ofReal η₀ ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ G) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Ui)) :
    ∃ cert : WallCertificate (Space d), cert.Valid D E eligible ∧
      cert.profile = f ∧ cert.ξ = ξ ∧ cert.buffers = buf ∧ cert.W = W ∧ cert.U = U ∧
      cert.Ui = Ui ∧ cert.A = A ∧ cert.a = a ∧ cert.b = b ∧ cert.c1 = c1 ∧ cert.ε₀ = ε₀ ∧
      cert.rRest = rRest ∧ cert.Z = Z ∧ cert.collector = Col ∧ cert.upperTube = G ∧
      cert.lamMinus = lamM ∧ cert.lamPlus = lamP ∧ cert.Bminus = BM ∧ cert.Bplus = BP ∧
      cert.aWall = aW ∧ cert.LT = LT ∧ cert.η₀ = η₀ ∧
      cert.outerWall.constraint ⊆ {y | Fr.q y ≤ Fr.r₃} ∧
      (∀ i, closure (cert.leafOuter i) ⊆ ⋃ i, closure (Fr.cut.gate i)) ∧
      (∀ R s, closure (cert.cutOuter R s) ⊆ {y | Fr.q y ≤ Fr.r₃}) ∧
      cert.body ⊆ {y | Fr.q y ≤ Fr.r₃} ∪ ⋃ i, closure (Fr.cut.gate i) ∧
      cert.L ⊆ {y | Fr.q y ≤ Fr.r₃} ∧
      cert.C = C ∧ cert.T = Tch ∧ cert.Lin = {y | Fr.q y ≤ o1geoρ Fr} ∧
      (⋃ i, cert.leafHole i) = ⋃ i, Ch.holeL i := by
  classical
  have hqc : Continuous Fr.q := Fr.continuous_q
  let Lq : Set (Space d) := {y | Fr.q y ≤ Fr.r₃}
  let ρ : ℝ := o1geoρ Fr
  have hρ1 : ρ < Fr.r₁ := by simp only [ρ, o1geoρ]; linarith [Fr.h₀₁]
  have h₀₃ : Fr.r₀ < Fr.r₃ := Fr.h₀₁.trans (Fr.h₁₂.trans Fr.h₂₃)
  have hLqW : Lq ⊆ W := fun y hy => (hLUW hy).2
  have hLqU : Lq ⊆ U := fun y hy => (hLUW hy).1
  have hr₀Lq : {y | Fr.q y ≤ Fr.r₀} ⊆ Lq := fun y hy => le_trans hy h₀₃.le
  have hgateW : ∀ i, closure (Fr.cut.gate i) ⊆ U ∩ W := Fr.cut.gate_buffer
  have hOK : ∀ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ o1geoLeafK Fr i := fun i x hx =>
    ⟨subset_closure hx.1, Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hx.2)⟩
  have hstubK : ∀ i, Fr.stub i ⊆ o1geoLeafK Fr i := fun i x hx =>
    ⟨subset_closure (Fr.stub_gate i hx), Or.inr hx⟩
  have hleafKc : ∀ i, IsCompact (o1geoLeafK Fr i) := fun i =>
    (Fr.cut.compact_gate i).inter_right
      ((isClosed_le continuous_const hqc).union (Fr.stub_compact i).isClosed)
  let body : Set (Space d) := Lq ∪ ⋃ i, Ch.holeL i
  have hholeL_gate : ∀ i, Ch.holeL i ⊆ Fr.cut.gate i := fun i =>
    (Ch.holeL_sub i).trans inter_subset_left
  let outerWall : CoordinateWall (Space d) :=
    { coordinate := ⟨Fr.q, hqc⟩, low := Fr.r₁, high := Fr.r₂, low_lt_high := Fr.h₁₂,
      region := Lq, constraint := Lq, holes := ⋃ i, Ch.holeL i, compact_constraint := hLc,
      slab_confinement := fun x hx => hx.1 }
  have hcutconf : ∀ R s, body ∩ (⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩ :
      C(Space d, ℝ)) ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Lq := by
    rintro R s x ⟨hx | hx, hxs⟩
    · exact hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact absurd hxs (cutCoordOf_gate_not_slab Fr.cut R s (hholeL_gate i hi))
  let cutWall : Fin n → Bool → CoordinateWall (Space d) := fun R s =>
    { coordinate := ⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩,
      low := -(1 / 2), high := 1 / 2, low_lt_high := by norm_num,
      region := body, constraint := Lq, holes := Ch.holeC R s, compact_constraint := hLc,
      slab_confinement := hcutconf R s }
  let cert : WallCertificate (Space d) :=
    { cstar := cstar, C := C, ξ := ξ, A := A, a := a, ε₀ := ε₀, c1 := c1, cprime := cprime,
      b := b, rRest := rRest, lamMinus := lamM, lamPlus := lamP, Bminus := BM, Bplus := BP,
      T := Tch, δ₀ := δ₀, δ := δ, ηcut := ηcut, η₀ := η₀, LT := LT, aWall := aW,
      collector := Col, W := W, U := U, Ui := Ui, L := {y | Fr.q y ≤ Fr.r₂},
      Lin := {y | Fr.q y ≤ ρ}, body := body, profile := f, Z := Z, buffers := buf,
      m := n, nr := n,
      leafOuter := fun i => Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}, leafHole := Ch.holeL,
      leafK := o1geoLeafK Fr, leafJ := Ch.JL,
      leafH := fun i => Fr.stub i ∩ {y | ρ ≤ Fr.q y}, stub := Fr.stubLen,
      leafIndex := leafIndex, genIndex := genIndex, leafMark := id,
      outerWall := outerWall, cutWall := cutWall, cutWallLow := fun _ _ => aW,
      cutOuter := fun R s => cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}, cutHole := Ch.holeC,
      cutKc := fun _ _ => {y | Fr.q y ≤ Fr.r₀}, cutJ := Ch.JC,
      cutH := fun R s => Fr.T ∩ o1geoSlab Fr R s,
      cutK := fun _ => Lq ∪ ⋃ i, closure (Fr.cut.gate i), cutLow := a',
      markUpper := Fr.cutLen, upperTube := G,
      cstar_pos := hcstar, A_nonneg := hA, a_pos := ha, lamMinus_pos := hlamM,
      lamPlus_pos := hlamP, Bminus_pos := hBM, Bplus_nonneg := hBP,
      δ₀_nonneg := hδ₀.le, δ₀_lt_δ := hδ₀δ, ηcut_nonneg := hηcut, η₀_nonneg := hη₀,
      LT_nonneg := hLT, cprime_pos := hcprime, cprime_lt := hcprime1,
      stub_nonneg := Fr.stubLen_nonneg, markUpper_nonneg := Fr.cutLen_nonneg,
      cutLow_pos := Fr.cut.positive_cutLower, aWall_pos := haW,
      cutWallLow_pos := fun _ _ => haW,
      reserve_wall := hwall, reserve_cutWall := fun _ _ => hwall, reserve_insertion := hinsres,
      reserve_shortcut := hshort, reserve_threshold := hthr, reserve_inactive := hinact,
      reserve_general := hgen, reserve_cutoff := hcutoff,
      weight_lower := hwlow, weight_upper := hwup,
      weight_tube := hwG,
      profile_continuous := hfc,
      profile_support := hcol,
      carrier_compact := hZc, carrier_pos := hZpos,
      carrier_sub := hZsub,
      wall_weight := fun x hx hxh h1 h2 => hwOut x hx hxh h1 h2,
      cutWall_weight := fun R s x hx hxh h1 h2 => hwCut R s x hx hxh ⟨h1, h2⟩,
      Lin_sub_L := fun x hx => le_trans hx (hρ1.trans Fr.h₁₂).le,
      L_sub_body := fun x hx => Or.inl (le_trans hx Fr.h₂₃.le),
      L_sub_W := fun x hx => hLqW (le_trans hx Fr.h₂₃.le),
      outer_region := fun x hx => by
        rcases hx with hx | hx
        · exact le_trans hx Fr.h₂₃.le
        · show Fr.q x ≤ Fr.r₃
          rw [show Fr.q x = Fr.r₂ from hx]; exact Fr.h₂₃.le,
      outer_constraint_W := hLqW,
      outer_inner := fun x hx => le_trans hx hρ1.le,
      outer_exterior := fun x hx => le_of_lt (not_le.mp hx),
      outer_holes := subset_rfl,
      leafOuter_open := fun i => (Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc),
      leafHole_sub := Ch.holeL_sub,
      leafHole_body := fun i x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩),
      leafOuter_W := fun i => (closure_mono inter_subset_left).trans
        ((hgateW i).trans inter_subset_right),
      leafOuter_disjoint := fun i j hij =>
        (Fr.cut.gateDisjoint hij).mono inter_subset_left inter_subset_left,
      leafOuter_buffer := fun i => (hOK i).trans (hbufL i),
      leafOuter_gen := fun i => (hOK i).trans (hbufG i),
      leafK_buffer := hbufL,
      leafK_gen := hbufG,
      leafJ_K := fun i => (Ch.JL_sub i).trans (hOK i),
      leafH_K := fun i x hx => hstubK i hx.1,
      leafJ_outer := Ch.JL_sub, leafJ_compact := Ch.JL_compact,
      leafK_compact := hleafKc,
      leafH_compact := fun i =>
        (Fr.stub_compact i).inter_right (isClosed_le continuous_const hqc),
      leafMark_injective := Function.injective_id,
      cut_low := fun _ _ => rfl, cut_high := fun _ _ => rfl,
      cut_compatible := fun R x _ => Fr.cut.compatible R x,
      leaf_own_side := fun i x hx => Fr.cut.leafSigns i x hx.1,
      leaf_other_side := fun i R x hR hx => Fr.cut.centralSigns R i hR x hx.1,
      cut_region := fun _ _ => subset_rfl,
      body_W := by
        rintro x (hx | hx)
        · exact hLqW hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact ((hgateW i) (subset_closure (hholeL_gate i hi))).2,
      body_U := by
        rintro x (hx | hx)
        · exact hLqU hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact ((hgateW i) (subset_closure (hholeL_gate i hi))).1,
      cutOuter_open := fun R s =>
        (isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const),
      cutHole_sub := Ch.holeC_sub,
      cutOuter_W := fun R s => (closure_minimal (inter_subset_right.trans
        fun y (hy : Fr.q y < Fr.r₀) => (show Fr.q y ≤ Fr.r₀ from hy.le))
        (isClosed_le hqc continuous_const)).trans (hr₀Lq.trans hLqW),
      cut_holes := fun _ _ => subset_rfl,
      leaf_cut_disjoint := fun i R s =>
        (cutNbhdOf_disjoint_gate Fr.cut R s i).symm.mono inter_subset_left inter_subset_left,
      body_cutK := by
        rintro R x (hx | hx)
        · exact Or.inl hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨i, subset_closure (hholeL_gate i hi)⟩),
      cutJ_K := fun R s y hy => (show Fr.q y < Fr.r₀ from (Ch.JC_sub R s hy).2).le,
      cutH_K := fun R s y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.2.le,
      cutKc_U := fun R s => hr₀Lq.trans hLqU }
  have hvalid : cert.Valid D E eligible := by
    refine
      { comparable := hcomp,
        outerLower := fun x y hx hy => internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal haWle).trans (Fr.outerLower x.1 x.2 hx y.1 y.2 hy)),
        cutWallLower := ?_,
        cutLower := fun R x y _ _ hxJ hyJ => internal_lower_of_dist_lower _
          (cutLowerTest_of_nbhd Fr.cut R (Ch.JC_sub R false hxJ).1 (Ch.JC_sub R true hyJ).1),
        leafChart := Ch.chartL,
        cutChart := fun R s => (Ch.chartC R s).gate,
        stubRoute := fun i p q hp hq => route_of_carrierRoutes _ (Fr.stubRoutes i)
          (hstubK i) hp.1 hq.1,
        networkRoute := fun i j p q hp hq => by
          obtain ⟨γ, hγ, hl⟩ := hNetRoutes i j p hp.1 q hq.1
          exact ⟨γ, fun t => ⟨_, hNetG (hγ t), rfl⟩, hl⟩,
        cutMiddleRoute := ?_,
        insertionRoute := ?_ }
    · intro R s x y hx hy
      cases s
      · exact internal_lower_of_dist_lower _ ((ENNReal.ofReal_le_ofReal haWle).trans
          (Fr.cut.lower_u R x.1 x.2 hx y.1 y.2 hy))
      · exact internal_lower_of_dist_lower _ ((ENNReal.ofReal_le_ofReal haWle).trans
          (Fr.cut.lower_v R x.1 x.2 hx y.1 y.2 hy))
    · intro R p q hp hq
      obtain ⟨j, rfl⟩ := Fr.cutCover_u R p hp.1 hp.2
      obtain ⟨k, rfl⟩ := Fr.cutCover_v R q hq.1 hq.2
      obtain ⟨Q, hQ, hQlen⟩ := hcut R j k
      refine ⟨Q, hQ, hQlen.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      show Fr.cutLen R ≤ Fr.cutLen R + 2 * ηcut
      linarith
    · intro x y hxy
      obtain ⟨p, q, left, right, tree, hl, hr, ht, hwl, hwr, htT, hlU, hrU, htU⟩ := hins x y hxy
      exact ⟨p, q, left, right, tree, hl, hr, ht, hwl, hwr, htT, hlU, hrU, htU⟩
  refine ⟨cert, hvalid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, subset_rfl,
    fun i => (closure_mono inter_subset_left).trans (subset_iUnion (fun i => closure
      (Fr.cut.gate i)) i), fun R s => ?_, ?_, fun x hx => le_trans hx Fr.h₂₃.le, rfl, rfl, rfl,
    rfl⟩
  · exact (closure_minimal (inter_subset_right.trans
      fun y (hy : Fr.q y < Fr.r₀) => (show Fr.q y ≤ Fr.r₀ from hy.le))
      (isClosed_le hqc continuous_const)).trans hr₀Lq
  · rintro x (hx | hx)
    · exact Or.inl hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i, subset_closure (hholeL_gate i hi)⟩)

end Assembly

/-! ## §3. From construction data to the slack form -/

/-- The label datum of the template `τ` placed at level `j + σ` around `z + v (j + σ)`. -/
abbrev o1realθ (p : Parameters) (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))) : T18PDc3bArmData p.d :=
  o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))

/-- **Construction data give the slack form.** O1-Geo's construction data at the placement of a `Λ`-bounded template,
with a strict cutoff reserve `C·A/λ₋ < T` and the carrier strictly inside `{q < ρ} ∪ ⋃ holes`, put the realization in
`o1slackGood … Λ κ` for some `κ > 0`. -/
theorem o1real_good_of_data {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ} {K₀ : T18C7Consts}
    {v : ℤ → Space p.d} {σ j : ℤ} {z : Space p.d} {h : Distribution p.d}
    {τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))} {Λ : ℝ} (hτ : O1TplBnd K₀ Λ τ)
    (Dat : O1GeoData D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) (o1realθ p c c₁ v σ j z τ) h)
    (hstrict : Dat.C * (o1realθ p c c₁ v σ j z τ).base.A / Dat.lamM < Dat.Tch)
    (hZo : Dat.Z ⊆ {y | Dat.Fr.q y < o1geoρ Dat.Fr} ∪ ⋃ i, Dat.Ch.holeL i) :
    ∃ κ : ℝ, 0 < κ ∧ h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ κ := by
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  obtain ⟨cert, hv, hprof, hξ, hbuf, hW, hU, hUi, hA, ha, hb, hc1, hε₀, hrR, hZc, -, -, hlamM, -, -,
      -, -, -, -, hcon, hleaf, hcutO, hbody, hL, hC, hT, hLin, hholes⟩ :=
    o1real_cert_of_profile_ext (D (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h))
      (E (t18wlRec ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) h)) Dat.hcomp Dat.hcstar Dat.Fr
      Dat.hLc Dat.hLUW Dat.Ch Dat.hcut Dat.hLT Dat.hNetRoutes
      (o1realθ p c c₁ v σ j z τ).base.buffers
      Dat.leafIndex Dat.genIndex Dat.hbufL Dat.hbufG Dat.hNetG (o1realθ p c c₁ v σ j z τ).base.f
      Dat.hfc Dat.Col Dat.hcol
      Dat.hZc Dat.hZpos Dat.hZsub Dat.hwlow Dat.hwup Dat.hwG Dat.hwOut Dat.hwCut Dat.hlamM
      Dat.hlamP Dat.hBM Dat.hBP Dat.haW Dat.haWle Dat.hA Dat.ha Dat.hδ₀ Dat.hδ₀δ Dat.hηcut
      Dat.hη₀ Dat.hcprime Dat.hcprime1 Dat.hwall Dat.hinsres Dat.hshort Dat.hthr Dat.hinact
      Dat.hgen Dat.hcutoff (o1realθ p c c₁ v σ j z τ).base.Ui Dat.eligible Dat.hins
  have hgB : (⋃ i, closure (Dat.Fr.cut.gate i)) ⊆ (o1realθ p c c₁ v σ j z τ).base.B :=
    iUnion_subset fun i => Dat.hgateB i
  have hweight : cert.weight = ⇑(o1realθ p c c₁ v σ j z τ).base.w.toContinuousMap := by
    rw [Dat.hw]
    funext x
    simp only [WallCertificate.weight, hξ, hprof]
  have hcert : O1RealCertWith D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) (o1realθ p c c₁ v σ j z τ) h
      cert Dat.eligible := by
    refine ⟨hweight, hprof, hW, hU, hUi, hA, hb, hc1, ha, hbuf,
      by rw [hε₀]; exact Dat.hε₀, by rw [hrR]; exact Dat.hrRest,
      hcon.trans Dat.hLB, fun i => (hleaf i).trans hgB,
      fun R s => (hcutO R s).trans Dat.hLB,
      hbody.trans (union_subset Dat.hLB hgB), hL.trans Dat.hLB,
      fun m i => by rw [hW]; exact Dat.hotherW m i, fun m i => by rw [hU]; exact Dat.hotherU m i,
      by rw [hb]; exact Dat.hb0, hv, ?_, Dat.helig⟩
    rw [hweight]
    exact (o1realθ p c c₁ v σ j z τ).base.w.toContinuousMap.continuous.comp Dat.hDval
  -- the slack window
  have hcut' : cert.C * cert.A / cert.lamMinus < cert.T := by
    rw [hC, hA, hlamM, hT]; exact hstrict
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp (o1real_slack_eventually cert p.ξ.1 hcut')
  -- the carrier's Lebesgue number
  have hOopen : IsOpen ({y | Dat.Fr.q y < o1geoρ Dat.Fr} ∪ ⋃ i, Dat.Ch.holeL i) :=
    (isOpen_lt Dat.Fr.continuous_q continuous_const).union (isOpen_iUnion Dat.Ch.holeL_open)
  obtain ⟨δ, hδ, hδsub⟩ := Dat.hZc.exists_cthickening_subset_open hOopen hZo
  have hs : (0 : ℝ) < Real.sqrt (p.d : ℝ) + 1 := by positivity
  refine ⟨min (ε / 4) (δ / ((Real.sqrt (p.d : ℝ) + 1) * (64 : ℝ) ^ (j + σ))),
    lt_min (by positivity) (by positivity), τ, cert, Dat.eligible, hτ, hcert, ?_, ?_, Dat.hDval⟩
  · apply hεball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := min_le_left (ε / 4) (δ / ((Real.sqrt (p.d : ℝ) + 1) * (64 : ℝ) ^ (j + σ)))
    linarith
  · rintro x ⟨y, hy, hxy⟩
    rw [hZc] at hy
    have hmin := min_le_right (ε / 4) (δ / ((Real.sqrt (p.d : ℝ) + 1) * (64 : ℝ) ^ (j + σ)))
    have hdist : dist x y ≤ δ := by
      rw [dist_eq_norm]
      calc ‖x - y‖ ≤ Real.sqrt (p.d : ℝ) * cubicalRadius (x - y) := norm_le_sqrt_mul_cubicalRadius _
        _ ≤ (Real.sqrt (p.d : ℝ) + 1) * ((64 : ℝ) ^ (j + σ) *
              (δ / ((Real.sqrt (p.d : ℝ) + 1) * (64 : ℝ) ^ (j + σ)))) := by
          apply mul_le_mul (by linarith) (hxy.trans (mul_le_mul_of_nonneg_left hmin hr.le))
            (norm_nonneg _) hs.le
        _ = δ := by field_simp
    have hxO := hδsub (Metric.mem_cthickening_of_dist_le x y δ _ hy hdist)
    rw [hLin, hholes]
    rcases hxO with hx | hx
    · exact Or.inl (show Dat.Fr.q x ≤ o1geoρ Dat.Fr from le_of_lt hx)
    · exact Or.inr hx

/-! ## §4. The construction-data inputs and (a), (a♭) -/

/-- **The construction-data set at a placed label**: a `Λ`-bounded template whose placement carries O1-Geo's
construction data for the recentred metrics, with a strict cutoff reserve and the carrier strictly inside
`{q < ρ} ∪ ⋃ holes`. -/
def o1realDataSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) : Set (Distribution p.d) :=
  {h | ∃ (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))) (Λ : ℝ)
      (Dat : O1GeoData D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ)) (o1realθ p c c₁ v σ j z τ) h),
    O1TplBnd K₀ Λ τ ∧
    Dat.C * (o1realθ p c c₁ v σ j z τ).base.A / Dat.lamM < Dat.Tch ∧
    Dat.Z ⊆ {y | Dat.Fr.q y < o1geoρ Dat.Fr} ∪ ⋃ i, Dat.Ch.holeL i}

theorem o1real_good_of_mem {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ} {K₀ : T18C7Consts}
    {v : ℤ → Space p.d} {σ j : ℤ} {z : Space p.d} {h : Distribution p.d}
    (hh : h ∈ o1realDataSet p D E c c₁ K₀ v σ j z) :
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧ h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ κ := by
  obtain ⟨τ, Λ, Dat, hτ, hs, hZ⟩ := hh
  obtain ⟨κ, hκ, hg⟩ := o1real_good_of_data hτ Dat hs hZ
  exact ⟨Λ, κ, hτ.2.1, hκ, hg⟩

/-- The per-realization failure set lies in the complement of the construction-data set. -/
theorem o1real_bad_subset {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev b₂ : ℝ}
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) :
    o1slackEvent p D E c ARev b₂ G σ β z j ∩
        {h | ∀ Λ κ : ℝ, 0 < Λ → 0 < κ → h ∉ o1slackGood p D E c c₁ K₀ G.v σ j z Λ κ} ⊆
      o1slackEvent p D E c ARev b₂ G σ β z j ∩ (o1realDataSet p D E c c₁ K₀ G.v σ j z)ᶜ := by
  rintro h ⟨hg, hn⟩
  refine ⟨hg, fun hd => ?_⟩
  obtain ⟨Λ, κ, hΛ, hκ, hm⟩ := o1real_good_of_mem hd
  exact hn Λ κ hΛ hκ hm

/-- **The construction data on marks ∩ scale at one input, failure level and geometry**: outside failure `η'`, at
every `σ ≥ σR`, `β > 0`, capped level and centre. -/
def O1RealDataAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ η' : ℝ)
    {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) : Prop :=
  ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
    i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩ (o1realDataSet p D E c c₁ K₀ G.v σ j z)ᶜ) ≤
      ENNReal.ofReal η'

/-- **The construction data almost surely on marks ∩ scale** at a geometry chosen before any failure level (the
input of (a)). -/
def O1RealDataInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∃ G : O1SlackGeom p.d K₀, O1RealDataAt p D E c c₁ ARev pRev b₂ 0 G

/-- **The construction data on marks ∩ scale outside any failure level `η' > 0`**, at a geometry chosen after `η'`
(the input of (a♭); the paper's form, 4136–4149). -/
def O1RealDataProbInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η' : ℝ, 0 < η' → ∃ G : O1SlackGeom p.d K₀, O1RealDataAt p D E c c₁ ARev pRev b₂ η' G

theorem o1real_probAt_of_data {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ η' : ℝ}
    {K₀ : T18C7Consts} {G : O1SlackGeom p.d K₀} (H : O1RealDataAt p D E c c₁ ARev pRev b₂ η' G) :
    O1PerRealProbAt p D E c c₁ ARev pRev b₂ η' G :=
  fun σ hσ β hβ j hj z => (measure_mono (o1real_bad_subset G σ β z j)).trans (H σ hσ β hβ j hj z)

/-- **(a) from the construction data almost surely** (`O1PerRealInputAll`). -/
theorem o1real_holds (p : Parameters) (H : O1RealDataInputAll p) : O1PerRealInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  obtain ⟨G, hG⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  refine ⟨G, fun σ hσ β hβ j hj z => le_antisymm ?_ bot_le⟩
  simpa using o1real_probAt_of_data hG σ hσ β hβ j hj z

/-- **(a♭) from the construction data outside any failure level** (`O1PerRealProbInputAll`). -/
theorem o1real_holds_prob (p : Parameters) (H : O1RealDataProbInputAll p) : O1PerRealProbInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη'
  obtain ⟨G, hG⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη'
  exact ⟨G, o1real_probAt_of_data hG⟩

/-- **The field-4 target from the construction data (paper's form) and the uniformity (b♭).** -/
theorem o1real_target (p : Parameters) (Ha : O1RealDataProbInputAll p) (Hb : O1UniformProbInputAll p) :
    0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
      ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
      ∀ η : ℝ, 0 < η → O1CertInputC7rS p D E c c₁ ARev pRev b₂ η K₀ :=
  o1realsplit_target p (o1real_holds_prob p Ha) Hb

end PositiveQMetric

#print axioms PositiveQMetric.o1real_slack_eventually
#print axioms PositiveQMetric.o1real_cert_of_profile_ext
#print axioms PositiveQMetric.o1real_good_of_data
#print axioms PositiveQMetric.o1real_good_of_mem
#print axioms PositiveQMetric.o1real_bad_subset
#print axioms PositiveQMetric.o1real_probAt_of_data
#print axioms PositiveQMetric.o1real_holds
#print axioms PositiveQMetric.o1real_holds_prob
#print axioms PositiveQMetric.o1real_target
