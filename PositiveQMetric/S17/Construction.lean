import PositiveQMetric.S17.ValidConstruction
import PositiveQMetric.S16.LocalContacts
import PositiveQMetric.S16.CutFrame
import PositiveQMetric.S16.SignedProfile

/-!
# SV-17.12 construction obligation: the literal certificate from SV-16.8's frame

Proposition 13.19 (paper pp. 70–71, text lines 3638–3657), Lemma 13.12 (text lines 3372–3386) and
Definition 13.24 (text lines 3893–3925), with the correction of finding F1 (strict leaf charts,
`StrictCharts.lean`).

* `exists_strictChart_of_nonsingular`: Lemma 13.12 at a compact set of nonsingular anchor points —
  reference germs from SV-11.14 (`S11.B_short_reference`), recorded annuli from SV-11.3/11.20
  (`exists_compactGateChart`): one open hole covering the anchors, a compact contact location and
  a strict chart for the chart region.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S17

variable {d : ℕ}

/-- Lemma 13.12 at a compact set of nonsingular anchor points (Prop. 13.19's "tiny holes about the
leaf and cut arcs"): an open hole containing the anchors inside the chart region `O`, a compact
contact location inside `O`, and the strict chart for the outer buffer `O`. -/
theorem exists_strictChart_of_nonsingular {A : Type*} (hd : 0 < d) (E : ExtMetric (Space d))
    (hval : Continuous E.val) (hG : S11.B_GeodesicInput E)
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (success : A → Prop)
    (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    {S O K : Set (Space d)} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) (hOK : O ⊆ K)
    (hns : ∀ x ∈ S, E.Nonsingular x) {T δ₀ : ℝ} (hT : 0 ≤ T) (hδ₀ : 0 < δ₀) :
    ∃ (hole J : Set (Space d)), IsOpen hole ∧ S ⊆ hole ∧ hole ⊆ O ∧ IsCompact J ∧ J ⊆ O ∧
      StrictGateAccess E O hole (closedGateAccessSet E K J S δ₀) T := by
  classical
  have hgerm : ∀ x ∈ S, ∃ (R : ℝ → Space d) (tR : ℝ), E.IsCurve R 0 tR ∧
      ContinuousOn R (Icc 0 tR) ∧ R 0 = x ∧ R tR ≠ x ∧ MapsTo R (Icc 0 tR) O ∧
      E.len R 0 tR ≤ ENNReal.ofReal (δ₀ / 2) := by
    intro x hx
    obtain ⟨P, t, -, hP, hP0, hPt, hPO, hfin, hlen⟩ :=
      S11.B_short_reference E hG hval (hns x hx) hO (hSO hx) 0 hδ₀
    refine ⟨P, t, hP, hval.comp_continuousOn hP.2, hP0, hPt, hPO, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin.ne]
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_zero, add_zero, one_mul] at hlen
    linarith
  obtain ⟨F, r, hole, hhole, hcov, hholebox, hr, hchart⟩ :=
    exists_compactGateChart hd E inner outer work success C0 hIO hband hdens hconn hS hO hSO hOK
      (ref := δ₀ / 2) (δ₀ := δ₀) (by positivity) hT (by linarith) hgerm
  have hbox : ∀ x : S, HigherDimLFPP.DGZ.cbox x.1 (r x) ⊆ O := fun x => (hr x).2
  refine ⟨⋃ x ∈ F, hole x, ⋃ x ∈ F, HigherDimLFPP.DGZ.cbox x.1 (r x),
    isOpen_biUnion fun x _ => hhole x, hcov,
    iUnion₂_subset fun x _ => (hholebox x).trans
      ((HigherDimLFPP.DGZ.obox_subset_cbox _ _).trans (hbox x)),
    F.isCompact_biUnion fun x _ => HigherDimLQGMetric.DGZ.isCompact_cbox _ _,
    iUnion₂_subset fun x _ => hbox x, ?_⟩
  exact hchart O fun x _ => (HigherDimLFPP.DGZ.obox_subset_cbox _ _).trans (hbox x)

/-! ## The frame's cut sides -/

section CutSides

variable {X I Ju Jv : Type*} [MetricSpace X] {D E : ExtMetric X} {L U W : Set X} {aWall : ℝ}
  {cutLower : I → ℝ}

/-- The cut coordinate of a mark on one side (`false`: `u`, `true`: `v`). -/
def cutCoordOf (F : S16CutFrameGeometry (I := I) (Ju := Ju) (Jv := Jv) D E L U W aWall cutLower)
    (R : I) (s : Bool) : X → ℝ :=
  cond s (F.v R) (F.u R)

/-- The union of the anchor neighbourhoods of a mark on one side. -/
def cutNbhdOf (F : S16CutFrameGeometry (I := I) (Ju := Ju) (Jv := Jv) D E L U W aWall cutLower)
    (R : I) (s : Bool) : Set X :=
  cond s (⋃ k, F.Ov R k) (⋃ j, F.Ou R j)

variable (F : S16CutFrameGeometry (I := I) (Ju := Ju) (Jv := Jv) D E L U W aWall cutLower)

theorem continuous_cutCoordOf (R : I) (s : Bool) : Continuous (cutCoordOf F R s) := by
  cases s
  · exact F.continuous_u R
  · exact F.continuous_v R

theorem isOpen_cutNbhdOf (R : I) (s : Bool) : IsOpen (cutNbhdOf F R s) := by
  cases s
  · exact isOpen_iUnion fun j => F.open_Ou R j
  · exact isOpen_iUnion fun k => F.open_Ov R k

theorem cutCoordOf_mem_of_nbhd (R : I) (s : Bool) {x : X} (hx : x ∈ cutNbhdOf F R s) :
    cutCoordOf F R s x ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := by
  cases s
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact F.Ou_slab R j hj
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact F.Ov_slab R k hk

/-- On every leaf gate the cut coordinates are `±1`. -/
theorem cutCoordOf_gate (R : I) (s : Bool) {i : I} {x : X} (hx : x ∈ F.gate i) :
    cutCoordOf F R s x = -1 ∨ cutCoordOf F R s x = 1 := by
  by_cases hRi : R = i
  · subst hRi
    cases s
    · exact Or.inl (F.leafSigns R x hx).1
    · exact Or.inl (F.leafSigns R x hx).2
  · cases s
    · exact Or.inr (F.centralSigns R i hRi x hx).1
    · exact Or.inr (F.centralSigns R i hRi x hx).2

theorem cutCoordOf_gate_not_slab (R : I) (s : Bool) {i : I} {x : X} (hx : x ∈ F.gate i) :
    cutCoordOf F R s x ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  rintro ⟨h1, h2⟩
  rcases cutCoordOf_gate F R s hx with h | h
  · rw [h] at h1; norm_num at h1
  · rw [h] at h2; norm_num at h2

theorem cutNbhdOf_disjoint_gate (R : I) (s : Bool) (i : I) :
    Disjoint (cutNbhdOf F R s) (F.gate i) := by
  refine Set.disjoint_left.mpr fun x hx hg => ?_
  have h := cutCoordOf_mem_of_nbhd F R s hx
  rcases cutCoordOf_gate F R s hg with h' | h' <;> rw [h'] at h <;> norm_num at h

theorem cutLowerTest_of_nbhd (R : I) {x y : X} (hx : x ∈ cutNbhdOf F R false)
    (hy : y ∈ cutNbhdOf F R true) : ENNReal.ofReal (cutLower R) ≤ D (x, y) := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  exact (F.cutLowerTest R j k x hj y hk).le

end CutSides

/-! ## The certificate from the frame -/

section FrameAnchors

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D E : ExtMetric X} {U W : Set X}
  {aWall : ℝ} {cutLower : I → ℝ}
  (Fr : S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D E U W aWall cutLower)

/-- The tree meets a cut slab only at recorded anchors: inside the anchor neighbourhoods, at
nonsingular points, in the central region `q < r₀` (never on a stub, where the cut coordinates
are `±1`). -/
theorem frame_cut_anchor (R : I) (s : Bool) {y : X} (hy : y ∈ Fr.T)
    (hslab : cutCoordOf Fr.cut R s y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    y ∈ cutNbhdOf Fr.cut R s ∧ E.Nonsingular y ∧ Fr.q y < Fr.r₀ := by
  have hq : Fr.q y < Fr.r₀ := by
    rcases Fr.T_cover hy with h | h
    · exact h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact absurd hslab (cutCoordOf_gate_not_slab Fr.cut R s (Fr.stub_gate i hi))
  cases s
  · obtain ⟨j, rfl⟩ := Fr.cutCover_u R y hy hslab
    exact ⟨mem_iUnion.mpr ⟨j, Fr.cut.xu_mem R j⟩, Fr.cut.nonsingular_xu R j, hq⟩
  · obtain ⟨k, rfl⟩ := Fr.cutCover_v R y hy hslab
    exact ⟨mem_iUnion.mpr ⟨k, Fr.cut.xv_mem R k⟩, Fr.cut.nonsingular_xv R k, hq⟩

end FrameAnchors

/-- SV-17.11 ⇒ the insertion routes in the weight-uniform form used by
`exists_valid_wallCertificate_of_frame`: closed-exterior accesses below `η` to the menu ports
(outside the collector, where every admissible weight is `1`), pendant arcs of length `≤ η'`
(weight `≤ B`), tree routes between interior ports inside `Tset ∩ Ui`. As
`WallCertificate.insertionRoute_of_menu`, for every weight `w ≤ B` equal to `1` off the collector. -/
theorem insertionRoutes_uniform_of_menu {ι : Type*} (E : ExtMetric (Space d))
    (Vc : RationalCube d) (Col Uacc Ui Tset : Set (Space d)) (eligible : Set (Space d × Space d))
    (qport pport : ι → Space d) {η η' B η₀ LT : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hB : 0 ≤ B)
    (hcollector : Col ⊆ Vc.openSet) (hUacc : Uacc ⊆ Ui) (hbudget : η + B * η' ≤ η₀)
    (hcover : ∀ x y, (x, y) ∈ eligible → (∃ i, internalEDist (E.pt '' (Vc.openSetᶜ ∩ Uacc))
      (E.pt x) (E.pt (qport i)) < ENNReal.ofReal η) ∧ (∃ i, internalEDist
      (E.pt '' (Vc.openSetᶜ ∩ Uacc)) (E.pt y) (E.pt (qport i)) < ENNReal.ofReal η))
    (pendant : ∀ i, Path (E.pt (qport i)) (E.pt (pport i)))
    (hpendant : ∀ i, pathLength (pendant i) ≤ ENNReal.ofReal η')
    (hpendantUi : ∀ i t, E.val (pendant i t) ∈ Ui)
    (treeR : ∀ i j, Path (E.pt (pport i)) (E.pt (pport j)))
    (htree : ∀ i j, pathLength (treeR i j) ≤ ENNReal.ofReal LT)
    (htreeT : ∀ i j t, E.val (treeR i j t) ∈ Tset ∩ Ui) :
    ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.pt x) (E.pt p)) (right : Path (E.pt y) (E.pt q))
      (tree : Path (E.pt p) (E.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal LT ∧
      (∀ w : Space d → ℝ, (∀ z, w z ≤ B) → (∀ z, z ∉ Col → w z = 1) →
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) left ≤ ENNReal.ofReal η₀ ∧
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) right ≤ ENNReal.ofReal η₀) ∧
      (∀ t, E.val (tree t) ∈ Tset) ∧
      (∀ t, E.val (left t) ∈ Ui) ∧ (∀ t, E.val (right t) ∈ Ui) ∧
      (∀ t, E.val (tree t) ∈ Ui) := by
  have hside : ∀ z i, internalEDist (E.pt '' (Vc.openSetᶜ ∩ Uacc)) (E.pt z) (E.pt (qport i)) <
      ENNReal.ofReal η → ∃ σ : Path (E.pt z) (E.pt (pport i)), pathLength σ ≠ ∞ ∧
        (∀ w : Space d → ℝ, (∀ z, w z ≤ B) → (∀ z, z ∉ Col → w z = 1) →
          HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) σ ≤ ENNReal.ofReal η₀) ∧
        ∀ t, E.val (σ t) ∈ Ui := by
    intro z i hz
    change (⨅ γ : {γ : Path (E.pt z) (E.pt (qport i)) // ∀ t, γ t ∈
      E.pt '' (Vc.openSetᶜ ∩ Uacc)}, pathLength γ.1) < _ at hz
    obtain ⟨⟨α, hα⟩, hαlen⟩ := iInf_lt_iff.mp hz
    refine ⟨α.trans (pendant i), ?_, fun w hwB hw1 => ?_, ?_⟩
    · rw [pathLength_trans]
      exact ENNReal.add_ne_top.mpr ⟨(hαlen.trans ENNReal.ofReal_lt_top).ne,
        ((hpendant i).trans_lt ENNReal.ofReal_lt_top).ne⟩
    · have hαw : HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) α ≤ ENNReal.ofReal η := by
        have h1 : HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) α ≤
            ENNReal.ofReal 1 * pathLength α := by
          apply HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
          intro s hs
          obtain ⟨y, hy, hye⟩ := hα ⟨s, hs⟩
          have hyC : y ∉ Col := fun h => hy.1 (hcollector h)
          simp only [Function.comp_apply, Path.extend_apply α hs, ← hye]
          exact (hw1 y hyC).le
        rw [ENNReal.ofReal_one, one_mul] at h1
        exact h1.trans hαlen.le
      have hβw : HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) (pendant i) ≤
          ENNReal.ofReal (B * η') := by
        calc _ ≤ ENNReal.ofReal B * pathLength (pendant i) := by
              apply HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
              intro s _
              exact hwB _
          _ ≤ ENNReal.ofReal B * ENNReal.ofReal η' := mul_le_mul' le_rfl (hpendant i)
          _ = _ := (ENNReal.ofReal_mul hB).symm
      rw [HigherDimLQGMetric.pathWeightedLength_trans]
      refine (add_le_add hαw hβw).trans ?_
      rw [← ENNReal.ofReal_add hη (mul_nonneg hB hη')]
      exact ENNReal.ofReal_le_ofReal hbudget
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · obtain ⟨y, hy, hye⟩ := hα _
        rw [← hye]; exact hUacc hy.2
      · exact hpendantUi i _
  intro x y hxy
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcover x y hxy
  obtain ⟨σx, hσxf, hσxw, hσxU⟩ := hside x i hi
  obtain ⟨σy, hσyf, hσyw, hσyU⟩ := hside y j hj
  exact ⟨pport i, pport j, σx, σy, treeR i j, hσxf, hσyf, htree i j,
    fun w hwB hw1 => ⟨hσxw w hwB hw1, hσyw w hwB hw1⟩,
    fun t => (htreeT i j t).1, hσxU, hσyU, fun t => (htreeT i j t).2⟩

/-- **SV-17.12, construction obligation** (Prop. 13.19's construction, with the F1 correction).
From SV-16.8's signed frame at a limiting realization (`s16_exists_signed_frame`: outer wall
`q`, levels `r₀ < r₁ < r₂ < r₃`, leaf gates and stubs, cut coordinates with anchors, tree, routes and
lower tests), SV-16.11's smooth signed profile (`s16_exists_signed_profile`, built here with weight
`λ` on a tube around the whole tree), the gate charts of Lemma 13.12 (SV-11.3/11.20 annuli,
SV-11.14 reference germs) and numbers satisfying the reserves (13.18)–(13.21) in the source's
order, a literal finite wall certificate exists and is valid for `(D, E)`. The insertion routes
are SV-17.11's (side accesses of weighted cost `≤ η₀` for every weight `≤ B` that equals `1`
outside the collector, tree routes in `T`). -/
theorem exists_valid_wallCertificate_of_frame {n : ℕ} (hd : 0 < d)
    (D E : LSCMetric (Space d)) {cstar C ξ : ℝ}
    (hcomp : MetricComparable D.toExtMetric E.toExtMetric cstar C) (hcstar : 0 < cstar)
    (hξ : 0 < ξ) (hval : Continuous E.toExtMetric.val) (hG : S11.B_GeodesicInput E.toExtMetric)
    {Ann : Type*} (inner outer : Ann → RationalCube d) (work : Ann → Set (Space d))
    (success : Ann → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E.toExtMetric inner outer work success C0)
    {V U W : Set (Space d)} (hVU : IsOpen (V ∩ U)) (hVW : V ⊆ W)
    {aWall : ℝ} {a' : Fin n → ℝ}
    (Fr : S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D.toExtMetric E.toExtMetric U W
      aWall a')
    (haWall : 0 < aWall) (hTVU : Fr.T ⊆ V ∩ U) (hTc : IsCompact Fr.T)
    (hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}) (hLVU : {y | Fr.q y ≤ Fr.r₃} ⊆ V ∩ U)
    {A a ε₀ c1 cprime b rRest lam B Tc δ₀ δ ηcut η₀ : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hlam : 0 < lam) (hlam1 : lam < 1) (hB : 1 ≤ B) (hTc0 : 0 ≤ Tc)
    (hδ₀ : 0 < δ₀) (hδ₀δ : δ₀ < δ) (hηcut : 0 ≤ ηcut) (hη₀ : 0 ≤ η₀)
    (hcprime : 0 < cprime) (hcprime1 : cprime < c1)
    (hwall : 2 * A < B * aWall)
    (hinsres : (2 * η₀ + lam * Fr.LT) / cstar < a / 2)
    (hshort : ∀ R, 2 * B * δ + lam * (Fr.cutLen R + 2 * ηcut) < cprime * lam * a' R)
    (hthr : ∀ R, b < lam * a' R)
    (hinact : (∑ i, (2 * δ + Fr.stubLen i)) < ε₀)
    (hgen : 2 * δ + Fr.LT < rRest)
    (hcutoff : C * A / lam ≤ Tc)
    (Ui : Set (Space d)) (eligible : Set (Space d × Space d))
    (hins : ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal Fr.LT ∧
      (∀ w : Space d → ℝ, (∀ z, w z ≤ B) → (∀ z, z ∉ V ∩ U → w z = 1) →
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) left ≤
          ENNReal.ofReal η₀ ∧
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) right ≤
          ENNReal.ofReal η₀) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Fr.T) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Ui)) :
    ∃ cert : WallCertificate (Space d), cert.Valid D E eligible ∧
      cert.cstar = cstar ∧ cert.C = C ∧ cert.ξ = ξ ∧ cert.A = A ∧ cert.a = a ∧ cert.ε₀ = ε₀ ∧
      cert.c1 = c1 ∧ cert.b = b ∧ cert.rRest = rRest ∧ cert.collector = V ∩ U ∧ cert.W = W ∧
      cert.U = U ∧ cert.Ui = Ui ∧ cert.T = Tc := by
  classical
  have hqc : Continuous Fr.q := Fr.continuous_q
  let Lq : Set (Space d) := {y | Fr.q y ≤ Fr.r₃}
  let ρ : ℝ := (Fr.r₀ + Fr.r₁) / 2
  have hρ0 : Fr.r₀ < ρ := by simp only [ρ]; linarith [Fr.h₀₁]
  have hρ1 : ρ < Fr.r₁ := by simp only [ρ]; linarith [Fr.h₀₁]
  have h₀₃ : Fr.r₀ < Fr.r₃ := Fr.h₀₁.trans (Fr.h₁₂.trans Fr.h₂₃)
  -- leaf charts (Lemma 13.12 at the stub pieces beyond `ρ`)
  have hleaf : ∀ i : Fin n, ∃ (hole J : Set (Space d)), IsOpen hole ∧
      Fr.stub i ∩ {y | ρ ≤ Fr.q y} ⊆ hole ∧ hole ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ∧
      IsCompact J ∧ J ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ∧
      StrictGateAccess E.toExtMetric (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}) hole
        (closedGateAccessSet E.toExtMetric (closure (Fr.cut.gate i)) J
          (Fr.stub i ∩ {y | ρ ≤ Fr.q y}) δ₀) Tc := fun i =>
    exists_strictChart_of_nonsingular hd E.toExtMetric hval hG inner outer work success C0 hIO
      hband hdens hconn ((Fr.stub_compact i).inter_right (isClosed_le continuous_const hqc))
      ((Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc))
      (fun x hx => ⟨Fr.stub_gate i hx.1, lt_of_lt_of_le hρ0 hx.2⟩)
      (inter_subset_left.trans subset_closure) (fun x hx => Fr.stub_nonsingular i x hx.1)
      hTc0 hδ₀
  choose holeL JL hholeL_open hSholeL hholeL_sub hJL_c hJL_sub hchartL using hleaf
  -- cut charts (Lemma 13.12 at the tree's anchors in each cut slab)
  let slab : Fin n → Bool → Set (Space d) := fun R s =>
    {y | cutCoordOf Fr.cut R s y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  have hslabc : ∀ R s, IsClosed (slab R s) := fun R s =>
    isClosed_Icc.preimage (continuous_cutCoordOf Fr.cut R s)
  have hcutc : ∀ (R : Fin n) (s : Bool), ∃ (hole J : Set (Space d)), IsOpen hole ∧
      Fr.T ∩ slab R s ⊆ hole ∧ hole ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ∧
      IsCompact J ∧ J ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ∧
      StrictGateAccess E.toExtMetric (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}) hole
        (closedGateAccessSet E.toExtMetric {y | Fr.q y ≤ Fr.r₀} J (Fr.T ∩ slab R s) δ₀) Tc :=
    fun R s => exists_strictChart_of_nonsingular hd E.toExtMetric hval hG inner outer work success
      C0 hIO hband hdens hconn (hTc.inter_right (hslabc R s))
      ((isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const))
      (fun y hy => ⟨(frame_cut_anchor Fr R s hy.1 hy.2).1, (frame_cut_anchor Fr R s hy.1 hy.2).2.2⟩)
      (fun y hy => (show Fr.q y < Fr.r₀ from hy.2).le) (fun y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.1) hTc0 hδ₀
  choose holeC JC hholeC_open hSholeC hholeC_sub hJC_c hJC_sub hchartC using hcutc
  -- the tube around the tree, the walls and the holes (Prop. 13.19)
  let N : Set (Space d) := (V ∩ U) ∩ ({y | Fr.q y < ρ} ∪ ⋃ i, holeL i) ∩
    ⋂ R, ⋂ s, (holeC R s ∪ (slab R s)ᶜ)
  let Swall : Set (Space d) := Lq ∩ ({y | Fr.q y ∈ Icc Fr.r₁ Fr.r₂} ∪ ⋃ R, ⋃ s, slab R s)
  let Hset : Set (Space d) := (⋃ i, holeL i) ∪ ⋃ R, ⋃ s, holeC R s
  let Cset : Set (Space d) := {y | Fr.q y < ρ} ∪ ⋃ i, holeL i
  have hN : IsOpen N := (hVU.inter ((isOpen_lt hqc continuous_const).union
    (isOpen_iUnion hholeL_open))).inter (isOpen_iInter_of_finite fun R =>
      isOpen_iInter_of_finite fun s => (hholeC_open R s).union (hslabc R s).isOpen_compl)
  have hTN : Fr.T ⊆ N := by
    intro y hy
    refine ⟨⟨hTVU hy, ?_⟩, mem_iInter.mpr fun R => mem_iInter.mpr fun s => ?_⟩
    · by_cases hyρ : Fr.q y < ρ
      · exact Or.inl hyρ
      · rcases Fr.T_cover hy with h | h
        · exact absurd (h.trans hρ0) hyρ
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h
          exact Or.inr (mem_iUnion.mpr ⟨i, hSholeL i ⟨hi, le_of_not_gt hyρ⟩⟩)
    · by_cases hs : y ∈ slab R s
      · exact Or.inl (hSholeC R s ⟨hy, hs⟩)
      · exact Or.inr hs
  have hSwall : IsCompact Swall := hLc.inter_right ((isClosed_Icc.preimage hqc).union
    (isClosed_iUnion_of_finite fun R => isClosed_iUnion_of_finite fun s => hslabc R s))
  have hholes : N ∩ Swall ⊆ Hset := by
    rintro y ⟨⟨⟨-, hy1⟩, hy2⟩, -, hy3⟩
    rcases hy3 with h | h
    · rcases hy1 with h' | h'
      · exact absurd (lt_of_lt_of_le (h'.trans hρ1) h.1) (lt_irrefl _)
      · exact Or.inl h'
    · obtain ⟨R, hR⟩ := mem_iUnion.mp h
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      rcases (mem_iInter.mp (mem_iInter.mp hy2 R) s) with h' | h'
      · exact Or.inr (mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨s, h'⟩⟩)
      · exact absurd hs h'
  obtain ⟨w₀, χ, f, G, J', K, -, -, hfsmooth, -, -, -, -, -, -, hTG, -, -, hKeq, hKc, hKN, hKC,
      -, -, hw₀S, -, -, -, -, hexp, hwb, hwG, -, hwout, -, hfK⟩ :=
    s16_exists_signed_profile (O := V ∩ U) (F := ∅) (S := Swall) (T := Fr.T) (N := N) (H := Hset)
      (C := Cset) hVU isClosed_empty hSwall (fun y hy => hLVU hy.1) (disjoint_empty _) hTc hN hTN
      (fun y hy => hy.1.1) (fun y hy => hy.1.2) hholes hξ hlam hlam1 hB
  have hχ0 : ∀ x, x ∉ N → χ x = 0 := by
    intro x hx
    by_contra h
    exact hx (hKN (hKeq ▸ subset_tsupport χ h))
  have hwallB : ∀ x ∈ Swall, x ∉ N → B ≤ Real.exp (-ξ * f x) := by
    intro x hxS hxN
    rw [hexp x, hχ0 x hxN, hw₀S x hxS]
    simp
  -- the buffer catalog
  let buffers : ℕ → Set (Space d) := fun k =>
    if h : k < n then closure (Fr.cut.gate ⟨k, h⟩) else Lq ∪ Fr.T ∪ ⋃ i, closure (Fr.cut.gate i)
  have hbufi : ∀ i : Fin n, buffers i.val = closure (Fr.cut.gate i) := fun i => by
    simp only [buffers, i.isLt, ↓reduceDIte, Fin.eta]
  have hbufn : buffers n = Lq ∪ Fr.T ∪ ⋃ i, closure (Fr.cut.gate i) := by
    simp only [buffers, lt_irrefl, ↓reduceDIte]
  have hgateW : ∀ i, closure (Fr.cut.gate i) ⊆ U ∩ W := Fr.cut.gate_buffer
  let body : Set (Space d) := Lq ∪ ⋃ i, holeL i
  have hholeL_gate : ∀ i, holeL i ⊆ Fr.cut.gate i := fun i => (hholeL_sub i).trans inter_subset_left
  let outerWall : CoordinateWall (Space d) :=
    { coordinate := ⟨Fr.q, hqc⟩, low := Fr.r₁, high := Fr.r₂, low_lt_high := Fr.h₁₂,
      region := Lq, constraint := Lq, holes := ⋃ i, holeL i, compact_constraint := hLc,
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
      region := body, constraint := Lq, holes := holeC R s, compact_constraint := hLc,
      slab_confinement := hcutconf R s }
  have hLqW : Lq ⊆ W := fun y hy => hVW (hLVU hy).1
  have hLqU : Lq ⊆ U := fun y hy => (hLVU hy).2
  have hr₀Lq : {y | Fr.q y ≤ Fr.r₀} ⊆ Lq := fun y hy => le_trans hy h₀₃.le
  let cert : WallCertificate (Space d) :=
    { cstar := cstar, C := C, ξ := ξ, A := A, a := a, ε₀ := ε₀, c1 := c1, cprime := cprime,
      b := b, rRest := rRest, lamMinus := lam, lamPlus := lam, Bminus := B, Bplus := B, T := Tc,
      δ₀ := δ₀, δ := δ, ηcut := ηcut, η₀ := η₀, LT := Fr.LT, aWall := aWall,
      collector := V ∩ U, W := W, U := U, Ui := Ui, L := {y | Fr.q y ≤ Fr.r₂},
      Lin := {y | Fr.q y ≤ ρ}, body := body, profile := f, Z := K, buffers := buffers,
      m := n, nr := n,
      leafOuter := fun i => Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}, leafHole := holeL,
      leafK := fun i => closure (Fr.cut.gate i), leafJ := JL,
      leafH := fun i => Fr.stub i ∩ {y | ρ ≤ Fr.q y}, stub := Fr.stubLen,
      leafIndex := fun i => i.val, genIndex := n, leafMark := id,
      outerWall := outerWall, cutWall := cutWall, cutWallLow := fun _ _ => aWall,
      cutOuter := fun R s => cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}, cutHole := holeC,
      cutKc := fun _ _ => {y | Fr.q y ≤ Fr.r₀}, cutJ := JC, cutH := fun R s => Fr.T ∩ slab R s,
      cutK := fun _ => Lq ∪ ⋃ i, closure (Fr.cut.gate i), cutLow := a',
      markUpper := Fr.cutLen, upperTube := G,
      cstar_pos := hcstar, A_nonneg := hA, a_pos := ha, lamMinus_pos := hlam,
      lamPlus_pos := hlam, Bminus_pos := by linarith, Bplus_nonneg := by linarith,
      δ₀_nonneg := hδ₀.le, δ₀_lt_δ := hδ₀δ, ηcut_nonneg := hηcut, η₀_nonneg := hη₀,
      LT_nonneg := Fr.LT_nonneg, cprime_pos := hcprime, cprime_lt := hcprime1,
      stub_nonneg := Fr.stubLen_nonneg, markUpper_nonneg := Fr.cutLen_nonneg,
      cutLow_pos := Fr.cut.positive_cutLower, aWall_pos := haWall,
      cutWallLow_pos := fun _ _ => haWall,
      reserve_wall := hwall, reserve_cutWall := fun _ _ => hwall, reserve_insertion := hinsres,
      reserve_shortcut := hshort, reserve_threshold := hthr, reserve_inactive := hinact,
      reserve_general := hgen, reserve_cutoff := hcutoff,
      weight_lower := fun x => (hwb x).1, weight_upper := fun x => (hwb x).2,
      weight_tube := fun x hx => (hwG x hx).le,
      profile_continuous := hfsmooth.continuous,
      profile_support := fun x hx => by
        have h := hwout x hx
        rw [Real.exp_eq_one_iff, mul_eq_zero] at h
        rcases h with h | h
        · exact absurd h (by linarith)
        · exact h,
      carrier_compact := hKc, carrier_pos := fun x hx => hfK hx,
      carrier_sub := fun x hx => (hKC hx).imp (fun h => (show Fr.q x < ρ from h).le) id,
      wall_weight := fun x hx hxh h1 h2 => hwallB x ⟨hx, Or.inl ⟨h1, h2⟩⟩ fun hxN => by
        rcases hxN.1.2 with h | h
        · exact absurd (lt_of_lt_of_le (h.trans hρ1) h1) (lt_irrefl _)
        · exact hxh h,
      cutWall_weight := fun R s x hx hxh h1 h2 =>
        hwallB x ⟨hx, Or.inr (mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨s, ⟨h1, h2⟩⟩⟩)⟩ fun hxN => by
          rcases mem_iInter.mp (mem_iInter.mp hxN.2 R) s with h | h
          · exact hxh h
          · exact h ⟨h1, h2⟩,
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
      leafHole_sub := hholeL_sub,
      leafHole_body := fun i x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩),
      leafOuter_W := fun i => (closure_mono inter_subset_left).trans
        ((hgateW i).trans inter_subset_right),
      leafOuter_disjoint := fun i j hij =>
        (Fr.cut.gateDisjoint hij).mono inter_subset_left inter_subset_left,
      leafOuter_buffer := fun i => by
        rw [hbufi i]; exact inter_subset_left.trans subset_closure,
      leafOuter_gen := fun i => by
        rw [hbufn]
        exact fun x hx => Or.inr (mem_iUnion.mpr ⟨i, subset_closure hx.1⟩),
      leafK_buffer := fun i => by rw [hbufi i],
      leafK_gen := fun i => by
        rw [hbufn]
        exact fun x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩),
      leafJ_K := fun i => (hJL_sub i).trans (inter_subset_left.trans subset_closure),
      leafH_K := fun i x hx => subset_closure (Fr.stub_gate i hx.1),
      leafJ_outer := hJL_sub, leafJ_compact := hJL_c,
      leafK_compact := Fr.cut.compact_gate,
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
      cutHole_sub := hholeC_sub,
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
      cutJ_K := fun R s y hy => (show Fr.q y < Fr.r₀ from (hJC_sub R s hy).2).le,
      cutH_K := fun R s y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.2.le,
      cutKc_U := fun R s => hr₀Lq.trans hLqU }
  refine ⟨cert, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine
    { comparable := hcomp,
      outerLower := fun x y hx hy =>
        internal_lower_of_dist_lower _ (Fr.outerLower x.1 x.2 hx y.1 y.2 hy),
      cutWallLower := ?_,
      cutLower := fun R x y _ _ hxJ hyJ => internal_lower_of_dist_lower _
        (cutLowerTest_of_nbhd Fr.cut R (hJC_sub R false hxJ).1 (hJC_sub R true hyJ).1),
      leafChart := hchartL,
      cutChart := fun R s => (hchartC R s).gate,
      stubRoute := fun i p q hp hq => route_of_carrierRoutes _ (Fr.stubRoutes i)
        (fun x hx => subset_closure (Fr.stub_gate i hx)) hp.1 hq.1,
      networkRoute := fun i j p q hp hq => route_of_carrierRoutes _ Fr.treeRoutes
        (fun x hx => by
          show x ∈ buffers n
          rw [hbufn]; exact Or.inl (Or.inr hx)) (Fr.stub_T i hp.1) (Fr.stub_T j hq.1),
      cutMiddleRoute := ?_,
      insertionRoute := ?_ }
  · intro R s x y hx hy
    cases s
    · exact internal_lower_of_dist_lower _ (Fr.cut.lower_u R x.1 x.2 hx y.1 y.2 hy)
    · exact internal_lower_of_dist_lower _ (Fr.cut.lower_v R x.1 x.2 hx y.1 y.2 hy)
  · intro R p q hp hq
    obtain ⟨j, rfl⟩ := Fr.cutCover_u R p hp.1 hp.2
    obtain ⟨k, rfl⟩ := Fr.cutCover_v R q hq.1 hq.2
    obtain ⟨Q, hQT, hQlen⟩ := Fr.cutRoutes R j k
    refine ⟨Q, fun t => ⟨hTG (hQT t), (Fr.T_sub (hQT t)).1⟩,
      hQlen.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    show Fr.cutLen R ≤ Fr.cutLen R + 2 * ηcut
    linarith
  · intro x y hxy
    obtain ⟨p, q, left, right, tree, hl, hr, ht, hw, htT, hlU, hrU, htU⟩ := hins x y hxy
    obtain ⟨hwl, hwr⟩ := hw (fun z => Real.exp (-ξ * f z)) (fun z => (hwb z).2) hwout
    exact ⟨p, q, left, right, tree, hl, hr, ht, hwl, hwr, fun t => hTG (htT t), hlU, hrU, htU⟩

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_lower_bound {n : ℕ} (f : Fin n → ℝ) (hf : ∀ R, 0 < f R) :
    ∃ m > 0, ∀ R, m ≤ f R := by
  rcases n with _ | k
  · exact ⟨1, one_pos, fun R => R.elim0⟩
  · refine ⟨Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ f, ?_, fun R =>
      Finset.inf'_le f (Finset.mem_univ R)⟩
    exact (Finset.lt_inf'_iff _).mpr fun R _ => hf R

/-- SV-17.12's strict numerical reserve is satisfiable in the source's choice order, given the
frame's outputs: the wall multiplier `B` after `aWall`; the discount `λ` after `L_T` (13.19); then
the access threshold `δ` and `η_cut` inside the shortcut slack of (13.13)/(13.20) and the inactive
budget (13.21); then `b`, `r_rest` and the enlarged cutoff `T ≥ C A/λ`. These are exactly the
numerical hypotheses of `exists_valid_wallCertificate_of_frame`. -/
theorem exists_reserve_numbers {n : ℕ} {A a cstar C ε₀ cprime aWall LT η₀ : ℝ}
    {a' cutLen stubLen : Fin n → ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hcstar : 0 < cstar)
    (haWall : 0 < aWall) (hLT : 0 ≤ LT) (hη₀ : 0 ≤ η₀) (ha' : ∀ R, 0 < a' R)
    (hcut : ∀ R, cutLen R < cprime * a' R) (hstub : (∑ i, stubLen i) < ε₀)
    (hη₀a : 2 * η₀ / cstar < a / 2) :
    ∃ lam B Tc δ₀ δ ηcut b rRest : ℝ, 0 < lam ∧ lam < 1 ∧ 1 ≤ B ∧ 0 ≤ Tc ∧ 0 < δ₀ ∧
      δ₀ < δ ∧ 0 ≤ ηcut ∧ 0 < b ∧
      2 * A < B * aWall ∧ (2 * η₀ + lam * LT) / cstar < a / 2 ∧
      (∀ R, 2 * B * δ + lam * (cutLen R + 2 * ηcut) < cprime * lam * a' R) ∧
      (∀ R, b < lam * a' R) ∧ (∑ i, (2 * δ + stubLen i)) < ε₀ ∧ 2 * δ + LT < rRest ∧
      C * A / lam ≤ Tc := by
  -- the wall multiplier
  set B : ℝ := max 1 (2 * A / aWall + 1) with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith
  have hwall : 2 * A < B * aWall := by
    have h1 : 2 * A / aWall + 1 ≤ B := le_max_right _ _
    have h2 : (2 * A / aWall + 1) * aWall = 2 * A + aWall := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 haWall.le]
  -- the discount depth
  set gap : ℝ := a / 2 - 2 * η₀ / cstar with hgap
  have hgap0 : 0 < gap := by simp only [gap]; linarith
  set lam : ℝ := min (1 / 2) (gap * cstar / (2 * (LT + 1))) with hlamdef
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hins : (2 * η₀ + lam * LT) / cstar < a / 2 := by
    have hle : lam ≤ gap * cstar / (2 * (LT + 1)) := min_le_right _ _
    have h1 : lam * LT ≤ gap * cstar / (2 * (LT + 1)) * LT := mul_le_mul_of_nonneg_right hle hLT
    have h2 : gap * cstar / (2 * (LT + 1)) * LT < gap * cstar := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hgap0 hcstar]
    rw [add_div, mul_div_assoc] at *
    have h3 : lam * LT / cstar < gap := by
      rw [div_lt_iff₀ hcstar]; linarith
    have : 2 * η₀ / cstar = 2 * (η₀ / cstar) := by ring
    simp only [gap] at h3
    linarith
  -- the shortcut slack and the thresholds
  obtain ⟨m, hm, hmR⟩ := exists_pos_lower_bound (fun R => lam * (cprime * a' R - cutLen R))
    fun R => mul_pos hlam0 (by linarith [hcut R])
  obtain ⟨m2, hm2, hm2R⟩ := exists_pos_lower_bound (fun R => lam * a' R)
    fun R => mul_pos hlam0 (ha' R)
  set room : ℝ := ε₀ - ∑ i, stubLen i with hroom
  have hroom0 : 0 < room := by simp only [room]; linarith
  set δ : ℝ := min (m / (4 * B)) (room / (4 * (n + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδm : 2 * B * δ < m := by
    have : δ ≤ m / (4 * B) := min_le_left _ _
    have h2 : 2 * B * (m / (4 * B)) = m / 2 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * B)]
  have hδroom : δ ≤ room / (4 * (n + 1)) := min_le_right _ _
  refine ⟨lam, B, max 0 (C * A / lam), δ / 2, δ, 0, m2 / 2, 2 * δ + LT + 1, hlam0, hlam1, hB1,
    le_max_left _ _, by positivity, by linarith, le_rfl, by positivity, hwall, hins,
    fun R => ?_, fun R => by linarith [hm2R R], ?_, by linarith, le_max_right _ _⟩
  · have := hmR R
    nlinarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn : (n : ℝ) * (2 * δ) ≤ (n : ℝ) * (2 * (room / (4 * (n + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    have hfrac : (n : ℝ) * (2 * (room / (4 * (n + 1)))) < room := by
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      rw [show (n : ℝ) * (2 * (room / (4 * (n + 1)))) = room * (n / (2 * (n + 1))) by
        field_simp; try ring]
      have : (n : ℝ) / (2 * (n + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    simp only [room] at hfrac
    linarith

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.exists_strictChart_of_nonsingular
#print axioms PositiveQMetric.S17.cutCoordOf_gate_not_slab
#print axioms PositiveQMetric.S17.cutNbhdOf_disjoint_gate
#print axioms PositiveQMetric.S17.frame_cut_anchor
#print axioms PositiveQMetric.S17.exists_valid_wallCertificate_of_frame
#print axioms PositiveQMetric.S17.insertionRoutes_uniform_of_menu
#print axioms PositiveQMetric.S17.exists_reserve_numbers
