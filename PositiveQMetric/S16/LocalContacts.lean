import PositiveQMetric.S16.FrameRouting
import PositiveQMetric.S16.B_Inputs
import PositiveQMetric.S16.ActiveEstimate
import PositiveQMetric.S16.LocalRoutes
import PositiveQMetric.S16.TreeRoutes
import PositiveQMetric.S16.Insertion

/-!
# SV-16.10, SV-16.12 and SV-16.14 on a fixed signed frame

Proposition 13.19, paper pp. 68–69, text lines 3626–3685. A *signed frame* is
the literal finite geometry fixed by SV-16.6–8 before any hole, tube, weight or
tested path: the outer distance body and its wall levels, the compatible cut
coordinates and their buffered cut-arc anchors (the `S16CutFrameGeometry` of
`FrameRouting`), the gates and leaf stubs, the protected tree with a finite route
budget and the cut-to-cut routes through the protected middles.

The main theorem constructs the actual-contact germ charts of SV-16.10 from the
exact upstream Lemma 13.12 input on *every* point of the compact stub and cut
arcs (no finite subcover is needed: compactness of the contact-time sets comes
from the compact spatial carriers and the internal lower semicontinuity input),
records the resulting open holes, and proves for every admissible original path
and every weight meeting the pointwise wall/tube conditions:
* the SV-16.14 implication from the ordered actual cut pattern to an active
  shortcut witness;
* the SV-16.12 compact original contact sets, general readings, the full-tree
  internal bound, same-gate inactive readings and the stub connectors, i.e. the
  B-packet interface `S16BLocalContactDataInput`.
No field of the frame asserts a path-routing conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The literal signed-frame geometry fixed in SV-16.6–8 (paper lines 3626–3640).
All fields are spatial sets, continuous coordinates, anchors, buffers, fixed
original-metric lower tests, or actual finite routes in the tree. -/
structure S16SignedFrame {X I Ju Jv : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D E : ExtMetric X) (U W : Set X) (aWall : ℝ) (cutLower : I → ℝ) where
  q : X → ℝ
  continuous_q : Continuous q
  r₀ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  h₀₁ : r₀ < r₁
  h₁₂ : r₁ < r₂
  h₂₃ : r₂ < r₃
  cut : S16CutFrameGeometry (I := I) (Ju := Ju) (Jv := Jv) D E {y | q y ≤ r₃} U W aWall
    cutLower
  outerLower : ∀ y, q y ≤ r₃ → q y = r₁ → ∀ z, q z ≤ r₃ → q z = r₂ →
    ENNReal.ofReal aWall ≤ D (y, z)
  T : Set X
  LT : ℝ
  LT_nonneg : 0 ≤ LT
  treeRoutes : S16CarrierRoutes E T (ENNReal.ofReal LT)
  T_sub : T ⊆ U ∩ W
  stub : I → Set X
  stubLen : I → ℝ
  stubLen_nonneg : ∀ i, 0 ≤ stubLen i
  stub_compact : ∀ i, IsCompact (stub i)
  stub_gate : ∀ i, stub i ⊆ cut.gate i
  stub_T : ∀ i, stub i ⊆ T
  stub_nonsingular : ∀ i, ∀ x ∈ stub i, E.Nonsingular x
  stubRoutes : ∀ i, S16CarrierRoutes E (stub i) (ENNReal.ofReal (stubLen i))
  T_cover : T ⊆ {y | q y < r₀} ∪ ⋃ i, stub i
  cutLen : I → ℝ
  cutLen_nonneg : ∀ i, 0 ≤ cutLen i
  cutRoutes : ∀ i j k, ∃ Q : Path (E.pt (cut.xu i j)) (E.pt (cut.xv i k)),
    (∀ t, E.val (Q t) ∈ T) ∧ pathLength Q ≤ ENNReal.ofReal (cutLen i)
  cutCover_u : ∀ i, ∀ y ∈ T, cut.u i y ∈ Icc (-(1 / 2)) (1 / 2) → ∃ j, y = cut.xu i j
  cutCover_v : ∀ i, ∀ y ∈ T, cut.v i y ∈ Icc (-(1 / 2)) (1 / 2) → ∃ k, y = cut.xv i k

/-- Upper comparison transports original `D` curves to `E` curves. -/
theorem s16_isCurve_of_le_mul {X : Type*} (D E : ExtMetric X) {C : ℝ} (hC : 0 < C)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) {P : ℝ → X} {a b : ℝ}
    (hP : D.IsCurve P a b) : E.IsCurve P a b := by
  have hc : (Real.toNNReal C)⁻¹ ≠ 0 := inv_ne_zero (by simpa using hC)
  have hcont := s16_continuous_metric_map_of_comparison E D (Real.toNNReal C)⁻¹ hc (by
    intro x y
    have h := hED x y
    rw [ENNReal.coe_inv (by simpa using hC)]
    have hpos : (↑(Real.toNNReal C) : ℝ≥0∞) ≠ 0 := by simpa using hC
    rw [← ENNReal.div_eq_inv_mul]
    apply ENNReal.div_le_of_le_mul
    simpa [ENNReal.ofReal, mul_comm] using h)
  exact ⟨hP.1, hcont.comp_continuousOn hP.2⟩

/-- A metric-continuous path gives the literal curve `E.val ∘ γ.extend` on `[0,1]`. -/
theorem s16_isCurve_path {X : Type*} (E : ExtMetric X) {x y : X}
    (γ : Path (E.pt x) (E.pt y)) : E.IsCurve (fun u => E.val (γ.extend u)) 0 1 :=
  ⟨zero_le_one, γ.continuous_extend.continuousOn⟩

/-- SV-16.14 (paper lines 3662–3671), on the fixed frame: an actual ordered cut
pattern with access budget `η` yields an active original interval of weighted
`D` length above `threshold` and an actual `E` shortcut of ratio below `c₁`:
reversed access, the tree route through the protected middle (weight `lam`), and
the second access. -/
theorem s16_active_of_cut_pattern {X I Ju Jv : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D E : ExtMetric X} {U W : Set X} {aWall : ℝ} {cutLower : I → ℝ}
    (Fr : S16SignedFrame (Ju := Ju) (Jv := Jv) D E U W aWall cutLower)
    (w : X → ℝ) {lam B η threshold cprime c₁ : ℝ}
    (hlam : 0 < lam) (hB : 0 < B) (hη : 0 < η) (hthr : 0 < threshold)
    (hcprime : 0 < cprime) (hc₁ : cprime < c₁)
    (hw : ∀ x ∈ W, lam ≤ w x ∧ w x ≤ B) (hwT : ∀ x ∈ Fr.T, w x = lam)
    (hthreshold : ∀ i, threshold < lam * cutLower i)
    (hslack : ∀ i, 2 * B * η + lam * Fr.cutLen i < cprime * lam * cutLower i)
    {P : ℝ → X} {a b : ℝ} (hPD : D.IsCurve P a b) (hPfin : D.len P a b ≠ ∞)
    (hpat : S16ActualCutPattern Fr.cut η P a b) :
    S16BActiveWitness D E w U threshold c₁ P a b := by
  obtain ⟨i, j, k, s, t, hs, ht, hst, hPs, hPt, hPU, htest, Qs, Qt, as_, bs, at_, bt,
    hQs, -, hQsO, hQsA, hQsB, hQsL, hQt, -, hQtO, hQtA, hQtB, hQtL⟩ := hpat
  obtain ⟨A', hA'r, hA'l⟩ := s16_path_between_curve_points E hQs
    (s := bs) (t := as_) ⟨hQs.1, le_rfl⟩ ⟨le_rfl, hQs.1⟩
  obtain ⟨Z', hZ'r, hZ'l⟩ := s16_path_between_curve_points E hQt
    (s := bt) (t := at_) ⟨hQt.1, le_rfl⟩ ⟨le_rfl, hQt.1⟩
  let A : Path (E.pt (P s)) (E.pt (Fr.cut.xu i j)) :=
    A'.cast (congrArg E.pt hQsB.symm) (congrArg E.pt hQsA.symm)
  let Z : Path (E.pt (P t)) (E.pt (Fr.cut.xv i k)) :=
    Z'.cast (congrArg E.pt hQtB.symm) (congrArg E.pt hQtA.symm)
  obtain ⟨R, hRT, hRl⟩ := Fr.cutRoutes i j k
  have hOuU : Fr.cut.Ou i j ⊆ U := fun x hx => (Fr.cut.Ou_buffer i j (subset_closure hx)).1
  have hOvU : Fr.cut.Ov i k ⊆ U := fun x hx => (Fr.cut.Ov_buffer i k (subset_closure hx)).1
  have hOuW : Fr.cut.Ou i j ⊆ W := fun x hx => (Fr.cut.Ou_buffer i j (subset_closure hx)).2
  have hOvW : Fr.cut.Ov i k ⊆ W := fun x hx => (Fr.cut.Ov_buffer i k (subset_closure hx)).2
  have hAW : ∀ u, E.val (A u) ∈ W := by
    intro u
    obtain ⟨v, hv, hve⟩ := hA'r u
    exact hOuW (hve ▸ hQsO hv)
  have hZW : ∀ u, E.val (Z u) ∈ W := by
    intro u
    obtain ⟨v, hv, hve⟩ := hZ'r u
    exact hOvW (hve ▸ hQtO hv)
  have hAU : ∀ u, E.val (A u) ∈ U := by
    intro u
    obtain ⟨v, hv, hve⟩ := hA'r u
    exact hOuU (hve ▸ hQsO hv)
  have hZU : ∀ u, E.val (Z u) ∈ U := by
    intro u
    obtain ⟨v, hv, hve⟩ := hZ'r u
    exact hOvU (hve ▸ hQtO hv)
  obtain ⟨Q, hQU, hQfin, hQcost⟩ := s16_actual_weighted_cut_route E w U hη
    (Fr.cutLen_nonneg i) hB hlam.le A Z R (hA'l.trans_lt hQsL) (hZ'l.trans_lt hQtL) hRl
    (fun u => (hw _ (hAW u)).2) (fun u => (hw _ (hZW u)).2) (fun u => hwT _ (hRT u)) hAU hZU
    (fun u => (Fr.T_sub (hRT u)).1)
  have hPst : D.IsCurve P s t := ⟨hst.le, hPD.2.mono (Icc_subset_Icc hs.1 ht.2)⟩
  have hPwfin : D.weightedLen w P s t ≠ ∞ := by
    have h1 : D.weightedLen w P s t ≤ ENNReal.ofReal B * D.len P s t :=
      weightedLength_le_ofReal_mul_curveLength (P := D.pt ∘ P) (w := w ∘ D.val)
        (fun u hu => (hw _ (hPU hu).2).2)
    have h2 : D.len P s t ≤ D.len P a b := curveLength_mono _ hs.1 ht.2
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hPfin h2)) h1
  have hQcost' : E.weightedLen w (fun u => E.val (Q.extend u)) 0 1 <
      ENNReal.ofReal (2 * B * η + lam * (Fr.cutLen i + 2 * 0)) := by
    rw [mul_zero, add_zero]
    exact hQcost
  obtain ⟨-, -, hb, -, R', hR', hR'U, hR'fin, hR'0, hR'1, hR'cost⟩ :=
    s16_active_estimate_of_ordered_contact_cost D E w U P (fun u => E.val (Q.extend u))
      s t 0 1 lam (cutLower i) threshold B η (Fr.cutLen i) 0 cprime c₁ hPst
      (fun u hu => (hPU hu).1) hPwfin
      (s16_isCurve_path E Q) (fun u _ => hQU _) hQfin (by simp) (by simp) hlam
      (Fr.cut.positive_cutLower i) hthr (hthreshold i) (fun u hu => (hw _ (hPU hu).2).1) htest
      hcprime hc₁
      (by simpa only [mul_zero, add_zero] using hslack i) hQcost'
  exact ⟨s, t, hs.1, hst, ht.2, fun u hu => (hPU hu).1, hb, R', 0, 1, hR', hR'fin, hR'U, hR'0,
    hR'1, hR'cost⟩

/-- SV-16.10 and SV-16.12 on the fixed frame (paper lines 3645–3685).
Germ charts are constructed from Lemma 13.12 (`S16BoundedPathGermAccessInput`,
with the cap `C A / lam` of SV-16.12) at every point of the leaf stubs and cut
arcs; their trigger balls give the open holes `Hout`, `Hu i`, `Hv i`, `Hfresh`,
which cover the tree's intersections with the fixed wall slabs. These radii are
fixed before the weight and the tested path. Then for every weight with
`lam ≤ w ≤ B`, `w = lam` on the tree and `w ≥ B` on the wall slabs outside the
holes, every carrier `K` inside the inner body or the leaf holes and every
admissible original path, the literal local contact data of
`S16BLocalContactDataInput` hold: compact original contact-time sets in the
disjoint gates, general and same-gate inactive readings (the inactive case via
SV-16.14), the full-tree internal bound and the stub connectors. -/
theorem s16_signed_frame_local_contacts {X I Ju Jv : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype I]
    {D E : ExtMetric X} {U W : Set X} {aWall : ℝ} {cutLower : I → ℝ}
    (Fr : S16SignedFrame (Ju := Ju) (Jv := Jv) D E U W aWall cutLower)
    (hEuclidean : Continuous E.val)
    (hgerm : S16BoundedPathGermAccessInput E) (hls : S16InternalLowerSemicontinuityInput E)
    {C lam A δ B threshold cprime c₁ : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hB : 0 < B) (haWall : 0 < aWall) (hbarrier : A < B * aWall)
    (hthr : 0 < threshold) (hcprime : 0 < cprime) (hc₁ : cprime < c₁)
    (hED : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hthreshold : ∀ i, threshold < lam * cutLower i)
    (hslack : ∀ i, 2 * B * δ + lam * Fr.cutLen i < cprime * lam * cutLower i) :
    ∃ (Hout Hfresh : Set X) (Hu Hv : I → Set X),
      IsOpen Hout ∧ IsOpen Hfresh ∧ (∀ i, IsOpen (Hu i)) ∧ (∀ i, IsOpen (Hv i)) ∧
      (∀ y ∈ Fr.T, Fr.q y ∈ Icc Fr.r₁ Fr.r₂ → y ∈ Hout) ∧
      (∀ i, ∀ y ∈ Fr.T, Fr.cut.u i y ∈ Icc (-(1 / 2)) (1 / 2) → y ∈ Hu i) ∧
      (∀ i, ∀ y ∈ Fr.T, Fr.cut.v i y ∈ Icc (-(1 / 2)) (1 / 2) → y ∈ Hv i) ∧
      Fr.T ⊆ {y | Fr.q y < Fr.r₀} ∪ Hfresh ∧ Hfresh ⊆ ⋃ i, Fr.cut.gate i ∧
      ∀ w : X → ℝ, (∀ x ∈ W, lam ≤ w x ∧ w x ≤ B) → (∀ x ∈ Fr.T, w x = lam) →
        (∀ y, Fr.q y ∈ Icc Fr.r₁ Fr.r₂ → y ∉ Hout → B ≤ w y) →
        (∀ i, ∀ y, Fr.q y ≤ Fr.r₃ → Fr.cut.u i y ∈ Icc (-(1 / 2)) (1 / 2) → y ∉ Hu i →
          B ≤ w y) →
        (∀ i, ∀ y, Fr.q y ≤ Fr.r₃ → Fr.cut.v i y ∈ Icc (-(1 / 2)) (1 / 2) → y ∉ Hv i →
          B ≤ w y) →
        ∀ K : Set X, K ⊆ {y | Fr.q y ≤ Fr.r₀} ∪ Hfresh →
          S16BLocalContactDataInput D E w W U K Fr.cut.gate A threshold c₁ δ Fr.LT
            Fr.stubLen := by
  classical
  have hη : 0 < δ / 2 := half_pos hδ
  have hgateW (i : I) : Fr.cut.gate i ⊆ W :=
    fun x hx => (Fr.cut.gate_buffer i (subset_closure hx)).2
  have hG' := fun i => exists_open_between_and_isCompact_closure (Fr.stub_compact i)
    (Fr.cut.open_gate i) (Fr.stub_gate i)
  choose G' hG'o hG'stub hG'cl hG'c using hG'
  have hG'gate (i : I) : G' i ⊆ Fr.cut.gate i := subset_closure.trans (hG'cl i)
  have hG'W (i : I) : G' i ⊆ W := (hG'gate i).trans (hgateW i)
  -- leaf anchor menus: all stub points (fresh charts) and those in the open outer shell
  let Jf := {p : I × X // p.2 ∈ Fr.stub p.1}
  let Jb := {p : I × X // p.2 ∈ Fr.stub p.1 ∧ Fr.r₀ < Fr.q p.2 ∧ Fr.q p.2 < Fr.r₃}
  let Ob : Jb → Set X := fun p => G' p.1.1 ∩ {y | Fr.r₀ < Fr.q y ∧ Fr.q y < Fr.r₃}
  have hObo (p : Jb) : IsOpen (Ob p) :=
    (hG'o _).inter ((isOpen_lt continuous_const Fr.continuous_q).inter
      (isOpen_lt Fr.continuous_q continuous_const))
  obtain ⟨ρin, Rin, ρout, Rout, hgin, hgout, hbody⟩ := s16_exists_body_gate_contact_menus
    D E hgerm hC.le hlam hA hη hB haWall hbarrier hED Fr.q W Fr.cut.body_W
    (fun p : Jb => p.1.2) Ob (fun p => Fr.stub_nonsingular _ _ p.2.1) hObo
    (fun p => ⟨hG'stub _ p.2.1, p.2.2⟩) (fun p y hy => hy.2) Fr.h₀₁ Fr.h₁₂ Fr.h₂₃
    Fr.outerLower
  have hfr := fun p : Jf => s16_fresh_contacts_at_trigger D E hgerm hC.le hlam hA hη hED
    p.1.2 (Fr.stub_nonsingular _ _ p.2) (G' p.1.1) W (hG'o _) (hG'stub _ p.2) (hG'W _)
  choose ρf Rf hρf hρRf hRf hfresh using hfr
  obtain ⟨ρu, Ru, ρv, Rv, hgu, hgv, hcutroute⟩ :=
    s16_inactive_frame_gate_labels_and_freshness D E Fr.cut hgerm hC.le hlam hA hη hB
      haWall hbarrier hED
  let Hout : Set X := (⋃ p : Jb, ball p.1.2 (ρin p)) ∩ (⋃ p : Jb, ball p.1.2 (ρout p))
  let Hfresh : Set X := ⋃ p : Jf, ball p.1.2 (ρf p)
  let Hu : I → Set X := fun i => ⋃ j, ball (Fr.cut.xu i j) (ρu i j)
  let Hv : I → Set X := fun i => ⋃ k, ball (Fr.cut.xv i k) (ρv i k)
  have hballG' (p : Jf) : ball p.1.2 (Rf p) ⊆ G' p.1.1 := subset_closure.trans (hRf p)
  refine ⟨Hout, Hfresh, Hu, Hv,
    (isOpen_iUnion fun _ => isOpen_ball).inter (isOpen_iUnion fun _ => isOpen_ball),
    isOpen_iUnion fun _ => isOpen_ball, fun i => isOpen_iUnion fun _ => isOpen_ball,
    fun i => isOpen_iUnion fun _ => isOpen_ball, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hyT hyq
    rcases Fr.T_cover hyT with hy | hy
    · exact absurd hy (not_lt.mpr (Fr.h₀₁.le.trans hyq.1))
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    let p : Jb := ⟨(i, y), hi, Fr.h₀₁.trans_le hyq.1, hyq.2.trans_lt Fr.h₂₃⟩
    exact ⟨mem_iUnion.mpr ⟨p, mem_ball_self (hgin p).1⟩,
      mem_iUnion.mpr ⟨p, mem_ball_self (hgout p).1⟩⟩
  · intro i y hyT hyu
    obtain ⟨j, rfl⟩ := Fr.cutCover_u i y hyT hyu
    exact mem_iUnion.mpr ⟨j, mem_ball_self (hgu i j).1⟩
  · intro i y hyT hyv
    obtain ⟨k, rfl⟩ := Fr.cutCover_v i y hyT hyv
    exact mem_iUnion.mpr ⟨k, mem_ball_self (hgv i k).1⟩
  · intro y hyT
    rcases Fr.T_cover hyT with hy | hy
    · exact Or.inl hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact Or.inr (mem_iUnion.mpr ⟨⟨(i, y), hi⟩, mem_ball_self (hρf _)⟩)
  · intro y hy
    obtain ⟨p, hp⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨p.1.1, hG'gate _ (hballG' p (ball_subset_ball (hρRf p).le hp))⟩
  intro w hw hwT hwout hwu hwv K hK P a b hadm
  obtain ⟨hPD, hPfin, hPa, hPb, hspan⟩ := hadm
  have hPE : E.IsCurve P a b := s16_isCurve_of_le_mul D E hC hED hPD
  have hPc : ContinuousOn P (Icc a b) := hEuclidean.comp_continuousOn hPE.2
  have hab : a ≤ b := hPD.1
  have hwW : ∀ y ∈ W, lam ≤ w y := fun y hy => (hw y hy).1
  have hwin : ∀ y, Fr.q y ≤ Fr.r₃ → Fr.q y ∈ Icc Fr.r₁ Fr.r₂ →
      y ∉ ⋃ p : Jb, ball p.1.2 (ρin p) → B ≤ w y :=
    fun y _ hy hn => hwout y hy fun h => hn h.1
  have hwout' : ∀ y, Fr.q y ≤ Fr.r₃ → Fr.q y ∈ Icc Fr.r₁ Fr.r₂ →
      y ∉ ⋃ p : Jb, ball p.1.2 (ρout p) → B ≤ w y :=
    fun y _ hy hn => hwout y hy fun h => hn h.2
  -- the compact original contact-time sets
  let Kc : ∀ i, Set ↥(Fr.cut.gate i) := fun i => Subtype.val ⁻¹' Fr.stub i
  have hKc (i : I) : IsCompact (Kc i) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr (Fr.stub_gate i)]
    exact Fr.stub_compact i
  let Cs : I → Set ℝ := fun i => S16BufferedContactTimes E P a b (Fr.cut.gate i)
    (closure (G' i)) (hG'cl i) (Kc i) (ENNReal.ofReal (δ / 2))
  have hCs (i : I) := s16_buffered_contact_times_compact E hls hPc (Fr.cut.gate i)
    (closure (G' i)) (Fr.cut.open_gate i) (hG'c i) (hG'cl i) (Kc i) (hKc i)
    (ENNReal.ofReal (δ / 2))
  have hCgate (i : I) : ∀ t ∈ Cs i, P t ∈ Fr.cut.gate i :=
    s16_buffered_contact_times_in_gate E P a b (Fr.cut.gate i) (closure (G' i))
      (Fr.cut.gate i) (hG'cl i) (Kc i) _ (hG'cl i)
  have hmem : ∀ (i : I) (x : X) (hx : x ∈ Fr.stub i) (t c d : ℝ), t ∈ Icc a b →
      P t ∈ G' i → ∀ Q : ℝ → X, E.IsCurve Q c d → MapsTo Q (Icc c d) (G' i) →
      Q c = x → Q d = P t → E.len Q c d < ENNReal.ofReal (δ / 2) → t ∈ Cs i := by
    intro i x hx t c d ht htG Q hQ hQG hQa hQb hQL
    exact s16_actual_path_mem_buffered_contacts E ht (Fr.cut.gate i) (closure (G' i))
      (hG'cl i) (Kc i) (subset_closure htG) ⟨x, Fr.stub_gate i hx⟩ hx Q hQ
      (hQG.mono_right (hG'gate i)) hQa hQb hQL.le
  have hballW (p : Jf) : ∀ r, P r ∉ W → P r ∉ ball p.1.2 (Rf p) :=
    fun r hr hball => hr (hG'W _ (hballG' p hball))
  -- body-case readings
  have hbodyCase : ∀ t ∈ Icc a b, Fr.q (P t) ≤ Fr.r₀ → ∃ (j k : Jb) (s t' : ℝ),
      a ≤ s ∧ s ≤ t ∧ t ≤ t' ∧ t' ≤ b ∧ MapsTo P (Icc s t') {y | Fr.q y ≤ Fr.r₃} ∧
      s ∈ Cs j.1.1 ∧ t' ∈ Cs k.1.1 := by
    intro t ht hq
    obtain ⟨j, k, s, t', has, hst, htt', ht'b, hPsO, hPt'O, hmaps, Qs, Qt, as_, bs, at_, bt,
      hQs, -, hQsO, hQsA, hQsB, hQsL, hQt, -, hQtO, hQtA, hQtB, hQtL⟩ :=
      hbody w P a b t hPD hPE hPc (Fr.continuous_q.comp_continuousOn hPc) ht hPa hPb hq
        hwW hspan hwin hwout'
    exact ⟨j, k, s, t', has, hst, htt', ht'b, hmaps,
      hmem j.1.1 j.1.2 j.2.1 s as_ bs ⟨has, hst.trans (htt'.trans ht'b)⟩ hPsO.1 Qs hQs
        (fun u hu => (hQsO hu).1) hQsA hQsB hQsL,
      hmem k.1.1 k.1.2 k.2.1 t' at_ bt ⟨(has.trans hst).trans htt', ht'b⟩ hPt'O.1 Qt hQt
        (fun u hu => (hQtO hu).1) hQtA hQtB hQtL⟩
  -- hole-case readings
  have hholePast : ∀ (p : Jf) (t r : ℝ), t ∈ Icc a b → P t ∈ ball p.1.2 (ρf p) →
      r ∈ Icc a t → P r ∉ ball p.1.2 (Rf p) → ∃ s ∈ Cs p.1.1, r ≤ s ∧ s ≤ t := by
    intro p t r ht hPt hr hPr
    obtain ⟨s, t', hrs, hst, -, -, hPsO, -, Qs, -, as_, bs, -, -, hQs, -, hQsO, hQsA, hQsB,
      hQsL, -⟩ := hfresh p w P a b r t hPE hPc hr ht.2 hPr hPb hPt hwW hspan
    exact ⟨s, hmem p.1.1 p.1.2 p.2 s as_ bs ⟨hr.1.trans hrs, hst.trans ht.2⟩ hPsO Qs hQs hQsO
      hQsA hQsB hQsL, hrs, hst⟩
  have hholeFuture : ∀ (p : Jf) (t r : ℝ), t ∈ Icc a b → P t ∈ ball p.1.2 (ρf p) →
      r ∈ Icc t b → P r ∉ W → ∃ s ∈ Cs p.1.1, t ≤ s ∧ s ≤ r := by
    intro p t r ht hPt hr hPr
    have hPEr : E.IsCurve P a r := ⟨ht.1.trans hr.1, hPE.2.mono (Icc_subset_Icc le_rfl hr.2)⟩
    have hPcr : ContinuousOn P (Icc a r) := hPc.mono (Icc_subset_Icc le_rfl hr.2)
    have hspanr : D.weightedVisitSpan w P a r W ≤ ENNReal.ofReal A :=
      (D.weightedVisitSpan_mono_interval w P W le_rfl hr.2).trans hspan
    obtain ⟨-, t', -, -, htt', ht'r, -, hPt'O, -, Qt, -, -, at_, bt, -, -, -, -, -, -, hQt,
      -, hQtO, hQtA, hQtB, hQtL⟩ := hfresh p w P a r a t hPEr hPcr ⟨le_rfl, ht.1⟩ hr.1
        (hballW p a hPa) hPr hPt hwW hspanr
    exact ⟨t', hmem p.1.1 p.1.2 p.2 t' at_ bt ⟨ht.1.trans htt', ht'r.trans hr.2⟩ hPt'O Qt hQt
      hQtO hQtA hQtB hQtL, htt', ht'r⟩
  have hLW : {y | Fr.q y ≤ Fr.r₃} ⊆ W := Fr.cut.body_W
  refine ⟨Cs, fun i => (hCs i).1, fun i => (hCs i).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    exact Set.disjoint_left.mp (Fr.cut.gateDisjoint hij) (hCgate i t hti) (hCgate j t htj)
  · intro i t ht
    exact hgateW i (hCgate i t ht)
  · constructor
    · intro t ht htK r hr hrW
      rcases hK htK with hq | hfr'
      · obtain ⟨j, k, s, t', has, hst, htt', ht'b, hmaps, hs, -⟩ := hbodyCase t ht hq
        refine ⟨s, mem_iUnion.mpr ⟨j.1.1, hs⟩, ?_, hst⟩
        by_contra hn
        exact hrW (hLW (hmaps ⟨(not_le.mp hn).le, hr.2.trans htt'⟩))
      · obtain ⟨p, hp⟩ := mem_iUnion.mp hfr'
        obtain ⟨s, hs, hrs, hst⟩ := hholePast p t r ht hp hr (hballW p r hrW)
        exact ⟨s, mem_iUnion.mpr ⟨p.1.1, hs⟩, hrs, hst⟩
    · intro t ht htK r hr hrW
      rcases hK htK with hq | hfr'
      · obtain ⟨j, k, s, t', has, hst, htt', ht'b, hmaps, -, ht'⟩ := hbodyCase t ht hq
        refine ⟨t', mem_iUnion.mpr ⟨k.1.1, ht'⟩, htt', ?_⟩
        by_contra hn
        exact hrW (hLW (hmaps ⟨hst.trans hr.1, (not_le.mp hn).le⟩))
      · obtain ⟨p, hp⟩ := mem_iUnion.mp hfr'
        obtain ⟨s, hs, hts, hsr⟩ := hholeFuture p t r ht hp hr hrW
        exact ⟨s, mem_iUnion.mpr ⟨p.1.1, hs⟩, hts, hsr⟩
  · -- the full-tree internal bound
    have hext : ∀ (i : I) (t : ℝ), t ∈ Cs i → ∃ x ∈ Fr.stub i,
        ∃ (hPt : P t ∈ Fr.cut.gate i) (hx : x ∈ Fr.cut.gate i),
          E.internal (Fr.cut.gate i) (⟨P t, hPt⟩, ⟨x, hx⟩) ≤ ENNReal.ofReal (δ / 2) := by
      rintro i _ ⟨τ, ⟨hτJ, x, hxK, hxint⟩, rfl⟩
      exact ⟨x, hxK, hG'cl i hτJ, x.2, hxint⟩
    have hintW : ∀ (i : I) (t : ℝ) (htC : t ∈ Cs i) (hPtW : P t ∈ W), ∃ x ∈ Fr.stub i,
        ∃ hxW : x ∈ W, E.internal W (⟨P t, hPtW⟩, ⟨x, hxW⟩) ≤ ENNReal.ofReal (δ / 2) := by
      intro i t htC hPtW
      obtain ⟨x, hx, hPt, hxg, hint⟩ := hext i t htC
      exact ⟨x, hx, hgateW i hxg, (E.internal_anti (hgateW i) ⟨P t, hPt⟩ ⟨x, hxg⟩).trans hint⟩
    intro s hs t ht hPs hPt
    obtain ⟨i, hsi⟩ := mem_iUnion.mp hs
    obtain ⟨j, htj⟩ := mem_iUnion.mp ht
    obtain ⟨x, hx, hxW, hsx⟩ := hintW i s hsi hPs
    obtain ⟨y, hy, hyW, hty⟩ := hintW j t htj hPt
    obtain ⟨R, hRT, hRl⟩ := Fr.treeRoutes x (Fr.stub_T i hx) y (Fr.stub_T j hy)
    have hRW : MapsTo (fun u => E.val (R.extend u)) (Icc 0 1) W :=
      fun u _ => (Fr.T_sub (hRT _)).2
    have hxy : E.internal W (⟨x, hxW⟩, ⟨y, hyW⟩) ≤ ENNReal.ofReal Fr.LT := by
      have h := E.internal_le_len W (s16_isCurve_path E R) hRW
      have h0 : (⟨E.val (R.extend 0), hRW (left_mem_Icc.mpr zero_le_one)⟩ : W) = ⟨x, hxW⟩ :=
        Subtype.ext (by simp)
      have h1 : (⟨E.val (R.extend 1), hRW (right_mem_Icc.mpr zero_le_one)⟩ : W) = ⟨y, hyW⟩ :=
        Subtype.ext (by simp)
      rw [h0, h1] at h
      exact h.trans hRl
    calc E.internal W (⟨P s, hPs⟩, ⟨P t, hPt⟩)
        ≤ E.internal W (⟨P s, hPs⟩, ⟨x, hxW⟩) + E.internal W (⟨x, hxW⟩, ⟨P t, hPt⟩) :=
          E.internal_triangle W _ _ _
      _ ≤ E.internal W (⟨P s, hPs⟩, ⟨x, hxW⟩) + (E.internal W (⟨x, hxW⟩, ⟨y, hyW⟩) +
            E.internal W (⟨y, hyW⟩, ⟨P t, hPt⟩)) :=
          add_le_add le_rfl (E.internal_triangle W _ _ _)
      _ ≤ ENNReal.ofReal (δ / 2) + (ENNReal.ofReal Fr.LT + ENNReal.ofReal (δ / 2)) := by
          refine add_le_add hsx (add_le_add hxy ?_)
          rw [E.internal_comm]
          exact hty
      _ = ENNReal.ofReal (δ / 2 + (Fr.LT + δ / 2)) := by
          rw [ENNReal.ofReal_add hη.le (add_nonneg Fr.LT_nonneg hη.le),
            ENNReal.ofReal_add Fr.LT_nonneg hη.le]
      _ ≤ ENNReal.ofReal (2 * δ + Fr.LT) := ENNReal.ofReal_le_ofReal (by linarith)
  · -- same-gate inactive readings (SV-16.12.3), using SV-16.14 for the cut pattern
    intro hnact
    have hslack' : ∀ i, 2 * B * (δ / 2) + lam * Fr.cutLen i < cprime * lam * cutLower i :=
      fun i => by nlinarith [hslack i]
    have hnopat : ¬ S16ActualCutPattern Fr.cut (δ / 2) P a b := fun hpat =>
      hnact (s16_active_of_cut_pattern Fr w hlam hB hη hthr hcprime hc₁ hw hwT hthreshold
        hslack' hPD hPfin hpat)
    obtain ⟨hsame, -⟩ := hcutroute w P a b hPD hPE hPc hwW hspan hwu hwv hnopat
    have hlab : ∀ t : {t | t ∈ Icc a b ∧ P t ∈ K}, ∃ i : I,
        (∀ r ∈ Icc a (t : ℝ), (P r ∉ W ∨ ∃ j, j ≠ i ∧ r ∈ Cs j) →
          ∃ s ∈ Cs i, r ≤ s ∧ s ≤ (t : ℝ)) ∧
        (∀ r ∈ Icc (t : ℝ) b, P r ∉ W → ∃ s ∈ Cs i, (t : ℝ) ≤ s ∧ s ≤ r) := by
      rintro ⟨t, ht, htK⟩
      by_cases hq : Fr.q (P t) ≤ Fr.r₀
      · obtain ⟨j, k, s, t', has, hst, htt', ht'b, hmaps, hs, ht'⟩ := hbodyCase t ht hq
        have hjk : j.1.1 = k.1.1 := hsame s t' j.1.1 k.1.1 has (hst.trans htt') ht'b hmaps
          (hCgate _ s hs) (hCgate _ t' ht')
        refine ⟨j.1.1, ?_, ?_⟩
        · intro r hr hqual
          refine ⟨s, hs, ?_, hst⟩
          by_contra hn
          have hsr : s < r := not_le.mp hn
          have hrL : P r ∈ {y | Fr.q y ≤ Fr.r₃} := hmaps ⟨hsr.le, hr.2.trans htt'⟩
          rcases hqual with hrW | ⟨j', hj', hrj'⟩
          · exact hrW (hLW hrL)
          · exact hj' ((hsame r t' j' k.1.1 hr.1 (hr.2.trans htt') ht'b
              (hmaps.mono_left (Icc_subset_Icc hsr.le le_rfl)) (hCgate j' r hrj')
              (hCgate _ t' ht')).trans hjk.symm)
        · intro r hr hrW
          refine ⟨t', hjk ▸ ht', htt', ?_⟩
          by_contra hn
          exact hrW (hLW (hmaps ⟨hst.trans hr.1, (not_le.mp hn).le⟩))
      · have hfr' : P t ∈ Hfresh := (hK htK).resolve_left hq
        obtain ⟨p, hp⟩ := mem_iUnion.mp hfr'
        refine ⟨p.1.1, ?_, fun r hr hrW => hholeFuture p t r ht hp hr hrW⟩
        intro r hr hqual
        apply hholePast p t r ht hp hr
        rcases hqual with hrW | ⟨j', hj', hrj'⟩
        · exact hballW p r hrW
        · intro hball
          exact Set.disjoint_left.mp (Fr.cut.gateDisjoint hj') (hCgate j' r hrj')
            (hG'gate _ (hballG' p hball))
    choose label hlabel using hlab
    exact ⟨label, fun t r hr hqual => (hlabel t).1 r hr hqual,
      fun t r hr hrW => (hlabel t).2 r hr hrW⟩
  · -- stub connectors inside the gate
    have hext : ∀ (i : I) (t : ℝ), t ∈ Cs i → ∃ x ∈ Fr.stub i,
        ∃ A : Path (E.pt (P t)) (E.pt x), (∀ u, E.val (A u) ∈ Fr.cut.gate i) ∧
          pathLength A < ENNReal.ofReal δ := by
      rintro i _ ⟨τ, ⟨hτJ, x, hxK, hxint⟩, rfl⟩
      obtain ⟨Q, c, d, hQ, hQU, hQc, hQd, hQL⟩ :=
        s16_actual_path_of_internal_reserve E (Fr.cut.gate i) _ x hδ hxint
      obtain ⟨A', hA'r, hA'l⟩ := s16_path_between_curve_points E hQ
        (s := c) (t := d) ⟨le_rfl, hQ.1⟩ ⟨hQ.1, le_rfl⟩
      refine ⟨x, hxK, A'.cast (congrArg E.pt hQc.symm) (congrArg E.pt hQd.symm), ?_,
        hA'l.trans_lt hQL⟩
      intro u
      obtain ⟨v, hv, hve⟩ := hA'r u
      exact hve ▸ hQU hv
    intro i s hs t ht _
    obtain ⟨x, hx, A, hAU, hAl⟩ := hext i s hs
    obtain ⟨y, hy, Z, hZU, hZl⟩ := hext i t ht
    obtain ⟨R, hRK, hRl⟩ := Fr.stubRoutes i x hx y hy
    exact s16_actual_route_of_two_accesses E (Fr.cut.gate i) hδ (Fr.stubLen_nonneg i) A Z R
      hAl hZl hRl hAU hZU (fun u => Fr.stub_gate i (hRK u))

end PositiveQMetric
