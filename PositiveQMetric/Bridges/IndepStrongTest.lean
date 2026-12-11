import PositiveQMetric.Bridges.IndepPairMixedLocality
import PositiveQMetric.Prelim.E24CappedMeasurable
import PositiveQMetric.S14.ArmArclength

/-!
# INDEP-1 round 6: a code-level mixed-success test for strong competitors (SV-14.16)

For two lower semicontinuous metrics `D, E` on `Fin d → ℝ`, `StrongTest δD δE z r ε A` is S14's
mixed success read on **curve codes** (SV-14.16) instead of literal arms and connectors:

* an arm code is `(L, Q)`, `Q ∈ C([0,1], ℝᵈ)` an `L`-Lipschitz curve for the metric in the
  closed test band from the inner to the outer sphere (a closed condition, Lemma A.4);
* a connector is replaced by the **constrained connector cost** of Lemma A.2 on the compact
  exhaustion `workingExhaustion z r j` of the working annulus (lower semicontinuous in the
  metric code and the endpoints);
* nonsingularity of the seed `q` is replaced by a finite constrained distance, in some
  exhaustion set, to a point at positive distance.

Results.
* `mixedSuccess_of_strongTest` (I'): the test at `(ε/2, A/2)` gives literal mixed success at
  `(ε, A)` (every arm has an arclength code, `RectArm.exists_arclength`; a constrained cost
  `≤ c` gives an actual connector of cost `2c`).
* `strongTest_of_mixedSuccess` (S'): literal mixed success at `(ε, A)` gives the test at
  `(ε, A)`, when `E` is a length metric with bounded balls (connectors are Euclidean continuous
  by lower semicontinuity, so they lie in some exhaustion set; a nonsingular seed in the open
  annulus has a finite constrained distance to a nearby point, `exists_local_finite_of_nonsingular`).
* `strongTest_congr`: the test depends only on the internal metrics of `D` and `E` on the
  working annulus (`E24SameInternal`).
* `nullMeasurableSet_strongTest_failure`: for a measurable map into A.4's metric codes, the failure
  of the test is null-measurable (a Borel set of codes × arm codes, projected; Lemma A.8).

No rational density, germ access or point finiteness is used for `D`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open S14

variable {d : ℕ}

/-! ## The test -/

/-- Curve codes on `[0,1]`. -/
abbrev SCurve (d : ℕ) := C(Icc (0 : ℝ) 1, Fin d → ℝ)

/-- The endpoints of `[0,1]`. -/
def i0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- The endpoints of `[0,1]`. -/
def i1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- An arm code for the distance function `δ`. -/
def SArmCode (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (z : Fin d → ℝ) (r L : ℝ) (Q : SCurve d) :
    Prop :=
  0 ≤ L ∧ (∀ τ τ' : Icc (0 : ℝ) 1, δ (Q τ) (Q τ') ≤ ENNReal.ofReal (L * dist τ τ')) ∧
    (∀ τ, Q τ ∈ testBand z r) ∧ ‖Q i0 - z‖ = r ∧ ‖Q i1 - z‖ = 2 * r

/-- The constrained connector cost on the `j`-th exhaustion set (Lemma A.2). -/
def wcs (δ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (z : Fin d → ℝ) (r : ℝ) (j : ℕ)
    (x y : Fin d → ℝ) : ℝ≥0∞ :=
  Appendix.constrainedSpeedInf δ (workingExhaustion z r j) x y

/-- The pair clause of the test. -/
def SConn1 (δE : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (z : Fin d → ℝ) (r ε A LD : ℝ)
    (QD : SCurve d) (LE : ℝ) (QE : SCurve d) : Prop :=
  ∃ j : ℕ, ∃ u v : Icc (0 : ℝ) 1,
    wcs δE z r j (QE v) (QD u) ≤
      ENNReal.ofReal ε * ENNReal.ofReal LE + ENNReal.ofReal A * ENNReal.ofReal LD

/-- The seed clause of the test. -/
def SConn2 (δE : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (z : Fin d → ℝ) (r A LD : ℝ)
    (QD : SCurve d) : Prop :=
  ∃ j j' n N : ℕ, ∃ q ∈ workingExhaustion z r j, ∃ y ∈ workingExhaustion z r j',
    ∃ u : Icc (0 : ℝ) 1, 1 / ((n : ℝ) + 1) ≤ ‖y - q‖ ∧ wcs δE z r j' q y ≤ N ∧
      wcs δE z r j q (QD u) ≤ ENNReal.ofReal A * ENNReal.ofReal LD

/-- **The code-level mixed-success test** (SV-14.16). -/
def StrongTest (δD δE : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (z : Fin d → ℝ) (r ε A : ℝ) :
    Prop :=
  (∀ LD QD LE QE, SArmCode δD z r LD QD → SArmCode δE z r LE QE →
      SConn1 δE z r ε A LD QD LE QE) ∧
    (∀ LD QD, SArmCode δD z r LD QD → SConn2 δE z r A LD QD)

/-! ## Deterministic lemmas -/

theorem isCompact_wex (z : Fin d → ℝ) (r : ℝ) (j : ℕ) :
    IsCompact (workingExhaustion z r j) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · unfold workingExhaustion
    exact (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  · refine (Metric.isBounded_closedBall (x := z) (r := 4 * |r|)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h3 : -(r / ((j : ℝ) + 3)) ≤ |r| := by
      have h4 : |r / ((j : ℝ) + 3)| ≤ |r| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 3)]
        exact div_le_self (abs_nonneg r) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      exact (neg_le_abs _).trans h4
    linarith [hx.2, le_abs_self r]

theorem isClosed_testBand (z : Fin d → ℝ) (r : ℝ) : IsClosed (testBand z r) :=
  (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

/-- Lemma A.2 for an extended metric: the constrained speed infimum is the internal distance. -/
theorem csi_eq_internalEDist {α : Type*} (M : ExtMetric α) (K : Set α) (x y : α) :
    Appendix.constrainedSpeedInf (fun u v => M (u, v)) K x y =
      internalEDist (M.pt '' K) (M.pt x) (M.pt y) := by
  rw [← Appendix.constrainedSpeedInf_eq_internalEDist (M.pt '' K)]
  have hK : M.pt '' K = K := Set.image_id K
  rw [hK]
  rfl

/-- The extension of a code to `ℝ`. -/
def cext (Q : SCurve d) : ℝ → (Fin d → ℝ) := fun t => Q (e24p01 t)

theorem cext_mem (Q : SCurve d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cext Q t = Q ⟨t, ht⟩ := by
  simp only [cext, e24p01, Set.projIcc_of_mem _ ht]

theorem cext_coe (Q : SCurve d) (τ : Icc (0 : ℝ) 1) : cext Q τ = Q τ := by
  simp only [cext, e24p01, Set.projIcc_val]

theorem lip_cext (M : ExtMetric (Fin d → ℝ)) {L : ℝ} (hL : 0 ≤ L) {Q : SCurve d}
    (h : ∀ τ τ' : Icc (0 : ℝ) 1, M (Q τ, Q τ') ≤ ENNReal.ofReal (L * dist τ τ')) :
    LipschitzOnWith (Real.toNNReal L) (M.pt ∘ cext Q) (Icc 0 1) := by
  intro s hs t ht
  change M (cext Q s, cext Q t) ≤ _
  rw [cext_mem Q hs, cext_mem Q ht]
  refine (h _ _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hL, Subtype.dist_eq, edist_dist]
  rfl

theorem len_cext_le (M : ExtMetric (Fin d → ℝ)) {L : ℝ} (hL : 0 ≤ L) {Q : SCurve d}
    (h : ∀ τ τ' : Icc (0 : ℝ) 1, M (Q τ, Q τ') ≤ ENNReal.ofReal (L * dist τ τ'))
    {s t : ℝ} (hs : 0 ≤ s) (_hst : s ≤ t) (ht : t ≤ 1) :
    M.len (cext Q) s t ≤ ENNReal.ofReal (L * (t - s)) := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
  have hv := ((lip_cext M hL h).mono hsub).comp_eVariationOn_le (g := id) (s := Icc s t)
    (mapsTo_id _)
  have e : M.len (cext Q) s t = eVariationOn ((M.pt ∘ cext Q) ∘ id) (Icc s t) := rfl
  rw [e]
  refine hv.trans (le_of_eq ?_)
  rw [eVariationOn_id_Icc, ENNReal.ofReal_mul hL]
  rfl

/-- A code gives a literal arm of duration `1`. -/
theorem exists_rectArm_of_sArmCode (M : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r L : ℝ}
    {Q : SCurve d} (hQ : SArmCode (fun x y => M (x, y)) z r L Q) :
    ∃ AD : RectArm M z r, AD.duration = 1 ∧ AD.curve = cext Q ∧
      M.len AD.curve 0 AD.duration ≤ ENNReal.ofReal L := by
  obtain ⟨hL, hlip, hband, h0, h1⟩ := hQ
  have hl := lip_cext M hL hlip
  have hlen : M.len (cext Q) 0 1 ≤ ENNReal.ofReal L := by
    have := len_cext_le M hL hlip le_rfl zero_le_one le_rfl
    rwa [sub_zero, mul_one] at this
  refine ⟨{ duration := 1
            duration_pos := one_pos
            curve := cext Q
            metric_curve := ⟨zero_le_one, hl.continuousOn⟩
            euclidean_continuous :=
              (Q.continuous.comp (continuous_projIcc (h := zero_le_one))).continuousOn
            contained := fun t ht => by rw [cext_mem Q ht]; exact hband _
            inner := by rw [cext_mem Q (left_mem_Icc.2 zero_le_one)]; exact h0
            outer := by rw [cext_mem Q (right_mem_Icc.2 zero_le_one)]; exact h1
            finite_length := hlen.trans_lt ENNReal.ofReal_lt_top }, rfl, rfl, hlen⟩

/-- Every arm of an lsc metric has an arclength code with the same length and values. -/
theorem exists_sArmCode_of_rectArm (M : LSCMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (AD : RectArm M.toExtMetric z r) :
    ∃ (L : ℝ) (Q : SCurve d), SArmCode (fun x y => M.toExtMetric (x, y)) z r L Q ∧
      ENNReal.ofReal L = M.toExtMetric.len AD.curve 0 AD.duration ∧
      ∀ τ, ∃ t ∈ Icc (0 : ℝ) AD.duration, Q τ = AD.curve t := by
  obtain ⟨A', hdur, hlen, hvals, hunit⟩ := RectArm.exists_arclength M hr AD
  have hΛpos : 0 < A'.duration := A'.duration_pos
  have hmem : ∀ τ : Icc (0 : ℝ) 1, A'.duration * (τ : ℝ) ∈ Icc (0 : ℝ) A'.duration := fun τ =>
    ⟨mul_nonneg hΛpos.le τ.2.1, by nlinarith [τ.2.2, τ.2.1]⟩
  let Q : SCurve d := ⟨fun τ => A'.curve (A'.duration * (τ : ℝ)),
    A'.euclidean_continuous.comp_continuous (continuous_const.mul continuous_subtype_val) hmem⟩
  have hQ : ∀ τ, Q τ = A'.curve (A'.duration * (τ : ℝ)) := fun _ => rfl
  refine ⟨A'.duration, Q, ⟨hΛpos.le, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have key : ∀ a b : Icc (0 : ℝ) 1, (a : ℝ) ≤ b →
        M.toExtMetric (Q a, Q b) ≤ ENNReal.ofReal (A'.duration * dist a b) := by
      intro a b hab
      have hab' : A'.duration * (a : ℝ) ≤ A'.duration * b :=
        mul_le_mul_of_nonneg_left hab hΛpos.le
      have hle := M.toExtMetric.le_len A'.curve hab'
      rw [hunit _ (hmem a) _ (hmem b) hab'] at hle
      rw [hQ, hQ]
      refine hle.trans (le_of_eq ?_)
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
      ring_nf
    intro τ τ'
    rcases le_total (τ : ℝ) τ' with h | h
    · exact key τ τ' h
    · show M.toExtMetric (Q τ, Q τ') ≤ _
      rw [M.toExtMetric.comm, dist_comm]
      exact key τ' τ h
  · intro τ
    exact A'.contained (hmem τ)
  · rw [hQ]
    change ‖A'.curve (A'.duration * 0) - z‖ = r
    rw [mul_zero]
    exact A'.inner
  · rw [hQ]
    change ‖A'.curve (A'.duration * 1) - z‖ = 2 * r
    rw [mul_one]
    exact A'.outer
  · rw [hdur]
    exact ENNReal.ofReal_toReal AD.finite_length.ne
  · intro τ
    exact hvals _ (hmem τ)

/-- An actual connector of an lsc metric lies in some exhaustion set and bounds the constrained
cost there. -/
theorem exists_wcs_le_of_connector (M : LSCMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) {x y : Fin d → ℝ} {c : ℝ≥0∞}
    (h : ActualConnector M.toExtMetric z r x y c) :
    ∃ j, x ∈ workingExhaustion z r j ∧ y ∈ workingExhaustion z r j ∧
      wcs (fun u v => M.toExtMetric (u, v)) z r j x y ≤ c := by
  obtain ⟨σ, a, b, hσ, h0, h1, hV, hlen⟩ := h
  have hcont : ContinuousOn σ (Icc a b) :=
    continuousOn_ambient_of_bounded M hσ.2 (x := z) (R := 3 * r) (fun t ht => by
      rw [dist_eq_norm]
      exact (hV ht).2.le)
  have hcpt : IsCompact (σ '' Icc a b) := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨j, hj⟩ := exists_workingExhaustion z hr _ hcpt (image_subset_iff.2 hV)
  have hab := hσ.1
  refine ⟨j, h0 ▸ hj ⟨a, left_mem_Icc.2 hab, rfl⟩, h1 ▸ hj ⟨b, right_mem_Icc.2 hab, rfl⟩, ?_⟩
  unfold wcs
  rw [csi_eq_internalEDist, ← h0, ← h1]
  refine (internalEDist_le_curveLength hab hσ.2 ?_).trans hlen
  intro t ht
  exact ⟨σ t, hj ⟨t, ht, rfl⟩, rfl⟩

/-- A constrained cost `≤ c` gives an actual connector of cost `2c`. -/
theorem connector_of_wcs_le (M : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {j : ℕ} {x y : Fin d → ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hx : x ∈ workingAnnulus z r)
    (h : wcs (fun u v => M (u, v)) z r j x y ≤ c) :
    ActualConnector M z r x y (2 * c) := by
  unfold wcs at h
  rw [csi_eq_internalEDist] at h
  rcases eq_or_ne c 0 with h0 | h0
  · subst h0
    have hxy : M (x, y) = 0 := le_antisymm ((edist_le_internalEDist _ _ _).trans h) bot_le
    have hxy' := (M.eq_zero_iff x y).mp hxy
    subst hxy'
    refine ⟨fun _ => x, 0, 0, ⟨le_rfl, continuousOn_const⟩, rfl, rfl, fun _ _ => hx, ?_⟩
    have e : M.len (fun _ => x) 0 0 = 0 :=
      eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl)
    rw [e]
    exact bot_le
  · have hlt : internalEDist (M.pt '' workingExhaustion z r j) (M.pt x) (M.pt y) < c + c :=
      h.trans_lt (ENNReal.lt_add_right hc h0)
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlt
    refine ⟨M.val ∘ γ.1.extend, 0, 1, ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩,
      congrArg M.val γ.1.extend_zero, congrArg M.val γ.1.extend_one, ?_, ?_⟩
    · intro t ht
      have hm := γ.2 ⟨t, ht⟩
      obtain ⟨w, hw, he⟩ := hm
      have e1 : γ.1.extend t = γ.1 ⟨t, ht⟩ := Path.extend_apply _ ht
      change M.val (γ.1.extend t) ∈ workingAnnulus z r
      rw [e1, ← he]
      exact workingExhaustion_subset z hr j hw
    · rw [two_mul]
      exact hγ.le

/-- **A nonsingular point of the open annulus** has, for a length metric with bounded balls, a
finite constrained distance to a different point of some exhaustion set. -/
theorem exists_local_finite_of_nonsingular (M : LSCMetric (Fin d → ℝ))
    (hL : M.toExtMetric.IsLength)
    (hballs : ∀ (x : Fin d → ℝ) (R : ℝ≥0∞), R < ⊤ →
      Bornology.IsBounded {y | M.toExtMetric (x, y) ≤ R})
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {q : Fin d → ℝ} (hq : q ∈ workingAnnulus z r)
    (hns : M.toExtMetric.Nonsingular q) :
    ∃ j, ∃ y ∈ workingExhaustion z r j, y ≠ q ∧
      wcs (fun u v => M.toExtMetric (u, v)) z r j q y < ⊤ := by
  obtain ⟨y0, hy0, hfin⟩ := hns
  set E := M.toExtMetric with hEdef
  have hB : E (q, y0) < E (q, y0) + 1 := ENNReal.lt_add_right hfin.ne one_ne_zero
  obtain ⟨P, hPc, hP0, hP1, hPlen⟩ := S13.exists_curve_len_lt E hL hB
  have hlenfin : E.len P 0 1 < ⊤ :=
    hPlen.trans (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.one_lt_top⟩)
  have hmono : ∀ {s t : ℝ}, 0 ≤ s → t ≤ 1 → E.len P s t ≤ E.len P 0 1 := by
    intro s t hs ht
    exact eVariationOn.mono _ (Icc_subset_Icc hs ht)
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, dist (P t) q ≤ R := by
    obtain ⟨R, hR⟩ := (hballs q (E.len P 0 1) hlenfin).subset_closedBall q
    refine ⟨R, fun t ht => Metric.mem_closedBall.1 (hR ?_)⟩
    change E (q, P t) ≤ E.len P 0 1
    have h1 := E.le_len P ht.1
    rw [hP0] at h1
    exact h1.trans (hmono le_rfl ht.2)
  have hPe : ContinuousOn P (Icc 0 1) := continuousOn_ambient_of_bounded M hPc.2 hR
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (isOpen_workingAnnulus z r) q hq
  have hcb : Metric.closedBall q (η / 2) ⊆ workingAnnulus z r :=
    (Metric.closedBall_subset_ball (half_lt_self hη)).trans hball
  obtain ⟨j, hj⟩ := exists_workingExhaustion z hr _ (isCompact_closedBall q (η / 2)) hcb
  set T : Set ℝ := Icc 0 1 ∩ P ⁻¹' {q} with hT
  have hTc : IsClosed T := hPe.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hTne : T.Nonempty := ⟨0, left_mem_Icc.2 zero_le_one, hP0⟩
  have hTbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set s := sSup T with hs
  have hsT : s ∈ T := hTc.csSup_mem hTne hTbdd
  have hPs : P s = q := hsT.2
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne hsT.1.2 fun h => hy0 ?_
    rw [← hP1, ← h, hPs]
  obtain ⟨δ, hδ, hδP⟩ := Metric.continuousWithinAt_iff.mp (hPe s hsT.1) (η / 2) (half_pos hη)
  set t1 := min 1 (s + δ / 2) with ht1def
  have hst1 : s < t1 := lt_min hs1 (by linarith)
  have ht1 : t1 ∈ Icc (0 : ℝ) 1 := ⟨hsT.1.1.trans hst1.le, min_le_left _ _⟩
  have hseg : ∀ t ∈ Icc s t1, P t ∈ workingExhaustion z r j := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hsT.1.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have hd : dist t s < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, min_le_right 1 (s + δ / 2)]
    have h1 := hδP htI hd
    rw [hPs] at h1
    exact hj (Metric.mem_closedBall.2 h1.le)
  refine ⟨j, P t1, hseg t1 ⟨hst1.le, le_rfl⟩, fun h => ?_, ?_⟩
  · have : t1 ≤ s := le_csSup hTbdd ⟨ht1, h⟩
    linarith
  · unfold wcs
    rw [csi_eq_internalEDist]
    have h1 : internalEDist (E.pt '' workingExhaustion z r j) ((E.pt ∘ P) s) ((E.pt ∘ P) t1) ≤
        curveLength (E.pt ∘ P) s t1 :=
      internalEDist_le_curveLength hst1.le (hPc.2.mono (Icc_subset_Icc hsT.1.1 ht1.2))
        (fun t ht => ⟨P t, hseg t ht, rfl⟩)
    have e : (E.pt ∘ P) s = E.pt q := by simp only [Function.comp_apply, hPs]
    rw [e] at h1
    exact h1.trans_lt ((hmono hsT.1.1 ht1.2).trans_lt hlenfin)

/-- **(S')**: literal mixed success gives the code-level test at the same constants. -/
theorem strongTest_of_mixedSuccess (D E : LSCMetric (Fin d → ℝ))
    (hEL : E.toExtMetric.IsLength)
    (hEb : ∀ (x : Fin d → ℝ) (R : ℝ≥0∞), R < ⊤ →
      Bornology.IsBounded {y | E.toExtMetric (x, y) ≤ R})
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {ε A : ℝ}
    (h : MixedSuccess D.toExtMetric E.toExtMetric ε A 3 z r) :
    StrongTest (fun x y => D.toExtMetric (x, y)) (fun x y => E.toExtMetric (x, y)) z r ε A := by
  refine ⟨fun LD QD LE QE hD hE => ?_, fun LD QD hD => ?_⟩
  · obtain ⟨AD, hADd, hADc, hADl⟩ := exists_rectArm_of_sArmCode D.toExtMetric hD
    obtain ⟨AE, hAEd, hAEc, hAEl⟩ := exists_rectArm_of_sArmCode E.toExtMetric hE
    obtain ⟨u, hu, v, hv, hc⟩ := h.1 AD AE
    rw [hADd] at hu
    rw [hAEd] at hv
    obtain ⟨j, -, -, hj⟩ := exists_wcs_le_of_connector E hr hc
    refine ⟨j, ⟨u, hu⟩, ⟨v, hv⟩, ?_⟩
    rw [hADc, cext_mem QD hu, hAEc, cext_mem QE hv] at hj
    refine hj.trans ?_
    rw [hADc] at hADl
    rw [hAEc] at hAEl
    gcongr
  · obtain ⟨AD, hADd, hADc, hADl⟩ := exists_rectArm_of_sArmCode D.toExtMetric hD
    obtain ⟨q, hq, -, u, hu, hc⟩ := h.2 AD
    rw [hADd] at hu
    obtain ⟨j, hqj, -, hj⟩ := exists_wcs_le_of_connector E hr hc
    have hqW : q ∈ workingAnnulus z r := workingExhaustion_subset z hr j hqj
    obtain ⟨j', y, hy, hyq, hfin⟩ := exists_local_finite_of_nonsingular E hEL hEb hr hqW hq
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin.ne
    have hpos : 0 < ‖y - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hyq)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨j, j', n, N, q, hqj, y, hy, ⟨u, hu⟩, hn.le, hN.le, ?_⟩
    rw [hADc, cext_mem QD hu] at hj
    refine hj.trans ?_
    rw [hADc] at hADl
    gcongr

theorem two_mul_ofReal_half (x : ℝ) : 2 * ENNReal.ofReal (x / 2) = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- **(I')**: the code-level test at `(ε/2, A/2)` gives literal mixed success at `(ε, A)`. -/
theorem mixedSuccess_of_strongTest (D E : LSCMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) {ε A : ℝ}
    (h : StrongTest (fun x y => D.toExtMetric (x, y)) (fun x y => E.toExtMetric (x, y)) z r
      (ε / 2) (A / 2)) :
    MixedSuccess D.toExtMetric E.toExtMetric ε A 3 z r := by
  have hband := testBand_subset_workingAnnulus z hr
  refine ⟨fun AD AE => ?_, fun AD => ?_⟩
  · obtain ⟨LD, QD, hQD, hLD, hvD⟩ := exists_sArmCode_of_rectArm D hr AD
    obtain ⟨LE, QE, hQE, hLE, hvE⟩ := exists_sArmCode_of_rectArm E hr AE
    obtain ⟨j, u, v, hj⟩ := h.1 LD QD LE QE hQD hQE
    obtain ⟨tu, htu, hu⟩ := hvD u
    obtain ⟨tv, htv, hv⟩ := hvE v
    refine ⟨tu, htu, tv, htv, ?_⟩
    have hx : QE v ∈ workingAnnulus z r := hband (by rw [hv]; exact AE.contained htv)
    have hc := connector_of_wcs_le E.toExtMetric hr (by finiteness) hx hj
    rw [hu, hv] at hc
    refine hc.mono_cost (le_of_eq ?_)
    rw [hLD, hLE, mul_add, ← mul_assoc, ← mul_assoc, two_mul_ofReal_half, two_mul_ofReal_half]
  · obtain ⟨LD, QD, hQD, hLD, hvD⟩ := exists_sArmCode_of_rectArm D hr AD
    obtain ⟨j, j', n, N, q, hq, y, hy, u, hn, hN, hj⟩ := h.2 LD QD hQD
    obtain ⟨tu, htu, hu⟩ := hvD u
    have hqW := workingExhaustion_subset z hr j hq
    refine ⟨q, ⟨y, fun hyq => ?_, ?_⟩, hqW.2.le, tu, htu, ?_⟩
    · rw [hyq, sub_self, norm_zero] at hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · unfold wcs at hN
      rw [csi_eq_internalEDist] at hN
      exact ((edist_le_internalEDist _ _ _).trans hN).trans_lt (ENNReal.natCast_lt_top N)
    · have hc := connector_of_wcs_le E.toExtMetric hr (by finiteness) hqW hj
      rw [hu] at hc
      refine hc.mono_cost (le_of_eq ?_)
      rw [hLD, ← mul_assoc, two_mul_ofReal_half]

/-- Arm codes transfer between metrics with the same internal distances on the working
annulus. -/
theorem sArmCode_transfer {A A' : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (h : E24SameInternal A A' (workingAnnulus z r)) {L : ℝ} {Q : SCurve d}
    (hQ : SArmCode (fun x y => A (x, y)) z r L Q) : SArmCode (fun x y => A' (x, y)) z r L Q := by
  obtain ⟨hL, hlip, hband, h0, h1⟩ := hQ
  refine ⟨hL, ?_, hband, h0, h1⟩
  have hl := lip_cext A hL hlip
  have key : ∀ τ τ' : Icc (0 : ℝ) 1, (τ : ℝ) ≤ τ' →
      A' (Q τ, Q τ') ≤ ENNReal.ofReal (L * dist τ τ') := by
    intro τ τ' hle
    have hsub : Icc (τ : ℝ) τ' ⊆ Icc 0 1 := Icc_subset_Icc τ.2.1 τ'.2.2
    have h1 := e24_dist_le_curveLength h hle (hl.continuousOn.mono hsub) (fun t ht =>
      testBand_subset_workingAnnulus z hr (by rw [cext_mem Q (hsub ht)]; exact hband _))
    rw [cext_coe, cext_coe] at h1
    refine h1.trans ((len_cext_le A hL hlip τ.2.1 hle τ'.2.2).trans (le_of_eq ?_))
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    ring_nf
  intro τ τ'
  rcases le_total (τ : ℝ) τ' with hle | hle
  · exact key τ τ' hle
  · show A' (Q τ, Q τ') ≤ _
    rw [A'.comm, dist_comm]
    exact key τ' τ hle

theorem wcs_congr {A A' : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (h : E24SameInternal A A' (workingAnnulus z r)) (j : ℕ) (x y : Fin d → ℝ) :
    wcs (fun u v => A' (u, v)) z r j x y = wcs (fun u v => A (u, v)) z r j x y := by
  unfold wcs
  rw [csi_eq_internalEDist, csi_eq_internalEDist]
  exact e24_internal_eq_of_sameInternal (workingExhaustion_subset z hr j) h x y

/-- **The test depends only on the internal metrics on the working annulus.** -/
theorem strongTest_congr {D D' E E' : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hD : E24SameInternal D D' (workingAnnulus z r))
    (hE : E24SameInternal E E' (workingAnnulus z r)) {ε A : ℝ}
    (h : StrongTest (fun x y => D (x, y)) (fun x y => E (x, y)) z r ε A) :
    StrongTest (fun x y => D' (x, y)) (fun x y => E' (x, y)) z r ε A := by
  refine ⟨fun LD QD LE QE hQD hQE => ?_, fun LD QD hQD => ?_⟩
  · obtain ⟨j, u, v, hj⟩ := h.1 LD QD LE QE (sArmCode_transfer hr hD.symm hQD)
      (sArmCode_transfer hr hE.symm hQE)
    exact ⟨j, u, v, by rw [wcs_congr hr hE]; exact hj⟩
  · obtain ⟨j, j', n, N, q, hq, y, hy, u, hn, hN, hj⟩ := h.2 LD QD (sArmCode_transfer hr hD.symm hQD)
    exact ⟨j, j', n, N, q, hq, y, hy, u, hn, by rw [wcs_congr hr hE]; exact hN,
      by rw [wcs_congr hr hE]; exact hj⟩

/-! ## Measurability (Lemmas A.2, A.4, A.8) -/

section Measurability

attribute [local instance] epigraphBorel

local instance sCurveMeas : MeasurableSpace (SCurve d) := borel _
local instance sCurveBorel : BorelSpace (SCurve d) := ⟨rfl⟩

/-- Two A.4 metric codes. -/
abbrev SCodes (d : ℕ) :=
  Appendix.EpigraphFun (Space d × Space d) × Appendix.EpigraphFun (Space d × Space d)

/-- The first code read in coordinates. -/
def evS1 (c : SCodes d) (x y : Fin d → ℝ) : ℝ≥0∞ := c.1 (coordEquiv d x, coordEquiv d y)

/-- The second code read in coordinates. -/
def evS2 (c : SCodes d) (x y : Fin d → ℝ) : ℝ≥0∞ := c.2 (coordEquiv d x, coordEquiv d y)

theorem lsc_evS1 :
    LowerSemicontinuous (fun p : SCodes d × ((Fin d → ℝ) × (Fin d → ℝ)) => evS1 p.1 p.2.1 p.2.2) := by
  have hc : Continuous (fun p : SCodes d × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      (p.1.1, (coordEquiv d p.2.1, coordEquiv d p.2.2))) :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_coordEquiv d).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_coordEquiv d).comp (continuous_snd.comp continuous_snd)))
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc

theorem lsc_evS2 :
    LowerSemicontinuous (fun p : SCodes d × ((Fin d → ℝ) × (Fin d → ℝ)) => evS2 p.1 p.2.1 p.2.2) := by
  have hc : Continuous (fun p : SCodes d × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      (p.1.2, (coordEquiv d p.2.1, coordEquiv d p.2.2))) :=
    (continuous_snd.comp continuous_fst).prodMk
      (((continuous_coordEquiv d).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_coordEquiv d).comp (continuous_snd.comp continuous_snd)))
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp hc

variable {P : Type*} [TopologicalSpace P]

/-- Arm codes form a closed set. -/
theorem isClosed_sArmCode (F : P → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hF : LowerSemicontinuous (fun q : P × ((Fin d → ℝ) × (Fin d → ℝ)) => F q.1 q.2.1 q.2.2))
    (L : P → ℝ) (hL : Continuous L) (Q : P → SCurve d) (hQ : Continuous Q)
    (z : Fin d → ℝ) (r : ℝ) :
    IsClosed {p | SArmCode (F p) z r (L p) (Q p)} := by
  have hev : ∀ τ : Icc (0 : ℝ) 1, Continuous (fun p => Q p τ) := fun τ =>
    (continuous_eval_const τ).comp hQ
  have h1 : IsClosed {p | 0 ≤ L p} := isClosed_le continuous_const hL
  have h2 : IsClosed {p | ∀ τ τ' : Icc (0 : ℝ) 1,
      F p (Q p τ) (Q p τ') ≤ ENNReal.ofReal (L p * dist τ τ')} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun τ => ?_
    rw [ofPred_forall]
    refine isClosed_iInter fun τ' => ?_
    have hc : Continuous (fun p : P => (p, (Q p τ, Q p τ'))) :=
      continuous_id.prodMk ((hev τ).prodMk (hev τ'))
    exact e24_isClosed_lsc_le (hF.comp hc)
      (ENNReal.continuous_ofReal.comp (hL.mul continuous_const))
  have h3 : IsClosed {p | ∀ τ, Q p τ ∈ testBand z r} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun τ => (isClosed_testBand z r).preimage (hev τ)
  have h4 : IsClosed {p | ‖Q p i0 - z‖ = r} :=
    isClosed_eq (continuous_norm.comp ((hev i0).sub continuous_const)) continuous_const
  have h5 : IsClosed {p | ‖Q p i1 - z‖ = 2 * r} :=
    isClosed_eq (continuous_norm.comp ((hev i1).sub continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- The pair clause at a fixed exhaustion index is closed. -/
theorem isClosed_sConn1_j (F : P → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hF : LowerSemicontinuous (fun q : P × ((Fin d → ℝ) × (Fin d → ℝ)) => F q.1 q.2.1 q.2.2))
    (QD QE : P → SCurve d) (hQD : Continuous QD) (hQE : Continuous QE)
    (c : P → ℝ≥0∞) (hc : Continuous c) (z : Fin d → ℝ) (r : ℝ) (j : ℕ) :
    IsClosed {p | ∃ u v : Icc (0 : ℝ) 1, wcs (F p) z r j (QE p v) (QD p u) ≤ c p} := by
  have hcs := Appendix.lowerSemicontinuous_constrainedSpeedInf F hF (isCompact_wex z r j)
  have hmap : Continuous (fun w : P × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
      (w.1, (QE w.1 w.2.2, QD w.1 w.2.1))) :=
    continuous_fst.prodMk ((Continuous.eval (hQE.comp continuous_fst)
      (continuous_snd.comp continuous_snd)).prodMk
      (Continuous.eval (hQD.comp continuous_fst) (continuous_fst.comp continuous_snd)))
  have h0 := hcs.comp hmap
  have hf : LowerSemicontinuous (fun w : P × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) =>
      wcs (F w.1) z r j (QE w.1 w.2.2) (QD w.1 w.2.1)) := by
    unfold wcs
    simp only [Function.comp_def] at h0
    exact h0
  have hg : Continuous (fun w : P × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) => c w.1) :=
    hc.comp continuous_fst
  have hSc : IsClosed {w : P × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) |
      wcs (F w.1) z r j (QE w.1 w.2.2) (QD w.1 w.2.1) ≤ c w.1} := e24_isClosed_lsc_le hf hg
  have himg := isClosedMap_fst_of_compactSpace _ hSc
  have e : {p | ∃ u v : Icc (0 : ℝ) 1, wcs (F p) z r j (QE p v) (QD p u) ≤ c p} =
      Prod.fst '' {w : P × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) |
        wcs (F w.1) z r j (QE w.1 w.2.2) (QD w.1 w.2.1) ≤ c w.1} := by
    ext p
    constructor
    · rintro ⟨u, v, h⟩
      exact ⟨(p, (u, v)), h, rfl⟩
    · rintro ⟨⟨p', u, v⟩, h, rfl⟩
      exact ⟨u, v, h⟩
  rw [e]
  exact himg

/-- The seed clause at fixed indices is closed. -/
theorem isClosed_sConn2_j (F : P → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hF : LowerSemicontinuous (fun q : P × ((Fin d → ℝ) × (Fin d → ℝ)) => F q.1 q.2.1 q.2.2))
    (QD : P → SCurve d) (hQD : Continuous QD)
    (c : P → ℝ≥0∞) (hc : Continuous c) (z : Fin d → ℝ) (r : ℝ) (j j' n N : ℕ) :
    IsClosed {p | ∃ q ∈ workingExhaustion z r j, ∃ y ∈ workingExhaustion z r j',
      ∃ u : Icc (0 : ℝ) 1, 1 / ((n : ℝ) + 1) ≤ ‖y - q‖ ∧ wcs (F p) z r j' q y ≤ N ∧
        wcs (F p) z r j q (QD p u) ≤ c p} := by
  have : CompactSpace (workingExhaustion z r j) :=
    isCompact_iff_compactSpace.mp (isCompact_wex z r j)
  have : CompactSpace (workingExhaustion z r j') :=
    isCompact_iff_compactSpace.mp (isCompact_wex z r j')
  have hcs := Appendix.lowerSemicontinuous_constrainedSpeedInf F hF (isCompact_wex z r j)
  have hcs' := Appendix.lowerSemicontinuous_constrainedSpeedInf F hF (isCompact_wex z r j')
  have hq : Continuous (fun w : P × (workingExhaustion z r j × workingExhaustion z r j' ×
      Icc (0 : ℝ) 1) => (w.2.1 : Fin d → ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun w : P × (workingExhaustion z r j × workingExhaustion z r j' ×
      Icc (0 : ℝ) 1) => (w.2.2.1 : Fin d → ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hQu : Continuous (fun w : P × (workingExhaustion z r j × workingExhaustion z r j' ×
      Icc (0 : ℝ) 1) => QD w.1 w.2.2.2) :=
    Continuous.eval (hQD.comp continuous_fst)
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hS1 : IsClosed {w : P × (workingExhaustion z r j × workingExhaustion z r j' ×
      Icc (0 : ℝ) 1) | 1 / ((n : ℝ) + 1) ≤ ‖(w.2.2.1 : Fin d → ℝ) - w.2.1‖} :=
    isClosed_le continuous_const (continuous_norm.comp (hy.sub hq))
  have h20 := hcs'.comp (continuous_fst.prodMk (hq.prodMk hy))
  have hf2 : LowerSemicontinuous (fun w : P × (workingExhaustion z r j ×
      workingExhaustion z r j' × Icc (0 : ℝ) 1) => wcs (F w.1) z r j' w.2.1 w.2.2.1) := by
    unfold wcs
    simp only [Function.comp_def] at h20
    exact h20
  have hS2 : IsClosed {w : P × (workingExhaustion z r j × workingExhaustion z r j' ×
      Icc (0 : ℝ) 1) | wcs (F w.1) z r j' w.2.1 w.2.2.1 ≤ N} :=
    e24_isClosed_lsc_le hf2 continuous_const
  have h30 := hcs.comp (continuous_fst.prodMk (hq.prodMk hQu))
  have hf3 : LowerSemicontinuous (fun w : P × (workingExhaustion z r j ×
      workingExhaustion z r j' × Icc (0 : ℝ) 1) => wcs (F w.1) z r j w.2.1 (QD w.1 w.2.2.2)) := by
    unfold wcs
    simp only [Function.comp_def] at h30
    exact h30
  have hS3 : IsClosed {w : P × (workingExhaustion z r j × workingExhaustion z r j' ×
      Icc (0 : ℝ) 1) | wcs (F w.1) z r j w.2.1 (QD w.1 w.2.2.2) ≤ c w.1} :=
    e24_isClosed_lsc_le hf3 (hc.comp continuous_fst)
  have himg := isClosedMap_fst_of_compactSpace _ (hS1.inter (hS2.inter hS3))
  have e : {p | ∃ q ∈ workingExhaustion z r j, ∃ y ∈ workingExhaustion z r j',
      ∃ u : Icc (0 : ℝ) 1, 1 / ((n : ℝ) + 1) ≤ ‖y - q‖ ∧ wcs (F p) z r j' q y ≤ N ∧
        wcs (F p) z r j q (QD p u) ≤ c p} =
      Prod.fst '' ({w : P × (workingExhaustion z r j × workingExhaustion z r j' ×
        Icc (0 : ℝ) 1) | 1 / ((n : ℝ) + 1) ≤ ‖(w.2.2.1 : Fin d → ℝ) - w.2.1‖} ∩
        ({w | wcs (F w.1) z r j' w.2.1 w.2.2.1 ≤ N} ∩
          {w | wcs (F w.1) z r j w.2.1 (QD w.1 w.2.2.2) ≤ c w.1})) := by
    ext p
    constructor
    · rintro ⟨q, hqm, y, hym, u, h1, h2, h3⟩
      exact ⟨(p, (⟨q, hqm⟩, ⟨y, hym⟩, u)), ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨⟨p', ⟨q, hqm⟩, ⟨y, hym⟩, u⟩, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨q, hqm, y, hym, u, h1, h2, h3⟩
  rw [e]
  exact himg

theorem continuous_cost (a b : ℝ) :
    Continuous (fun x : ℝ × ℝ => ENNReal.ofReal a * ENNReal.ofReal x.1 +
      ENNReal.ofReal b * ENNReal.ofReal x.2) :=
  ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (ENNReal.continuous_ofReal.comp continuous_fst)).add
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (ENNReal.continuous_ofReal.comp continuous_snd))

/-- The pair-clause data. -/
abbrev SData1 (d : ℕ) := ℝ × SCurve d × ℝ × SCurve d

/-- The seed-clause data. -/
abbrev SData2 (d : ℕ) := ℝ × SCurve d

local instance sData1Polish : PolishSpace (SData1 d) :=
  @instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace _ _ inferInstance inferInstance

local instance sData2Polish : PolishSpace (SData2 d) :=
  @instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace _ _ inferInstance inferInstance

theorem lsc_evS1_comp {X : Type*} [TopologicalSpace X] {g : X → SCodes d} (hg : Continuous g) :
    LowerSemicontinuous (fun q : X × ((Fin d → ℝ) × (Fin d → ℝ)) => evS1 (g q.1) q.2.1 q.2.2) := by
  have h0 := lsc_evS1.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  simp only [Function.comp_def] at h0
  exact h0

theorem lsc_evS2_comp {X : Type*} [TopologicalSpace X] {g : X → SCodes d} (hg : Continuous g) :
    LowerSemicontinuous (fun q : X × ((Fin d → ℝ) × (Fin d → ℝ)) => evS2 (g q.1) q.2.1 q.2.2) := by
  have h0 := lsc_evS2.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  simp only [Function.comp_def] at h0
  exact h0

/-- The pair-clause failures form a Borel set of codes × arm codes. -/
theorem measurableSet_sFail1 (z : Fin d → ℝ) (r ε A : ℝ) :
    MeasurableSet {w : SCodes d × SData1 d |
      SArmCode (evS1 w.1) z r w.2.1 w.2.2.1 ∧ SArmCode (evS2 w.1) z r w.2.2.2.1 w.2.2.2.2 ∧
        ¬ SConn1 (evS2 w.1) z r ε A w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2} := by
  have hFD := lsc_evS1_comp (X := SCodes d × SData1 d) continuous_fst
  have hFE := lsc_evS2_comp (X := SCodes d × SData1 d) continuous_fst
  have hLD : Continuous (fun w : SCodes d × SData1 d => w.2.1) := continuous_fst.comp continuous_snd
  have hQD : Continuous (fun w : SCodes d × SData1 d => w.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hLE : Continuous (fun w : SCodes d × SData1 d => w.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hQE : Continuous (fun w : SCodes d × SData1 d => w.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hA1 := isClosed_sArmCode (fun w => evS1 w.1) hFD _ hLD _ hQD z r
  have hA2 := isClosed_sArmCode (fun w => evS2 w.1) hFE _ hLE _ hQE z r
  have hcost : Continuous (fun w : SCodes d × SData1 d => ENNReal.ofReal ε * ENNReal.ofReal w.2.2.2.1 +
      ENNReal.ofReal A * ENNReal.ofReal w.2.1) :=
    (continuous_cost ε A).comp (hLE.prodMk hLD)
  have hC : MeasurableSet {w : SCodes d × SData1 d |
      SConn1 (evS2 w.1) z r ε A w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2} := by
    have e : {w : SCodes d × SData1 d |
        SConn1 (evS2 w.1) z r ε A w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2} =
        ⋃ j : ℕ, {w : SCodes d × SData1 d | ∃ u v : Icc (0 : ℝ) 1,
          wcs (evS2 w.1) z r j (w.2.2.2.2 v) (w.2.2.1 u) ≤
            ENNReal.ofReal ε * ENNReal.ofReal w.2.2.2.1 + ENNReal.ofReal A * ENNReal.ofReal w.2.1} := by
      ext w
      simp only [SConn1, mem_ofPred_eq, mem_iUnion]
    have hcl : ∀ j : ℕ, IsClosed {w : SCodes d × SData1 d | ∃ u v : Icc (0 : ℝ) 1,
          wcs (evS2 w.1) z r j (w.2.2.2.2 v) (w.2.2.1 u) ≤
            ENNReal.ofReal ε * ENNReal.ofReal w.2.2.2.1 + ENNReal.ofReal A * ENNReal.ofReal w.2.1} :=
      fun j => by
        have h := isClosed_sConn1_j (P := SCodes d × SData1 d) (fun w => evS2 w.1) hFE
          (fun w => w.2.2.1) (fun w => w.2.2.2.2) hQD hQE _ hcost z r j
        beta_reduce at h
        exact h
    have hom : OpensMeasurableSpace (SCodes d × SData1 d) := inferInstance
    rw [e]
    exact MeasurableSet.iUnion fun j => (hcl j).measurableSet
  exact hA1.measurableSet.inter (hA2.measurableSet.inter hC.compl)

/-- The seed-clause failures form a Borel set of codes × arm codes. -/
theorem measurableSet_sFail2 (z : Fin d → ℝ) (r A : ℝ) :
    MeasurableSet {w : SCodes d × SData2 d |
      SArmCode (evS1 w.1) z r w.2.1 w.2.2 ∧ ¬ SConn2 (evS2 w.1) z r A w.2.1 w.2.2} := by
  have hFD := lsc_evS1_comp (X := SCodes d × SData2 d) continuous_fst
  have hFE := lsc_evS2_comp (X := SCodes d × SData2 d) continuous_fst
  have hLD : Continuous (fun w : SCodes d × SData2 d => w.2.1) := continuous_fst.comp continuous_snd
  have hQD : Continuous (fun w : SCodes d × SData2 d => w.2.2) := continuous_snd.comp continuous_snd
  have hA1 := isClosed_sArmCode (fun w => evS1 w.1) hFD _ hLD _ hQD z r
  have hcost : Continuous (fun w : SCodes d × SData2 d =>
      ENNReal.ofReal A * ENNReal.ofReal w.2.1) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (ENNReal.continuous_ofReal.comp hLD)
  have hC : MeasurableSet {w : SCodes d × SData2 d | SConn2 (evS2 w.1) z r A w.2.1 w.2.2} := by
    have e : {w : SCodes d × SData2 d | SConn2 (evS2 w.1) z r A w.2.1 w.2.2} =
        ⋃ j : ℕ, ⋃ j' : ℕ, ⋃ n : ℕ, ⋃ N : ℕ, {w : SCodes d × SData2 d |
          ∃ q ∈ workingExhaustion z r j, ∃ y ∈ workingExhaustion z r j',
            ∃ u : Icc (0 : ℝ) 1, 1 / ((n : ℝ) + 1) ≤ ‖y - q‖ ∧ wcs (evS2 w.1) z r j' q y ≤ N ∧
              wcs (evS2 w.1) z r j q (w.2.2 u) ≤ ENNReal.ofReal A * ENNReal.ofReal w.2.1} := by
      ext w
      simp only [SConn2, mem_ofPred_eq, mem_iUnion]
    have hcl : ∀ j j' n N : ℕ, IsClosed {w : SCodes d × SData2 d |
          ∃ q ∈ workingExhaustion z r j, ∃ y ∈ workingExhaustion z r j',
            ∃ u : Icc (0 : ℝ) 1, 1 / ((n : ℝ) + 1) ≤ ‖y - q‖ ∧ wcs (evS2 w.1) z r j' q y ≤ N ∧
              wcs (evS2 w.1) z r j q (w.2.2 u) ≤ ENNReal.ofReal A * ENNReal.ofReal w.2.1} :=
      fun j j' n N => by
        have h := isClosed_sConn2_j (P := SCodes d × SData2 d) (fun w => evS2 w.1) hFE
          (fun w => w.2.2) hQD _ hcost z r j j' n N
        beta_reduce at h
        exact h
    rw [e]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun j' =>
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun N => (hcl j j' n N).measurableSet
  exact hA1.measurableSet.inter hC.compl

/-- **The failure of the code-level test is null-measurable** along any measurable map into
A.4's metric codes, under any finite law (Lemma A.8). -/
theorem nullMeasurableSet_strongTest_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (σ : Ω → SCodes d) (hσ : Measurable σ) (z : Fin d → ℝ) (r ε A : ℝ) :
    NullMeasurableSet {ω | ¬ StrongTest (evS1 (σ ω)) (evS2 (σ ω)) z r ε A} μ := by
  set W1 := {w : SCodes d × SData1 d |
      SArmCode (evS1 w.1) z r w.2.1 w.2.2.1 ∧ SArmCode (evS2 w.1) z r w.2.2.2.1 w.2.2.2.2 ∧
        ¬ SConn1 (evS2 w.1) z r ε A w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2} with hW1
  set W2 := {w : SCodes d × SData2 d |
      SArmCode (evS1 w.1) z r w.2.1 w.2.2 ∧ ¬ SConn2 (evS2 w.1) z r A w.2.1 w.2.2} with hW2
  have hset : {ω | ¬ StrongTest (evS1 (σ ω)) (evS2 (σ ω)) z r ε A} =
      σ ⁻¹' (Prod.fst '' W1 ∪ Prod.fst '' W2) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_image]
    constructor
    · intro h
      by_cases h1 : ∀ LD QD LE QE, SArmCode (evS1 (σ ω)) z r LD QD →
          SArmCode (evS2 (σ ω)) z r LE QE → SConn1 (evS2 (σ ω)) z r ε A LD QD LE QE
      · have h2 : ¬ ∀ LD QD, SArmCode (evS1 (σ ω)) z r LD QD → SConn2 (evS2 (σ ω)) z r A LD QD :=
          fun h2 => h ⟨h1, h2⟩
        simp only [not_forall] at h2
        obtain ⟨LD, QD, ha, hc⟩ := h2
        exact Or.inr ⟨(σ ω, (LD, QD)), ⟨ha, hc⟩, rfl⟩
      · simp only [not_forall] at h1
        obtain ⟨LD, QD, LE, QE, ha, hb, hc⟩ := h1
        exact Or.inl ⟨(σ ω, (LD, QD, LE, QE)), ⟨ha, hb, hc⟩, rfl⟩
    · rintro (⟨⟨c, LD, QD, LE, QE⟩, ⟨ha, hb, hc⟩, hcω⟩ | ⟨⟨c, LD, QD⟩, ⟨ha, hc⟩, hcω⟩) hST
      · simp only at hcω
        subst hcω
        exact hc (hST.1 _ _ _ _ ha hb)
      · simp only at hcω
        subst hcω
        exact hc (hST.2 _ _ ha)
  rw [hset]
  have hp1 := ((Appendix.lemmaA8_borel_projection (measurableSet_sFail1 (d := d) z r ε A)).2
    (μ.map σ) inferInstance).1
  have hp2 := ((Appendix.lemmaA8_borel_projection (measurableSet_sFail2 (d := d) z r A)).2
    (μ.map σ) inferInstance).1
  exact (hp1.union hp2).preimage (hσ.quasiMeasurePreserving μ)

end Measurability

end PositiveQMetric.Bridges
