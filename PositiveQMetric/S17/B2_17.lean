import PositiveQMetric.S17.Persistence
import PositiveQMetric.S17.PersistentMenu
import PositiveQMetric.S17.PortMenuCover

/-!
# SV-17.17 (backward prover B2): the insertion routes of the approximants

Lemma 13.25 (second part), paper p. 75, text lines 3983–3989 ("… and Lemma 13.23 to insertion
contacts"); blueprint SV-17.17 ("step 11 to every insertion contact from `K_n`").

`WallCertificate.eventually_valid` (`Persistence.lean`) takes the approximants' insertion
routes as its hypothesis `hins`. Its producers are proved: SV-17.11 (4)
(`RecordedPortMenu.eventually_covers`: every approximating contact has closed-exterior access to a
fixed rational exterior port at cost `< η`), SV-17.11 (5) (`eventually_port_recovery`: recovered
pendant arcs from that exterior port to the interior port, length `< η`, inside the menu
neighbourhood) and SV-17.8 (tree routes between the fixed interior ports). Here they are glued:

* `eventually_insertionRoutes` produces exactly `hins` for the eligible pairs
  `{(x, y) | x ∈ contactIn n, y ∈ contactOut n}` from: eventual exterior accesses for incoming and
  outgoing contacts (two menus), the recovered pendants of both menus, and eventual tree routes
  between their interior ports. The left/right route is the exterior access followed by the
  recovered pendant. Its weighted cost is at most `η` on the exterior access (the weight is `1` off
  the collector) plus `B₊ η` on the pendant (`cert.weight_upper`); `(1 + B₊) η ≤ η₀` gives
  `η₀`.
* `eventually_insertionRoutes_of_menus` is the same statement fed directly by the outputs of
  `RecordedPortMenu.eventually_covers` and `eventually_port_recovery` (`X = Space d`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

section Generic

variable {X : Type*} [MetricSpace X]

/-- An actual path realizing an internal distance below a strict budget. -/
theorem exists_path_of_internalEDist_lt {E : ExtMetric X} {A : Set X} {x y : X} {r : ℝ≥0∞}
    (h : internalEDist (E.pt '' A) (E.pt x) (E.pt y) < r) :
    ∃ γ : Path (E.pt x) (E.pt y), (∀ t, E.val (γ t) ∈ A) ∧ pathLength γ < r := by
  unfold internalEDist at h
  obtain ⟨⟨γ, hγ⟩, hlt⟩ := iInf_lt_iff.mp h
  refine ⟨γ, fun t => ?_, hlt⟩
  obtain ⟨z, hz, hzγ⟩ := hγ t
  have : E.val (γ t) = z := hzγ.symm
  rw [this]
  exact hz

/-- An actual path from a metric-continuous curve with the same length and image. -/
theorem exists_path_of_isCurve {E : ExtMetric X} {F : ℝ → X} (hF : E.IsCurve F 0 1)
    {x y : X} (h0 : F 0 = x) (h1 : F 1 = y) {N : Set X} (hFN : MapsTo F (Icc 0 1) N) :
    ∃ γ : Path (E.pt x) (E.pt y), (∀ t, E.val (γ t) ∈ N) ∧ pathLength γ = E.len F 0 1 := by
  obtain ⟨γ, hlen, hrange⟩ := exists_path_of_curve hF.1 hF.2
  let γ' : Path (E.pt x) (E.pt y) := γ.cast (by rw [← h0]; rfl) (by rw [← h1]; rfl)
  refine ⟨γ', fun t => ?_, ?_⟩
  · obtain ⟨s, hs, hsγ⟩ := hrange (mem_range_self t)
    have : E.val (γ' t) = F s := by
      show E.val (γ t) = F s
      rw [← hsγ]
      rfl
    rw [this]
    exact hFN hs
  · show pathLength γ = _
    rw [hlen]
    rfl

/-- Weighted path length is at most `M` times the length when the weight is at most `M` along
the path. -/
theorem pathWeightedLength_le_mul {E : ExtMetric X} {w : X → ℝ} {M : ℝ} {x y : X}
    (γ : Path (E.pt x) (E.pt y)) (hw : ∀ t, w (E.val (γ t)) ≤ M) :
    HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) γ ≤ ENNReal.ofReal M * pathLength γ := by
  unfold HigherDimLQGMetric.pathWeightedLength pathLength
  refine HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength fun s hs => ?_
  rw [Path.extend_apply γ hs]
  exact hw _

/-- The left (or right) insertion route: exterior access followed by the recovered pendant. -/
theorem exists_side_route (cert : WallCertificate X) {E : ExtMetric X} {Ext N : Set X}
    (hExtUi : Ext ⊆ cert.Ui) (hExtColl : ∀ z ∈ Ext, z ∉ cert.collector) (hNUi : N ⊆ cert.Ui)
    {η : ℝ} (hη : 0 ≤ η) {x q p : X}
    (hacc : internalEDist (E.pt '' Ext) (E.pt x) (E.pt q) < ENNReal.ofReal η)
    {F : ℝ → X} (hF : E.IsCurve F 0 1) (hF0 : F 0 = q) (hF1 : F 1 = p)
    (hFN : MapsTo F (Icc 0 1) N) (hFlen : E.len F 0 1 < ENNReal.ofReal η) :
    ∃ γ : Path (E.pt x) (E.pt p), pathLength γ ≠ ∞ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) γ ≤
        ENNReal.ofReal ((1 + cert.Bplus) * η) ∧
      ∀ t, E.val (γ t) ∈ cert.Ui := by
  obtain ⟨α, hαExt, hαlen⟩ := exists_path_of_internalEDist_lt hacc
  obtain ⟨β, hβN, hβlen⟩ := exists_path_of_isCurve hF hF0 hF1 hFN
  refine ⟨α.trans β, ?_, ?_, ?_⟩
  · rw [pathLength_trans]
    exact ENNReal.add_ne_top.mpr ⟨(hαlen.trans ENNReal.ofReal_lt_top).ne,
      (hβlen ▸ hFlen.trans ENNReal.ofReal_lt_top).ne⟩
  · rw [HigherDimLQGMetric.pathWeightedLength_trans]
    have hα : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) α ≤
        ENNReal.ofReal η := by
      refine (pathWeightedLength_le_mul α (M := 1) fun t => ?_).trans ?_
      · have h0 := cert.profile_support _ (hExtColl _ (hαExt t))
        simp only [WallCertificate.weight, h0, mul_zero, Real.exp_zero, le_refl]
      · rw [ENNReal.ofReal_one, one_mul]
        exact hαlen.le
    have hβ : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) β ≤
        ENNReal.ofReal (cert.Bplus * η) := by
      refine (pathWeightedLength_le_mul β (M := cert.Bplus) fun t => cert.weight_upper _).trans ?_
      rw [ENNReal.ofReal_mul cert.Bplus_nonneg, hβlen]
      exact mul_le_mul' le_rfl hFlen.le
    calc _ ≤ ENNReal.ofReal η + ENNReal.ofReal (cert.Bplus * η) := add_le_add hα hβ
      _ = ENNReal.ofReal ((1 + cert.Bplus) * η) := by
        rw [← ENNReal.ofReal_add hη (mul_nonneg cert.Bplus_nonneg hη)]
        congr 1
        ring
  · intro t
    have ht : (α.trans β) t ∈ range (α.trans β) := mem_range_self t
    rw [Path.trans_range] at ht
    rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      exact hExtUi (hαExt u)
    · rw [← hu]
      exact hNUi (hβN u)

/-- SV-17.17 glue: the insertion-route hypothesis `hins` of `WallCertificate.eventually_valid`,
for the eligible pairs of an incoming and an outgoing approximating contact, from the persistent
port menus (SV-17.11 (4)–(5)) and the recovered tree routes between their interior ports
(SV-17.8). -/
theorem eventually_insertionRoutes (cert : WallCertificate X) (En : ℕ → ExtMetric X)
    {ι κ : Type*} [Finite ι] [Finite κ]
    (qIn pIn : ι → X) (NIn : ι → Set X) (qOut pOut : κ → X) (NOut : κ → Set X)
    {Ext : Set X} (hExtUi : Ext ⊆ cert.Ui) (hExtColl : ∀ z ∈ Ext, z ∉ cert.collector)
    (hNIn : ∀ i, NIn i ⊆ cert.Ui) (hNOut : ∀ j, NOut j ⊆ cert.Ui)
    {η : ℝ} (hη : 0 ≤ η) (hηη₀ : (1 + cert.Bplus) * η ≤ cert.η₀)
    (contactIn contactOut : ℕ → Set X)
    (haccIn : ∀ᶠ n in atTop, ∀ x ∈ contactIn n, ∃ i, internalEDist ((En n).pt '' Ext)
      ((En n).pt x) ((En n).pt (qIn i)) < ENNReal.ofReal η)
    (haccOut : ∀ᶠ n in atTop, ∀ y ∈ contactOut n, ∃ j, internalEDist ((En n).pt '' Ext)
      ((En n).pt y) ((En n).pt (qOut j)) < ENNReal.ofReal η)
    (hpendIn : ∀ i, ∃ Fn : ℕ → ℝ → X, (∀ n, (En n).IsCurve (Fn n) 0 1 ∧ Fn n 0 = qIn i ∧
      Fn n 1 = pIn i ∧ MapsTo (Fn n) (Icc 0 1) (NIn i)) ∧
      ∀ᶠ n in atTop, (En n).len (Fn n) 0 1 < ENNReal.ofReal η)
    (hpendOut : ∀ j, ∃ Fn : ℕ → ℝ → X, (∀ n, (En n).IsCurve (Fn n) 0 1 ∧ Fn n 0 = qOut j ∧
      Fn n 1 = pOut j ∧ MapsTo (Fn n) (Icc 0 1) (NOut j)) ∧
      ∀ᶠ n in atTop, (En n).len (Fn n) 0 1 < ENNReal.ofReal η)
    (htree : ∀ᶠ n in atTop, ∀ i j, ∃ γ : Path ((En n).pt (pIn i)) ((En n).pt (pOut j)),
      pathLength γ ≤ ENNReal.ofReal cert.LT ∧
        ∀ t, (En n).val (γ t) ∈ cert.upperTube ∩ cert.Ui) :
    ∀ᶠ n in atTop, ∀ x y, (x, y) ∈ {xy : X × X | xy.1 ∈ contactIn n ∧ xy.2 ∈ contactOut n} →
      ∃ (p q : X) (left : Path ((En n).pt x) ((En n).pt p))
        (right : Path ((En n).pt y) ((En n).pt q))
        (tree : Path ((En n).pt p) ((En n).pt q)),
        pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
        HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).val) left ≤
          ENNReal.ofReal cert.η₀ ∧
        HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).val) right ≤
          ENNReal.ofReal cert.η₀ ∧
        (∀ t, (En n).val (tree t) ∈ cert.upperTube) ∧
        (∀ t, (En n).val (left t) ∈ cert.Ui) ∧
        (∀ t, (En n).val (right t) ∈ cert.Ui) ∧
        (∀ t, (En n).val (tree t) ∈ cert.Ui) := by
  choose FIn hFIn hFInlen using hpendIn
  choose FOut hFOut hFOutlen using hpendOut
  have hlenIn : ∀ᶠ n in atTop, ∀ i, (En n).len (FIn i n) 0 1 < ENNReal.ofReal η :=
    Filter.eventually_all.mpr hFInlen
  have hlenOut : ∀ᶠ n in atTop, ∀ j, (En n).len (FOut j n) 0 1 < ENNReal.ofReal η :=
    Filter.eventually_all.mpr hFOutlen
  filter_upwards [haccIn, haccOut, hlenIn, hlenOut, htree] with n hin hout hli hlo htr
  rintro x y ⟨hx, hy⟩
  obtain ⟨i, hi⟩ := hin x hx
  obtain ⟨j, hj⟩ := hout y hy
  obtain ⟨hF1, hF10, hF11, hF1N⟩ := hFIn i n
  obtain ⟨hF2, hF20, hF21, hF2N⟩ := hFOut j n
  obtain ⟨left, hlfin, hlw, hlU⟩ := exists_side_route cert hExtUi hExtColl (hNIn i) hη hi
    hF1 hF10 hF11 hF1N (hli i)
  obtain ⟨right, hrfin, hrw, hrU⟩ := exists_side_route cert hExtUi hExtColl (hNOut j) hη hj
    hF2 hF20 hF21 hF2N (hlo j)
  obtain ⟨tree, htlen, htin⟩ := htr i j
  exact ⟨pIn i, pOut j, left, right, tree, hlfin, hrfin, htlen,
    hlw.trans (ENNReal.ofReal_le_ofReal hηη₀), hrw.trans (ENNReal.ofReal_le_ofReal hηη₀),
    fun t => (htin t).1, hlU, hrU, fun t => (htin t).2⟩

end Generic

section Menus

variable {d : ℕ}

/-- SV-17.17 glue fed by SV-17.11: the outputs of `RecordedPortMenu.eventually_covers` (for the
incoming class `KIn` and for the reversed outgoing class `KOut`) and `eventually_port_recovery`
(for both menus) with eventual tree routes between the interior ports give `hins` for the eligible
pairs `{(P(0), Q(0)) | (P, ℓ) ∈ KIn n, (Q, ℓ') ∈ KOut n}` (outgoing arms are recorded reversed,
so their contact is again the time-0 point). -/
theorem eventually_insertionRoutes_of_menus (cert : WallCertificate (Space d))
    (En : ℕ → ExtMetric (Space d)) {E : ExtMetric (Space d)} (hEuclidean : Continuous E.val)
    (hrec : RationalBufferedWeightedRecoveryInput En E (Set.range HigherDimLFPP.ratPt))
    {V : RationalCube d} {UIn UOut safeIn safeOut : Set (Space d)} {η : ℝ}
    (MIn : FinitePortMenu E V UIn safeIn η) (MOut : FinitePortMenu E V UOut safeOut η)
    {Ext : Set (Space d)} (hExtUi : Ext ⊆ cert.Ui)
    (hExtColl : ∀ z ∈ Ext, z ∉ cert.collector)
    (hNIn : ∀ i, MIn.neighborhood i ⊆ cert.Ui) (hNOut : ∀ j, MOut.neighborhood j ⊆ cert.Ui)
    {η' : ℝ} (hηη' : η ≤ η') (hη : 0 ≤ η) (hηη₀ : (1 + cert.Bplus) * η' ≤ cert.η₀)
    (KIn KOut : ℕ → Set (C(unitInterval, Space d) × ℝ))
    (hcovIn : ∀ᶠ n in atTop, ∀ w ∈ KIn n, ∃ i : MIn.representatives,
      internalEDist ((En n).pt '' Ext) ((En n).pt (w.1 0))
        ((En n).pt (MIn.exteriorPoint i)) < ENNReal.ofReal η')
    (hcovOut : ∀ᶠ n in atTop, ∀ w ∈ KOut n, ∃ j : MOut.representatives,
      internalEDist ((En n).pt '' Ext) ((En n).pt (w.1 0))
        ((En n).pt (MOut.exteriorPoint j)) < ENNReal.ofReal η')
    (htree : ∀ᶠ n in atTop, ∀ (i : MIn.representatives) (j : MOut.representatives),
      ∃ γ : Path ((En n).pt (HigherDimLFPP.ratPt (MIn.port i).p))
        ((En n).pt (HigherDimLFPP.ratPt (MOut.port j).p)),
      pathLength γ ≤ ENNReal.ofReal cert.LT ∧
        ∀ t, (En n).val (γ t) ∈ cert.upperTube ∩ cert.Ui) :
    ∀ᶠ n in atTop, ∀ x y, (x, y) ∈ {xy : Space d × Space d |
        xy.1 ∈ (fun w : C(unitInterval, Space d) × ℝ => w.1 0) '' KIn n ∧
        xy.2 ∈ (fun w : C(unitInterval, Space d) × ℝ => w.1 0) '' KOut n} →
      ∃ (p q : Space d) (left : Path ((En n).pt x) ((En n).pt p))
        (right : Path ((En n).pt y) ((En n).pt q))
        (tree : Path ((En n).pt p) ((En n).pt q)),
        pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
        HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).val) left ≤
          ENNReal.ofReal cert.η₀ ∧
        HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).val) right ≤
          ENNReal.ofReal cert.η₀ ∧
        (∀ t, (En n).val (tree t) ∈ cert.upperTube) ∧
        (∀ t, (En n).val (left t) ∈ cert.Ui) ∧
        (∀ t, (En n).val (right t) ∈ cert.Ui) ∧
        (∀ t, (En n).val (tree t) ∈ cert.Ui) := by
  have hη' : 0 ≤ η' := hη.trans hηη'
  refine eventually_insertionRoutes cert En (fun i => MIn.exteriorPoint i)
    (fun i => HigherDimLFPP.ratPt (MIn.port i).p) MIn.neighborhood
    (fun j => MOut.exteriorPoint j) (fun j => HigherDimLFPP.ratPt (MOut.port j).p)
    MOut.neighborhood hExtUi hExtColl hNIn hNOut hη' hηη₀ _ _ ?_ ?_ ?_ ?_ htree
  · filter_upwards [hcovIn] with n hn
    rintro x ⟨w, hw, rfl⟩
    exact hn w hw
  · filter_upwards [hcovOut] with n hn
    rintro y ⟨w, hw, rfl⟩
    exact hn w hw
  · intro i
    obtain ⟨Fn, hFn, hlen⟩ := eventually_port_recovery hEuclidean hrec MIn i
    exact ⟨Fn, fun n => ⟨(hFn n).1, (hFn n).2.2.1, (hFn n).2.2.2.1, (hFn n).2.2.2.2⟩,
      hlen.mono fun n hn => hn.trans_le (ENNReal.ofReal_le_ofReal hηη')⟩
  · intro j
    obtain ⟨Fn, hFn, hlen⟩ := eventually_port_recovery hEuclidean hrec MOut j
    exact ⟨Fn, fun n => ⟨(hFn n).1, (hFn n).2.2.1, (hFn n).2.2.2.1, (hFn n).2.2.2.2⟩,
      hlen.mono fun n hn => hn.trans_le (ENNReal.ofReal_le_ofReal hηη')⟩

end Menus

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.eventually_insertionRoutes
#print axioms PositiveQMetric.S17.eventually_insertionRoutes_of_menus
