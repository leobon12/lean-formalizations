import PositiveQMetric.S17.GateCharts
import PositiveQMetric.S11.B_23
import PositiveQMetric.S17.StrictCharts

/-!
# SV-17.12 construction: gate charts with recorded annuli at interior points

Lemma 13.12 (paper p. 63, text lines 3372–3386) and Definition 13.24(4)
(text lines 3896–3900). Leaf and cut gates lie inside the collector, so their
charts use the interior annuli of SV-11.3 (`S11.B_AnnularDensityInput`) with the
actual all-arm connectors of SV-11.20 (`S11.B_ActualConnectorInput`), in SV-11's
cube format (band between an open inner and an open outer rational cube).

* `gateAccess_of_cubeAnnuli`: finitely many successful cube annuli around an
  anchor, with disjoint working sets, and a reference germ from the anchor
  crossing them, give the gate-chart conclusion `GateAccessProperty` for the
  hole `⋂ inner cubes` and every buffer containing the outer cubes. This is the
  proof of Lemma 13.12, with the annuli recorded (persistence, SV-17.17, needs
  them: `eventually_gateAccess` style).
* `exists_cubeGateChart`: at a point with a short reference germ, SV-11.3
  supplies such annuli inside any prescribed cube neighbourhood.
* `gateAccess_of_finite_charts`: Lemma 13.12's "finite cover gives the
  corresponding assertion for any compact set": the union of finitely many
  point-chart holes is a gate hole, with the union of their contact tests.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S17

variable {d : ℕ}

/-- Monotonicity of the closed contact test in its location and anchor sets. -/
theorem closedGateAccessSet_mono {X : Type*} (E : ExtMetric X) {K J J' H H' : Set X}
    {δ₀ : ℝ} (hJ : J ⊆ J') (hH : H ⊆ H') :
    closedGateAccessSet E K J H δ₀ ⊆ closedGateAccessSet E K J' H' δ₀ :=
  fun _ hx => ⟨hJ hx.1, hx.2.imp fun y hy => ⟨hH hy.1, hy.2⟩⟩

/-- Lemma 13.12 with recorded cube annuli: the gate-chart conclusion. -/
theorem gateAccess_of_cubeAnnuli {N : ℕ} {A : Type*} (E : ExtMetric (Space d)) (hN : 0 < N)
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (success : A → Prop)
    (C0 : ℝ≥0) (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (ann : Fin N → A) (hsucc : ∀ i, success (ann i))
    (hIO : ∀ i, closure (inner (ann i)).openSet ⊆ (outer (ann i)).openSet)
    (hdisj : Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))))
    {gateOuter K J H : Set (Space d)} {ref T δ₀ : ℝ}
    (houterIn : ∀ i, (outer (ann i)).openSet ⊆ gateOuter)
    (hworkK : ∀ i, work (ann i) ⊆ K)
    (hbandJ : ∀ i, S11.B_band (inner (ann i)) (outer (ann i)) ⊆ J) (hJK : J ⊆ K) (hHK : H ⊆ K)
    (R : ℝ → Space d) {tR : ℝ} (hR : E.IsCurve R 0 tR) (hRc : ContinuousOn R (Icc 0 tR))
    (hR0 : ∀ i, R 0 ∈ (inner (ann i)).openSet) (hRexit : ∀ i, R tR ∉ (outer (ann i)).openSet)
    (hRK : MapsTo R (Icc 0 tR) K) (hRH : R 0 ∈ H)
    (hRlen : E.len R 0 tR ≤ ENNReal.ofReal ref) (href : 0 ≤ ref) (hT : 0 ≤ T)
    (hnum : ref + C0 * (ref + T) / N ≤ δ₀) :
    GateAccessProperty E gateOuter (⋂ i, (inner (ann i)).openSet)
      (closedGateAccessSet E K J H δ₀) T := by
  classical
  intro P a b hab hPc hP hPlen hcase
  -- the hole point and the outside point of the arm
  obtain ⟨u, hu, v, hv, huI, hvO⟩ : ∃ u ∈ Icc a b, ∃ v ∈ Icc a b,
      (∀ i, P u ∈ (inner (ann i)).openSet) ∧ (∀ i, P v ∉ (outer (ann i)).openSet) := by
    rcases hcase with ⟨hPa, hPb, -⟩ | ⟨hPa, hPb, -⟩
    · exact ⟨b, right_mem_Icc.mpr hab, a, left_mem_Icc.mpr hab, mem_iInter.mp hPb,
        fun i h => hPa (houterIn i h)⟩
    · exact ⟨a, left_mem_Icc.mpr hab, b, right_mem_Icc.mpr hab, mem_iInter.mp hPa,
        fun i h => hPb (houterIn i h)⟩
  have hPfin : E.len P a b < ∞ := hPlen.trans_lt ENNReal.ofReal_lt_top
  have hRfin : E.len R 0 tR < ∞ := hRlen.trans_lt ENNReal.ofReal_lt_top
  have hPcross (i : Fin N) := S11.B_extract_arm E hP hPc hPfin (inner (ann i)) (outer (ann i))
    (hIO i) hu hv (huI i) (hvO i)
  have hRcross (i : Fin N) := S11.B_extract_arm E hR hRc hRfin (inner (ann i)) (outer (ann i))
    (hIO i) (left_mem_Icc.mpr hR.1) (right_mem_Icc.mpr hR.1) (hR0 i) (hRexit i)
  choose ps pt hps using hPcross
  choose rs rt hrs using hRcross
  have hPifin (i : Fin N) : E.len P (ps i) (pt i) ≠ ∞ := (hps i).2.2.2.2.1.ne
  have hRifin (i : Fin N) : E.len R (rs i) (rt i) ≠ ∞ := (hrs i).2.2.2.2.1.ne
  have hPwork (i : Fin N) : MapsTo P (Icc (ps i) (pt i)) (work (ann i)) :=
    fun r hr => hband _ ((hps i).2.2.2.2.2.1 hr)
  have hRwork (i : Fin N) : MapsTo R (Icc (rs i) (rt i)) (work (ann i)) :=
    fun r hr => hband _ ((hrs i).2.2.2.2.2.1 hr)
  have hPsum : ∑ i, E.len P (ps i) (pt i) ≤ E.len P a b :=
    S11.B_sum_disjoint_lengths_le (E.pt ∘ P) Finset.univ ps pt
      (fun i _ => ⟨(hps i).1, (hps i).2.1, (hps i).2.2.1⟩)
      (fun i _ j _ hij => Set.disjoint_left.mpr fun t hti htj => Set.disjoint_left.mp
        (hdisj hij) (hPwork i hti) (hPwork j htj))
  have hRsum : ∑ i, E.len R (rs i) (rt i) ≤ E.len R 0 tR :=
    S11.B_sum_disjoint_lengths_le (E.pt ∘ R) Finset.univ rs rt
      (fun i _ => ⟨(hrs i).1, (hrs i).2.1, (hrs i).2.2.1⟩)
      (fun i _ j _ hij => Set.disjoint_left.mpr fun t hti htj => Set.disjoint_left.mp
        (hdisj hij) (hRwork i hti) (hRwork j htj))
  let mass : Fin N → ℝ := fun i =>
    (E.len R (rs i) (rt i)).toReal + (E.len P (ps i) (pt i)).toReal
  have hRreal : ∑ i, (E.len R (rs i) (rt i)).toReal ≤ ref := by
    rw [← ENNReal.toReal_sum (fun i _ => hRifin i)]
    simpa only [ENNReal.toReal_ofReal href] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRsum.trans hRlen)
  have hPreal : ∑ i, (E.len P (ps i) (pt i)).toReal ≤ T := by
    rw [← ENNReal.toReal_sum (fun i _ => hPifin i)]
    simpa only [ENNReal.toReal_ofReal hT] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hPsum.trans hPlen)
  have hsum : ∑ i, mass i ≤ ref + T := by
    simpa only [mass, Finset.sum_add_distrib] using add_le_add hRreal hPreal
  obtain ⟨i, hi⟩ := S15.exists_arm_le_average hN mass hsum
  obtain ⟨s, hs, t, ht, γ, hγwork, hγlen⟩ := hconn (ann i) (hsucc i) P R (ps i) (pt i)
    (rs i) (rt i) (hps i).2.2.2 (hrs i).2.2.2
  have hsI : s ∈ Icc a b := Icc_subset_Icc (hps i).1 (hps i).2.2.1 hs
  have htI : t ∈ Icc (0 : ℝ) tR := Icc_subset_Icc (hrs i).1 (hrs i).2.2.1 ht
  have hPsJ : P s ∈ J := hbandJ i ((hps i).2.2.2.2.2.1 hs)
  have h1 : internalEDist (E.pt '' K) (E.pt (R 0)) (E.pt (R t)) ≤ ENNReal.ofReal ref := by
    have : internalEDist (E.pt '' K) (E.pt (R 0)) (E.pt (R t)) ≤ E.len R 0 t :=
      E.internal_le_len K (P := R) (a := 0) (b := t)
        ⟨htI.1, hR.2.mono (Icc_subset_Icc le_rfl htI.2)⟩
        (hRK.mono_left (Icc_subset_Icc le_rfl htI.2))
    exact this.trans ((curveLength_mono (E.pt ∘ R) le_rfl htI.2).trans hRlen)
  have hmass0 : 0 ≤ mass i := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h2 : internalEDist (E.pt '' K) (E.pt (P s)) (E.pt (R t)) ≤
      ENNReal.ofReal (C0 * mass i) := by
    have hin : ∀ r, γ r ∈ E.pt '' K := fun r =>
      ⟨E.val (γ r), hworkK i (hγwork r), rfl⟩
    refine (internalEDist_le_pathLength γ hin).trans (hγlen.trans ?_)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C0), ENNReal.ofReal_coe_nnreal]
    refine mul_le_mul' le_rfl ?_
    dsimp [mass]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hRifin i), ENNReal.ofReal_toReal (hPifin i), add_comm]
  have htotal : internalEDist (E.pt '' K) (E.pt (P s)) (E.pt (R 0)) ≤ ENNReal.ofReal δ₀ := by
    refine (internalEDist_triangle _ _ (E.pt (R t)) _).trans ?_
    rw [internalEDist_comm (E.pt '' K) (E.pt (R t))]
    refine (add_le_add h2 h1).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg C0) hmass0) href]
    apply ENNReal.ofReal_le_ofReal
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have : (C0 : ℝ) * mass i ≤ C0 * (ref + T) / N := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hi (NNReal.coe_nonneg C0)
    linarith
  refine ⟨s, hsI, hPsJ, R 0, hRH, ?_⟩
  rw [constrainedSpeedInf_eq_internal E K ⟨P s, hJK hPsJ⟩ ⟨R 0, hHK hRH⟩]
  exact htotal

/-- Lemma 13.12's finite cover: the union of finitely many point-chart holes is a
gate hole, with the union of their contact tests. -/
theorem gateAccess_of_finite_charts {X : Type*} [TopologicalSpace X] {ι : Type*}
    (E : ExtMetric X) {gateOuter : Set X} {T : ℝ} (hole Γ : ι → Set X) (Γ' : Set X)
    (hΓ : ∀ j, Γ j ⊆ Γ') (hchart : ∀ j, GateAccessProperty E gateOuter (hole j) (Γ j) T) :
    GateAccessProperty E gateOuter (⋃ j, hole j) Γ' T := by
  intro P a b hab hPc hP hPlen hcase
  rcases hcase with ⟨hPa, hPb, hPin⟩ | ⟨hPa, hPb, hPin⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hPb
    obtain ⟨s, hs, hsΓ⟩ := hchart j P a b hab hPc hP hPlen (Or.inl ⟨hPa, hj, hPin⟩)
    exact ⟨s, hs, hΓ j hsΓ⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hPa
    obtain ⟨s, hs, hsΓ⟩ := hchart j P a b hab hPc hP hPlen (Or.inr ⟨hj, hPb, hPin⟩)
    exact ⟨s, hs, hΓ j hsΓ⟩

/-- SV-11.3 + SV-11.20 at an interior point with a reference germ: a point chart
with recorded annuli inside the cube `obox x r`. The contact location set is the
closed cube minus the hole (contacts lie in the annular bands, outside the inner cubes); the
anchor set is any set containing `x`. -/
theorem exists_cubeGateChart {A : Type*} (hd : 0 < d) (E : ExtMetric (Space d))
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (success : A → Prop)
    (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    {x : Space d} (R : ℝ → Space d) {tR : ℝ} (hR : E.IsCurve R 0 tR)
    (hRc : ContinuousOn R (Icc 0 tR)) (hR0 : R 0 = x) {r : ℝ} (hr : 0 < r)
    (hRexit : R tR ∉ HigherDimLFPP.DGZ.obox x r)
    {K H : Set (Space d)} (hRK : MapsTo R (Icc 0 tR) K)
    (hcK : HigherDimLFPP.DGZ.cbox x r ⊆ K) (hxH : x ∈ H) (hHK : H ⊆ K)
    {ref T δ₀ : ℝ} (hRlen : E.len R 0 tR ≤ ENNReal.ofReal ref) (href : 0 ≤ ref) (hT : 0 ≤ T)
    (hrefδ : ref < δ₀) :
    ∃ (N : ℕ) (ann : Fin N → A), 0 < N ∧ (∀ i, success (ann i)) ∧
      (∀ i, x ∈ (inner (ann i)).openSet) ∧
      (∀ i, (outer (ann i)).openSet ⊆ HigherDimLFPP.DGZ.obox x r) ∧
      (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox x r) ∧
      Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
      ∀ gateOuter : Set (Space d), HigherDimLFPP.DGZ.obox x r ⊆ gateOuter →
        GateAccessProperty E gateOuter (⋂ i, (inner (ann i)).openSet)
          (closedGateAccessSet E K
            (HigherDimLFPP.DGZ.cbox x r \ ⋂ i, (inner (ann i)).openSet) H δ₀) T := by
  obtain ⟨N, hN, hNcost⟩ := S15.exists_shell_count (C := (C0 : ℝ) * (ref + T))
    (ε := δ₀ - ref) (by linarith)
  obtain ⟨ann, hsucc, hxin, hwork, hdisj⟩ := hdens x N r hr
  have houter (i : Fin N) : (outer (ann i)).openSet ⊆ HigherDimLFPP.DGZ.obox x r := by
    have hhull := S11.B_outer_subset_band_hull hd (inner (ann i)) (outer (ann i)) (hIO (ann i))
    have hconv : convexHull ℝ (S11.B_band (inner (ann i)) (outer (ann i))) ⊆
        HigherDimLFPP.DGZ.obox x r :=
      convexHull_min ((hband _).trans (hwork i)) (HigherDimLFPP.DGZ.convex_obox _ _)
    intro z hz
    apply hconv
    apply hhull
    rw [← (outer (ann i)).closure_openSet_eq_closedSet]
    exact subset_closure hz
  refine ⟨N, ann, hN, hsucc, hxin, houter, hwork, hdisj, fun gateOuter hgate => ?_⟩
  have hcube : HigherDimLFPP.DGZ.obox x r ⊆ HigherDimLFPP.DGZ.cbox x r :=
    HigherDimLFPP.DGZ.obox_subset_cbox _ _
  exact gateAccess_of_cubeAnnuli E hN inner outer work success C0 hconn hband ann hsucc
    (fun i => hIO _) hdisj (fun i => (houter i).trans hgate)
    (fun i => ((hwork i).trans hcube).trans hcK)
    (fun i z hz => ⟨hcube (hwork i (hband _ hz)), fun hmem =>
      (show z ∈ (outer (ann i)).closedSet \ (inner (ann i)).openSet from hz).2
        (mem_iInter.mp hmem i)⟩)
    (diff_subset.trans hcK) hHK R hR hRc (fun i => by rw [hR0]; exact hxin i)
    (fun i h => hRexit (houter i h)) hRK (by rw [hR0]; exact hxH) hRlen href hT
    (by
      have : (C0 : ℝ) * (ref + T) / N ≤ δ₀ - ref := hNcost
      have h2 : ref + (C0 : ℝ) * (ref + T) / N ≤ δ₀ := by linarith
      simpa only [mul_div_assoc] using h2)

/-- Lemma 13.12 for a compact anchor set (Prop. 13.19's "tiny holes about the leaf
and cut arcs"): finitely many point charts with recorded annuli
(`exists_cubeGateChart`) whose holes cover `S`. The reference germs are the
hypotheses `hgerm` (produced by `S11.B_short_reference` from the geodesic input
at nonsingular points). The contact test has locations in the finitely many
closed chart cubes and anchors in `S`. The chart is *strict* (`StrictGateAccess`): the contact
on an arm entering the hole of one point chart lies in that chart's bands, so it differs from
the arm's hole endpoint; no relation between contacts and the carrier is needed (F1). -/
theorem exists_compactGateChart {A : Type*} (hd : 0 < d) (E : ExtMetric (Space d))
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (success : A → Prop)
    (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    {S O K : Set (Space d)} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) (hOK : O ⊆ K)
    {ref T δ₀ : ℝ} (href : 0 ≤ ref) (hT : 0 ≤ T) (hrefδ : ref < δ₀)
    (hgerm : ∀ x ∈ S, ∃ (R : ℝ → Space d) (tR : ℝ), E.IsCurve R 0 tR ∧
      ContinuousOn R (Icc 0 tR) ∧ R 0 = x ∧ R tR ≠ x ∧ MapsTo R (Icc 0 tR) O ∧
      E.len R 0 tR ≤ ENNReal.ofReal ref) :
    ∃ (F : Finset S) (r : S → ℝ) (hole : S → Set (Space d)),
      (∀ x, IsOpen (hole x)) ∧ S ⊆ ⋃ x ∈ F, hole x ∧
      (∀ x, hole x ⊆ HigherDimLFPP.DGZ.obox x.1 (r x)) ∧
      (∀ x, 0 < r x ∧ HigherDimLFPP.DGZ.cbox x.1 (r x) ⊆ O) ∧
      ∀ gateOuter : Set (Space d), (∀ x ∈ F, HigherDimLFPP.DGZ.obox x.1 (r x) ⊆ gateOuter) →
        StrictGateAccess E gateOuter (⋃ x ∈ F, hole x)
          (closedGateAccessSet E K (⋃ x ∈ F, HigherDimLFPP.DGZ.cbox x.1 (r x)) S δ₀) T := by
  classical
  have hpoint : ∀ x : S, ∃ (rx : ℝ) (hx : Set (Space d)), IsOpen hx ∧ x.1 ∈ hx ∧
      hx ⊆ HigherDimLFPP.DGZ.obox x.1 rx ∧ 0 < rx ∧
      HigherDimLFPP.DGZ.cbox x.1 rx ⊆ O ∧
      ∀ gateOuter : Set (Space d), HigherDimLFPP.DGZ.obox x.1 rx ⊆ gateOuter →
        GateAccessProperty E gateOuter hx
          (closedGateAccessSet E K (HigherDimLFPP.DGZ.cbox x.1 rx \ hx) S δ₀) T := by
    intro x
    obtain ⟨R, tR, hR, hRc, hR0, hRne, hRO, hRlen⟩ := hgerm x.1 x.2
    obtain ⟨i, hi⟩ : ∃ i, R tR i ≠ x.1 i := by
      by_contra h
      push Not at h
      exact hRne (by ext i; exact h i)
    have hgap : 0 < |R tR i - x.1 i| := abs_pos.mpr (sub_ne_zero.mpr hi)
    obtain ⟨r', hr', hr's, hcl⟩ := S11.B_small_cube hO (hSO x.2) hgap
    let rx := r' / 2
    have hrx : 0 < rx := by positivity
    have hcbox : HigherDimLFPP.DGZ.cbox x.1 rx ⊆ O := by
      intro z hz
      apply hcl
      apply subset_closure
      intro j
      exact (hz j).trans_lt (by dsimp [rx]; linarith)
    have hexit : R tR ∉ HigherDimLFPP.DGZ.obox x.1 rx := by
      intro h
      have := h i
      dsimp [rx] at this
      linarith
    obtain ⟨N, ann, hN, hsucc, hxin, houter, hwork, hdisj, hchart⟩ :=
      exists_cubeGateChart hd E inner outer work success C0 hIO hband hdens hconn R hR hRc hR0
        hrx hexit (hRO.mono_right hOK) (hcbox.trans hOK) x.2 (hSO.trans hOK) hRlen href hT hrefδ
    have hsub : (⋂ j, (inner (ann j)).openSet) ⊆ HigherDimLFPP.DGZ.obox x.1 rx := by
      intro z hz
      have h0 := mem_iInter.mp hz ⟨0, hN⟩
      exact houter ⟨0, hN⟩ (hIO _ (subset_closure h0))
    exact ⟨rx, ⋂ j, (inner (ann j)).openSet,
      isOpen_iInter_of_finite fun j => (inner (ann j)).isOpen, mem_iInter.mpr hxin, hsub, hrx,
      hcbox, hchart⟩
  choose r hole hhole hxhole hholebox hr hrO hchart using hpoint
  have hcover : S ⊆ ⋃ x : S, hole x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxhole ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover hole hhole hcover
  refine ⟨F, r, hole, hhole, hF, hholebox, fun x => ⟨hr x, hrO x⟩, fun gateOuter hgate => ?_⟩
  have hU : (⋃ x ∈ F, hole x) = ⋃ x : F, hole x.1 := by
    ext z; simp only [mem_iUnion, exists_prop, Subtype.exists]
  have hU' : (⋃ x : F, hole x.1) = ⋃ x ∈ (univ : Set F), hole x.1 := by simp
  rw [hU, hU']
  refine strictGateAccess_biUnion univ (fun x : F => hole x.1)
    (fun x : F => closedGateAccessSet E K (HigherDimLFPP.DGZ.cbox x.1.1 (r x.1) \ hole x.1) S δ₀) _
    (fun x _ => closedGateAccessSet_mono E (diff_subset.trans (subset_biUnion_of_mem
      (u := fun y : S => HigherDimLFPP.DGZ.cbox y.1 (r y)) x.2)) le_rfl)
    (fun x _ => Set.disjoint_left.mpr fun z hz hzh => hz.1.2 hzh)
    (fun x _ => hchart x.1 gateOuter (hgate x.1 x.2))

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.closedGateAccessSet_mono
#print axioms PositiveQMetric.S17.gateAccess_of_cubeAnnuli
#print axioms PositiveQMetric.S17.gateAccess_of_finite_charts
#print axioms PositiveQMetric.S17.exists_cubeGateChart
#print axioms PositiveQMetric.S17.exists_compactGateChart
