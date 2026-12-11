import PositiveQMetric.S18.O1PersRoute
import PositiveQMetric.S17.Construction

/-!
# O1-Pers, part 2: gate charts that EXPOSE their annuli, and their persistence (QAUDIT-9 §N, N4.6)

S17's persistence asks the approximants' gate charts (`hleafChart`, `hcutChart` of
`WallCertificate.eventually_valid`). They do not follow from any convergence: they come from the **approximants'**
all-arm successes at the chart's own annuli (paper 3805–3808) and from approximating reference germs.
The landed chart lemmas (`S17.exists_compactGateChart`, `S17.exists_strictChart_of_nonsingular`, and through them
O1-Geo's `o1cfg_frame`) hide the annuli and the germs. This file records them.

* `O1PersPointChart` — one point chart, exposed: a cube `cbox c ρ` inside the chart region, a **rational anchor**
  `q`, `N` successful annuli whose inner cubes contain `q` and whose outer cubes and working sets lie in
  `obox c ρ`, and a reference germ from `q` that leaves `cbox c ρ`, with a strict numerical reserve.
* `o1pers_gate_of_annuli` — the chart conclusion for ANY metric `E'` with the same annuli, given `E'`'s connector
  input at them and a germ of `E'` from `q` (`S17.gateAccess_of_cubeAnnuli`).
* `o1pers_pointChart_gate` — the limit's own chart.
* `o1pers_pointChart_persist` — **persistence**: the same hole and contact location are a chart for every late
  approximant, from the approximants' successes at the recorded annuli and the recovered germ (rational anchor:
  the recovered germ starts exactly at `q`).
* `o1pers_strict_of_points`, `o1pers_strict_persist` — finitely many point charts give a strict chart for the union
  of their holes (`S17.strictGateAccess_biUnion`), in the limit and in all late approximants.
* `o1pers_exists_pointChart`, `o1pers_exists_charts` — **the exposing chart lemma**: at every nonsingular point
  `s` of a compact set `S` of nonsingular points there is an exposed point chart whose hole contains `s`, with a
  rational anchor joined to `s` by a short path; finitely many of them cover `S`. This is
  `S17.exists_strictChart_of_nonsingular` (Lemma 13.12) with the annuli, the germs and rational anchors exposed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ

variable {d : ℕ}

/-- **An exposed point chart** (Lemma 13.12 at one point, with everything recorded) for the metric `E`, the annulus
family `(inner, outer, work, success)`, connector constant `C0`, arm cutoff `T`, contact threshold `δ₀` and chart
region `O`. -/
structure O1PersPointChart {A : Type*} (E : ExtMetric (Space d)) (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0) (T δ₀ : ℝ) (O : Set (Space d)) where
  c : Space d
  ρ : ℝ
  ρ_pos : 0 < ρ
  cbox_sub : cbox c ρ ⊆ O
  q : Fin d → ℚ
  N : ℕ
  N_pos : 0 < N
  ann : Fin N → A
  succ : ∀ i, success (ann i)
  mem_inner : ∀ i, HigherDimLFPP.ratPt q ∈ (inner (ann i)).openSet
  outer_sub : ∀ i, (outer (ann i)).openSet ⊆ obox c ρ
  work_sub : ∀ i, work (ann i) ⊆ obox c ρ
  disj : Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j)))
  R : ℝ → Space d
  R_curve : E.IsCurve R 0 1
  R_zero : R 0 = HigherDimLFPP.ratPt q
  R_exit : R 1 ∉ cbox c ρ
  R_maps : MapsTo R (Icc 0 1) O
  ref : ℝ
  ref_nonneg : 0 ≤ ref
  R_len : E.len R 0 1 ≤ ENNReal.ofReal ref
  num : ref + C0 * (ref + T) / N < δ₀

namespace O1PersPointChart

variable {A : Type*} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d} {work : A → Set (Space d)}
  {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}

/-- The hole of the point chart: the intersection of the inner cubes. -/
def hole (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) : Set (Space d) :=
  ⋂ i, (inner (pc.ann i)).openSet

/-- The contact location of the point chart: the closed cube minus the hole. -/
def loc (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) : Set (Space d) :=
  cbox pc.c pc.ρ \ pc.hole

theorem isOpen_hole (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) : IsOpen pc.hole :=
  isOpen_iInter_of_finite fun i => (inner (pc.ann i)).isOpen

theorem anchor_mem_hole (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) :
    HigherDimLFPP.ratPt pc.q ∈ pc.hole := mem_iInter.mpr pc.mem_inner

theorem disjoint_loc_hole (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) :
    Disjoint pc.loc pc.hole := disjoint_sdiff_left

theorem loc_sub (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) : pc.loc ⊆ O :=
  sdiff_subset.trans pc.cbox_sub

end O1PersPointChart

/-- **The chart conclusion for any metric with the same annuli** (Lemma 13.12; `S17.gateAccess_of_cubeAnnuli`):
the annuli succeed for `E'`, `E'` has the connector input at successful annuli, and `E'` has a germ from the
anchor `q` leaving `cbox c ρ` inside `K`, of length `≤ ref'` with `ref' + C0 (ref' + T)/N ≤ δ₀`. -/
theorem o1pers_gate_of_annuli {A : Type*} (E' : ExtMetric (Space d)) {N : ℕ} (hN : 0 < N)
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (success' : A → Prop) (C0 : ℝ≥0)
    (hconn' : S11.B_ActualConnectorInput E' inner outer work success' C0)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (c : Space d) (ρ : ℝ) (ann : Fin N → A) (hsucc : ∀ i, success' (ann i)) (q : Space d)
    (hq : ∀ i, q ∈ (inner (ann i)).openSet) (houter : ∀ i, (outer (ann i)).openSet ⊆ obox c ρ)
    (hwork : ∀ i, work (ann i) ⊆ obox c ρ)
    (hdisj : Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))))
    {gateOuter K H : Set (Space d)} (hgate : obox c ρ ⊆ gateOuter) (hcK : cbox c ρ ⊆ K) (hqH : q ∈ H)
    (hHK : H ⊆ K) (R' : ℝ → Space d) (hR' : E'.IsCurve R' 0 1) (hR'c : ContinuousOn R' (Icc 0 1))
    (hR'0 : R' 0 = q) (hR'exit : R' 1 ∉ cbox c ρ) (hR'K : MapsTo R' (Icc 0 1) K) {ref' T δ₀ : ℝ}
    (hlen : E'.len R' 0 1 ≤ ENNReal.ofReal ref') (href' : 0 ≤ ref') (hT : 0 ≤ T)
    (hnum : ref' + C0 * (ref' + T) / N ≤ δ₀) :
    S17.GateAccessProperty E' gateOuter (⋂ i, (inner (ann i)).openSet)
      (S17.closedGateAccessSet E' K (cbox c ρ \ ⋂ i, (inner (ann i)).openSet) H δ₀) T := by
  have hcube : obox c ρ ⊆ cbox c ρ := obox_subset_cbox _ _
  refine S17.gateAccess_of_cubeAnnuli E' hN inner outer work success' C0 hconn' hband ann hsucc
    (fun i => hIO _) hdisj (fun i => (houter i).trans hgate)
    (fun i => ((hwork i).trans hcube).trans hcK)
    (fun i z hz => ⟨hcube (hwork i (hband _ hz)), fun hmem =>
      (show z ∈ (outer (ann i)).closedSet \ (inner (ann i)).openSet from hz).2
        (mem_iInter.mp hmem i)⟩)
    (sdiff_subset.trans hcK) hHK R' hR' hR'c (fun i => by rw [hR'0]; exact hq i)
    (fun i h => hR'exit (hcube (houter i h))) hR'K (by rw [hR'0]; exact hqH) hlen href' hT ?_
  simpa only [mul_div_assoc] using hnum

/-- **The limit's own point chart.** -/
theorem o1pers_pointChart_gate {A : Type*} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}
    (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) (hval : Continuous E.val)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) (hT : 0 ≤ T)
    {gateOuter K H : Set (Space d)} (hgate : obox pc.c pc.ρ ⊆ gateOuter) (hOK : O ⊆ K)
    (hqH : HigherDimLFPP.ratPt pc.q ∈ H) (hHK : H ⊆ K) :
    S17.GateAccessProperty E gateOuter pc.hole (S17.closedGateAccessSet E K pc.loc H δ₀) T :=
  o1pers_gate_of_annuli E pc.N_pos inner outer work success C0 hconn hband hIO pc.c pc.ρ pc.ann pc.succ
    _ pc.mem_inner pc.outer_sub pc.work_sub pc.disj hgate (pc.cbox_sub.trans hOK) hqH hHK pc.R pc.R_curve
    (hval.comp_continuousOn pc.R_curve.2) pc.R_zero pc.R_exit (pc.R_maps.mono_right hOK) pc.R_len
    pc.ref_nonneg hT pc.num.le

/-- The arithmetic room of a point chart: a positive `η` keeping the numerics after the germ grows by `η`. -/
theorem o1pers_num_room {C0 : ℝ≥0} {ref T δ₀ : ℝ} {N : ℕ} (hN : 0 < N) (hnum : ref + C0 * (ref + T) / N < δ₀) :
    ∃ η : ℝ, 0 < η ∧ (ref + η) + C0 * ((ref + η) + T) / N ≤ δ₀ := by
  set gap := δ₀ - (ref + C0 * (ref + T) / N) with hgap
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  have hC0 : (0 : ℝ) ≤ C0 := NNReal.coe_nonneg C0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨gap / (2 * (1 + C0)), by positivity, ?_⟩
  have hNpos : (0 : ℝ) < N := by linarith
  set η := gap / (2 * (1 + C0)) with hη
  have hη0 : 0 ≤ η := by positivity
  have h1 : (C0 : ℝ) * ((ref + η) + T) / N = C0 * (ref + T) / N + C0 * η / N := by ring
  have h2 : (C0 : ℝ) * η / N ≤ C0 * η := by
    rw [div_le_iff₀ hNpos]
    nlinarith [mul_nonneg hC0 hη0]
  have h3 : η * (1 + C0) = gap / 2 := by
    rw [hη]; field_simp
  nlinarith

/-- **Persistence of one exposed point chart** (Lemma 13.25 for the charts; paper 3805–3808, 3838–3844): if the
approximants have the connector input at their successful annuli, the recorded annuli succeed for every late
approximant, and the limit recovers paths with rational endpoints (`QuantitativeRationalLinkRecoveryInput`), then the
same hole and the same contact location form a chart for every late approximant, with anchors in `H ∋ q`. -/
theorem o1pers_pointChart_persist {A : Type*} {En : ℕ → ExtMetric (Space d)} {E : ExtMetric (Space d)}
    {inner outer : A → RationalCube d} {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0}
    {T δ₀ : ℝ} {O : Set (Space d)} (pc : O1PersPointChart E inner outer work success C0 T δ₀ O)
    (hval : Continuous E.val) (hquant : S15.QuantitativeRationalLinkRecoveryInput En E) (hO : IsOpen O)
    (successN : ℕ → A → Prop)
    (hconnN : ∀ n, S11.B_ActualConnectorInput (En n) inner outer work (successN n) C0)
    (hsuccN : ∀ᶠ n in atTop, ∀ i, successN n (pc.ann i))
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) (hT : 0 ≤ T)
    {gateOuter K H : Set (Space d)} (hgate : obox pc.c pc.ρ ⊆ gateOuter) (hOK : O ⊆ K)
    (hqH : HigherDimLFPP.ratPt pc.q ∈ H) (hHK : H ⊆ K) :
    ∀ᶠ n in atTop, S17.GateAccessProperty (En n) gateOuter pc.hole
      (S17.closedGateAccessSet (En n) K pc.loc H δ₀) T := by
  classical
  have hRe : ContinuousOn pc.R (Icc 0 1) := hval.comp_continuousOn pc.R_curve.2
  -- margins: exit and confinement
  have hcl : IsClosed (cbox pc.c pc.ρ) := (HigherDimLQGMetric.DGZ.isCompact_cbox _ _).isClosed
  obtain ⟨a₁, ha₁, hball₁⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (pc.R 1) pc.R_exit
  have hKc : IsCompact (pc.R '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hRe
  obtain ⟨a₂, ha₂, hball₂⟩ := o1pers_ball_margin hKc hO (image_subset_iff.mpr pc.R_maps)
  obtain ⟨η, hη, hηnum⟩ := o1pers_num_room (C0 := C0) pc.N_pos pc.num
  -- the germ is not constant: it starts in the hole and ends outside the cube
  have hq_cube : HigherDimLFPP.ratPt pc.q ∈ cbox pc.c pc.ρ := by
    have h0 := pc.mem_inner ⟨0, pc.N_pos⟩
    exact obox_subset_cbox _ _ (pc.outer_sub _ (hIO _ (subset_closure h0)))
  have hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, pc.R s ≠ pc.R t :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, fun h => pc.R_exit (h ▸ pc.R_zero ▸ hq_cube)⟩
  have hfin : E.len pc.R 0 1 < ∞ := pc.R_len.trans_lt ENNReal.ofReal_lt_top
  have hrec := hquant pc.R pc.R_curve hfin hnc O hO pc.R_maps (min a₁ a₂) η (lt_min ha₁ ha₂) hη
    (fun t ht => (Metric.ball_subset_ball (min_le_right _ _)).trans (hball₂ _ ⟨t, ht, rfl⟩))
  filter_upwards [hrec, hsuccN] with n hn hs
  obtain ⟨Q, hQc, hQe, hQO, hQd, hQlen, hQ0, -⟩ := hn
  have hQ0' : Q 0 = HigherDimLFPP.ratPt pc.q := (hQ0 pc.q pc.R_zero).trans pc.R_zero
  have hQexit : Q 1 ∉ cbox pc.c pc.ρ := by
    have h := hQd 1 ⟨zero_le_one, le_rfl⟩
    exact hball₁ (Metric.mem_ball.mpr (h.trans_le (min_le_left _ _)))
  have hQlen' : (En n).len Q 0 1 ≤ ENNReal.ofReal (pc.ref + η) := by
    refine hQlen.trans ?_
    rw [ENNReal.ofReal_add pc.ref_nonneg hη.le]
    exact add_le_add pc.R_len le_rfl
  exact o1pers_gate_of_annuli (En n) pc.N_pos inner outer work (successN n) C0 (hconnN n) hband hIO pc.c
    pc.ρ pc.ann hs _ pc.mem_inner pc.outer_sub pc.work_sub pc.disj hgate (pc.cbox_sub.trans hOK) hqH hHK Q
    hQc hQe hQ0' hQexit (hQO.mono_right hOK) hQlen' (by linarith [pc.ref_nonneg]) hT hηnum

/-- **Finitely many point charts give a strict chart** for the union of their holes, for any metric, as soon as
each one is a chart with contact location `cbox \ hole` and all locations lie in `J`. -/
theorem o1pers_strict_of_points {ι : Type*} (E' : ExtMetric (Space d)) {gateOuter K J H : Set (Space d)}
    {T δ₀ : ℝ} (c : ι → Space d) (ρ : ι → ℝ) (hole : ι → Set (Space d))
    (hchart : ∀ j, S17.GateAccessProperty E' gateOuter (hole j)
      (S17.closedGateAccessSet E' K (cbox (c j) (ρ j) \ hole j) H δ₀) T)
    (hJ : ∀ j, cbox (c j) (ρ j) \ hole j ⊆ J) :
    S17.StrictGateAccess E' gateOuter (⋃ j, hole j) (S17.closedGateAccessSet E' K J H δ₀) T := by
  have h := S17.strictGateAccess_biUnion (E := E') (outer := gateOuter) (T := T) (univ : Set ι) hole
    (fun j => S17.closedGateAccessSet E' K (cbox (c j) (ρ j) \ hole j) H δ₀)
    (S17.closedGateAccessSet E' K J H δ₀)
    (fun j _ => S17.closedGateAccessSet_mono E' (hJ j) subset_rfl)
    (fun j _ => Set.disjoint_left.mpr fun x hx hxh => hx.1.2 hxh) (fun j _ => hchart j)
  simpa only [mem_univ, iUnion_true] using h

/-- **The limit's strict gate chart** from finitely many exposed point charts. -/
theorem o1pers_strict_limit {ι A : Type*} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}
    (pc : ι → O1PersPointChart E inner outer work success C0 T δ₀ O) (hval : Continuous E.val)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) (hT : 0 ≤ T)
    {gateOuter K J H : Set (Space d)} (hgate : ∀ j, obox (pc j).c (pc j).ρ ⊆ gateOuter) (hOK : O ⊆ K)
    (hqH : ∀ j, HigherDimLFPP.ratPt (pc j).q ∈ H) (hHK : H ⊆ K) (hJ : ∀ j, (pc j).loc ⊆ J) :
    S17.StrictGateAccess E gateOuter (⋃ j, (pc j).hole) (S17.closedGateAccessSet E K J H δ₀) T :=
  o1pers_strict_of_points E (fun j => (pc j).c) (fun j => (pc j).ρ) (fun j => (pc j).hole)
    (fun j => o1pers_pointChart_gate (pc j) hval hconn hband hIO hT (hgate j) hOK (hqH j) hHK) hJ

/-- **Persistence of the strict gate chart** of finitely many exposed point charts. -/
theorem o1pers_strict_persist {ι A : Type*} [Finite ι] {En : ℕ → ExtMetric (Space d)}
    {E : ExtMetric (Space d)} {inner outer : A → RationalCube d} {work : A → Set (Space d)}
    {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}
    (pc : ι → O1PersPointChart E inner outer work success C0 T δ₀ O) (hval : Continuous E.val)
    (hquant : S15.QuantitativeRationalLinkRecoveryInput En E) (hO : IsOpen O) (successN : ℕ → A → Prop)
    (hconnN : ∀ n, S11.B_ActualConnectorInput (En n) inner outer work (successN n) C0)
    (hsuccN : ∀ᶠ n in atTop, ∀ j i, successN n ((pc j).ann i))
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) (hT : 0 ≤ T)
    {gateOuter K J H : Set (Space d)} (hgate : ∀ j, obox (pc j).c (pc j).ρ ⊆ gateOuter) (hOK : O ⊆ K)
    (hqH : ∀ j, HigherDimLFPP.ratPt (pc j).q ∈ H) (hHK : H ⊆ K) (hJ : ∀ j, (pc j).loc ⊆ J) :
    ∀ᶠ n in atTop, S17.StrictGateAccess (En n) gateOuter (⋃ j, (pc j).hole)
      (S17.closedGateAccessSet (En n) K J H δ₀) T := by
  have hall : ∀ᶠ n in atTop, ∀ j, S17.GateAccessProperty (En n) gateOuter (pc j).hole
      (S17.closedGateAccessSet (En n) K (pc j).loc H δ₀) T :=
    Filter.eventually_all.mpr fun j => o1pers_pointChart_persist (pc j) hval hquant hO successN hconnN
      (hsuccN.mono fun n hn => hn j) hband hIO hT (hgate j) hOK (hqH j) hHK
  filter_upwards [hall] with n hn
  exact o1pers_strict_of_points (En n) (fun j => (pc j).c) (fun j => (pc j).ρ) (fun j => (pc j).hole) hn hJ

/-! ## The exposing chart lemma (Lemma 13.12 with annuli, germs and rational anchors recorded) -/

/-- **An exposed point chart at a nonsingular point `s`** whose hole contains `s`: S11's short reference germ at
`s` (`S11.B_short_reference`) fixes a cube inside the chart region `O`; S11.3's annular density gives `N` successful
annuli about `s` inside the cube; a rational anchor `q` is chosen inside their common hole, intrinsically close to `s`
(`S16LocalRationalDensityInput`); the recorded germ runs from `q` to `s` and then along the germ of `s`. The access
path from `q` to `s` (inside the hole, length `< ε`) is returned. -/
theorem o1pers_exists_pointChart {A : Type*} (hd : 0 < d) (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (hG : S11.B_GeodesicInput E) (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success) (hrd : S16LocalRationalDensityInput E)
    {O : Set (Space d)} (hO : IsOpen O) {T δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε)
    {s : Space d} (hsO : s ∈ O) (hs : E.Nonsingular s) :
    ∃ pc : O1PersPointChart E inner outer work success C0 T δ₀ O, s ∈ pc.hole ∧
      ∃ γ : Path (E.pt (HigherDimLFPP.ratPt pc.q)) (E.pt s), (∀ t, E.val (γ t) ∈ pc.hole ∩ O) ∧
        pathLength γ < ENNReal.ofReal ε := by
  classical
  -- 1. a short germ from `s` inside `O`
  obtain ⟨P, t, ht, hP, hP0, hPt, hPO, hPfin, hPlen⟩ :=
    S11.B_short_reference E hG hval hs hO hsO C0 hδ₀
  set L0 := (E.len P 0 t).toReal with hL0def
  have hL0 : 0 ≤ L0 := ENNReal.toReal_nonneg
  have hC0 : (0 : ℝ) ≤ C0 := NNReal.coe_nonneg C0
  have hL0δ : L0 < δ₀ / 2 := by nlinarith
  -- 2. the exit coordinate and the cube
  obtain ⟨i, hi⟩ : ∃ i, P t i ≠ s i := by
    by_contra h
    push Not at h
    exact hPt (by ext j; exact h j)
  have hgap : 0 < |P t i - s i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  obtain ⟨r, hr, hrgap, hcl⟩ := S11.B_small_cube hO hsO hgap
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hcbox : cbox s ρ ⊆ O := fun z hz =>
    hcl (subset_closure (fun j => (hz j).trans_lt (by rw [hρdef]; linarith)))
  have hexit : P t ∉ cbox s ρ := by
    intro h
    have := h i
    rw [hρdef] at this
    linarith
  -- 3. the number of annuli
  obtain ⟨N, hN, hNcost⟩ := S15.exists_shell_count (C := (C0 : ℝ) * (δ₀ / 2 + T)) (ε := δ₀ / 4)
    (by linarith)
  -- 4. the annuli
  obtain ⟨ann, hsucc, hsin, hwork, hdisj⟩ := hdens s N ρ hρ
  have houter (j : Fin N) : (outer (ann j)).openSet ⊆ obox s ρ := by
    have hhull := S11.B_outer_subset_band_hull hd (inner (ann j)) (outer (ann j)) (hIO (ann j))
    have hconv : convexHull ℝ (S11.B_band (inner (ann j)) (outer (ann j))) ⊆ obox s ρ :=
      convexHull_min ((hband _).trans (hwork j)) (HigherDimLFPP.DGZ.convex_obox _ _)
    intro z hz
    apply hconv
    apply hhull
    rw [← (outer (ann j)).closure_openSet_eq_closedSet]
    exact subset_closure hz
  -- 5. the rational anchor inside the hole
  set hole := ⋂ j, (inner (ann j)).openSet with hholedef
  have hholeO : IsOpen (hole ∩ O) := (isOpen_iInter_of_finite fun j => (inner (ann j)).isOpen).inter hO
  have hs_hole : s ∈ hole := mem_iInter.mpr hsin
  set ηq := min ε (δ₀ / 2 - L0) with hηqdef
  have hηq : 0 < ηq := lt_min hε (by linarith)
  obtain ⟨q, hqU, hqint⟩ := hrd (hole ∩ O) hholeO ⟨s, hs_hole, hsO⟩ hs ηq hηq
  -- 6. the access path from `q` to `s`
  have hint' : internalEDist (E.pt '' (hole ∩ O)) (E.pt (HigherDimLFPP.ratPt q)) (E.pt s) <
      ENNReal.ofReal ηq := by
    rw [internalEDist_comm]
    exact hqint
  obtain ⟨γ1, hγ1U, hγ1len⟩ := S17.exists_path_of_internalEDist_lt hint'
  -- 7. the germ of `s` as a path
  obtain ⟨γ2, hγ2len, hγ2range⟩ := exists_path_of_curve (X := E.Space) (P := E.pt ∘ P) ht.le hP.2
  have hs0 : (E.pt ∘ P) 0 = E.pt s := by simp only [Function.comp_apply, hP0]
  let γ2' : Path (E.pt s) (E.pt (P t)) := γ2.cast hs0.symm rfl
  have hγ2'len : pathLength γ2' = E.len P 0 t := hγ2len
  -- 8. the recorded germ
  let γ : Path (E.pt (HigherDimLFPP.ratPt q)) (E.pt (P t)) := γ1.trans γ2'
  obtain ⟨hRc, hRlen, hR0, hR1⟩ := o1pers_curve_of_path E γ
  have hγlen : pathLength γ ≤ ENNReal.ofReal (δ₀ / 2) := by
    show pathLength (γ1.trans γ2') ≤ _
    rw [pathLength_trans, hγ2'len, ← ENNReal.ofReal_toReal hPfin.ne, ← hL0def]
    have : δ₀ / 2 = ηq + L0 - (ηq - (δ₀ / 2 - L0)) := by ring
    calc pathLength γ1 + ENNReal.ofReal L0 ≤ ENNReal.ofReal ηq + ENNReal.ofReal L0 :=
          add_le_add hγ1len.le le_rfl
      _ = ENNReal.ofReal (ηq + L0) := (ENNReal.ofReal_add hηq.le hL0).symm
      _ ≤ ENNReal.ofReal (δ₀ / 2) := ENNReal.ofReal_le_ofReal (by
          have := min_le_right ε (δ₀ / 2 - L0); linarith)
  have hRmaps : MapsTo (fun u => E.val (γ.extend u)) (Icc 0 1) O := by
    intro u _
    have hz : γ.extend u ∈ range γ := by rw [Path.extend]; exact mem_range_self _
    have hz' : γ.extend u ∈ range γ1 ∪ range γ2' := by
      simpa only [γ, Path.trans_range] using hz
    rcases hz' with ⟨v, hv⟩ | ⟨v, hv⟩
    · show E.val (γ.extend u) ∈ O
      rw [← hv]; exact (hγ1U v).2
    · show E.val (γ.extend u) ∈ O
      rw [← hv]
      obtain ⟨w, hw, hwv⟩ := hγ2range (mem_range_self v)
      have : E.val (γ2' v) = P w := by
        show E.val (γ2 v) = P w
        rw [← hwv]; rfl
      rw [this]
      exact hPO hw
  have hnum : δ₀ / 2 + C0 * (δ₀ / 2 + T) / N < δ₀ := by linarith
  let pc : O1PersPointChart E inner outer work success C0 T δ₀ O :=
    { c := s, ρ := ρ, ρ_pos := hρ, cbox_sub := hcbox, q := q, N := N, N_pos := hN, ann := ann,
      succ := hsucc, mem_inner := fun j => mem_iInter.mp hqU.1 j, outer_sub := houter,
      work_sub := hwork, disj := hdisj, R := fun u => E.val (γ.extend u), R_curve := hRc,
      R_zero := hR0, R_exit := (fun h => hexit (hR1 ▸ h)), R_maps := hRmaps, ref := δ₀ / 2,
      ref_nonneg := (by linarith), R_len := (by rw [hRlen]; exact hγlen), num := hnum }
  exact ⟨pc, hs_hole, γ1, fun v => hγ1U v,
    hγ1len.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

/-- **The exposing chart lemma for a compact set of nonsingular points** (Lemma 13.12 as in
`S17.exists_strictChart_of_nonsingular`, with everything recorded): finitely many exposed point charts, with
rational anchors, whose holes cover `S`; each anchor is joined to its centre inside its hole by a path of length
`< ε`. -/
theorem o1pers_exists_charts {A : Type*} (hd : 0 < d) (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (hG : S11.B_GeodesicInput E) (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success) (hrd : S16LocalRationalDensityInput E)
    {O S : Set (Space d)} (hO : IsOpen O) (hS : IsCompact S) (hSO : S ⊆ O)
    (hns : ∀ x ∈ S, E.Nonsingular x) {T δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    ∃ (F : Finset S) (pc : S → O1PersPointChart E inner outer work success C0 T δ₀ O),
      S ⊆ ⋃ x ∈ F, (pc x).hole ∧
      ∀ x : S, (x : Space d) ∈ (pc x).hole ∧
        ∃ γ : Path (E.pt (HigherDimLFPP.ratPt (pc x).q)) (E.pt x), (∀ t, E.val (γ t) ∈ (pc x).hole ∩ O) ∧
          pathLength γ < ENNReal.ofReal ε := by
  classical
  have hpt : ∀ x : S, ∃ pc : O1PersPointChart E inner outer work success C0 T δ₀ O,
      (x : Space d) ∈ pc.hole ∧
        ∃ γ : Path (E.pt (HigherDimLFPP.ratPt pc.q)) (E.pt x), (∀ t, E.val (γ t) ∈ pc.hole ∩ O) ∧
          pathLength γ < ENNReal.ofReal ε := fun x =>
    o1pers_exists_pointChart hd E hval hG inner outer work success C0 hIO hband hdens hrd hO (T := T) hδ₀ hε
      (hSO x.2) (hns x x.2)
  choose pc hpc using hpt
  have hcover : S ⊆ ⋃ x : S, (pc x).hole := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hpc ⟨x, hx⟩).1⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S => (pc x).hole) (fun x => (pc x).isOpen_hole) hcover
  exact ⟨F, pc, hF, hpc⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1pers_exists_pointChart
#print axioms PositiveQMetric.o1pers_exists_charts
#print axioms PositiveQMetric.o1pers_gate_of_annuli
#print axioms PositiveQMetric.o1pers_pointChart_gate
#print axioms PositiveQMetric.o1pers_num_room
#print axioms PositiveQMetric.o1pers_pointChart_persist
#print axioms PositiveQMetric.o1pers_strict_of_points
#print axioms PositiveQMetric.o1pers_strict_limit
#print axioms PositiveQMetric.o1pers_strict_persist
