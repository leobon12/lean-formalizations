import PositiveQMetric.S18.O1PersChart
import PositiveQMetric.S18.O1GeoCert

/-!
# O1-Geo, round 8, step 1: exposed charts chosen before the profile

The persistable construction (`O1CfgPersCoreInput`, report §10.4) needs leaf and cut holes that are finite unions of
EXPOSED point charts (O1-Pers's `O1PersPointChart`, with rational anchors), chosen BEFORE the profile (the profile's
heavy set is "slabs minus holes"). Two anchors are needed for one hole:

* for the landed construction data (`O1GeoCharts`, whose chart conclusion uses the ARC anchors
  `Fr.stub i ∩ {ρ ≤ q}`, `Fr.T ∩ slab`), the anchor is the chart's own CENTRE, a point of the arc;
* for the persistable certificate, the anchor is a RATIONAL point near the centre, chosen AFTER the profile, inside
  any prescribed open set around the centre (the upper tube, for the cut charts).

So the chart records the centre's reference germ (`O1CPChart`), not a rational anchor; `O1CPChart.gate` gives the
chart conclusion with the centre as anchor, and `O1CPChart.anchor` turns the chart into an `O1PersPointChart` with
the SAME hole and contact location and a rational anchor joined to the centre inside a prescribed open set.

* `O1CPChart`, `o1cp_exists_chart` — S11's short germ, the cube, S11.3's successful annuli (the proof of
  `o1pers_exists_pointChart`, steps 1–4 and 7);
* `O1CPChart.gate`, `O1CPChart.anchor`;
* `o1cp_exists_cover` — finitely many charts, centred on a compact set of nonsingular points, cover it;
* `O1CPCharts` (one finite family per leaf gate and per cut side of S16's frame), `O1CPCharts.toCharts`
  (O1-Geo's `O1GeoCharts` with these holes), **`o1cp_exists_charts`**.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-- **An exposed chart centred at a nonsingular point**: a cube `cbox c ρ` inside the chart region `O`, `N`
successful annuli whose inner cubes contain the centre `c` and whose outer cubes and working sets lie in `obox c ρ`,
and the centre's reference germ (leaving the cube inside `O`, of length `L < δ₀/2`), with the numerical reserve
`δ₀/2 + C0 (δ₀/2 + T)/N < δ₀`. -/
structure O1CPChart {A : Type*} (E : ExtMetric (Space d)) (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0) (T δ₀ : ℝ) (O : Set (Space d)) where
  c : Space d
  c_ns : E.Nonsingular c
  ρ : ℝ
  ρ_pos : 0 < ρ
  cbox_sub : cbox c ρ ⊆ O
  N : ℕ
  N_pos : 0 < N
  ann : Fin N → A
  succ : ∀ i, success (ann i)
  c_mem : ∀ i, c ∈ (inner (ann i)).openSet
  outer_sub : ∀ i, (outer (ann i)).openSet ⊆ obox c ρ
  work_sub : ∀ i, work (ann i) ⊆ obox c ρ
  disj : Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j)))
  e : Space d
  e_exit : e ∉ cbox c ρ
  germ : Path (E.pt c) (E.pt e)
  germ_O : ∀ t, E.val (germ t) ∈ O
  L : ℝ
  L_nonneg : 0 ≤ L
  L_lt : L < δ₀ / 2
  germ_len : pathLength germ ≤ ENNReal.ofReal L
  num : δ₀ / 2 + C0 * (δ₀ / 2 + T) / N < δ₀

namespace O1CPChart

variable {A : Type*} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d} {work : A → Set (Space d)}
  {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}

/-- The hole: the intersection of the inner cubes. -/
def hole (ch : O1CPChart E inner outer work success C0 T δ₀ O) : Set (Space d) :=
  ⋂ i, (inner (ch.ann i)).openSet

/-- The contact location: the closed cube minus the hole. -/
def loc (ch : O1CPChart E inner outer work success C0 T δ₀ O) : Set (Space d) :=
  cbox ch.c ch.ρ \ ch.hole

theorem isOpen_hole (ch : O1CPChart E inner outer work success C0 T δ₀ O) : IsOpen ch.hole :=
  isOpen_iInter_of_finite fun i => (inner (ch.ann i)).isOpen

theorem c_mem_hole (ch : O1CPChart E inner outer work success C0 T δ₀ O) : ch.c ∈ ch.hole :=
  mem_iInter.mpr ch.c_mem

theorem hole_sub_cbox (ch : O1CPChart E inner outer work success C0 T δ₀ O)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) : ch.hole ⊆ cbox ch.c ch.ρ := by
  intro z hz
  have h0 : z ∈ (inner (ch.ann ⟨0, ch.N_pos⟩)).openSet := mem_iInter.mp hz _
  exact obox_subset_cbox _ _ (ch.outer_sub _ (hIO _ (subset_closure h0)))

theorem hole_sub (ch : O1CPChart E inner outer work success C0 T δ₀ O)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) : ch.hole ⊆ O :=
  (ch.hole_sub_cbox hIO).trans ch.cbox_sub

theorem c_mem_O (ch : O1CPChart E inner outer work success C0 T δ₀ O)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) : ch.c ∈ O :=
  ch.hole_sub hIO ch.c_mem_hole

theorem isCompact_loc (ch : O1CPChart E inner outer work success C0 T δ₀ O) : IsCompact ch.loc :=
  (HigherDimLQGMetric.DGZ.isCompact_cbox _ _).diff ch.isOpen_hole

theorem loc_sub (ch : O1CPChart E inner outer work success C0 T δ₀ O) : ch.loc ⊆ O :=
  sdiff_subset.trans ch.cbox_sub

/-- The germ as a curve on `[0, 1]`, with values in `O`. -/
theorem germ_maps (ch : O1CPChart E inner outer work success C0 T δ₀ O) :
    MapsTo (fun u => E.val (ch.germ.extend u)) (Icc 0 1) O := by
  intro u _
  have hz : ch.germ.extend u ∈ range ch.germ := by rw [Path.extend]; exact mem_range_self _
  obtain ⟨v, hv⟩ := hz
  show E.val (ch.germ.extend u) ∈ O
  rw [← hv]
  exact ch.germ_O v

/-- **The chart conclusion with the centre as anchor** (Lemma 13.12 at one point; `o1pers_gate_of_annuli` with the
centre's germ): for any anchor set `H ∋ c` and constraint `K ⊇ O ∪ H`. -/
theorem gate (ch : O1CPChart E inner outer work success C0 T δ₀ O) (hval : Continuous E.val)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) (hT : 0 ≤ T)
    {gateOuter K H : Set (Space d)} (hgate : obox ch.c ch.ρ ⊆ gateOuter) (hOK : O ⊆ K) (hcH : ch.c ∈ H)
    (hHK : H ⊆ K) :
    S17.GateAccessProperty E gateOuter ch.hole (S17.closedGateAccessSet E K ch.loc H δ₀) T := by
  obtain ⟨hRc, hRlen, hR0, hR1⟩ := o1pers_curve_of_path E ch.germ
  have hδ : 0 ≤ δ₀ / 2 := le_of_lt (lt_of_le_of_lt ch.L_nonneg ch.L_lt)
  exact o1pers_gate_of_annuli E ch.N_pos inner outer work success C0 hconn hband hIO ch.c ch.ρ ch.ann ch.succ
    ch.c ch.c_mem ch.outer_sub ch.work_sub ch.disj hgate (ch.cbox_sub.trans hOK) hcH hHK _ hRc
    (hval.comp_continuousOn hRc.2) hR0 (fun h => ch.e_exit (hR1 ▸ h)) (ch.germ_maps.mono_right hOK)
    (by rw [hRlen]; exact ch.germ_len.trans (ENNReal.ofReal_le_ofReal ch.L_lt.le)) hδ hT ch.num.le

/-- **Rational re-anchoring inside a prescribed open set** (`o1pers_exists_pointChart`, steps 5–8, after the fact):
the same annuli, hole and cube, with a rational anchor `q` in the hole, inside `O ∩ V`, joined to the centre inside
`hole ∩ O ∩ V` by a path of length `< ε`; the recorded germ is that path followed by the centre's germ. -/
theorem anchor (ch : O1CPChart E inner outer work success C0 T δ₀ O) (hrd : S16LocalRationalDensityInput E)
    (hO : IsOpen O) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    {V : Set (Space d)} (hV : IsOpen V) (hcV : ch.c ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ pc : O1PersPointChart E inner outer work success C0 T δ₀ O, pc.c = ch.c ∧ pc.ρ = ch.ρ ∧
      pc.hole = ch.hole ∧ pc.loc = ch.loc ∧
      ∃ γ : Path (E.pt (HigherDimLFPP.ratPt pc.q)) (E.pt ch.c), (∀ t, E.val (γ t) ∈ ch.hole ∩ O ∩ V) ∧
        pathLength γ < ENNReal.ofReal ε := by
  classical
  have hU : IsOpen (ch.hole ∩ O ∩ V) := (ch.isOpen_hole.inter hO).inter hV
  set ηq := min ε (δ₀ / 2 - ch.L) with hηqdef
  have hηq : 0 < ηq := lt_min hε (by linarith [ch.L_lt])
  obtain ⟨q, hqU, hqint⟩ := hrd (ch.hole ∩ O ∩ V) hU ⟨ch.c, ⟨ch.c_mem_hole, ch.c_mem_O hIO⟩, hcV⟩ ch.c_ns ηq hηq
  have hint' : internalEDist (E.pt '' (ch.hole ∩ O ∩ V)) (E.pt (HigherDimLFPP.ratPt q)) (E.pt ch.c) <
      ENNReal.ofReal ηq := by
    rw [internalEDist_comm]
    exact hqint
  obtain ⟨γ1, hγ1U, hγ1len⟩ := S17.exists_path_of_internalEDist_lt hint'
  let γ : Path (E.pt (HigherDimLFPP.ratPt q)) (E.pt ch.e) := γ1.trans ch.germ
  obtain ⟨hRc, hRlen, hR0, hR1⟩ := o1pers_curve_of_path E γ
  have hγlen : pathLength γ ≤ ENNReal.ofReal (δ₀ / 2) := by
    show pathLength (γ1.trans ch.germ) ≤ _
    rw [pathLength_trans]
    calc pathLength γ1 + pathLength ch.germ ≤ ENNReal.ofReal ηq + ENNReal.ofReal ch.L :=
          add_le_add hγ1len.le ch.germ_len
      _ = ENNReal.ofReal (ηq + ch.L) := (ENNReal.ofReal_add hηq.le ch.L_nonneg).symm
      _ ≤ ENNReal.ofReal (δ₀ / 2) := ENNReal.ofReal_le_ofReal (by
          have := min_le_right ε (δ₀ / 2 - ch.L); linarith)
  have hRmaps : MapsTo (fun u => E.val (γ.extend u)) (Icc 0 1) O := by
    intro u _
    have hz : γ.extend u ∈ range γ := by rw [Path.extend]; exact mem_range_self _
    have hz' : γ.extend u ∈ range γ1 ∪ range ch.germ := by
      simpa only [γ, Path.trans_range] using hz
    rcases hz' with ⟨v, hv⟩ | ⟨v, hv⟩
    · show E.val (γ.extend u) ∈ O
      rw [← hv]; exact (hγ1U v).1.2
    · show E.val (γ.extend u) ∈ O
      rw [← hv]; exact ch.germ_O v
  have href : 0 ≤ δ₀ / 2 := le_of_lt (lt_of_le_of_lt ch.L_nonneg ch.L_lt)
  let pc : O1PersPointChart E inner outer work success C0 T δ₀ O :=
    { c := ch.c, ρ := ch.ρ, ρ_pos := ch.ρ_pos, cbox_sub := ch.cbox_sub, q := q, N := ch.N, N_pos := ch.N_pos,
      ann := ch.ann, succ := ch.succ, mem_inner := fun j => mem_iInter.mp hqU.1.1 j,
      outer_sub := ch.outer_sub, work_sub := ch.work_sub, disj := ch.disj,
      R := fun u => E.val (γ.extend u), R_curve := hRc, R_zero := hR0,
      R_exit := fun h => ch.e_exit (hR1 ▸ h), R_maps := hRmaps, ref := δ₀ / 2, ref_nonneg := href,
      R_len := by rw [hRlen]; exact hγlen, num := ch.num }
  exact ⟨pc, rfl, rfl, rfl, rfl, γ1, fun v => hγ1U v,
    hγ1len.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

end O1CPChart

/-- **An exposed chart centred at a nonsingular point `s`** (the proof of `o1pers_exists_pointChart`, steps 1–4 and
7: S11's short germ at `s` inside `O`, the cube, `N` successful annuli about `s`). -/
theorem o1cp_exists_chart {A : Type*} (hd : 0 < d) (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (hG : S11.B_GeodesicInput E) (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    {O : Set (Space d)} (hO : IsOpen O) {T δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {s : Space d} (hsO : s ∈ O) (hs : E.Nonsingular s) :
    ∃ ch : O1CPChart E inner outer work success C0 T δ₀ O, ch.c = s := by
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
  -- 7. the germ of `s` as a path
  obtain ⟨γ2, hγ2len, hγ2range⟩ := exists_path_of_curve (X := E.Space) (P := E.pt ∘ P) ht.le hP.2
  have hs0 : (E.pt ∘ P) 0 = E.pt s := by simp only [Function.comp_apply, hP0]
  let γ2' : Path (E.pt s) (E.pt (P t)) := γ2.cast hs0.symm rfl
  have hγ2'len : pathLength γ2' = E.len P 0 t := hγ2len
  have hnum : δ₀ / 2 + C0 * (δ₀ / 2 + T) / N < δ₀ := by linarith
  have hgermO : ∀ v, E.val (γ2' v) ∈ O := by
    intro v
    obtain ⟨w, hw, hwv⟩ := hγ2range (mem_range_self v)
    have : E.val (γ2' v) = P w := by
      show E.val (γ2 v) = P w
      rw [← hwv]; rfl
    rw [this]
    exact hPO hw
  have hgermlen : pathLength γ2' ≤ ENNReal.ofReal L0 := by
    rw [hγ2'len, hL0def, ENNReal.ofReal_toReal hPfin.ne]
  let ch : O1CPChart E inner outer work success C0 T δ₀ O :=
    { c := s, c_ns := hs, ρ := ρ, ρ_pos := hρ, cbox_sub := hcbox, N := N, N_pos := hN, ann := ann,
      succ := hsucc, c_mem := hsin, outer_sub := houter, work_sub := hwork, disj := hdisj, e := P t,
      e_exit := hexit, germ := γ2', germ_O := hgermO, L := L0, L_nonneg := hL0, L_lt := hL0δ,
      germ_len := hgermlen, num := hnum }
  exact ⟨ch, rfl⟩

/-- **Finitely many exposed charts, centred on a compact set of nonsingular points, cover it.** -/
theorem o1cp_exists_cover {A : Type*} (hd : 0 < d) (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (hG : S11.B_GeodesicInput E) (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (success : A → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    {O S : Set (Space d)} (hO : IsOpen O) (hS : IsCompact S) (hSO : S ⊆ O)
    (hns : ∀ x ∈ S, E.Nonsingular x) {T δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (F : Finset S) (ch : S → O1CPChart E inner outer work success C0 T δ₀ O),
      (∀ x : S, (ch x).c = x) ∧ S ⊆ ⋃ x : F, (ch x.1).hole := by
  classical
  have hpt : ∀ x : S, ∃ ch : O1CPChart E inner outer work success C0 T δ₀ O, ch.c = x := fun x =>
    o1cp_exists_chart hd E hval hG inner outer work success C0 hIO hband hdens hO hδ₀ (hSO x.2) (hns x x.2)
  choose ch hch using hpt
  have hcover : S ⊆ ⋃ x : S, (ch x).hole := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, by have h := (ch ⟨x, hx⟩).c_mem_hole; rwa [hch] at h⟩
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S => (ch x).hole) (fun x => (ch x).isOpen_hole) hcover
  refine ⟨F, ch, hch, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hF hx)
  exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

/-! ## The charts of S16's frame -/

section Frame

variable {n : ℕ} {D E : ExtMetric (Space d)} {U W : Set (Space d)} {aWall : ℝ} {a' : Fin n → ℝ}

/-- **Exposed charts for S16's frame**: one finite family per leaf gate, centred on the stub piece beyond `ρ` in
the region `gate ∩ {q > r₀}`, and one per cut side, centred on the tree's slab piece in `cutNbhd ∩ {q < r₀}`. -/
structure O1CPCharts (Fr : O1GeoFrame D E U W aWall a') {A : Type*} (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0) (δ₀ Tch : ℝ) where
  ιL : Fin n → Type
  finL : ∀ i, Finite (ιL i)
  chL : ∀ i, ιL i →
    O1CPChart E inner outer work success C0 Tch δ₀ (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y})
  cL : ∀ i j, (chL i j).c ∈ Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y}
  coverL : ∀ i, Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y} ⊆ ⋃ j, (chL i j).hole
  ιC : Fin n → Bool → Type
  finC : ∀ R s, Finite (ιC R s)
  chC : ∀ R s, ιC R s →
    O1CPChart E inner outer work success C0 Tch δ₀ (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀})
  cC : ∀ R s j, (chC R s j).c ∈ Fr.T ∩ o1geoSlab Fr R s
  coverC : ∀ R s, Fr.T ∩ o1geoSlab Fr R s ⊆ ⋃ j, (chC R s j).hole

/-- **O1-Geo's charts from the exposed ones**: holes and contact locations are the unions over each family; the
chart conclusions (with the arc anchors) come from the centres' germs (`O1CPChart.gate`,
`o1pers_strict_of_points`). -/
def O1CPCharts.toCharts {Fr : O1GeoFrame D E U W aWall a'} {A : Type*} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {δ₀ Tch : ℝ}
    (X : O1CPCharts Fr inner outer work success C0 δ₀ Tch) (hval : Continuous E.val)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) (hT : 0 ≤ Tch) :
    O1GeoCharts Fr δ₀ Tch where
  holeL i := ⋃ j, (X.chL i j).hole
  JL i := ⋃ j, (X.chL i j).loc
  holeL_open i := isOpen_iUnion fun j => (X.chL i j).isOpen_hole
  stub_holeL := X.coverL
  holeL_sub i := iUnion_subset fun j => (X.chL i j).hole_sub hIO
  JL_compact i := by
    have := X.finL i
    exact isCompact_iUnion fun j => (X.chL i j).isCompact_loc
  JL_sub i := iUnion_subset fun j => (X.chL i j).loc_sub
  chartL i := by
    have hqc : Continuous Fr.q := Fr.continuous_q
    have hOK : Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ o1geoLeafK Fr i := fun x hx =>
      ⟨subset_closure hx.1, Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hx.2)⟩
    have hHK : Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y} ⊆ o1geoLeafK Fr i := fun x hx =>
      ⟨subset_closure (Fr.stub_gate i hx.1), Or.inr hx.1⟩
    exact o1pers_strict_of_points E (fun j => (X.chL i j).c) (fun j => (X.chL i j).ρ)
      (fun j => (X.chL i j).hole)
      (fun j => (X.chL i j).gate hval hconn hband hIO hT
        ((obox_subset_cbox _ _).trans (X.chL i j).cbox_sub) hOK (X.cL i j) hHK)
      (fun j => subset_iUnion (fun j => (X.chL i j).loc) j)
  holeC R s := ⋃ j, (X.chC R s j).hole
  JC R s := ⋃ j, (X.chC R s j).loc
  holeC_open R s := isOpen_iUnion fun j => (X.chC R s j).isOpen_hole
  T_holeC := X.coverC
  holeC_sub R s := iUnion_subset fun j => (X.chC R s j).hole_sub hIO
  JC_compact R s := by
    have := X.finC R s
    exact isCompact_iUnion fun j => (X.chC R s j).isCompact_loc
  JC_sub R s := iUnion_subset fun j => (X.chC R s j).loc_sub
  chartC R s := by
    have hOK : cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ⊆ {y | Fr.q y ≤ Fr.r₀} := fun x hx =>
      (show Fr.q x < Fr.r₀ from hx.2).le
    have hHK : Fr.T ∩ o1geoSlab Fr R s ⊆ {y | Fr.q y ≤ Fr.r₀} := fun y hy =>
      (frame_cut_anchor Fr R s hy.1 hy.2).2.2.le
    exact o1pers_strict_of_points E (fun j => (X.chC R s j).c) (fun j => (X.chC R s j).ρ)
      (fun j => (X.chC R s j).hole)
      (fun j => (X.chC R s j).gate hval hconn hband hIO hT
        ((obox_subset_cbox _ _).trans (X.chC R s j).cbox_sub) hOK (X.cC R s j) hHK)
      (fun j => subset_iUnion (fun j => (X.chC R s j).loc) j)

/-- **Exposed charts exist for every frame** (Lemma 13.12 at the stub pieces beyond `ρ` and the tree's slab
pieces, with everything recorded). -/
theorem o1cp_exists_charts (hd : 0 < d) {D : ExtMetric (Space d)} (E : ExtMetric (Space d))
    (hval : Continuous E.val) (hG : S11.B_GeodesicInput E) {A : Type*} (inner outer : A → RationalCube d)
    (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    {U W : Set (Space d)} {aWall : ℝ} {a' : Fin n → ℝ} (Fr : O1GeoFrame D E U W aWall a')
    (hTc : IsCompact Fr.T) {δ₀ Tch : ℝ} (hδ₀ : 0 < δ₀) :
    Nonempty (O1CPCharts Fr inner outer work success C0 δ₀ Tch) := by
  classical
  have hqc : Continuous Fr.q := Fr.continuous_q
  have hρ0 : Fr.r₀ < o1geoρ Fr := by simp only [o1geoρ]; linarith [Fr.h₀₁]
  have hleaf : ∀ i : Fin n, ∃ (F : Finset ↥(Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y}))
      (ch : ↥(Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y}) →
        O1CPChart E inner outer work success C0 Tch δ₀ (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y})),
      (∀ x, (ch x).c = x) ∧ Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y} ⊆ ⋃ x : F, (ch x.1).hole := fun i =>
    o1cp_exists_cover hd E hval hG inner outer work success C0 hIO hband hdens
      ((Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc))
      ((Fr.stub_compact i).inter_right (isClosed_le continuous_const hqc))
      (fun x hx => ⟨Fr.stub_gate i hx.1, lt_of_lt_of_le hρ0 hx.2⟩)
      (fun x hx => Fr.stub_nonsingular i x hx.1) hδ₀
  choose FL chL hcL hcovL using hleaf
  have hslabc : ∀ R s, IsClosed (o1geoSlab Fr R s) := fun R s =>
    isClosed_Icc.preimage (continuous_cutCoordOf Fr.cut R s)
  have hcut : ∀ (R : Fin n) (s : Bool), ∃ (F : Finset ↥(Fr.T ∩ o1geoSlab Fr R s))
      (ch : ↥(Fr.T ∩ o1geoSlab Fr R s) →
        O1CPChart E inner outer work success C0 Tch δ₀ (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀})),
      (∀ x, (ch x).c = x) ∧ Fr.T ∩ o1geoSlab Fr R s ⊆ ⋃ x : F, (ch x.1).hole := fun R s =>
    o1cp_exists_cover hd E hval hG inner outer work success C0 hIO hband hdens
      ((isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const))
      (hTc.inter_right (hslabc R s))
      (fun y hy => ⟨(frame_cut_anchor Fr R s hy.1 hy.2).1, (frame_cut_anchor Fr R s hy.1 hy.2).2.2⟩)
      (fun y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.1) hδ₀
  choose FC chC hcC hcovC using hcut
  let X : O1CPCharts Fr inner outer work success C0 δ₀ Tch :=
    { ιL := fun i => ↥(FL i), finL := fun i => inferInstance, chL := fun i j => chL i j.1,
      cL := fun i j => by rw [hcL i j.1]; exact j.1.2, coverL := hcovL,
      ιC := fun R s => ↥(FC R s), finC := fun R s => inferInstance, chC := fun R s j => chC R s j.1,
      cC := fun R s j => by rw [hcC R s j.1]; exact j.1.2, coverC := hcovC }
  exact ⟨X⟩

end Frame

end PositiveQMetric

#print axioms PositiveQMetric.O1CPChart.gate
#print axioms PositiveQMetric.O1CPChart.anchor
#print axioms PositiveQMetric.o1cp_exists_chart
#print axioms PositiveQMetric.o1cp_exists_cover
#print axioms PositiveQMetric.o1cp_exists_charts
