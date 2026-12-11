import PositiveQMetric.S17.PortMenuCover

/-!
# SV-17.11: anchored clipped-core events with their menu and ports fixed

Lemma 13.23 (paper pp. 72–73, text lines 3846–3866) uses the anchored clipped
cores of Lemma 12.14 (SV-12.8) twice: in the limit, to build the pendant port
arc and the short access from a representative contact to the rational
exterior port `q`; in the approximants, "apply the same retained successes and
strict unit bound to `P_{i,n}`, obtaining `x_{i,n}`-to-`q_i` cost `< η/2`".
The second use needs the *same* port `q` in every approximation, i.e. the
event with its finite menu and rational ports fixed — exactly the discrete
coordinates retained by the enhancement (SV-17.9).

`AnchoredEventWith` is the body of `S16AnchoredClippedCoreEvent` with
`menu, q, p, y` as parameters (`s16Event_iff_exists_with` is `Iff.rfl`).
`access_of_eventWith` and `pendantWitness_of_eventWith` repeat the access and
pendant constructions of `s16_pendant_access_on_successful_annulus`, but
return the event's own port `q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

variable {d : ℕ}

/-- The anchored clipped-core event of SV-12.8 / Lemma 12.14 with its finite
menu and rational ports fixed. -/
def AnchoredEventWith (E : ExtMetric (Space d)) (V : RationalCube d)
    (g : S16ClippedAnnulusGeometry d) (unit C H a : ℝ) (menu : Finset (Fin d → ℚ))
    (q p y : Fin d → ℚ) : Prop :=
  menu.Nonempty ∧ HigherDimLFPP.ratPt q ∉ closure V.openSet ∧
    HigherDimLFPP.ratPt p ∈ V.openSet ∧
    S16OnOpenCubeFace V (HigherDimLFPP.ratPt y) ∧
    HigherDimLFPP.ratPt y ∈ frontier V.openSet ∧
    ∃ (outward : Path (E.pt (HigherDimLFPP.ratPt y)) (E.pt (HigherDimLFPP.ratPt q)))
      (inward : Path (E.pt (HigherDimLFPP.ratPt y)) (E.pt (HigherDimLFPP.ratPt p)))
      (core : ∀ v : menu, Path (E.pt (HigherDimLFPP.ratPt q))
        (E.pt (HigherDimLFPP.ratPt v))),
      (∀ t : unitInterval, E.val (outward t) ∈ g.working ∧
        (t ≠ 0 → E.val (outward t) ∉ closure V.openSet)) ∧
      (∀ t : unitInterval, E.val (inward t) ∈ g.working ∧
        (t ≠ 0 → E.val (inward t) ∈ V.openSet)) ∧
      (∀ (v : menu) t, E.val (core v t) ∈ g.working ∧
        E.val (core v t) ∉ closure V.openSet) ∧
      pathLength outward + pathLength inward + (∑ v : menu, pathLength (core v)) ≤
        ENNReal.ofReal (H * unit) ∧
      ∀ (P : ℝ → Space d) (s t : ℝ),
        E.IsCurve P s t → ContinuousOn P (Icc s t) → E.len P s t ≠ ∞ →
        MapsTo P (Icc s t)
          {z | g.radial z ∈ Icc g.innerRadius g.outerRadius ∧ z ∉ V.openSet} →
        g.radial (P s) = g.innerRadius → g.radial (P t) = g.outerRadius →
        ENNReal.ofReal (a * unit) ≤ E.len P s t ∧
          ∃ u ∈ Icc s t, ∃ v : menu,
            ∃ link : Path (E.pt (P u)) (E.pt (HigherDimLFPP.ratPt v)),
              (∀ r, E.val (link r) ∈ g.working ∧ E.val (link r) ∉ V.openSet) ∧
              pathLength link ≤ ENNReal.ofReal C * E.len P s t

/-- The SV-12.8 event is the existence of its fixed-menu form. -/
theorem s16Event_iff_exists_with (E : ExtMetric (Space d)) (V : RationalCube d)
    (g : S16ClippedAnnulusGeometry d) (unit C H a : ℝ) :
    S16AnchoredClippedCoreEvent E V g unit C H a ↔
      ∃ menu q p y, AnchoredEventWith E V g unit C H a menu q p y :=
  Iff.rfl

/-- Access from the start of a short crossing arm to the event's own port `q`,
in any open region containing the arm and the working buffer. -/
theorem access_of_eventWith {E : ExtMetric (Space d)} {V : RationalCube d}
    {g : S16ClippedAnnulusGeometry d} {unit C H a τ η T : ℝ}
    {menu : Finset (Fin d → ℚ)} {q p y : Fin d → ℚ}
    (hevent : AnchoredEventWith E V g unit C H a menu q p y)
    (ha : 0 < a) (hC : 0 ≤ C) (hH : 0 ≤ H) (hτ : 0 < τ)
    (hη : 0 < η) (hbudget : (1 + C) * τ + H * (τ / a) < η)
    (P : ℝ → Space d) (hP : E.IsCurve P 0 T)
    (hPambient : ContinuousOn P (Icc 0 T))
    (hPshort : E.len P 0 T < ENNReal.ofReal τ)
    (hPoutside : ∀ t ∈ Icc 0 T, P t ∉ V.openSet)
    (hstart : g.radial (P 0) < g.innerRadius)
    (hend : g.outerRadius ≤ g.radial (P T))
    (G : Set (Space d)) (hPG : MapsTo P (Icc 0 T) G)
    (hworking : g.working ⊆ G) :
    (unit < τ / a) ∧
    ∃ access : Path (E.pt (P 0)) (E.pt (HigherDimLFPP.ratPt q)),
      pathLength access < ENNReal.ofReal η ∧
      ∀ t, E.val (access t) ∈ G ∧ E.val (access t) ∉ V.openSet := by
  obtain ⟨_, _, _, _, _, outward, inward, core, _, _, hcore, htotal, harms⟩ := hevent
  have hradial : ContinuousOn (g.radial ∘ P) (Icc 0 T) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist _).comp_continuousOn hPambient
  obtain ⟨s, t, hs, ht, hst, hgs, hgt, hband, _, _⟩ :=
    s16_exists_last_lower_first_upper hP.1 hradial g.inner_lt_outer hstart.le hend
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have harmlen : E.len P s t ≤ E.len P 0 T := curveLength_mono (E.pt ∘ P) hs.1 ht.2
  have hPfinite : E.len P 0 T ≠ ∞ := ne_top_of_lt hPshort
  obtain ⟨hlower, u, hu, v, link, hlink, hlinklen⟩ := harms P s t
    ⟨hst.le, hP.2.mono hsub⟩ (hPambient.mono hsub)
    (ne_top_of_le_ne_top hPfinite harmlen)
    (fun r hr => ⟨hband hr, hPoutside r (hsub hr)⟩) hgs hgt
  have hunit : unit < τ / a := by
    have hlt : ENNReal.ofReal (a * unit) < ENNReal.ofReal τ :=
      hlower.trans harmlen |>.trans_lt hPshort
    have hreal := (ENNReal.ofReal_lt_ofReal_iff hτ).mp hlt
    exact (lt_div_iff₀ ha).mpr (by nlinarith)
  have hHunit : H * unit ≤ H * (τ / a) := mul_le_mul_of_nonneg_left hunit.le hH
  have hcorele : pathLength (core v) ≤ ENNReal.ofReal (H * unit) := by
    have hsum : pathLength (core v) ≤ ∑ z : menu, pathLength (core z) :=
      Finset.single_le_sum (f := fun z : menu => pathLength (core z))
        (fun _ _ => bot_le) (Finset.mem_univ v)
    exact hsum.trans (le_add_self.trans htotal)
  have hpref : E.len P 0 u ≤ E.len P 0 T :=
    curveLength_mono (E.pt ∘ P) le_rfl (hu.2.trans ht.2)
  obtain ⟨initial, hinitiallen, hinitialrange⟩ := exists_path_of_curve
    (hs.1.trans hu.1) (hP.2.mono (Icc_subset_Icc le_rfl (hu.2.trans ht.2)))
  let access := (initial.trans link).trans (core v).symm
  have haccesslen : pathLength access ≤
      ENNReal.ofReal ((1 + C) * τ + H * (τ / a)) := by
    dsimp [access]
    rw [pathLength_trans, pathLength_trans, pathLength_symm, hinitiallen]
    calc
      E.len P 0 u + pathLength link + pathLength (core v)
          ≤ ENNReal.ofReal τ + ENNReal.ofReal C * ENNReal.ofReal τ +
              ENNReal.ofReal (H * (τ / a)) :=
        add_le_add (add_le_add (hpref.trans hPshort.le)
          (hlinklen.trans (mul_le_mul' le_rfl (harmlen.trans hPshort.le))))
          (hcorele.trans (ENNReal.ofReal_le_ofReal hHunit))
      _ = ENNReal.ofReal ((1 + C) * τ + H * (τ / a)) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add hτ.le (mul_nonneg hC hτ.le),
          ← ENNReal.ofReal_add (by positivity : 0 ≤ τ + C * τ)
            (mul_nonneg hH (div_nonneg hτ.le ha.le))]
        congr 1
        ring
  refine ⟨hunit, access, haccesslen.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hbudget), ?_⟩
  have hinitialside : ∀ r, E.val (initial r) ∈ G ∧ E.val (initial r) ∉ V.openSet := by
    intro r
    obtain ⟨z, hz, heq⟩ := hinitialrange (mem_range_self r)
    have hzT : z ∈ Icc 0 T := ⟨hz.1, hz.2.trans (hu.2.trans ht.2)⟩
    have heq' : P z = E.val (initial r) := congrArg E.val heq
    exact heq' ▸ ⟨hPG hzT, hPoutside z hzT⟩
  intro r
  dsimp [access]
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply]
    split_ifs
    · exact hinitialside _
    · exact ⟨hworking (hlink _).1, (hlink _).2⟩
  · exact ⟨hworking (hcore _ _).1, fun hbad => (hcore _ _).2 (subset_closure hbad)⟩

/-- A pendant witness whose port is the event's own `q`, from a short crossing
arm. The pendant arc is built from the event's outward/inward side paths. -/
theorem pendantWitness_of_eventWith {E : ExtMetric (Space d)} {V : RationalCube d}
    {g : S16ClippedAnnulusGeometry d} {unit C H a τ η T : ℝ}
    {menu : Finset (Fin d → ℚ)} {q p y : Fin d → ℚ}
    (hevent : AnchoredEventWith E V g unit C H a menu q p y)
    (ha : 0 < a) (hC : 0 ≤ C) (hH : 0 ≤ H) (hτ : 0 < τ)
    (hη : 0 < η) (hbudget : (1 + C) * τ + H * (τ / a) < η)
    (P : ℝ → Space d) (hP : E.IsCurve P 0 T)
    (hPambient : ContinuousOn P (Icc 0 T))
    (hPshort : E.len P 0 T < ENNReal.ofReal τ)
    (hPoutside : ∀ t ∈ Icc 0 T, P t ∉ V.openSet)
    (hstart : g.radial (P 0) < g.innerRadius)
    (hend : g.outerRadius ≤ g.radial (P T))
    (G : Set (Space d)) (hPG : MapsTo P (Icc 0 T) G)
    (hworking : g.working ⊆ G) (x : Space d) (hx : P 0 = x) :
    ∃ W : S16PendantWitness E V x G η, W.q = q := by
  obtain ⟨hunit, access, hacc, haccrange⟩ := access_of_eventWith hevent ha hC hH hτ hη hbudget
    P hP hPambient hPshort hPoutside hstart hend G hPG hworking
  obtain ⟨_, hq, hp, hyface, hy, outward, inward, core, hout, hin, _, htotal, _⟩ := hevent
  have hbody : pathLength outward + pathLength inward ≤ ENNReal.ofReal (H * unit) :=
    le_trans le_self_add htotal
  have houtfinite : pathLength outward ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_trans le_self_add hbody)
  have hinfinite : pathLength inward ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_trans le_add_self hbody)
  obtain ⟨F, hFinj, hFlen, hFrange, hFy, hFout, hFin⟩ :=
    s16_exists_simple_pendant_from_side_paths E V.openSet V.isOpen hy hq hp
      outward inward houtfinite hinfinite (fun r hr => (hout r).2 hr)
      (fun r hr => (hin r).2 hr)
  have hHunit : H * unit ≤ H * (τ / a) := mul_le_mul_of_nonneg_left hunit.le hH
  have hpendantbudget : H * (τ / a) < η := by
    have : 0 ≤ (1 + C) * τ := by positivity
    linarith
  refine ⟨{
    q := q
    p := p
    y := y
    q_outside := hq
    p_inside := hp
    y_openFace := hyface
    y_boundary := hy
    pendant := F
    pendant_injective := hFinj
    pendant_short := ?_
    pendant_range := ?_
    pendant_midpoint := hFy
    pendant_exterior := hFout
    pendant_interior := hFin
    access := access.cast (congrArg E.pt hx.symm) rfl
    access_short := hacc
    access_range := haccrange }, rfl⟩
  · exact (hFlen.trans hbody).trans_lt ((ENNReal.ofReal_le_ofReal hHunit).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hpendantbudget))
  · intro r
    have hm := hFrange ⟨F r, mem_range_self r, rfl⟩
    rcases hm with ⟨_, ⟨z, rfl⟩, heq⟩ | ⟨_, ⟨z, rfl⟩, heq⟩
    · exact heq ▸ hworking (hout z).1
    · exact heq ▸ hworking (hin z).1

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.s16Event_iff_exists_with
#print axioms PositiveQMetric.S17.access_of_eventWith
#print axioms PositiveQMetric.S17.pendantWitness_of_eventWith
