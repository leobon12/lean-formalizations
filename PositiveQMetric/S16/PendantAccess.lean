import PositiveQMetric.S16.BoundaryAccess
import PositiveQMetric.S16.WallCrossing

/-!
# Actual pendant access from clipped annuli (SV-16.4)

Lemma 13.16, text lines 3530–3553, applies the successful anchored clipped
annulus of Lemma 12.14 to an original short closed-exterior germ. The seed
link is concatenated with the original initial and the actual finite exterior
core; the two strict sides are loop-erased separately. No access from an
arbitrary collector contact to a rational port is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric

open Set Filter Topology LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

/-- SV-16.4's deterministic successful-annulus step: an original short exterior
arm supplies actual access to a rational exterior port and an actual simple
pendant crossing the open face exactly once. All curves remain in `G`. -/
theorem s16_pendant_access_on_successful_annulus {d : ℕ}
    (E : ExtMetric (Space d)) (V : RationalCube d)
    (g : S16ClippedAnnulusGeometry d) {unit C H a τ η T : ℝ}
    (hevent : S16AnchoredClippedCoreEvent E V g unit C H a)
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
    ∃ q p y : Fin d → ℚ,
      HigherDimLFPP.ratPt q ∉ closure V.openSet ∧
      HigherDimLFPP.ratPt p ∈ V.openSet ∧
      S16OnOpenCubeFace V (HigherDimLFPP.ratPt y) ∧
      HigherDimLFPP.ratPt y ∈ frontier V.openSet ∧
      ∃ F : Path (E.pt (HigherDimLFPP.ratPt q)) (E.pt (HigherDimLFPP.ratPt p)),
        Function.Injective F ∧ pathLength F < ENNReal.ofReal η ∧
        (∀ t, E.val (F t) ∈ G) ∧
        E.val (F ⟨1 / 2, by constructor <;> norm_num⟩) = HigherDimLFPP.ratPt y ∧
        (∀ t : unitInterval, (t : ℝ) < 1 / 2 → E.val (F t) ∉ closure V.openSet) ∧
        (∀ t : unitInterval, 1 / 2 < (t : ℝ) → E.val (F t) ∈ V.openSet) ∧
        ∃ access : Path (E.pt (P 0)) (E.pt (HigherDimLFPP.ratPt q)),
          pathLength access < ENNReal.ofReal η ∧
          ∀ t, E.val (access t) ∈ G ∧ E.val (access t) ∉ V.openSet := by
  obtain ⟨menu, q, p, y, _, hq, hp, hyface, hy, outward, inward, core,
    hout, hin, hcore, htotal, harms⟩ := hevent
  have hradial : ContinuousOn (g.radial ∘ P) (Icc 0 T) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist _).comp_continuousOn hPambient
  obtain ⟨s, t, hs, ht, hst, hgs, hgt, hband, _, _⟩ :=
    s16_exists_last_lower_first_upper hP.1 hradial g.inner_lt_outer hstart.le hend
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have harmlen : E.len P s t ≤ E.len P 0 T :=
    curveLength_mono (E.pt ∘ P) hs.1 ht.2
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
  have hbudgetENN : ENNReal.ofReal ((1 + C) * τ + H * (τ / a)) < ENNReal.ofReal η :=
    (ENNReal.ofReal_lt_ofReal_iff hη).mpr hbudget
  have hpendantbudget : H * (τ / a) < η := by
    have : 0 ≤ (1 + C) * τ := by positivity
    linarith
  refine ⟨q, p, y, hq, hp, hyface, hy, F, hFinj,
    hFlen.trans hbody |>.trans_lt ?_, ?_, hFy, hFout, hFin,
    access, haccesslen.trans_lt hbudgetENN, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal hHunit).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hpendantbudget)
  · intro r
    have hm := hFrange ⟨F r, mem_range_self r, rfl⟩
    rcases hm with ⟨_, ⟨z, rfl⟩, heq⟩ | ⟨_, ⟨z, rfl⟩, heq⟩
    · exact heq ▸ hworking (hout z).1
    · exact heq ▸ hworking (hin z).1
  · have hinitialside : ∀ r, E.val (initial r) ∈ G ∧ E.val (initial r) ∉ V.openSet := by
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

/-- Literal output geometry of one pendant: the two rational endpoints, its
rational open-face contact, and the actual two finite paths. This is finite
geometric data, rather than a universal local shortcut contract. -/
structure S16PendantWitness {d : ℕ} (E : ExtMetric (Space d))
    (V : RationalCube d) (x : Space d) (G : Set (Space d)) (η : ℝ) where
  q : Fin d → ℚ
  p : Fin d → ℚ
  y : Fin d → ℚ
  q_outside : HigherDimLFPP.ratPt q ∉ closure V.openSet
  p_inside : HigherDimLFPP.ratPt p ∈ V.openSet
  y_openFace : S16OnOpenCubeFace V (HigherDimLFPP.ratPt y)
  y_boundary : HigherDimLFPP.ratPt y ∈ frontier V.openSet
  pendant : Path (E.pt (HigherDimLFPP.ratPt q)) (E.pt (HigherDimLFPP.ratPt p))
  pendant_injective : Function.Injective pendant
  pendant_short : pathLength pendant < ENNReal.ofReal η
  pendant_range : ∀ t, E.val (pendant t) ∈ G
  pendant_midpoint : E.val (pendant ⟨1 / 2, by constructor <;> norm_num⟩) =
    HigherDimLFPP.ratPt y
  pendant_exterior : ∀ t : unitInterval, (t : ℝ) < 1 / 2 →
    E.val (pendant t) ∉ closure V.openSet
  pendant_interior : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
    E.val (pendant t) ∈ V.openSet
  access : Path (E.pt x) (E.pt (HigherDimLFPP.ratPt q))
  access_short : pathLength access < ENNReal.ofReal η
  access_range : ∀ t, E.val (access t) ∈ G ∧ E.val (access t) ∉ V.openSet

/-- SV-16.4, the all-point specialization of the annular construction: every
actual nonconstant finite closed-exterior germ at a boundary contact has
arbitrarily short pendant access inside each prescribed open neighborhood.
The only inputs are the earlier augmented local event and its all-point
density, with their parameters fixed before the tested germ. -/
theorem s16_exists_pendant_access {d : ℕ} {Λ : Type*}
    (E : ExtMetric (Space d)) (hEuclidean : Continuous E.val) (V : RationalCube d)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ) (unit : Λ → ℝ)
    {C H a : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (ha : 0 < a)
    (hcore : S16AnchoredClippedCoreInput E V geometry good unit C H a)
    (hdensity : S16AllPointClippedDensityInput V geometry good)
    {x z : Space d} (hx : x ∈ frontier V.openSet) (hxz : x ≠ z)
    (germ : Path (E.pt x) (E.pt z)) (hgerm : pathLength germ ≠ ∞)
    (hgermoutside : ∀ t, E.val (germ t) ∉ V.openSet)
    (G : Set (Space d)) (hG : IsOpen G) (hxG : x ∈ G) {η : ℝ} (hη : 0 < η) :
    Nonempty (S16PendantWitness E V x G η) := by
  let K : ℝ := 1 + C + H / a
  have hK : 0 < K := by dsimp [K]; positivity
  let τ : ℝ := η / (2 * K)
  have hτ : 0 < τ := div_pos hη (by positivity)
  have hbudget : (1 + C) * τ + H * (τ / a) < η := by
    have heq : (1 + C) * τ + H * (τ / a) = η / 2 := by
      dsimp [τ, K]
      field_simp
    rw [heq]
    linarith
  obtain ⟨L, R, hL, hR, hRrange, hR0, _, hRinj, hRlen⟩ :=
    E.s16_exists_simple_connector hxz germ hgerm
  obtain ⟨t, ht, htL, hnonconstant, hRG, hRshort⟩ :=
    s16_exists_short_initial_subarc E hEuclidean R L hL hR
      (ne_top_of_le_ne_top hgerm hRlen) hRinj G hG (hR0.symm ▸ hxG) τ hτ
  obtain ⟨r, hr, hballG⟩ := Metric.isOpen_iff.mp hG x hxG
  have hd : 0 < dist (R t) x := dist_pos.mpr (by simpa only [hR0] using hnonconstant)
  let ε := min r (dist (R t) x / 2)
  have hε : 0 < ε := lt_min hr (by positivity)
  obtain ⟨l, _, hgood, _, hshrink⟩ := hdensity x hx
  obtain ⟨n, hn⟩ := (hshrink ε hε).exists
  have hworking : (geometry (l n)).working ⊆ G := by
    intro v hv
    exact hballG (Metric.ball_subset_ball (min_le_left _ _) (hn (Or.inr hv)))
  have hend : (geometry (l n)).outerRadius ≤ (geometry (l n)).radial (R t) := by
    by_contra hbad
    have hmem : R t ∈ (geometry (l n)).outerFill := (not_le.mp hbad).le
    have hdist := hn (Or.inl hmem)
    rw [Metric.mem_ball] at hdist
    have hεdist : ε ≤ dist (R t) x / 2 := min_le_right _ _
    linarith
  obtain ⟨q, p, y, hq, hp, hyface, hy, F, hFinj, hFshort, hFG, hFy, hFout, hFin,
    access, haccessshort, haccessrange⟩ :=
    s16_pendant_access_on_successful_annulus E V (geometry (l n))
      (hcore (l n) (hgood n).1).2 ha hC hH hτ hη hbudget R
      ⟨ht.le, hR.2.mono (Icc_subset_Icc le_rfl htL)⟩
      (hEuclidean.comp_continuousOn (hR.2.mono (Icc_subset_Icc le_rfl htL)))
      hRshort (fun u hu => by
        obtain ⟨_, ⟨v, rfl⟩, heq⟩ := hRrange ⟨hu.1, hu.2.trans htL⟩
        exact heq ▸ hgermoutside v)
      (by simpa only [hR0] using (hgood n).2) hend G hRG hworking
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
    pendant_short := hFshort
    pendant_range := hFG
    pendant_midpoint := hFy
    pendant_exterior := hFout
    pendant_interior := hFin
    access := access.cast (congrArg E.pt hR0.symm) rfl
    access_short := ?_
    access_range := ?_ }⟩
  · exact haccessshort
  · exact haccessrange

namespace S16PendantWitness

/-- The strict halves make the boundary intersection exactly the advertised
single rational open-face point; this follows from the actual pendant image. -/
theorem boundary_intersection {d : ℕ} {E : ExtMetric (Space d)}
    {V : RationalCube d} {x : Space d} {G : Set (Space d)} {η : ℝ}
    (W : S16PendantWitness E V x G η) :
    (E.val '' range W.pendant) ∩ frontier V.openSet = {HigherDimLFPP.ratPt W.y} := by
  ext z
  constructor
  · rintro ⟨⟨_, ⟨t, rfl⟩, rfl⟩, hz⟩
    have ht : (t : ℝ) = 1 / 2 := by
      rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
      · exact (W.pendant_exterior t hlt (frontier_subset_closure hz)).elim
      · exact heq
      · have hnot : E.val (W.pendant t) ∉ V.openSet := by
          rw [V.isOpen.frontier_eq] at hz
          exact hz.2
        exact (hnot (W.pendant_interior t hgt)).elim
    have hparam : t = ⟨1 / 2, by constructor <;> norm_num⟩ := Subtype.ext ht
    simpa only [mem_singleton_iff, hparam] using W.pendant_midpoint
  · rintro rfl
    exact ⟨⟨_, mem_range_self _, W.pendant_midpoint⟩, W.y_boundary⟩

/-- Each actual pendant is an ambient embedded compact arc as soon as the
inverse-modulus bridge makes the metric topology finer than the ambient one. -/
theorem isClosedEmbedding {d : ℕ} {E : ExtMetric (Space d)}
    {V : RationalCube d} {x : Space d} {G : Set (Space d)} {η : ℝ}
    (W : S16PendantWitness E V x G η) (hEuclidean : Continuous E.val) :
    IsClosedEmbedding (E.val ∘ W.pendant) := by
  apply (hEuclidean.comp W.pendant.continuous).isClosedEmbedding
  intro s t hst
  apply W.pendant_injective
  exact hst

/-- Appending the new port access to an original contact-net path increases
its tolerance by less than the chosen `η`, and preserves the actual closed
exterior image and the prescribed neighborhood. -/
theorem append_contact_access {d : ℕ} {E : ExtMetric (Space d)}
    {V : RationalCube d} {x z : Space d} {G : Set (Space d)} {η ε : ℝ}
    (W : S16PendantWitness E V x G η) (hε : 0 < ε)
    (P : Path (E.pt z) (E.pt x)) (hP : pathLength P < ENNReal.ofReal ε)
    (hPG : ∀ t, E.val (P t) ∈ G ∧ E.val (P t) ∉ V.openSet) :
    ∃ Q : Path (E.pt z) (E.pt (HigherDimLFPP.ratPt W.q)),
      pathLength Q < ENNReal.ofReal (ε + η) ∧
      ∀ t, E.val (Q t) ∈ G ∧ E.val (Q t) ∉ V.openSet := by
  refine ⟨P.trans W.access, ?_, ?_⟩
  · rw [pathLength_trans]
    have hη : 0 < η := by
      by_contra hn
      have : ENNReal.ofReal η = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn)
      simpa only [this, not_lt_zero] using W.access_short
    rw [ENNReal.ofReal_add hε.le hη.le]
    exact ENNReal.add_lt_add hP W.access_short
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hPG _
    · exact W.access_range _

end S16PendantWitness

/-- SV-16.4 for a finite contact menu in chosen disjoint neighborhoods. The
actual pendant images are pairwise disjoint because each stays inside its
own prescribed neighborhood. Avoidance of fixed trial boxes is inherited
from those very same neighborhoods. -/
theorem s16_exists_finite_pendant_accesses {d : ℕ} {Λ I : Type*} [Fintype I]
    (E : ExtMetric (Space d)) (hEuclidean : Continuous E.val) (V : RationalCube d)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ) (unit : Λ → ℝ)
    {C H a : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (ha : 0 < a)
    (hcore : S16AnchoredClippedCoreInput E V geometry good unit C H a)
    (hdensity : S16AllPointClippedDensityInput V geometry good)
    (x z : I → Space d) (hx : ∀ i, x i ∈ frontier V.openSet)
    (hxz : ∀ i, x i ≠ z i)
    (germ : ∀ i, Path (E.pt (x i)) (E.pt (z i)))
    (hgerm : ∀ i, pathLength (germ i) ≠ ∞)
    (hgermoutside : ∀ i t, E.val (germ i t) ∉ V.openSet)
    (G : I → Set (Space d)) (hG : ∀ i, IsOpen (G i)) (hxG : ∀ i, x i ∈ G i)
    (hdisjoint : Pairwise (fun i j => Disjoint (G i) (G j)))
    (trial : Set (Space d)) (htrial : ∀ i, Disjoint (G i) trial)
    {η : ℝ} (hη : 0 < η) :
    ∃ W : ∀ i, S16PendantWitness E V (x i) (G i) η,
      Pairwise (fun i j => Disjoint (E.val '' range (W i).pendant)
        (E.val '' range (W j).pendant)) ∧
      ∀ i, Disjoint (E.val '' range (W i).pendant) trial := by
  classical
  let W : ∀ i, S16PendantWitness E V (x i) (G i) η := fun i => Classical.choice
    (s16_exists_pendant_access E hEuclidean V geometry good unit hC hH ha hcore hdensity
      (hx i) (hxz i) (germ i) (hgerm i) (hgermoutside i) (G i) (hG i) (hxG i) hη)
  have hWG (i : I) : E.val '' range (W i).pendant ⊆ G i := by
    rintro v ⟨_, ⟨t, rfl⟩, rfl⟩
    exact (W i).pendant_range t
  refine ⟨W, fun i j hij => (hdisjoint hij).mono (hWG i) (hWG j), ?_⟩
  exact fun i => (htrial i).mono_left (hWG i)

end PositiveQMetric
