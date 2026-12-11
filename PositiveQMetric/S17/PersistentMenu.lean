import PositiveQMetric.S17.PersistentCharts

/-!
# SV-17.11: the persistent finite port menu

Lemma 13.23, paper pp. 72–73, text lines 3844–3868, clauses 3–4 of blueprint
SV-17.11: a finite rational port menu covering every limiting contact at
closed-exterior cost `< η`, and, for all late approximations, every
approximating contact at cost `< η` (the blueprint allows `< 2η`).

Route (the paper's): the contact image of `K` is covered by finitely many
recorded SV-17.10 charts; each representative contact `x` gets a disjoint small
neighbourhood and, inside it, a small anchored clipped-core annulus with its
event (menu and ports fixed, `AnchoredEventWith`). In the limit: contact → `x`
by the chart (`< η/4`), `x` → `q` by the anchored access (`< η/2`). In the
approximants: contact → the approximating representative contact `x_n` by the
persistent chart, `x_n` → the *same* `q` by the retained anchored event applied
to the approximating representative arm itself, which crosses the anchored
annulus by the uniform constants of the incoming class (`incoming_exit`,
`incoming_len_le`). No recovery of a closed-constraint path is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

variable {d : ℕ}

/-- The anchored access from the contact of an incoming arm to the event's port,
in any comparable metric. -/
theorem anchored_access_of_arm {D' : LSCMetric (Space d)} {E' : ExtMetric (Space d)}
    {cstar C : ℝ} (hc : MetricComparable D'.toExtMetric E' cstar C)
    (V : RationalCube d) (c : ArmCollar (Space d)) (hcF : c.F = V.openSetᶜ)
    {g : S16ClippedAnnulusGeometry d} {unit Cc Hc a τ η : ℝ}
    {menu : Finset (Fin d → ℚ)} {q p y : Fin d → ℚ}
    (hevent : AnchoredEventWith E' V g unit Cc Hc a menu q p y)
    (ha : 0 < a) (hCc : 0 ≤ Cc) (hHc : 0 ≤ Hc) (hτ : 0 < τ) (hη : 0 < η)
    (hbudget : (1 + Cc) * τ + Hc * (τ / a) < η)
    (P : C(unitInterval, Space d)) {ellP : ℝ} (hP : Incoming D'.toExtMetric c P ellP)
    (T : unitInterval) (hlen : C * c.ellMax * (T : ℝ) < τ)
    (hstart : g.radial (P 0) < g.innerRadius) {x : Space d} {ε : ℝ} (hε : 0 ≤ ε)
    (hfill : g.outerFill ⊆ Metric.ball x ε) (hP0x : dist (P 0) x < ε)
    (hcross : c.H * (2 * ε) ^ c.beta < c.ellMin * (T : ℝ)) (hworkU : g.working ⊆ c.U) :
    ∃ access : Path (E'.pt (P 0)) (E'.pt (HigherDimLFPP.ratPt q)),
      pathLength access < ENNReal.ofReal η ∧
      ∀ t, E'.val (access t) ∈ c.U ∧ E'.val (access t) ∉ V.openSet := by
  have hD := incoming_actual_curve D' hP
  have hE := (hc.isCurve_iff _ 0 1).mp hD
  have hPc : Continuous (armExtension P) := continuous_IccExtend_iff.mpr P.continuous
  have h0 : armExtension P 0 = P 0 := by simpa using armExtension_apply P 0
  have hT : armExtension P T = P T := armExtension_apply P T
  have hend : g.outerRadius ≤ g.radial (armExtension P T) := by
    rw [hT]
    by_contra hbad
    have hfillT : P T ∈ g.outerFill := by
      simp only [S16ClippedAnnulusGeometry.outerFill, mem_ofPred_eq]
      exact (not_le.mp hbad).le
    have h1 := Metric.mem_ball.mp (hfill hfillT)
    have h2 := incoming_exit hP T hε hcross
    have h3 := dist_triangle (P 0) x (P T)
    rw [dist_comm x (P T)] at h3
    linarith
  obtain ⟨-, access, hacc, hrange⟩ := access_of_eventWith hevent ha hCc hHc hτ hη hbudget
    (armExtension P) ⟨T.2.1, hE.2.mono (Icc_subset_Icc le_rfl T.2.2)⟩ hPc.continuousOn
    ((incoming_len_le hc hP T).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hτ).mpr hlen))
    (fun t ht => by
      rw [show armExtension P t = P ⟨t, ht.1, ht.2.trans T.2.2⟩ from
        IccExtend_of_mem _ _ ⟨ht.1, ht.2.trans T.2.2⟩]
      have := (hP.1 ⟨t, ht.1, ht.2.trans T.2.2⟩).2
      rw [hcF] at this
      exact this)
    (by rw [h0]; exact hstart) hend c.U
    (fun t ht => by
      rw [show armExtension P t = P ⟨t, ht.1, ht.2.trans T.2.2⟩ from
        IccExtend_of_mem _ _ ⟨ht.1, ht.2.trans T.2.2⟩]
      exact c.K_subset_U (hP.1 _).1) hworkU
  exact ⟨access.cast (congrArg E'.pt h0.symm) rfl, hacc, hrange⟩

/-- SV-17.11: a finite port menu with every datum its persistence uses: the
covering charts (indexed by the finite subcover `t`), the representative of each
chart, and at each representative the anchored annulus with its fixed menu and
ports, the crossing time `T`, the radius `ε` and the access budget `τ`. -/
structure RecordedPortMenu (E : ExtMetric (Space d)) (V : RationalCube d)
    (c : ArmCollar (Space d)) (safe : Set (Space d)) (C C0 Cc Hc a η : ℝ)
    (K : Set (C(unitInterval, Space d) × ℝ)) where
  menuM : FinitePortMenu E V c.U safe (η / 2)
  t : Finset K
  chart : ∀ z : t, PersistentChartData E c C C0 η z.1.1.1
  rep : t → menuM.representatives
  rep_val : ∀ z, (rep z).1 = z.1.1.1 0
  ag : menuM.representatives → S16ClippedAnnulusGeometry d
  menu : menuM.representatives → Finset (Fin d → ℚ)
  pp : menuM.representatives → Fin d → ℚ
  yy : menuM.representatives → Fin d → ℚ
  T : menuM.representatives → unitInterval
  ε : menuM.representatives → ℝ
  τ : ℝ
  τ_pos : 0 < τ
  budget : (1 + Cc) * τ + Hc * (τ / a) < η / 2
  len : ∀ i, C * c.ellMax * (T i : ℝ) < τ
  ε_pos : ∀ i, 0 < ε i
  anchor : ∀ i, (ag i).radial i.1 < (ag i).innerRadius
  fill : ∀ i, (ag i).outerFill ⊆ Metric.ball i.1 (ε i)
  workU : ∀ i, (ag i).working ⊆ c.U
  cross : ∀ i, c.H * (2 * ε i) ^ c.beta < c.ellMin * (T i : ℝ)
  event : ∀ i, ∃ u, AnchoredEventWith E V (ag i) u Cc Hc a (menu i) (menuM.port i).q (pp i) (yy i)
  cover : (fun z : C(unitInterval, Space d) × ℝ => z.1 0) '' K ⊆ ⋃ z : t, (chart z).nbhd
  covers : FinitePortMenu.CoversContacts (fun z : C(unitInterval, Space d) × ℝ => z.1 0) K menuM η

/-- SV-17.11, clause 4: the same recorded menu covers every approximating
contact at closed-exterior cost `< η` in all late approximations. The
hypotheses are the enhanced-convergence data: comparable approximating pairs,
retained anchored events with the recorded menus and ports, retained all-arm
successes of the recorded chart annuli (SV-17.9), approximating representative
arms (SV-17.4/17.6) and the eventual cover of the approximating contacts by the
fixed open set `⋃ nbhd` (SV-17.4, `eventually_contact_cover_of_compacts_tendsto`). -/
theorem RecordedPortMenu.eventually_covers {E : ExtMetric (Space d)} {V : RationalCube d}
    {c : ArmCollar (Space d)} {safe : Set (Space d)} {C C0 Cc Hc a η : ℝ}
    {K : Set (C(unitInterval, Space d) × ℝ)}
    (rm : RecordedPortMenu E V c safe C C0 Cc Hc a η K)
    (hcF : c.F = V.openSetᶜ) (hC0 : 0 ≤ C0) (ha : 0 < a) (hCc : 0 ≤ Cc) (hHc : 0 ≤ Hc)
    (hη : 0 < η) (Dn : ℕ → LSCMetric (Space d)) (En : ℕ → ExtMetric (Space d)) {cstar : ℝ}
    (hc : ∀ n, MetricComparable (Dn n).toExtMetric (En n) cstar C)
    (unitn : ℕ → rm.menuM.representatives → ℝ)
    (hevent : ∀ᶠ n in atTop, ∀ i, AnchoredEventWith (En n) V (rm.ag i) (unitn n i) Cc Hc a
      (rm.menu i) (rm.menuM.port i).q (rm.pp i) (rm.yy i))
    (hsucc : ∀ᶠ n in atTop, ∀ (z : rm.t) j, S15.AllArmAnnulus (En n)
      {w | ((rm.chart z).geometry j).radial w ≤ ((rm.chart z).geometry j).innerRadius}
      {w | ((rm.chart z).geometry j).radial w < ((rm.chart z).geometry j).outerRadius}
      ((rm.chart z).geometry j).working c.F C0)
    (Rn : rm.t → ℕ → C(unitInterval, Space d)) (ellRn : rm.t → ℕ → ℝ)
    (hRn : ∀ z n, Incoming (Dn n).toExtMetric c (Rn z n) (ellRn z n))
    (hconv : ∀ z, Tendsto (Rn z) atTop (𝓝 z.1.1.1))
    (Kn : ℕ → Set (C(unitInterval, Space d) × ℝ))
    (hKn : ∀ n, ∀ w ∈ Kn n, Incoming (Dn n).toExtMetric c w.1 w.2)
    (hcoverN : ∀ᶠ n in atTop, ∀ w ∈ Kn n, w.1 0 ∈ ⋃ z : rm.t, (rm.chart z).nbhd) :
    ∀ᶠ n in atTop, ∀ w ∈ Kn n, ∃ i : rm.menuM.representatives,
      internalEDist ((En n).pt '' (V.openSetᶜ ∩ c.U)) ((En n).pt (w.1 0))
        ((En n).pt (rm.menuM.exteriorPoint i)) < ENNReal.ofReal η := by
  have hpath : ∀ᶠ n in atTop, ∀ z : rm.t, ∀ (P : C(unitInterval, Space d)) (ellP : ℝ),
      Incoming (Dn n).toExtMetric c P ellP → P 0 ∈ (rm.chart z).nbhd →
      ∃ γ : Path ((En n).pt (Rn z n 0)) ((En n).pt (P 0)),
        (∀ t, γ t ∈ (En n).pt '' (c.F ∩ c.U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) :=
    Filter.eventually_all.mpr fun z => (rm.chart z).eventually_path Dn En hc hC0 (Rn z)
      (ellRn z) (hRn z) (hconv z) (hsucc.mono fun n h => h z)
  have hev0 (z : rm.t) : Tendsto (fun n => Rn z n 0) atTop (𝓝 (z.1.1.1 0)) :=
    ((continuous_eval_const (0 : unitInterval)).tendsto _).comp (hconv z)
  have hstart : ∀ᶠ n in atTop, ∀ z : rm.t,
      (rm.ag (rm.rep z)).radial (Rn z n 0) < (rm.ag (rm.rep z)).innerRadius ∧
      dist (Rn z n 0) (rm.rep z).1 < rm.ε (rm.rep z) := by
    refine Filter.eventually_all.mpr fun z => ?_
    have hrad : Continuous (rm.ag (rm.rep z)).radial := HigherDimLQGMetric.DGZ.continuous_linfDist _
    have h1 := ((hrad.tendsto _).comp (hev0 z)).eventually
      (gt_mem_nhds (by rw [← rm.rep_val z]; exact rm.anchor (rm.rep z)))
    have h2 := (hev0 z).eventually (Metric.ball_mem_nhds _ (rm.ε_pos (rm.rep z)))
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨hn1, ?_⟩
    rw [rm.rep_val z]
    exact hn2
  filter_upwards [hpath, hstart, hevent, hcoverN] with n hp hs he hcov
  intro w hw
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hcov w hw)
  obtain ⟨γ1, hγ1in, hγ1len⟩ := hp z w.1 w.2 (hKn n w hw) hz
  let i := rm.rep z
  obtain ⟨acc, hacclen, haccin⟩ := anchored_access_of_arm (hc n) V c hcF (he i) ha hCc hHc
    rm.τ_pos (by positivity) rm.budget (Rn z n) (hRn z n) (rm.T i) (rm.len i) (hs z).1
    (rm.ε_pos i).le (rm.fill i) (hs z).2 (rm.cross i) (rm.workU i)
  refine ⟨i, ?_⟩
  let γ := γ1.symm.trans acc
  have hγin : ∀ s, γ s ∈ (En n).pt '' (V.openSetᶜ ∩ c.U) := by
    intro s
    have hz' : γ s ∈ range γ := mem_range_self _
    simp only [γ] at hz'
    rw [Path.trans_range, Path.symm_range] at hz'
    rcases hz' with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      have := hγ1in u
      rwa [hcF] at this
    · rw [← hu]
      exact ⟨(En n).val (acc u), ⟨(haccin u).2, (haccin u).1⟩, rfl⟩
  calc internalEDist ((En n).pt '' (V.openSetᶜ ∩ c.U)) ((En n).pt (w.1 0))
        ((En n).pt (rm.menuM.exteriorPoint i)) ≤ pathLength γ :=
        internalEDist_le_pathLength γ hγin
    _ = pathLength γ1 + pathLength acc := by
      simp only [γ, pathLength_trans, pathLength_symm]
    _ < ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) := ENNReal.add_lt_add hγ1len hacclen
    _ ≤ ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The crossing time `T` takes an incoming arm out of the anchored annulus,
when its start is within `ε` of the annulus centre region. -/
theorem incoming_end_of_fill {X : Type*} [MetricSpace X] {D : ExtMetric X}
    {c : ArmCollar X} {P : C(unitInterval, X)} {ell : ℝ} (hP : Incoming D c P ell)
    (T : unitInterval) {x : X} {ε : ℝ} {B : Set X} (hε : 0 ≤ ε)
    (hfill : B ⊆ Metric.ball x ε) (hP0x : dist (P 0) x < ε)
    (hcross : c.H * (2 * ε) ^ c.beta < c.ellMin * (T : ℝ)) : P T ∉ B := by
  intro hT
  have h1 := Metric.mem_ball.mp (hfill hT)
  have h2 := incoming_exit hP T hε hcross
  have h3 := dist_triangle (P 0) x (P T)
  rw [dist_comm x (P T)] at h3
  linarith

/-- SV-17.11, limiting construction: a recorded finite port menu exists for
every compact family `K` of limiting incoming codes. -/
theorem exists_recordedPortMenu {Λ : Type*} (D : LSCMetric (Space d))
    (E : ExtMetric (Space d)) {cstar C C0 Cc Hc a : ℝ}
    (hc : MetricComparable D.toExtMetric E cstar C) (hC0 : 0 ≤ C0)
    (V : RationalCube d) (c : ArmCollar (Space d)) (hcF : c.F = V.openSetᶜ)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ) (unit : Λ → ℝ)
    (hdensity : S16AllPointClippedDensityInput V geometry good)
    (hsuccess : ClippedSymmetricConnectorInput E V geometry good C0)
    (hCc : 0 ≤ Cc) (hHc : 0 ≤ Hc) (ha : 0 < a)
    (hcore : S16AnchoredClippedCoreInput E V geometry good unit Cc Hc a)
    (K : Set (C(unitInterval, Space d) × ℝ)) (hK : IsCompact K)
    (hKin : ∀ z ∈ K, Incoming D.toExtMetric c z.1 z.2)
    (safe : Set (Space d)) (hsafe : IsOpen safe) (hKsafe : ∀ z ∈ K, z.1 0 ∈ safe)
    {η : ℝ} (hη : 0 < η) :
    Nonempty (RecordedPortMenu E V c safe C C0 Cc Hc a η K) := by
  classical
  have hC : 0 < C := hc.lower_pos.trans_le hc.constants_le
  have hell : 0 < c.ellMax := c.ellMin_pos.trans c.ellMin_lt_ellMax
  have hch : ∀ z : K, Nonempty (PersistentChartData E c C C0 η z.1.1) := fun z =>
    exists_persistentChartData D E hc hC0 V c hcF geometry good hdensity hsuccess z.1.1
      (hKin z z.2) hη
  let chart0 : ∀ z : K, PersistentChartData E c C C0 η z.1.1 := fun z => Classical.choice (hch z)
  have hcont : Continuous (fun z : C(unitInterval, Space d) × ℝ => z.1 0) :=
    (continuous_eval_const (0 : unitInterval)).comp continuous_fst
  have hcover0 : (fun z : C(unitInterval, Space d) × ℝ => z.1 0) '' K ⊆
      ⋃ z : K, (chart0 z).nbhd := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, (chart0 ⟨z, hz⟩).mem_nbhd⟩
  obtain ⟨t, ht⟩ := (hK.image hcont).elim_finite_subcover (fun z => (chart0 z).nbhd)
    (fun z => (chart0 z).isOpen_nbhd) hcover0
  let reps : Finset (Space d) := t.image (fun z : K => z.1.1 0)
  obtain ⟨Ug, hUg, hUgdisj⟩ := (reps.finite_toSet).t2_separation
  have hrep : ∀ x : reps, ∃ z : K, z ∈ t ∧ z.1.1 0 = x.1 := fun x => by
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp x.2
    exact ⟨z, hz, hzx⟩
  choose zrep hzrep_t hzrep_eq using hrep
  let G : reps → Set (Space d) := fun x => Ug x.1 ∩ c.U ∩ safe
  have hGopen : ∀ x, IsOpen (G x) := fun x => ((hUg x.1).2.inter c.open_U).inter hsafe
  have hGmem : ∀ x : reps, x.1 ∈ G x := by
    intro x
    have hz := (zrep x).2
    have hU : (zrep x).1.1 0 ∈ c.U := c.K_subset_U ((hKin _ hz).1 0).1
    have hs : (zrep x).1.1 0 ∈ safe := hKsafe _ hz
    rw [hzrep_eq] at hU hs
    exact ⟨⟨(hUg x.1).1, hU⟩, hs⟩
  -- the access budget
  have hK1 : 0 < 1 + Cc + Hc / a := by positivity
  let τ : ℝ := η / (4 * (1 + Cc + Hc / a))
  have hτ : 0 < τ := div_pos hη (by positivity)
  have hbudget : (1 + Cc) * τ + Hc * (τ / a) < η / 2 := by
    have heq : (1 + Cc) * τ + Hc * (τ / a) = η / 4 := by
      dsimp [τ]
      field_simp
    rw [heq]
    linarith
  -- per representative: anchored annulus, event, crossing time and pendant
  have hdata : ∀ x : reps, ∃ (g : S16ClippedAnnulusGeometry d) (menu : Finset (Fin d → ℚ))
      (q p y : Fin d → ℚ) (T : unitInterval) (ε u : ℝ),
      C * c.ellMax * (T : ℝ) < τ ∧ 0 < ε ∧ g.radial x.1 < g.innerRadius ∧
      g.outerFill ⊆ Metric.ball x.1 ε ∧ g.working ⊆ G x ∧
      c.H * (2 * ε) ^ c.beta < c.ellMin * (T : ℝ) ∧
      AnchoredEventWith E V g u Cc Hc a menu q p y ∧
      ∃ W : S16PendantWitness E V x.1 (G x) (η / 2), W.q = q := by
    intro x
    let P : C(unitInterval, Space d) := (zrep x).1.1
    have hP : Incoming D.toExtMetric c P (zrep x).1.2 := hKin _ (zrep x).2
    have hPc : Continuous (armExtension P) := continuous_IccExtend_iff.mpr P.continuous
    have hP0 : armExtension P 0 = x.1 := by
      have : armExtension P 0 = P 0 := by simpa using armExtension_apply P 0
      rw [this]; exact hzrep_eq x
    obtain ⟨δ1, hδ1, hball⟩ := Metric.isOpen_iff.mp ((hGopen x).preimage hPc) 0
      (by simp only [mem_preimage, hP0]; exact hGmem x)
    let T' : ℝ := min (δ1 / 2) (min (τ / (2 * (C * c.ellMax))) (1 / 2))
    have hT'pos : 0 < T' := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hT'1 : T' ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
    have hlen : C * c.ellMax * T' < τ := by
      have h1 : T' ≤ τ / (2 * (C * c.ellMax)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : C * c.ellMax * T' ≤ C * c.ellMax * (τ / (2 * (C * c.ellMax))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : C * c.ellMax * (τ / (2 * (C * c.ellMax))) = τ / 2 := by
        field_simp
      linarith
    let T : unitInterval := ⟨T', hT'pos.le, hT'1⟩
    have hTarm : MapsTo (armExtension P) (Icc 0 (T : ℝ)) (G x) := by
      intro s hs
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    obtain ⟨rG, hrG, hballG⟩ := Metric.isOpen_iff.mp (hGopen x) x.1 (hGmem x)
    have hsmall : {e : ℝ | c.H * (2 * e) ^ c.beta < c.ellMin * T'} ∈ 𝓝 0 := by
      have hf : Continuous (fun e : ℝ => c.H * (2 * e) ^ c.beta) :=
        continuous_const.mul ((Real.continuous_rpow_const c.beta_pos.le).comp
          (continuous_const.mul continuous_id))
      exact hf.continuousAt.preimage_mem_nhds (gt_mem_nhds (by
        simpa only [mul_zero, Real.zero_rpow c.beta_pos.ne'] using
          mul_pos c.ellMin_pos hT'pos))
    obtain ⟨e1, he1, he1small⟩ := Metric.mem_nhds_iff.mp hsmall
    let ε : ℝ := min (e1 / 2) rG
    have hε : 0 < ε := lt_min (by positivity) hrG
    have hcross : c.H * (2 * ε) ^ c.beta < c.ellMin * T' :=
      he1small (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
        exact (min_le_left _ _).trans_lt (by linarith))
    have hx : x.1 ∈ frontier V.openSet := by
      have := hP.2.1.2
      rw [hcF, frontier_compl] at this
      rwa [hzrep_eq x] at this
    obtain ⟨l, _, hgood, _, hshrink⟩ := hdensity x.1 hx
    obtain ⟨n, hn⟩ := (hshrink ε hε).exists
    let g := geometry (l n)
    have hworkG : g.working ⊆ G x := fun z hz =>
      hballG (Metric.ball_subset_ball (min_le_right _ _) (hn (Or.inr hz)))
    obtain ⟨-, hevent⟩ := hcore (l n) (hgood n).1
    obtain ⟨menu, q, p, y, hew⟩ := (s16Event_iff_exists_with E V g _ _ _ _).mp hevent
    have hE := (hc.isCurve_iff _ 0 1).mp (incoming_actual_curve D hP)
    have hPT : armExtension P T = P T := armExtension_apply P T
    have hend : g.outerRadius ≤ g.radial (armExtension P T) := by
      rw [hPT]
      by_contra hbad
      refine incoming_end_of_fill hP T hε.le (fun z hz => hn (Or.inl hz)) ?_ hcross ?_
      · rw [show P 0 = x.1 from hzrep_eq x, dist_self]; exact hε
      · simp only [S16ClippedAnnulusGeometry.outerFill, mem_ofPred_eq]
        exact (not_le.mp hbad).le
    obtain ⟨W, hWq⟩ := pendantWitness_of_eventWith hew ha hCc hHc hτ (by positivity) hbudget
      (armExtension P) ⟨T.2.1, hE.2.mono (Icc_subset_Icc le_rfl T.2.2)⟩ hPc.continuousOn
      ((incoming_len_le hc hP T).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hτ).mpr hlen))
      (fun s hs => by
        rw [show armExtension P s = P ⟨s, hs.1, hs.2.trans T.2.2⟩ from
          IccExtend_of_mem _ _ ⟨hs.1, hs.2.trans T.2.2⟩]
        have := (hP.1 ⟨s, hs.1, hs.2.trans T.2.2⟩).2
        rw [hcF] at this
        exact this)
      (by rw [hP0]; exact (hgood n).2) hend (G x) hTarm hworkG x.1 hP0
    exact ⟨g, menu, q, p, y, T, ε, _, hlen, hε, (hgood n).2, fun z hz => hn (Or.inl hz),
      hworkG, hcross, hew, W, hWq⟩
  choose ag menu qf pp yy T ε u hlen hε hanchor hfill hworkG hcross hev W hWq using hdata
  let M : FinitePortMenu E V c.U safe (η / 2) :=
    { representatives := reps
      neighborhood := G
      neighborhood_open := hGopen
      representative_mem := hGmem
      neighborhood_subset := fun x => fun y hy => ⟨hy.1.2, hy.2⟩
      neighborhood_disjoint := fun x y hxy =>
        ((hUgdisj x.2 y.2 (fun h => hxy (Subtype.ext h))).mono inter_subset_left
          inter_subset_left).mono inter_subset_left inter_subset_left
      port := W }
  refine ⟨{
    menuM := M
    t := t
    chart := fun z => chart0 z.1
    rep := fun z => ⟨z.1.1.1 0, Finset.mem_image_of_mem _ z.2⟩
    rep_val := fun z => rfl
    ag := ag
    menu := menu
    pp := pp
    yy := yy
    T := T
    ε := ε
    τ := τ
    τ_pos := hτ
    budget := hbudget
    len := hlen
    ε_pos := hε
    anchor := hanchor
    fill := hfill
    workU := fun x => (hworkG x).trans fun z hz => hz.1.2
    cross := hcross
    event := fun x => ⟨u x, by
      change AnchoredEventWith E V (ag x) (u x) Cc Hc a (menu x) (W x).q (pp x) (yy x)
      rw [hWq x]; exact hev x⟩
    cover := ?_
    covers := ?_ }⟩
  · intro w hw
    have := ht hw
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨z, hz, hmem⟩ := this
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hmem⟩
  · intro z hz
    have hzc := ht (mem_image_of_mem _ hz)
    simp only [mem_iUnion, exists_prop] at hzc
    obtain ⟨z', hz't, hmem⟩ := hzc
    let x : reps := ⟨z'.1.1 0, Finset.mem_image_of_mem _ hz't⟩
    obtain ⟨γ1, hγ1in, hγ1len⟩ := (chart0 z').limit_path D hc hC0 (hKin z' z'.2) z.1
      (hKin z hz) hmem
    refine ⟨x, ?_⟩
    let γ : Path (E.pt (z.1 0)) (E.pt (HigherDimLFPP.ratPt (W x).q)) := γ1.symm.trans (W x).access
    have hγin : ∀ s, γ s ∈ E.pt '' (V.openSetᶜ ∩ c.U) := by
      intro s
      have hz' : γ s ∈ range γ := mem_range_self _
      simp only [γ] at hz'
      rw [Path.trans_range, Path.symm_range] at hz'
      rcases hz' with ⟨v, hv⟩ | ⟨v, hv⟩
      · rw [← hv]
        have := hγ1in v
        rwa [hcF] at this
      · rw [← hv]
        exact ⟨E.val ((W x).access v), ⟨((W x).access_range v).2,
          (((W x).access_range v).1).1.2⟩, rfl⟩
    change internalEDist (E.pt '' (V.openSetᶜ ∩ c.U)) (E.pt (z.1 0))
      (E.pt (HigherDimLFPP.ratPt (W x).q)) < ENNReal.ofReal η
    calc internalEDist (E.pt '' (V.openSetᶜ ∩ c.U)) (E.pt (z.1 0))
          (E.pt (HigherDimLFPP.ratPt (W x).q)) ≤ pathLength γ := internalEDist_le_pathLength γ hγin
      _ = pathLength γ1 + pathLength (W x).access := by
        simp only [γ, pathLength_trans, pathLength_symm]
      _ < ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) :=
        ENNReal.add_lt_add hγ1len (W x).access_short
      _ ≤ ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.anchored_access_of_arm
#print axioms PositiveQMetric.S17.RecordedPortMenu.eventually_covers
#print axioms PositiveQMetric.S17.incoming_end_of_fill
#print axioms PositiveQMetric.S17.exists_recordedPortMenu
