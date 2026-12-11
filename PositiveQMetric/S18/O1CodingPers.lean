import PositiveQMetric.S18.O1InsP

/-!
# O1-Coding, part 2: a limit's persistable certificate and insertion datum persist to nearby regular limits

For the countable selection of Lemma 13.26 at the limit (paper 4157), a certificate of a regular limit `yinf` must
certify every regular configuration `y k` close to `yinf` in the sense of `O1CfgConv`. This must hold in the same
strong form: a PERSISTABLE certificate (`O1PersCert`) with Lemma 13.23's datum (`O1InsPData`), not only `Valid`.
Here the approximants `y k` are themselves limits: `B` is a length metric with bounded balls.

* `o1coding_chart` — an exposed point chart of the limit is rebuilt for each late configuration. The centre,
  radius, anchor and annuli are kept, so the hole and the contact location are kept. The germ is recovered from the
  anchor, with strictly smaller numerics.
* `o1coding_route`, `o1coding_routes` — routes with rational endpoints persist with STRICT budgets.
* **`o1coding_cert_persist`** — `O1PersCert` at room `κ` gives `O1PersCert` at room `κ/2` for late
  configurations. The room comes from `S17.eventually_wallLower`/`eventually_setLower`, the routes from recovery,
  the charts from `o1coding_chart`, and the bits are retained.
* **`o1coding_ins_persist`** — `O1InsPData` persists. The charts are rebuilt, the anchor and tree routes recovered,
  and the cover comes from `o1insP_cover`; the rest is configuration-free.
* `o1coding_isLength` — S11's geodesic input gives a length metric.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-! ## §1. Charts and routes -/

/-- **One exposed point chart is rebuilt for every late approximant**, with the same centre, radius, anchor and
annuli (hence the same hole and contact location), as soon as the recorded annuli succeed late. -/
theorem o1coding_chart {A : Type*} {En : ℕ → ExtMetric (Space d)} {E : ExtMetric (Space d)}
    {inner outer : A → RationalCube d} {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0}
    {T δ₀ : ℝ} {O : Set (Space d)} (pc : O1PersPointChart E inner outer work success C0 T δ₀ O)
    (hval : Continuous E.val) (hquant : S15.QuantitativeRationalLinkRecoveryInput En E) (hO : IsOpen O)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (successN : ℕ → A → Prop) (hsuccN : ∀ᶠ n in atTop, ∀ i, successN n (pc.ann i)) :
    ∀ᶠ n in atTop, ∃ pc' : O1PersPointChart (En n) inner outer work (successN n) C0 T δ₀ O,
      pc'.c = pc.c ∧ pc'.ρ = pc.ρ ∧ pc'.q = pc.q ∧ pc'.hole = pc.hole ∧ pc'.loc = pc.loc := by
  classical
  have hRe : ContinuousOn pc.R (Icc 0 1) := hval.comp_continuousOn pc.R_curve.2
  have hcl : IsClosed (cbox pc.c pc.ρ) := (HigherDimLQGMetric.DGZ.isCompact_cbox _ _).isClosed
  obtain ⟨a₁, ha₁, hball₁⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (pc.R 1) pc.R_exit
  have hKc : IsCompact (pc.R '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hRe
  obtain ⟨a₂, ha₂, hball₂⟩ := o1pers_ball_margin hKc hO (image_subset_iff.mpr pc.R_maps)
  obtain ⟨η, hη, hηnum⟩ := o1pers_num_room (C0 := C0) pc.N_pos pc.num
  have hη2 : 0 < η / 2 := half_pos hη
  have hq_cube : HigherDimLFPP.ratPt pc.q ∈ cbox pc.c pc.ρ := by
    have h0 := pc.mem_inner ⟨0, pc.N_pos⟩
    exact obox_subset_cbox _ _ (pc.outer_sub _ (hIO _ (subset_closure h0)))
  have hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, pc.R s ≠ pc.R t :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, fun h => pc.R_exit (h ▸ pc.R_zero ▸ hq_cube)⟩
  have hfin : E.len pc.R 0 1 < ∞ := pc.R_len.trans_lt ENNReal.ofReal_lt_top
  have hrec := hquant pc.R pc.R_curve hfin hnc O hO pc.R_maps (min a₁ a₂) (η / 2) (lt_min ha₁ ha₂) hη2
    (fun t ht => (Metric.ball_subset_ball (min_le_right _ _)).trans (hball₂ _ ⟨t, ht, rfl⟩))
  filter_upwards [hrec, hsuccN] with n hn hs
  obtain ⟨Q, hQc, -, hQO, hQd, hQlen, hQ0, -⟩ := hn
  have hQ0' : Q 0 = HigherDimLFPP.ratPt pc.q := (hQ0 pc.q pc.R_zero).trans pc.R_zero
  have hQexit : Q 1 ∉ cbox pc.c pc.ρ := by
    have h := hQd 1 ⟨zero_le_one, le_rfl⟩
    exact hball₁ (Metric.mem_ball.mpr (h.trans_le (min_le_left _ _)))
  have hQlen' : (En n).len Q 0 1 ≤ ENNReal.ofReal (pc.ref + η / 2) := by
    refine hQlen.trans ?_
    rw [ENNReal.ofReal_add pc.ref_nonneg hη2.le]
    exact add_le_add pc.R_len le_rfl
  have hnum' : (pc.ref + η / 2) + C0 * ((pc.ref + η / 2) + T) / pc.N < δ₀ := by
    have hN : (0 : ℝ) < pc.N := by exact_mod_cast pc.N_pos
    have hle : (C0 : ℝ) * ((pc.ref + η / 2) + T) / pc.N ≤ C0 * ((pc.ref + η) + T) / pc.N := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg C0)
    linarith
  refine ⟨{
    c := pc.c
    ρ := pc.ρ
    ρ_pos := pc.ρ_pos
    cbox_sub := pc.cbox_sub
    q := pc.q
    N := pc.N
    N_pos := pc.N_pos
    ann := pc.ann
    succ := hs
    mem_inner := pc.mem_inner
    outer_sub := pc.outer_sub
    work_sub := pc.work_sub
    disj := pc.disj
    R := Q
    R_curve := hQc
    R_zero := hQ0'
    R_exit := hQexit
    R_maps := hQO
    ref := pc.ref + η / 2
    ref_nonneg := by linarith [pc.ref_nonneg]
    R_len := hQlen'
    num := hnum' }, rfl, rfl, rfl, rfl, rfl⟩

/-- **One limiting route persists strictly below its budget.** -/
theorem o1coding_route {En : ℕ → ExtMetric (Space d)} {E : ExtMetric (Space d)}
    (hval : Continuous E.val) (hquant : S15.QuantitativeRationalLinkRecoveryInput En E)
    (p q : Fin d → ℚ) {O : Set (Space d)} (hO : IsOpen O)
    (γ : Path (E.pt (HigherDimLFPP.ratPt p)) (E.pt (HigherDimLFPP.ratPt q)))
    (hγO : ∀ t, E.val (γ t) ∈ O) {L : ℝ≥0∞} (hγL : pathLength γ < L) :
    ∀ᶠ n in atTop, ∃ η : Path ((En n).pt (HigherDimLFPP.ratPt p)) ((En n).pt (HigherDimLFPP.ratPt q)),
      (∀ t, (En n).val (η t) ∈ O) ∧ pathLength η < L := by
  obtain ⟨L', h1, h2⟩ := exists_between hγL
  filter_upwards [o1pers_route_eventually hval hquant p q hO γ hγO h1] with n hn
  obtain ⟨η, hη1, hη2⟩ := hn
  exact ⟨η, hη1, hη2.trans_lt h2⟩

/-- **Finitely many limiting routes persist strictly below their budgets**, on one common tail. -/
theorem o1coding_routes {En : ℕ → ExtMetric (Space d)} {E : ExtMetric (Space d)}
    (hval : Continuous E.val) (hquant : S15.QuantitativeRationalLinkRecoveryInput En E)
    {ι : Type*} [Finite ι] (p q : ι → Fin d → ℚ) (O : ι → Set (Space d)) (hO : ∀ i, IsOpen (O i))
    (L : ι → ℝ≥0∞)
    (hlim : ∀ i, ∃ γ : Path (E.pt (HigherDimLFPP.ratPt (p i))) (E.pt (HigherDimLFPP.ratPt (q i))),
      (∀ t, E.val (γ t) ∈ O i) ∧ pathLength γ < L i) :
    ∀ᶠ n in atTop, ∀ i, ∃ η : Path ((En n).pt (HigherDimLFPP.ratPt (p i)))
        ((En n).pt (HigherDimLFPP.ratPt (q i))),
      (∀ t, (En n).val (η t) ∈ O i) ∧ pathLength η < L i := by
  refine Filter.eventually_all.mpr fun i => ?_
  obtain ⟨γ, hγO, hγL⟩ := hlim i
  exact o1coding_route hval hquant (p i) (q i) (hO i) γ hγO hγL

/-- **S11's geodesic input gives a length metric.** -/
theorem o1coding_isLength {E : ExtMetric (Space d)} (h : S11.B_GeodesicInput E) : E.IsLength :=
  ExtMetric.isLength_of_finite_geodesics E fun x y hxy => by
    obtain ⟨P, hP, h0, h1, hlen, -⟩ := h x y hxy
    obtain ⟨γ, -, hγ⟩ := S17.exists_path_of_isCurve (N := univ) hP h0 h1 (fun _ _ => mem_univ _)
    exact ⟨γ, hγ.trans hlen⟩

/-! ## §2. The persistable certificate persists -/

/-- **A persistable certificate of the limit is a persistable certificate of every late configuration** (room
halved), given length metrics and bounded balls for the configurations' `B`, and bounded balls and rational density
for the limit's `B`. No connector input is needed: the charts' annuli are retained bits. -/
theorem o1coding_cert_persist {A : Type*} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {cert : WallCertificate (Space d)} {inner outer : A → RationalCube d} {work : A → Set (Space d)}
    (code : A → ℕ) {C0 : ℝ≥0} {κ : ℝ}
    (pc : O1PersCert yinf.A yinf.B cert inner outer work (fun a => yinf.bit (code a) = true) C0 κ)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hLen : ∀ k, (y k).B.toExtMetric.IsLength)
    (hballs : ∀ k (x : Space d), Bornology.IsBounded {z : Space d | (y k).B (z, x) ≤ 1})
    (hbounded : ∀ x : Space d, Bornology.IsBounded {z : Space d | yinf.B (z, x) ≤ 1})
    (hdens : ∀ x : Space d, yinf.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ yinf.B (x, HigherDimLFPP.ratPt q) < θ) :
    ∀ᶠ k in atTop, Nonempty (O1PersCert (y k).A (y k).B cert inner outer work
      (fun a => (y k).bit (code a) = true) C0 (κ / 2)) := by
  classical
  have hDn := o1pers_metricEpi hconv.1
  have hval : Continuous yinf.B.toExtMetric.val := yinf.B.continuous_val_of_bounded_balls hbounded
  have hquant := o1pers_quantInput hconv.2.1 hconv.2.2.2.1 hLen hballs hbounded hdens
  have hκ := pc.κ_pos
  -- room
  have houter := S17.eventually_wallLower hDn cert.outerWall (a := cert.aWall + κ)
    (a' := cert.aWall + κ / 2) (by linarith [cert.aWall_pos]) (by linarith) pc.outerRoom
  have hcutW : ∀ᶠ k in atTop, ∀ R s, ∀ u v : (cert.cutWall R s).constraint,
      (cert.cutWall R s).coordinate u = (cert.cutWall R s).low →
      (cert.cutWall R s).coordinate v = (cert.cutWall R s).high →
      ENNReal.ofReal (cert.cutWallLow R s + κ / 2) ≤
        (y k).A.toExtMetric.internal (cert.cutWall R s).constraint (u, v) :=
    Filter.eventually_all.mpr fun R => Filter.eventually_all.mpr fun s =>
      S17.eventually_wallLower hDn (cert.cutWall R s) (a := cert.cutWallLow R s + κ)
        (a' := cert.cutWallLow R s + κ / 2)
        (by linarith [cert.cutWallLow_pos R s]) (by linarith) (pc.cutWallRoom R s)
  have hcutR : ∀ᶠ k in atTop, ∀ R, ∀ u v (hu : u ∈ cert.cutJ R false) (hv : v ∈ cert.cutJ R true),
      ENNReal.ofReal (cert.cutLow R + κ / 2) ≤
        (y k).A.toExtMetric.internal (cert.cutK R) (⟨u, pc.cutJ_cutK R false hu⟩,
          ⟨v, pc.cutJ_cutK R true hv⟩) :=
    Filter.eventually_all.mpr fun R =>
      S17.eventually_setLower hDn (pc.cutK_compact R) (pc.cutJ_compact R false) (pc.cutJ_compact R true)
        (pc.cutJ_cutK R false) (pc.cutJ_cutK R true) (a := cert.cutLow R + κ) (a' := cert.cutLow R + κ / 2)
        (by linarith [cert.cutLow_pos R]) (by linarith)
        (fun u v hu hv => pc.cutRoom R u v _ _ hu hv)
  -- charts
  have hleaf : ∀ᶠ k in atTop, ∀ i j, ∃ pc' : O1PersPointChart (y k).B.toExtMetric inner outer work
      (fun a => (y k).bit (code a) = true) C0 cert.T cert.δ₀ (pc.leafChartO i),
      pc'.c = (pc.leafPC i j).c ∧ pc'.ρ = (pc.leafPC i j).ρ ∧ pc'.q = (pc.leafPC i j).q ∧
        pc'.hole = (pc.leafPC i j).hole ∧ pc'.loc = (pc.leafPC i j).loc := by
    refine Filter.eventually_all.mpr fun i => ?_
    have := pc.leafFin i
    exact Filter.eventually_all.mpr fun j =>
      o1coding_chart (pc.leafPC i j) hval hquant (pc.leafChartO_open i) hIO
        (fun k a => (y k).bit (code a) = true)
        (o1pers_bits_eventually hconv (fun i' => code ((pc.leafPC i j).ann i')) (pc.leafPC i j).succ)
  have hcut : ∀ᶠ k in atTop, ∀ R s j, ∃ pc' : O1PersPointChart (y k).B.toExtMetric inner outer work
      (fun a => (y k).bit (code a) = true) C0 cert.T cert.δ₀ (pc.cutChartO R s),
      pc'.c = (pc.cutPC R s j).c ∧ pc'.ρ = (pc.cutPC R s j).ρ ∧ pc'.q = (pc.cutPC R s j).q ∧
        pc'.hole = (pc.cutPC R s j).hole ∧ pc'.loc = (pc.cutPC R s j).loc := by
    refine Filter.eventually_all.mpr fun R => Filter.eventually_all.mpr fun s => ?_
    have := pc.cutFin R s
    exact Filter.eventually_all.mpr fun j =>
      o1coding_chart (pc.cutPC R s j) hval hquant (pc.cutChartO_open R s) hIO
        (fun k a => (y k).bit (code a) = true)
        (o1pers_bits_eventually hconv (fun i' => code ((pc.cutPC R s j).ann i')) (pc.cutPC R s j).succ)
  -- routes
  have hstubR := o1coding_routes hval hquant (En := fun k => (y k).B.toExtMetric)
    (ι := Σ i : Fin cert.m, (pc.leafAnc i) × (pc.leafAnc i))
    (fun x => x.2.1.1) (fun x => x.2.2.1) (fun x => pc.stubO x.1) (fun x => pc.stubO_open x.1)
    (fun x => ENNReal.ofReal (cert.stub x.1))
    (fun x => pc.stubRoute x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  have hnetR := o1coding_routes hval hquant (En := fun k => (y k).B.toExtMetric)
    (ι := Σ ij : Fin cert.m × Fin cert.m, (pc.leafAnc ij.1) × (pc.leafAnc ij.2))
    (fun x => x.2.1.1) (fun x => x.2.2.1) (fun _ => pc.netO) (fun _ => pc.netO_open)
    (fun _ => ENNReal.ofReal cert.LT)
    (fun x => pc.netRoute x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  have hmidR := o1coding_routes hval hquant (En := fun k => (y k).B.toExtMetric)
    (ι := Σ R : Fin cert.nr, (pc.cutAnc R false) × (pc.cutAnc R true))
    (fun x => x.2.1.1) (fun x => x.2.2.1) (fun x => pc.midO x.1) (fun x => pc.midO_open x.1)
    (fun x => ENNReal.ofReal (cert.markUpper x.1 + 2 * cert.ηcut))
    (fun x => pc.midRoute x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  filter_upwards [houter, hcutW, hcutR, hleaf, hcut, hstubR, hnetR, hmidR] with k h1 h2 h3 hl hc hs hn hm
  choose lpc hlc hlr hlq hlh hll using hl
  choose cpc hcc hcr hcq hch hcl using hc
  exact ⟨{
    κ_pos := half_pos hκ
    T_nonneg := pc.T_nonneg
    outerRoom := h1
    cutWallRoom := h2
    cutRoom := fun R u v _ _ huJ hvJ => h3 R u v huJ hvJ
    cutK_compact := pc.cutK_compact
    cutJ_compact := pc.cutJ_compact
    cutJ_cutK := pc.cutJ_cutK
    leafAnc := pc.leafAnc
    leafH_eq := pc.leafH_eq
    cutAnc := pc.cutAnc
    cutH_eq := pc.cutH_eq
    stubO := pc.stubO
    stubO_open := pc.stubO_open
    stubO_sub := pc.stubO_sub
    stubRoute := fun i a ha b hb => hs ⟨i, ⟨a, ha⟩, ⟨b, hb⟩⟩
    netO := pc.netO
    netO_open := pc.netO_open
    netO_sub := pc.netO_sub
    netRoute := fun i j a ha b hb => hn ⟨(i, j), ⟨a, ha⟩, ⟨b, hb⟩⟩
    midO := pc.midO
    midO_open := pc.midO_open
    midO_sub := pc.midO_sub
    midRoute := fun R a ha b hb => hm ⟨R, ⟨a, ha⟩, ⟨b, hb⟩⟩
    leafι := pc.leafι
    leafFin := pc.leafFin
    leafChartO := pc.leafChartO
    leafChartO_open := pc.leafChartO_open
    leafChartO_sub := pc.leafChartO_sub
    leafPC := lpc
    leafHole_eq := fun i => by rw [pc.leafHole_eq i]; simp only [hlh]
    leaf_gate := fun i j => by rw [hlc, hlr]; exact pc.leaf_gate i j
    leaf_anchor := fun i j => by rw [hlq]; exact pc.leaf_anchor i j
    leaf_loc := fun i j => by rw [hll]; exact pc.leaf_loc i j
    cutι := pc.cutι
    cutFin := pc.cutFin
    cutChartO := pc.cutChartO
    cutChartO_open := pc.cutChartO_open
    cutChartO_sub := pc.cutChartO_sub
    cutPC := cpc
    cutHole_eq := fun R s => by rw [pc.cutHole_eq R s]; simp only [hch]
    cut_gate := fun R s j => by rw [hcc, hcr]; exact pc.cut_gate R s j
    cut_anchor := fun R s j => by rw [hcq]; exact pc.cut_anchor R s j
    cut_loc := fun R s j => by rw [hcl]; exact pc.cut_loc R s j }⟩

/-! ## §3. Lemma 13.23's datum persists -/

/-- **Lemma 13.23's persistable insertion datum of the limit is a datum of every late configuration**, under the
same regularity as `o1coding_cert_persist`. -/
theorem o1coding_ins_persist {A : Type} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {inner outer : A → RationalCube d} {work : A → Set (Space d)} {code : A → ℕ} {C0 : ℝ≥0} {Cs : ℝ}
    {cert : WallCertificate (Space d)} {θ : T18PDc3bArmData d}
    (X : O1InsPData inner outer work code C0 Cs yinf cert θ)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hLen : ∀ k, (y k).B.toExtMetric.IsLength)
    (hballs : ∀ k (x : Space d), Bornology.IsBounded {z : Space d | (y k).B (z, x) ≤ 1})
    (hbounded : ∀ x : Space d, Bornology.IsBounded {z : Space d | yinf.B (z, x) ≤ 1})
    (hdens : ∀ x : Space d, yinf.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ yinf.B (x, HigherDimLFPP.ratPt q) < θ) :
    ∀ᶠ k in atTop, Nonempty (O1InsPData inner outer work code C0 Cs (y k) cert θ) := by
  classical
  have hval : Continuous yinf.B.toExtMetric.val := yinf.B.continuous_val_of_bounded_balls hbounded
  have hquant := o1pers_quantInput hconv.2.1 hconv.2.2.2.1 hLen hballs hbounded hdens
  have hpc : ∀ᶠ k in atTop, ∀ j, ∃ pc' : O1PersPointChart (y k).B.toExtMetric inner outer work
      (fun a => (y k).bit (code a) = true) C0 X.T X.δ₀ X.O,
      pc'.c = (X.pc j).c ∧ pc'.ρ = (X.pc j).ρ ∧ pc'.q = (X.pc j).q ∧ pc'.hole = (X.pc j).hole ∧
        pc'.loc = (X.pc j).loc :=
    Filter.eventually_all.mpr fun j =>
      o1coding_chart (X.pc j) hval hquant X.O_open hIO (fun k a => (y k).bit (code a) = true)
        (o1pers_bits_eventually hconv (fun i => code ((X.pc j).ann i)) (X.pc j).succ)
  have hroutes := o1coding_routes (En := fun k => (y k).B.toExtMetric) hval hquant
    (fun j => (X.pc j).q) X.port X.R X.R_open (fun j => ENNReal.ofReal (X.Lr j)) X.route
  have htrees := o1coding_routes (En := fun k => (y k).B.toExtMetric) hval hquant
    (ι := Fin X.n × Fin X.n) (fun jj => X.port jj.1) (fun jj => X.port jj.2) (fun _ => X.Otree)
    (fun _ => X.Otree_open) (fun _ => ENNReal.ofReal cert.LT) (fun jj => X.tree jj.1 jj.2)
  have hcov := o1insP_cover hconv X.K_compact X.A0_closed X.A1_closed X.El_compact
    (isOpen_iUnion fun j => (X.pc j).isOpen_hole) X.cover
  filter_upwards [hpc, hroutes, htrees, hcov] with k hp hr ht hcv
  choose pc' hc hρ hq hh hl using hp
  have hU : (⋃ j, (pc' j).hole) = ⋃ j, (X.pc j).hole := by simp only [hh]
  exact ⟨{
    K_compact := X.K_compact
    A0_closed := X.A0_closed
    A1_closed := X.A1_closed
    El_compact := X.El_compact
    n := X.n
    T := X.T
    T_nonneg := X.T_nonneg
    δ₀ := X.δ₀
    O := X.O
    O_open := X.O_open
    pc := pc'
    cover := fun PQ hPQ => by rw [hU]; exact hcv PQ hPQ
    Locc := X.Locc
    Locc_nonneg := X.Locc_nonneg
    exit := fun PQ hPQ c hc' j hj => by
      rw [hc j, hρ j]; rw [hh j] at hj; exact X.exit PQ hPQ c hc' j hj
    occ := fun PQ hPQ c hc' j hj t hts => by
      rw [hh j] at hj; rw [hc j, hρ j] at hts; exact X.occ PQ hPQ c hc' j hj t hts
    cutoff := X.cutoff
    port := X.port
    R := X.R
    R_open := X.R_open
    Lr := X.Lr
    route := fun j => by rw [hq j]; exact hr j
    Otree := X.Otree
    Otree_open := X.Otree_open
    Otree_sub := X.Otree_sub
    tree := fun j j' => ht (j, j')
    O_Ui := X.O_Ui
    R_Ui := X.R_Ui
    lamO := X.lamO
    lamR := X.lamR
    lamO_nonneg := X.lamO_nonneg
    lamR_nonneg := X.lamR_nonneg
    wO := X.wO
    wR := X.wR
    budget := X.budget }⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1coding_chart
#print axioms PositiveQMetric.o1coding_route
#print axioms PositiveQMetric.o1coding_routes
#print axioms PositiveQMetric.o1coding_isLength
#print axioms PositiveQMetric.o1coding_cert_persist
#print axioms PositiveQMetric.o1coding_ins_persist
