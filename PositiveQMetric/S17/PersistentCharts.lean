import PositiveQMetric.S17.AnchoredPorts

/-!
# SV-17.10/11: recorded contact charts and uniform arm facts

Lemma 13.23, paper pp. 72–73, text lines 3811–3868. A `PersistentChartData`
records everything of one SV-17.10 contact chart at a limiting representative
arm `R` (finite annuli with their all-arm successes, `t₀`, radius, constants)
that the approximants need (`contact_chart_persistent`). It is constructed from
the earlier clipped-event inputs exactly as in `contact_chart`
(`exists_persistentChartData`), with the terminal radius taken twice as large to
leave room for the approximating anchors.

The uniform arm facts use only the common constants of the incoming class
(Definition 13.20): in every comparable metric, an incoming arm has
`E`-length `≤ C ℓ₊ T` on `[0, T]`, and it leaves the ball of radius `2ε` about its
start by time `T` once `H (2ε)^β < ℓ₋ T`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

variable {d : ℕ}

/-- The literal data of one SV-17.10 contact chart at the arm `R`. -/
structure PersistentChartData (E : ExtMetric (Space d)) (c : ArmCollar (Space d))
    (C C0 η : ℝ) (R : C(unitInterval, Space d)) where
  N : ℕ
  N_pos : 0 < N
  geometry : Fin N → S16ClippedAnnulusGeometry d
  disjoint : Pairwise (fun i j => Disjoint (geometry i).working (geometry j).working)
  anchor : ∀ i, (geometry i).radial (R 0) < (geometry i).innerRadius
  workU : ∀ i, (geometry i).working ⊆ c.U
  t0 : unitInterval
  t0_pos : 0 < (t0 : ℝ)
  r : ℝ
  r_pos : 0 < r
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  work : ∀ i, (geometry i).working ⊆ Metric.ball (R 0) r
  outerA1 : ∀ i, Disjoint (geometry i).outerFill c.A1
  exit : ∀ i, (geometry i).outerRadius < (geometry i).radial (R t0)
  ref : C * c.ellMax * (t0 : ℝ) ≤ δ
  term : C * (c.H * (2 * (2 * r)) ^ c.beta) ≤ δ
  reserve : 2 * δ + C0 * (C * c.ellMax * (t0 : ℝ) + C * c.ellMax) / N < η / 4
  success : ∀ i, S15.AllArmAnnulus E {z | (geometry i).radial z ≤ (geometry i).innerRadius}
    {z | (geometry i).radial z < (geometry i).outerRadius} (geometry i).working c.F C0

namespace PersistentChartData

variable {E : ExtMetric (Space d)} {c : ArmCollar (Space d)} {C C0 η : ℝ}
  {R : C(unitInterval, Space d)}

/-- The chart's open contact neighbourhood. -/
def nbhd (cd : PersistentChartData E c C C0 η R) : Set (Space d) :=
  (⋂ i, {z | (cd.geometry i).radial z < (cd.geometry i).innerRadius}) ∩ Metric.ball (R 0) cd.r

theorem isOpen_nbhd (cd : PersistentChartData E c C C0 η R) : IsOpen cd.nbhd :=
  (isOpen_iInter_of_finite fun i => isOpen_lt
    (HigherDimLQGMetric.DGZ.continuous_linfDist _) continuous_const).inter Metric.isOpen_ball

theorem mem_nbhd (cd : PersistentChartData E c C C0 η R) : R 0 ∈ cd.nbhd :=
  ⟨mem_iInter.mpr cd.anchor, Metric.mem_ball_self cd.r_pos⟩

/-- SV-17.10 persistence for recorded chart data. -/
theorem eventually_path (cd : PersistentChartData E c C C0 η R)
    (Dn : ℕ → LSCMetric (Space d)) (En : ℕ → ExtMetric (Space d)) {cstar : ℝ}
    (hc : ∀ n, MetricComparable (Dn n).toExtMetric (En n) cstar C) (hC0 : 0 ≤ C0)
    (Rn : ℕ → C(unitInterval, Space d)) (ellRn : ℕ → ℝ)
    (hRn : ∀ n, Incoming (Dn n).toExtMetric c (Rn n) (ellRn n))
    (hconv : Tendsto Rn atTop (𝓝 R))
    (hsucc : ∀ᶠ n in atTop, ∀ i, S15.AllArmAnnulus (En n)
      {z | (cd.geometry i).radial z ≤ (cd.geometry i).innerRadius}
      {z | (cd.geometry i).radial z < (cd.geometry i).outerRadius} (cd.geometry i).working c.F C0) :
    ∀ᶠ n in atTop, ∀ (P : C(unitInterval, Space d)) (ellP : ℝ),
      Incoming (Dn n).toExtMetric c P ellP → P 0 ∈ cd.nbhd →
      ∃ γ : Path ((En n).pt (Rn n 0)) ((En n).pt (P 0)),
        (∀ t, γ t ∈ (En n).pt '' (c.F ∩ c.U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) :=
  contact_chart_persistent Dn En hc hC0 cd.δ_nonneg cd.r_pos c R Rn ellRn hRn hconv
    cd.geometry cd.N_pos cd.disjoint cd.anchor cd.workU hsucc cd.work cd.outerA1 cd.t0 cd.t0_pos
    cd.exit cd.ref cd.term cd.reserve

/-- The limiting chart itself (constant approximating sequence). -/
theorem limit_path (cd : PersistentChartData E c C C0 η R) (D : LSCMetric (Space d)) {cstar : ℝ}
    (hc : MetricComparable D.toExtMetric E cstar C) (hC0 : 0 ≤ C0) {ellR : ℝ}
    (hR : Incoming D.toExtMetric c R ellR) (P : C(unitInterval, Space d)) {ellP : ℝ}
    (hP : Incoming D.toExtMetric c P ellP) (hP0 : P 0 ∈ cd.nbhd) :
    ∃ γ : Path (E.pt (R 0)) (E.pt (P 0)),
      (∀ t, γ t ∈ E.pt '' (c.F ∩ c.U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) := by
  obtain ⟨n, hn⟩ := (cd.eventually_path (fun _ => D) (fun _ => E) (fun _ => hc) hC0
    (fun _ => R) (fun _ => ellR) (fun _ => hR) tendsto_const_nhds
    (Eventually.of_forall fun _ => cd.success)).exists
  exact hn P ellP hP hP0

end PersistentChartData

/-- SV-17.10: recorded chart data exist at every limiting incoming arm. -/
theorem exists_persistentChartData {Λ : Type*} (D : LSCMetric (Space d))
    (E : ExtMetric (Space d)) {cstar C C0 : ℝ}
    (hc : MetricComparable D.toExtMetric E cstar C) (hC0 : 0 ≤ C0)
    (V : RationalCube d) (c : ArmCollar (Space d)) (hcF : c.F = V.openSetᶜ)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ)
    (hdensity : S16AllPointClippedDensityInput V geometry good)
    (hsuccess : ClippedSymmetricConnectorInput E V geometry good C0)
    (R : C(unitInterval, Space d)) {ellR : ℝ}
    (hR : Incoming D.toExtMetric c R ellR) {η : ℝ} (hη : 0 < η) :
    Nonempty (PersistentChartData E c C C0 η R) := by
  have hC : 0 < C := hc.lower_pos.trans_le hc.constants_le
  have hell : 0 < c.ellMax := c.ellMin_pos.trans c.ellMin_lt_ellMax
  obtain ⟨t, ht, htbound⟩ := exists_between
    (lt_min zero_lt_one (div_pos hη (mul_pos (by norm_num : (0 : ℝ) < 80) (mul_pos hC hell))))
  let t0 : unitInterval := ⟨t, ht.le, (htbound.trans_le (min_le_left _ _)).le⟩
  have href : C * c.ellMax * t ≤ η / 40 := by
    have hlt := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 80) (mul_pos hC hell))).mp
      (htbound.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨N, hN, hNcost⟩ := S15.exists_shell_count
    (C := C0 * (C * c.ellMax * t + C * c.ellMax)) (ε := η / 80) (by positivity)
  have hnonconstant : R t0 ≠ R 0 := fun heq =>
    ht.ne' (congrArg (fun z : unitInterval => (z : ℝ)) (hR.injective heq))
  have hdist : 0 < dist (R t0) (R 0) := dist_pos.mpr hnonconstant
  have hsmall : {r : ℝ | C * (c.H * (2 * (2 * r)) ^ c.beta) < η / 40} ∈ 𝓝 0 := by
    have hf : Continuous (fun r : ℝ => C * (c.H * (2 * (2 * r)) ^ c.beta)) :=
      continuous_const.mul (continuous_const.mul
        ((Real.continuous_rpow_const c.beta_pos.le).comp
          (continuous_const.mul (continuous_const.mul continuous_id))))
    exact hf.continuousAt.preimage_mem_nhds (gt_mem_nhds (by
      simpa only [mul_zero, Real.zero_rpow c.beta_pos.ne'] using
        (show (0 : ℝ) < η / 40 by positivity)))
  obtain ⟨ε, hε, hεsmall⟩ := Metric.mem_nhds_iff.mp hsmall
  let r : ℝ := min (ε / 2) (min (c.separation / 2) (dist (R t0) (R 0) / 2))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity [c.separation_pos]) (by positivity))
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hrsep : r < c.separation := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (by linarith [c.separation_pos]))
  have hrdist : r < dist (R t0) (R 0) := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by linarith))
  have hterm : C * (c.H * (2 * (2 * r)) ^ c.beta) ≤ η / 40 :=
    (hεsmall (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr] using hrε)).le
  have hxboundary : R 0 ∈ frontier V.openSet := by
    simpa only [hcF, frontier_compl] using hR.2.1.2
  obtain ⟨g, hshrink, hsuccessg⟩ := exists_finite_annular_chart E V geometry good
    hdensity hsuccess c.open_U hxboundary (c.K_subset_U (hR.1 0).1) N hr
  have houter (i : Fin N) : Disjoint (g.geometry i).outerFill c.A1 := by
    apply Set.disjoint_left.mpr
    intro z hz hA
    have hnear := Metric.mem_ball.mp (hshrink i (Or.inl hz))
    have hfar := c.separated (R 0) hR.2.1.1 z hA
    rw [dist_comm] at hnear
    linarith
  have hexit (i : Fin N) : (g.geometry i).outerRadius < (g.geometry i).radial (R t0) := by
    by_contra hbad
    have hfill : R t0 ∈ (g.geometry i).outerFill := by
      simp only [S16ClippedAnnulusGeometry.outerFill, mem_ofPred_eq]
      exact not_lt.mp hbad
    have hnear := Metric.mem_ball.mp (hshrink i (Or.inl hfill))
    linarith
  exact ⟨{ N := N
           N_pos := hN
           geometry := g.geometry
           disjoint := g.pairwise_disjoint_working
           anchor := g.anchor_inside
           workU := g.working_subset_U
           t0 := t0
           t0_pos := ht
           r := r
           r_pos := hr
           δ := η / 40
           δ_nonneg := by positivity
           work := fun i z hz => hshrink i (Or.inr hz)
           outerA1 := houter
           exit := hexit
           ref := href
           term := hterm
           reserve := by
             have : C0 * (C * c.ellMax * t + C * c.ellMax) / N ≤ η / 80 := hNcost
             change 2 * (η / 40) + C0 * (C * c.ellMax * t + C * c.ellMax) / N < η / 4
             linarith
           success := fun i => by
             have h := hsuccessg i
             rw [← hcF] at h
             exact h }⟩

/-- Every incoming arm has `E`-length at most `C ℓ₊ T` on `[0, T]`, in any
metric `E` comparable to its own metric with upper constant `C`. -/
theorem incoming_len_le {X : Type*} [MetricSpace X] {D E : ExtMetric X} {cstar C : ℝ}
    (hc : MetricComparable D E cstar C) {c : ArmCollar X} {P : C(unitInterval, X)} {ell : ℝ}
    (hP : Incoming D c P ell) (T : unitInterval) :
    E.len (armExtension P) 0 T ≤ ENNReal.ofReal (C * c.ellMax * (T : ℝ)) := by
  have hC : 0 ≤ C := (hc.lower_pos.trans_le hc.constants_le).le
  have hlen := (hc.length_compare (armExtension P) 0 T).2.trans
    (mul_le_mul' le_rfl (hP.length_le 0 T T.2.1))
  have hellmax : ell ≤ c.ellMax := hP.2.2.2.1.2
  have hreal : C * (ell * ((T : ℝ) - 0)) ≤ C * c.ellMax * (T : ℝ) := by
    simpa only [sub_zero, mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hellmax T.2.1) hC
  rw [← ENNReal.ofReal_mul hC] at hlen
  exact hlen.trans (ENNReal.ofReal_le_ofReal hreal)

/-- Uniform exit: an incoming arm moves at least `2ε` from its start by time `T`
once `H (2ε)^β < ℓ₋ T`. -/
theorem incoming_exit {X : Type*} [MetricSpace X] {D : ExtMetric X} {c : ArmCollar X}
    {P : C(unitInterval, X)} {ell : ℝ} (hP : Incoming D c P ell) (T : unitInterval) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : c.H * (2 * ε) ^ c.beta < c.ellMin * (T : ℝ)) :
    2 * ε ≤ dist (P 0) (P T) := by
  by_contra hlt
  push Not at hlt
  have hinv := hP.2.2.2.2.2.1 0 T
  have hdT : dist (0 : unitInterval) T = (T : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_nonneg T.2.1]
  rw [hdT] at hinv
  have hellmin : c.ellMin ≤ ell := hP.2.2.2.1.1
  have hpow : dist (P 0) (P T) ^ c.beta ≤ (2 * ε) ^ c.beta :=
    Real.rpow_le_rpow dist_nonneg hlt.le c.beta_pos.le
  have : c.ellMin * (T : ℝ) ≤ c.H * (2 * ε) ^ c.beta :=
    (mul_le_mul_of_nonneg_right hellmin T.2.1).trans
      (hinv.trans (mul_le_mul_of_nonneg_left hpow c.H_nonneg))
  linarith

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.PersistentChartData.eventually_path
#print axioms PositiveQMetric.S17.PersistentChartData.limit_path
#print axioms PositiveQMetric.S17.exists_persistentChartData
#print axioms PositiveQMetric.S17.incoming_len_le
#print axioms PositiveQMetric.S17.incoming_exit
