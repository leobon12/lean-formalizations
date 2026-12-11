import PositiveQMetric.S17.Arms
import PositiveQMetric.S17.Inputs
import PositiveQMetric.S17.ContactCost
import PositiveQMetric.S11.B_23
import PositiveQMetric.S16.WallCrossing

/-!
# Finite universal clipped-annular contact charts

SV-17.10, Lemma 13.23 (paper pp. 71–72, text lines 3811–3844).
The chart contains literal rational-center annuli and their disjoint working
buffers. Its universal access conclusion is derived from actual crossing
arms and successful all-arm tests; it is not a field of the chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- The finite geometric record used in the contact argument. The metric
success, reference germ and its costs are recorded separately. -/
structure FiniteAnnularGateChart (d : ℕ) (U : Set (Space d)) (x : Space d) (N : ℕ) where
  geometry : Fin N → S16ClippedAnnulusGeometry d
  anchor_inside : ∀ i, (geometry i).radial x < (geometry i).innerRadius
  working_subset_U : ∀ i, (geometry i).working ⊆ U
  pairwise_disjoint_working : Pairwise (fun i j =>
    Disjoint (geometry i).working (geometry j).working)

namespace FiniteAnnularGateChart
variable {d N : ℕ} {U : Set (Space d)} {x : Space d}

/-- The closed inner hole in the universal crossing test. -/
def hole (g : FiniteAnnularGateChart d U x N) (i : Fin N) : Set (Space d) :=
  {z | (g.geometry i).radial z ≤ (g.geometry i).innerRadius}

/-- The open outer cube in the universal crossing test. -/
def outer (g : FiniteAnnularGateChart d U x N) (i : Fin N) : Set (Space d) :=
  {z | (g.geometry i).radial z < (g.geometry i).outerRadius}

/-- The shared open neighborhood contained in every selected inner hole. -/
def trigger (g : FiniteAnnularGateChart d U x N) : Set (Space d) :=
  ⋂ i, {z | (g.geometry i).radial z < (g.geometry i).innerRadius}

theorem isOpen_trigger (g : FiniteAnnularGateChart d U x N) : IsOpen g.trigger :=
  isOpen_iInter_of_finite fun i => isOpen_lt
    (HigherDimLQGMetric.DGZ.continuous_linfDist _) continuous_const

theorem anchor_mem_trigger (g : FiniteAnnularGateChart d U x N) : x ∈ g.trigger :=
  mem_iInter.mpr g.anchor_inside

/-- Last-inner/first-outer extraction retains an actual original subarm.
Its entire image lies in the selected annular working buffer. -/
theorem extract_crossing (g : FiniteAnnularGateChart d U x N) (i : Fin N)
    (E : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ}
    (hP : E.IsCurve P a b) (hPe : ContinuousOn P (Icc a b))
    (hstart : P a ∈ g.hole i) (hend : P b ∉ g.outer i) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧
      E.IsCurve P s t ∧ MapsTo P (Icc s t) (g.geometry i).working ∧
      P s ∈ g.hole i ∧ P t ∉ g.outer i := by
  have hrad : ContinuousOn ((g.geometry i).radial ∘ P) (Icc a b) :=
    (HigherDimLQGMetric.DGZ.continuous_linfDist _).comp_continuousOn hPe
  obtain ⟨s, t, hs, ht, hst, hsin, htout, hband, _, _⟩ :=
    s16_exists_last_lower_first_upper hP.1 hrad (g.geometry i).inner_lt_outer
      hstart (le_of_not_gt hend)
  refine ⟨s, t, hs.1, hst, ht.2,
    ⟨hst.le, hP.2.mono (Icc_subset_Icc hs.1 ht.2)⟩, ?_, ?_, ?_⟩
  · intro r hr
    exact (g.geometry i).band_subset_working _ (hband hr)
  · exact hsin.le
  · exact not_lt.mpr htout.ge

end FiniteAnnularGateChart

/-- SV-17.10's finite deterministic comparison. The two arm masses are
summed before taking the mean, so the reference contribution is retained.
The final terminal-piece hypothesis is discharged from the incoming clock
and inverse modulus in `incoming_contact_comparison` below. -/
theorem contact_cost_of_finite_chart {d N : ℕ} {U F : Set (Space d)} {x : Space d}
    (E : ExtMetric (Space d)) (g : FiniteAnnularGateChart d U x N) (hN : 0 < N)
    {C0 δ totalR totalP η : ℝ} (hC0 : 0 ≤ C0) (hδ : 0 ≤ δ)
    (htotalR : 0 ≤ totalR) (htotalP : 0 ≤ totalP)
    (hsuccess : ∀ i, S15.AllArmAnnulus E (g.hole i) (g.outer i)
      (g.geometry i).working F C0)
    (R P : ℝ → Space d) {tR : ℝ}
    (hR : E.IsCurve R 0 tR) (hRe : ContinuousOn R (Icc 0 tR))
    (hP : E.IsCurve P 0 1) (hPe : ContinuousOn P (Icc 0 1))
    (hR0 : R 0 = x) (hRF : MapsTo R (Icc 0 tR) (F ∩ U))
    (hPF : MapsTo P (Icc 0 1) (F ∩ U))
    (hRsmall : E.len R 0 tR ≤ ENNReal.ofReal δ)
    (hRtotal : E.len R 0 tR ≤ ENNReal.ofReal totalR)
    (hPtotal : E.len P 0 1 ≤ ENNReal.ofReal totalP)
    (hRexit : ∀ i, R tR ∉ g.outer i)
    (hPstart : ∀ i, P 0 ∈ g.hole i) (hPexit : ∀ i, P 1 ∉ g.outer i)
    (hterminal : ∀ i u, u ∈ Icc (0 : ℝ) 1 →
      P u ∈ (g.geometry i).working → E.len P 0 u ≤ ENNReal.ofReal δ)
    (hreserve : 2 * δ + C0 * (totalR + totalP) / N < η / 4) :
    ∃ γ : Path (E.pt x) (E.pt (P 0)),
      (∀ t, γ t ∈ E.pt '' (F ∩ U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) := by
  classical
  have hRfin : E.len R 0 tR < ∞ := hRtotal.trans_lt ENNReal.ofReal_lt_top
  have hPfin : E.len P 0 1 < ∞ := hPtotal.trans_lt ENNReal.ofReal_lt_top
  have hRcross (i : Fin N) := g.extract_crossing i E hR hRe
    (by rw [hR0]; exact (g.anchor_inside i).le) (hRexit i)
  have hPcross (i : Fin N) := g.extract_crossing i E hP hPe (hPstart i) (hPexit i)
  choose rs rt hrs using hRcross
  choose ps pt hps using hPcross
  have hRsub (i : Fin N) : Icc (rs i) (rt i) ⊆ Icc (0 : ℝ) tR :=
    Icc_subset_Icc (hrs i).1 (hrs i).2.2.1
  have hPsub (i : Fin N) : Icc (ps i) (pt i) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hps i).1 (hps i).2.2.1
  have hRifin (i : Fin N) : E.len R (rs i) (rt i) ≠ ∞ :=
    ne_of_lt ((curveLength_mono (E.pt ∘ R) (hrs i).1 (hrs i).2.2.1).trans_lt hRfin)
  have hPifin (i : Fin N) : E.len P (ps i) (pt i) ≠ ∞ :=
    ne_of_lt ((curveLength_mono (E.pt ∘ P) (hps i).1 (hps i).2.2.1).trans_lt hPfin)
  have hconnect (i : Fin N) :
      ∃ u ∈ Icc (rs i) (rt i), ∃ v ∈ Icc (ps i) (pt i),
      ∃ γ : Path (E.pt (R u)) (E.pt (P v)),
        (∀ t, γ t ∈ E.pt '' (F ∩ U)) ∧
        pathLength γ ≤ ENNReal.ofReal C0 *
          (E.len R (rs i) (rt i) + E.len P (ps i) (pt i)) := by
    obtain ⟨u, hu, v, hv, Q, a, b, hQ, hQin, hQ0, hQ1, hQlen⟩ :=
      hsuccess i R P (rs i) (rt i) (ps i) (pt i)
        (hrs i).2.2.2.1 (hps i).2.2.2.1
        (hRe.mono (hRsub i)) (hPe.mono (hPsub i))
        (lt_top_iff_ne_top.mpr (hRifin i)) (lt_top_iff_ne_top.mpr (hPifin i))
        (fun t ht => (hRF (hRsub i ht)).1) (fun t ht => (hPF (hPsub i ht)).1)
        (hrs i).2.2.2.2.2.1 (hrs i).2.2.2.2.2.2
        (hps i).2.2.2.2.2.1 (hps i).2.2.2.2.2.2
    obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hQ.1 hQ.2
    let γ' : Path (E.pt (R u)) (E.pt (P v)) :=
      γ.cast (congrArg E.pt hQ0).symm (congrArg E.pt hQ1).symm
    refine ⟨u, hu, v, hv, γ', ?_, hγlen.le.trans hQlen⟩
    intro t
    obtain ⟨r, hr, heq⟩ := hγrange (mem_range_self t)
    refine ⟨Q r, ⟨(hQin hr).2, g.working_subset_U i (hQin hr).1⟩, ?_⟩
    exact heq
  choose ur hur up hup link hlink hlinklen using hconnect
  have hRdisj : Pairwise (fun i j => Disjoint (Icc (rs i) (rt i)) (Icc (rs j) (rt j))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t hti htj => Set.disjoint_left.mp
      (g.pairwise_disjoint_working hij) ((hrs i).2.2.2.2.1 hti) ((hrs j).2.2.2.2.1 htj)
  have hPdisj : Pairwise (fun i j => Disjoint (Icc (ps i) (pt i)) (Icc (ps j) (pt j))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t hti htj => Set.disjoint_left.mp
      (g.pairwise_disjoint_working hij) ((hps i).2.2.2.2.1 hti) ((hps j).2.2.2.2.1 htj)
  have hRsum : ∑ i, E.len R (rs i) (rt i) ≤ E.len R 0 tR :=
    S11.B_sum_disjoint_lengths_le (E.pt ∘ R) Finset.univ rs rt
    (fun i _ => ⟨(hrs i).1, (hrs i).2.1.le, (hrs i).2.2.1⟩)
    (fun i _ j _ hij => hRdisj hij)
  have hPsum : ∑ i, E.len P (ps i) (pt i) ≤ E.len P 0 1 :=
    S11.B_sum_disjoint_lengths_le (E.pt ∘ P) Finset.univ ps pt
    (fun i _ => ⟨(hps i).1, (hps i).2.1.le, (hps i).2.2.1⟩)
    (fun i _ j _ hij => hPdisj hij)
  let mass : Fin N → ℝ := fun i =>
    (E.len R (rs i) (rt i)).toReal + (E.len P (ps i) (pt i)).toReal
  have hmass (i : Fin N) : 0 ≤ mass i := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hRreal : ∑ i, (E.len R (rs i) (rt i)).toReal ≤ totalR := by
    rw [← ENNReal.toReal_sum (fun i _ => hRifin i)]
    simpa only [ENNReal.toReal_ofReal htotalR] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRsum.trans hRtotal)
  have hPreal : ∑ i, (E.len P (ps i) (pt i)).toReal ≤ totalP := by
    rw [← ENNReal.toReal_sum (fun i _ => hPifin i)]
    simpa only [ENNReal.toReal_ofReal htotalP] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hPsum.trans hPtotal)
  have hsum : ∑ i, mass i ≤ totalR + totalP := by
    simpa only [mass, Finset.sum_add_distrib] using add_le_add hRreal hPreal
  have href (i : Fin N) : ∃ γ : Path (E.pt x) (E.pt (R (ur i))),
      (∀ t, γ t ∈ E.pt '' (F ∩ U)) ∧ pathLength γ ≤ ENNReal.ofReal δ := by
    have hu : ur i ∈ Icc (0 : ℝ) tR := hRsub i (hur i)
    obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hu.1
      (hR.2.mono (Icc_subset_Icc le_rfl hu.2))
    let γ' : Path (E.pt x) (E.pt (R (ur i))) :=
      γ.cast (congrArg E.pt hR0).symm rfl
    refine ⟨γ', ?_, hγlen.le.trans
      ((curveLength_mono (E.pt ∘ R) le_rfl hu.2).trans hRsmall)⟩
    intro t
    obtain ⟨r, hr, heq⟩ := hγrange (mem_range_self t)
    exact ⟨R r, hRF ⟨hr.1, hr.2.trans hu.2⟩, heq⟩
  have hterm (i : Fin N) : ∃ γ : Path (E.pt (P (up i))) (E.pt (P 0)),
      (∀ t, γ t ∈ E.pt '' (F ∩ U)) ∧ pathLength γ ≤ ENNReal.ofReal δ := by
    have hu : up i ∈ Icc (0 : ℝ) 1 := hPsub i (hup i)
    obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hu.1
      (hP.2.mono (Icc_subset_Icc le_rfl hu.2))
    refine ⟨γ.symm, ?_, ?_⟩
    · intro t
      obtain ⟨r, hr, heq⟩ := hγrange (mem_range_self (unitInterval.symm t))
      exact ⟨P r, hPF ⟨hr.1, hr.2.trans hu.2⟩, heq⟩
    · rw [pathLength_symm, hγlen]
      exact hterminal i (up i) hu ((hps i).2.2.2.2.1 (hup i))
  choose reference hrefin hreflen using href
  choose terminal htermin htermlen using hterm
  have hlinklen' (i : Fin N) : pathLength (link i) ≤ ENNReal.ofReal (C0 * mass i) := by
    rw [ENNReal.ofReal_mul hC0]
    dsimp [mass]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hRifin i), ENNReal.ofReal_toReal (hPifin i)]
    exact hlinklen i
  exact finite_annular_contact_cost E hN hδ hC0 mass hmass hsum
    (fun i => R (ur i)) (fun i => P (up i)) reference link terminal
    hrefin hlink htermin hreflen hlinklen' htermlen hreserve

/-- Every literal incoming code is an actual metric-continuous curve.
This uses the proved finite-length lsc bridge, rather than postulating a
metric topology on the Euclidean code space. -/
theorem incoming_actual_curve {X : Type*} [MetricSpace X] (D : LSCMetric X)
    {c : ArmCollar X} {P : C(unitInterval, X)} {ell : ℝ}
    (h : Incoming D.toExtMetric c P ell) :
    D.toExtMetric.IsCurve (armExtension P) 0 1 := by
  have hPe : Continuous (armExtension P) := continuous_IccExtend_iff.mpr P.continuous
  exact ⟨zero_le_one, D.continuousOn_of_finite_len hPe.continuousOn
    ((h.length_le 0 1 zero_le_one).trans_lt ENNReal.ofReal_lt_top)⟩

/-- The finite contact chart applies to every actual incoming arm starting
in its open trigger. The terminal estimate uses only the original clock and
inverse modulus, and charges both families of disjoint crossing subarms. -/
theorem incoming_contact_comparison {d N : ℕ} (D : LSCMetric (Space d))
    (E : ExtMetric (Space d)) {cstar C C0 δ r η : ℝ}
    (hc : MetricComparable D.toExtMetric E cstar C) (hC0 : 0 ≤ C0)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (c : ArmCollar (Space d))
    (R : C(unitInterval, Space d)) {ellR : ℝ}
    (hR : Incoming D.toExtMetric c R ellR)
    (g : FiniteAnnularGateChart d c.U (R 0) N) (hN : 0 < N)
    (hsuccess : ∀ i, S15.AllArmAnnulus E (g.hole i) (g.outer i)
      (g.geometry i).working c.F C0)
    (hwork : ∀ i, (g.geometry i).working ⊆ Metric.closedBall (R 0) r)
    (houter : ∀ i, Disjoint (g.geometry i).outerFill c.A1)
    (t0 : unitInterval) (ht0 : 0 < (t0 : ℝ))
    (hRexit : ∀ i, R t0 ∉ g.outer i)
    (href : C * c.ellMax * (t0 : ℝ) ≤ δ)
    (hterm : C * (c.H * (2 * r) ^ c.beta) ≤ δ)
    (hreserve : 2 * δ + C0 * (C * c.ellMax * (t0 : ℝ) + C * c.ellMax) / N < η / 4)
    (P : C(unitInterval, Space d)) {ellP : ℝ}
    (hP : Incoming D.toExtMetric c P ellP)
    (hstart : P 0 ∈ g.trigger ∩ Metric.ball (R 0) r) :
    ∃ γ : Path (E.pt (R 0)) (E.pt (P 0)),
      (∀ t, γ t ∈ E.pt '' (c.F ∩ c.U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) := by
  have hC : 0 ≤ C := (hc.lower_pos.trans_le hc.constants_le).le
  have hellMax : 0 ≤ c.ellMax := (c.ellMin_pos.trans c.ellMin_lt_ellMax).le
  have hRcurve := (hc.isCurve_iff _ _ _).mp (incoming_actual_curve D hR)
  have hPcurve := (hc.isCurve_iff _ _ _).mp (incoming_actual_curve D hP)
  have hRambient : Continuous (armExtension R) := continuous_IccExtend_iff.mpr R.continuous
  have hPambient : Continuous (armExtension P) := continuous_IccExtend_iff.mpr P.continuous
  have hcap {Q : C(unitInterval, Space d)} {ell : ℝ}
      (hQ : Incoming D.toExtMetric c Q ell) (t : unitInterval) :
      E.len (armExtension Q) 0 t ≤ ENNReal.ofReal (C * c.ellMax * (t : ℝ)) := by
    have hlen := (hc.length_compare (armExtension Q) 0 t).2.trans
      (mul_le_mul' le_rfl (hQ.length_le 0 t t.2.1))
    have hell : ell ≤ c.ellMax := hQ.2.2.2.1.2
    have hreal : C * (ell * ((t : ℝ) - 0)) ≤ C * c.ellMax * (t : ℝ) := by
      simpa only [sub_zero, mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hell t.2.1) hC
    rw [← ENNReal.ofReal_mul hC] at hlen
    exact hlen.trans (ENNReal.ofReal_le_ofReal hreal)
  have hmap {Q : C(unitInterval, Space d)} {ell : ℝ}
      (hQ : Incoming D.toExtMetric c Q ell) :
      MapsTo (armExtension Q) (Icc (0 : ℝ) 1) (c.F ∩ c.U) := by
    intro t ht
    rw [show armExtension Q t = Q ⟨t, ht⟩ from IccExtend_of_mem _ _ ht]
    exact ⟨(hQ.1 _).2, c.K_subset_U (hQ.1 _).1⟩
  have hP0 : armExtension P 0 = P 0 := by simpa using armExtension_apply P 0
  suffices hkey : ∃ γ : Path (E.pt (R 0)) (E.pt (armExtension P 0)),
      (∀ t, γ t ∈ E.pt '' (c.F ∩ c.U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) by
    obtain ⟨γ, hγin, hγlen⟩ := hkey
    exact ⟨γ.cast rfl (congrArg E.pt hP0).symm, hγin, hγlen⟩
  apply contact_cost_of_finite_chart E g hN hC0 hδ
    (mul_nonneg (mul_nonneg hC hellMax) t0.2.1) (mul_nonneg hC hellMax)
    hsuccess (armExtension R) (armExtension P)
    ⟨t0.2.1, hRcurve.2.mono (Icc_subset_Icc le_rfl t0.2.2)⟩
    hRambient.continuousOn hPcurve hPambient.continuousOn
    (armExtension_apply R 0)
    ((hmap hR).mono_left (Icc_subset_Icc le_rfl t0.2.2)) (hmap hP)
    ((hcap hR t0).trans (ENNReal.ofReal_le_ofReal href)) (hcap hR t0)
    (by simpa only [Set.Icc.coe_one, mul_one] using hcap hP 1)
    (by simpa only [armExtension_apply] using hRexit)
    (fun i => by
      have h := mem_iInter.mp hstart.1 i
      simp only [FiniteAnnularGateChart.hole, mem_ofPred_eq] at h ⊢
      rw [hP0]; exact h.le) ?_ ?_ hreserve
  · intro i hbad
    have h1 : armExtension P 1 = P 1 := by simpa using armExtension_apply P 1
    have hfill : P 1 ∈ (g.geometry i).outerFill := by
      simp only [FiniteAnnularGateChart.outer, S16ClippedAnnulusGeometry.outerFill,
        mem_ofPred_eq, h1] at hbad ⊢
      exact hbad.le
    exact Set.disjoint_left.mp (houter i) hfill hP.2.2.1
  · intro i u hu hworku
    let u' : unitInterval := ⟨u, hu⟩
    have hext : armExtension P u = P u' := IccExtend_of_mem _ _ hu
    have hdist : dist (P 0) (P u') ≤ 2 * r := by
      have hp := Metric.mem_ball.mp hstart.2
      have hq := Metric.mem_closedBall.mp (hwork i hworku)
      rw [hext] at hq
      have htri := dist_triangle (P 0) (R 0) (P u')
      rw [dist_comm (R 0) (P u')] at htri
      linarith
    have hlen := hP.terminal_comparison_length_le hc u' hdist
    rw [← ENNReal.ofReal_mul hC] at hlen
    exact hlen.trans (ENNReal.ofReal_le_ofReal hterm)

/-- Select finitely many actual successful annuli from the earlier all-point
shrinking environment. Both their filled outer cubes and their enlarged
working buffers lie in the requested small ball. -/
theorem exists_finite_annular_chart {d : ℕ} {Λ : Type*}
    (E : ExtMetric (Space d)) (V : RationalCube d)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ) {C0 : ℝ}
    (hdensity : S16AllPointClippedDensityInput V geometry good)
    (hsuccess : ClippedSymmetricConnectorInput E V geometry good C0)
    {U : Set (Space d)} (hU : IsOpen U) {x : Space d}
    (hx : x ∈ frontier V.openSet) (hxU : x ∈ U) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ g : FiniteAnnularGateChart d U x N,
      (∀ i, (g.geometry i).outerFill ∪ (g.geometry i).working ⊆ Metric.ball x r) ∧
      ∀ i, S15.AllArmAnnulus E (g.hole i) (g.outer i)
        (g.geometry i).working V.openSetᶜ C0 := by
  classical
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨l, _, hgood, hdisj, hshrink⟩ := hdensity x hx
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hshrink (min r ε) (lt_min hr hε))
  let g : FiniteAnnularGateChart d U x N :=
    { geometry := fun i => geometry (l (k + i.val))
      anchor_inside := fun i => (hgood _).2
      working_subset_U := fun i z hz => hεU
        (Metric.ball_subset_ball (min_le_right _ _) (hk _ (Nat.le_add_right _ _) (Or.inr hz)))
      pairwise_disjoint_working := fun i j hij => hdisj (by
        intro heq
        exact hij (Fin.ext (Nat.add_left_cancel heq))) }
  refine ⟨g, fun i z hz => Metric.ball_subset_ball (min_le_left _ _)
    (hk _ (Nat.le_add_right _ _) hz), ?_⟩
  intro i
  exact hsuccess _ (hgood _).1

/-- SV-17.10 in its source-facing limiting form: every prescribed incoming
contact has an open Euclidean contact chart with actual closed-exterior
access below `η/4`. The only unproved premises are the explicitly named
earlier clipped-event/density inputs. -/
theorem contact_chart {d : ℕ} {Λ : Type*} (D : LSCMetric (Space d))
    (E : ExtMetric (Space d)) {cstar C C0 : ℝ}
    (hc : MetricComparable D.toExtMetric E cstar C) (hC0 : 0 ≤ C0)
    (V : RationalCube d) (c : ArmCollar (Space d)) (hcF : c.F = V.openSetᶜ)
    (geometry : Λ → S16ClippedAnnulusGeometry d) (good : Set Λ)
    (hdensity : S16AllPointClippedDensityInput V geometry good)
    (hsuccess : ClippedSymmetricConnectorInput E V geometry good C0)
    (R : C(unitInterval, Space d)) {ellR : ℝ}
    (hR : Incoming D.toExtMetric c R ellR) {η : ℝ} (hη : 0 < η) :
    ∃ Hx : Set (Space d), IsOpen Hx ∧ R 0 ∈ Hx ∧
      ∀ (P : C(unitInterval, Space d)) (ellP : ℝ),
        Incoming D.toExtMetric c P ellP → P 0 ∈ Hx →
        ∃ γ : Path (E.pt (R 0)) (E.pt (P 0)),
          (∀ t, γ t ∈ E.pt '' (c.F ∩ c.U)) ∧
          pathLength γ < ENNReal.ofReal (η / 4) := by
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
  have hsmall : {r : ℝ | C * (c.H * (2 * r) ^ c.beta) < η / 40} ∈ 𝓝 0 := by
    have hf : Continuous (fun r : ℝ => C * (c.H * (2 * r) ^ c.beta)) :=
      continuous_const.mul (continuous_const.mul
        ((Real.continuous_rpow_const c.beta_pos.le).comp (continuous_const.mul continuous_id)))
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
  have hterm : C * (c.H * (2 * r) ^ c.beta) ≤ η / 40 :=
    (hεsmall (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr] using hrε)).le
  have hxboundary : R 0 ∈ frontier V.openSet := by
    simpa only [hcF, frontier_compl] using hR.2.1.2
  obtain ⟨g, hshrink, hsuccessg⟩ := exists_finite_annular_chart E V geometry good
    hdensity hsuccess c.open_U hxboundary (c.K_subset_U (hR.1 0).1) N hr
  have hwork (i : Fin N) : (g.geometry i).working ⊆ Metric.closedBall (R 0) r :=
    fun z hz => Metric.ball_subset_closedBall (hshrink i (Or.inr hz))
  have houter (i : Fin N) : Disjoint (g.geometry i).outerFill c.A1 := by
    apply Set.disjoint_left.mpr
    intro z hz hA
    have hnear := Metric.mem_ball.mp (hshrink i (Or.inl hz))
    have hfar := c.separated (R 0) hR.2.1.1 z hA
    rw [dist_comm] at hnear
    linarith
  have hexit (i : Fin N) : R t0 ∉ g.outer i := by
    intro hbad
    have hfill : R t0 ∈ (g.geometry i).outerFill := by
      simp only [FiniteAnnularGateChart.outer, S16ClippedAnnulusGeometry.outerFill,
        mem_ofPred_eq] at hbad ⊢
      exact hbad.le
    have hnear := Metric.mem_ball.mp (hshrink i (Or.inl hfill))
    exact (not_lt_of_ge hrdist.le) hnear
  let Hx := g.trigger ∩ Metric.ball (R 0) r
  refine ⟨Hx, g.isOpen_trigger.inter Metric.isOpen_ball,
    ⟨g.anchor_mem_trigger, Metric.mem_ball_self hr⟩, ?_⟩
  intro P ellP hP hstart
  apply incoming_contact_comparison D E hc hC0 (by positivity : 0 ≤ η / 40) hr.le
    c R hR g hN (by simpa only [hcF] using hsuccessg) hwork houter t0 ht hexit
    href hterm ?_ P hP hstart
  dsimp only [t0]
  nlinarith

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.contact_cost_of_finite_chart
#print axioms PositiveQMetric.S17.incoming_contact_comparison
#print axioms PositiveQMetric.S17.exists_finite_annular_chart
#print axioms PositiveQMetric.S17.contact_chart
