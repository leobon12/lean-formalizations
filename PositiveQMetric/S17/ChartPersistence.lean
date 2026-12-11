import PositiveQMetric.S17.ContactCharts

/-!
# SV-17.10, second theorem: the same finite chart compares approximating contacts

Lemma 13.23 (paper p. 72, text lines 3838–3844): "For the approximants, strict
crossings persist uniformly, reference lengths follow from their actual
Lipschitz clocks, and retained universal successes apply by step 9." The
finite annular chart (geometry, `N`, `t₀`, radius, constants) is fixed at the
limit; the approximating reference arm `R_n → R` (SV-17.6) is anchored in every
inner hole and exits every outer cube eventually, by the strict limiting
inequalities; the retained all-arm successes hold eventually (SV-17.9). Then
every actual approximating incoming contact in the fixed smaller neighbourhood
`trigger ∩ B(R(0), r)` has closed-exterior access below `η/4` to `R_n(0)`.
No closed-constraint recovery is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- SV-17.10 persistence. -/
theorem contact_chart_persistent {d N : ℕ} (Dn : ℕ → LSCMetric (Space d))
    (En : ℕ → ExtMetric (Space d)) {cstar C C0 δ r η : ℝ}
    (hc : ∀ n, MetricComparable (Dn n).toExtMetric (En n) cstar C) (hC0 : 0 ≤ C0)
    (hδ : 0 ≤ δ) (hr : 0 < r) (c : ArmCollar (Space d))
    (R : C(unitInterval, Space d)) (Rn : ℕ → C(unitInterval, Space d)) (ellRn : ℕ → ℝ)
    (hRn : ∀ n, Incoming (Dn n).toExtMetric c (Rn n) (ellRn n))
    (hconv : Tendsto Rn atTop (𝓝 R))
    (geometry : Fin N → S16ClippedAnnulusGeometry d) (hN : 0 < N)
    (hdisj : Pairwise (fun i j => Disjoint (geometry i).working (geometry j).working))
    (hanchor : ∀ i, (geometry i).radial (R 0) < (geometry i).innerRadius)
    (hworkU : ∀ i, (geometry i).working ⊆ c.U)
    (hsucc : ∀ᶠ n in atTop, ∀ i, S15.AllArmAnnulus (En n)
      {z | (geometry i).radial z ≤ (geometry i).innerRadius}
      {z | (geometry i).radial z < (geometry i).outerRadius} (geometry i).working c.F C0)
    (hwork : ∀ i, (geometry i).working ⊆ Metric.ball (R 0) r)
    (houter : ∀ i, Disjoint (geometry i).outerFill c.A1)
    (t0 : unitInterval) (ht0 : 0 < (t0 : ℝ))
    (hexit : ∀ i, (geometry i).outerRadius < (geometry i).radial (R t0))
    (href : C * c.ellMax * (t0 : ℝ) ≤ δ) (hterm : C * (c.H * (2 * (2 * r)) ^ c.beta) ≤ δ)
    (hreserve : 2 * δ + C0 * (C * c.ellMax * (t0 : ℝ) + C * c.ellMax) / N < η / 4) :
    ∀ᶠ n in atTop, ∀ (P : C(unitInterval, Space d)) (ellP : ℝ),
      Incoming (Dn n).toExtMetric c P ellP →
      P 0 ∈ (⋂ i, {z | (geometry i).radial z < (geometry i).innerRadius}) ∩ Metric.ball (R 0) r →
      ∃ γ : Path ((En n).pt (Rn n 0)) ((En n).pt (P 0)),
        (∀ t, γ t ∈ (En n).pt '' (c.F ∩ c.U)) ∧ pathLength γ < ENNReal.ofReal (η / 4) := by
  have hev (t : unitInterval) : Tendsto (fun n => Rn n t) atTop (𝓝 (R t)) :=
    ((continuous_eval_const t).tendsto R).comp hconv
  have hrad (i : Fin N) : Continuous (geometry i).radial :=
    HigherDimLQGMetric.DGZ.continuous_linfDist _
  have h0 : ∀ᶠ n in atTop, dist (Rn n 0) (R 0) < r :=
    (hev 0).eventually (Metric.ball_mem_nhds (R 0) hr)
  have hanc : ∀ᶠ n in atTop, ∀ i, (geometry i).radial (Rn n 0) < (geometry i).innerRadius :=
    Filter.eventually_all.mpr fun i =>
      ((hrad i).tendsto _).comp (hev 0) |>.eventually (gt_mem_nhds (hanchor i))
  have hex : ∀ᶠ n in atTop, ∀ i, (geometry i).outerRadius < (geometry i).radial (Rn n t0) :=
    Filter.eventually_all.mpr fun i =>
      ((hrad i).tendsto _).comp (hev t0) |>.eventually (lt_mem_nhds (hexit i))
  filter_upwards [h0, hanc, hex, hsucc] with n hn0 hnanc hnex hns
  intro P ellP hP hstart
  let g : FiniteAnnularGateChart d c.U (Rn n 0) N := ⟨geometry, hnanc, hworkU, hdisj⟩
  have hwork' : ∀ i, (g.geometry i).working ⊆ Metric.closedBall (Rn n 0) (2 * r) := by
    intro i z hz
    have h1 := Metric.mem_ball.mp (hwork i hz)
    rw [Metric.mem_closedBall]
    have := dist_triangle z (R 0) (Rn n 0)
    rw [dist_comm (R 0)] at this
    linarith
  have hstart' : P 0 ∈ g.trigger ∩ Metric.ball (Rn n 0) (2 * r) := by
    refine ⟨hstart.1, ?_⟩
    have h1 := Metric.mem_ball.mp hstart.2
    rw [Metric.mem_ball]
    have := dist_triangle (P 0) (R 0) (Rn n 0)
    rw [dist_comm (R 0)] at this
    linarith
  have hRexit : ∀ i, Rn n t0 ∉ g.outer i := fun i h => by
    simp only [FiniteAnnularGateChart.outer, mem_ofPred_eq] at h
    exact (lt_asymm h) (hnex i)
  exact incoming_contact_comparison (Dn n) (En n) (hc n) hC0 hδ (by positivity) c (Rn n) (hRn n)
    g hN hns hwork' houter t0 ht0 hRexit href hterm hreserve P hP hstart'

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.contact_chart_persistent
