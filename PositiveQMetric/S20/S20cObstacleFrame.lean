import PositiveQMetric.S20.S20CoreDefs
import PositiveQMetric.S20.WindowFamily
import PositiveQMetric.S20.S20ChainAS
import PositiveQMetric.Appendix.A12Distance

/-!
# S20c-Obstacle: PR-SV-20's code frame as an obstacle frame (Lemma 13.39, piece 1)

Paper: Lemma 13.39's proof, pp. 89–90, text 4720–4746. Packet S20c-Obstacle; see
`planning/reports/S20c-Obstacle.md`.

PR-SV-20 proved the deterministic geometry of SV-20.3's code class (`WindowFamily.lean`,
`ObstacleInternal.lean`). This file packages it as an obstacle frame `S20cFrame p Ecan` in the
sense of S20-CoreSplit and proves the frame's validity, locality and Borel structure:

* `S20cCodeData d`: the deterministic choices of SV-20.3 (span `A`, moduli `M, α, β`, window
  size `h`, separation `τ`, cutoff `χ`, port band `Kp`, trace buffer `K₂` where `χ = 1`, routing
  region `Ω`, margin `m`), with the constraints of `certified_detour_cost_codes`.
* `S20cCodeData.frame D Ecan`: codes `ObstacleCode A (CollapsedAnnulus d)` with their Borel
  σ-algebra, the class `obstacleClass` (13.34) as `Env`, traces `s20CodeTrace K₂`, windows
  `s20CodeWindow`, anchors `s20CodeAnchor`; the window fibre of a sample is PR-SV-20's internal
  fibre `s20Fiber` on the samples where Lemma 12.10 (germ access) and Proposition 12.7 (bounded
  balls) hold (`S20cSampleGood`), and empty elsewhere. This makes the sample-dependent axioms
  hold for every sample (CoreSplit's part (c)).
* `S20cCodeData.frame_valid`: `S20cFrameValid`.
* `S20cCodeData.frame_local`: `S20cFrameLocal` at any annulus `ann 0 a b ⊇ s20Annulus`
  (CoreSplit's part (b)): locality of the fibre from PreStrong locality on the open annulus;
  Polish Borel codes; an a.s. Borel version of the fibre graph from the countable rational window
  tests (`obstacleWindowFiber_iff_rational`) and Appendix A.2's joint Borel internal distances
  (`Appendix.lemmaA2_bounded_open_curve_measurable`) along the Borel rule (`PreStrong.borel`);
  closed/Fσ graphs of traces and windows; Borel anchors.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The deterministic data of SV-20.3's code frame** (text 4724–4744): span `A`, moduli
`M, α, β` of (13.34), window half-width `h`, window separation `τ`, the cutoff `χ` of the
quotient (equal to one on the trace buffer `K₂`), the compact port band `Kp ⊆ K₂`, the routing
(trial) region `Ω ⊇ Kp`, open and connected, and a margin `m` around `Ω` inside `K₂` and inside
the annulus. These are exactly the hypotheses of PR-SV-20's `certified_detour_cost_codes`. -/
structure S20cCodeData (d : ℕ) where
  A : ℝ
  M : ℝ
  α : ℝ
  β : ℝ
  h : ℝ
  τ : ℝ
  hA : 0 ≤ A
  χ : C(CollapsedAnnulus d, ℝ)
  Kp : Set (Space d)
  K₂ : Set (Space d)
  Ω : Set (Space d)
  m : ℝ
  hKp : IsCompact Kp
  hKpO : Kp ⊆ s20Annulus d
  hK₂ : IsCompact K₂
  hK₂O : K₂ ⊆ s20Annulus d
  hKpK₂ : Kp ⊆ K₂
  hKpΩ : Kp ⊆ Ω
  hΩ : IsOpen Ω
  hΩc : IsConnected Ω
  hm : 0 < m
  hmargin : ∀ x, (∃ z ∈ Ω, dist x z < m) →
    Metric.ball x m ⊆ K₂ ∧ m ≤ Metric.infDist x (s20Annulus d)ᶜ
  hχ : ∀ x ∈ K₂, χ (annulusQuotient x) = 1
  hα : 0 < α
  hβ : 0 < β
  hh : 0 < h
  hτ : 0 ≤ τ

/-- The sample conditions under which PR-SV-20's window fibre is an obstacle family: Lemma 12.10
(`BoundedPathGermAccessInput`) and Proposition 12.7 (`MetricBallsBoundedInput`). -/
def S20cSampleGood {d : ℕ} (E : ExtMetric (Space d)) : Prop :=
  BoundedPathGermAccessInput E ∧ MetricBallsBoundedInput E

namespace S20cCodeData

variable {d : ℕ} (D : S20cCodeData d)

/-- The code space. -/
abbrev Code : Type := ObstacleCode D.A (CollapsedAnnulus d)

/-- The deterministic geometric class (13.34) with its closed window conditions. -/
abbrev cls : Set D.Code :=
  obstacleClass D.A D.M D.α D.β D.h D.τ D.hA D.χ (annulusPort D.Kp)

/-- PR-SV-20's internal-speed window fibre of a metric. -/
abbrev fib (E : ExtMetric (Space d)) : Set D.Code :=
  s20Fiber E D.hKp D.hKpO D.A D.M D.α D.β D.h D.τ D.hA D.χ D.hh.le

theorem fib_sub_cls (E : ExtMetric (Space d)) : D.fib E ⊆ D.cls := by
  rintro o ⟨c, -, rfl⟩
  exact c.property

theorem isCompact_cls : IsCompact D.cls :=
  isCompact_obstacleClass D.A D.M D.α D.β D.h D.τ D.hA D.χ (isClosed_annulusPort D.hKp) D.hα
    D.hβ.le D.hh.le

theorem Ω_sub_K₂ : D.Ω ⊆ D.K₂ := fun x hx =>
  (D.hmargin x ⟨x, hx, by simpa using D.hm⟩).1 (Metric.mem_ball_self D.hm)

theorem Ω_sub_annulus : D.Ω ⊆ s20Annulus d := D.Ω_sub_K₂.trans D.hK₂O

/-- The anchors of fibre codes are nonsingular (the `hns` step of
`certified_detour_cost_codes`, which is a `have` there): the window curve at affine time `1/2` is
another point at finite distance. -/
theorem anchor_nonsingular (E : ExtMetric (Space d)) {o : D.Code} (ho : o ∈ D.fib E) (i : Bool) :
    E.Nonsingular (s20CodeAnchor D.hKp D.hKpO D.hA D.h o i) := by
  have hoC := D.fib_sub_cls E ho
  have hh := D.hh
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12 : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨s20CodeWinCurve D.hKp D.hKpO D.hA D.h o i (1 / 2), ?_, ?_⟩
  · intro heq
    obtain ⟨hK0, hq0, -⟩ := s20CodeWinCurve_spec (M := D.M) (a := D.α) (β := D.β) (τ := D.τ)
      (χ := D.χ) D.hKp D.hKpO hoC i h0
    obtain ⟨hK1, hq1, -⟩ := s20CodeWinCurve_spec (M := D.M) (a := D.α) (β := D.β) (τ := D.τ)
      (χ := D.χ) D.hKp D.hKpO hoC i h12
    have e0 := obstacleClass_windowEval_eq hoC D.hh.le i ⟨0, h0⟩
    have e1 := obstacleClass_windowEval_eq hoC D.hh.le i ⟨1 / 2, h12⟩
    rw [s20CodeWinCurve_zero] at hq0 hK0
    have hx : s20CodeAnchor D.hKp D.hKpO D.hA D.h o i ∈ D.K₂ := D.hKpK₂ hK0
    have ht := s20_code_time_unique (M := D.M) (a := D.α) (τ := D.τ) (Kp := D.Kp) D.hχ D.hβ hoC
      hx (e0.symm.trans hq0.symm) (heq ▸ (e1.symm.trans hq1.symm))
    have := congrArg Subtype.val ht
    simp only at this
    linarith
  · have := s20CodeWinCurve_lip E D.hKp D.hKpO D.hh ho i h0 h12
    rw [s20CodeWinCurve_zero] at this
    exact this.trans_lt ENNReal.ofReal_lt_top

/-- **PR-SV-20's code frame as an obstacle frame.** The window fibre of a sample is the internal
fibre `s20Fiber` when the sample satisfies Lemma 12.10 and Proposition 12.7, and empty
otherwise; both hold almost surely for canonical rules. -/
def frame {p : Parameters} (D : S20cCodeData p.d) (Ecan : Rule p) : S20cFrame p Ecan where
  Ω := D.Ω
  Ob := D.Code
  top := inferInstance
  ms := inferInstance
  Env := D.cls
  Tr := s20CodeTrace D.K₂
  Wm := fun o => s20CodeWindow D.A D.h D.K₂ o false
  Wp := fun o => s20CodeWindow D.A D.h D.K₂ o true
  am := fun o => s20CodeAnchor D.hKp D.hKpO D.hA D.h o false
  ap := fun o => s20CodeAnchor D.hKp D.hKpO D.hA D.h o true
  Z := s20CodeTrace D.K₂
  margin := D.m
  margin_pos := D.hm
  hTr := fun o _ => isClosed_s20CodeTrace D.hK₂ o
  hZ := fun o ho => s20CodeTrace_embedded D.hK₂ D.hK₂O D.hχ D.hβ ho
  hTrZ := fun _ _ => inter_subset_left
  hWm := fun o _ => s20CodeWindow_sub o false
  hWp := fun o _ => s20CodeWindow_sub o true
  hFm := fun o ho => isClosed_s20Code_forbidden D.hK₂ D.hχ D.hβ ho false
  hFp := fun o ho => isClosed_s20Code_forbidden D.hK₂ D.hχ D.hβ ho true
  hWmWp := fun o ho => s20CodeWindow_disjoint D.hχ D.hβ D.hτ ho
  ham := fun o ho => (s20CodeAnchor_spec D.hKp D.hKpO D.hKpK₂ D.hh ho false).2
  hap := fun o ho => (s20CodeAnchor_spec D.hKp D.hKpO D.hKpK₂ D.hh ho true).2
  hamΩ := fun o ho => D.hKpΩ (s20CodeAnchor_spec (K₂ := D.K₂) D.hKp D.hKpO D.hKpK₂ D.hh ho
    false).1
  hapΩ := fun o ho => D.hKpΩ (s20CodeAnchor_spec (K₂ := D.K₂) D.hKp D.hKpO D.hKpK₂ D.hh ho
    true).1
  trace_usc := fun o _ _ hδ => s20_code_trace_usc D.hm D.hmargin D.cls o hδ
  forbm_usc := fun _ ho _ hδ => s20_code_forbidden_usc D.hm D.hmargin D.hχ D.hβ D.hh D.cls ho
    false hδ
  forbp_usc := fun _ ho _ hδ => s20_code_forbidden_usc D.hm D.hmargin D.hχ D.hβ D.hh D.cls ho
    true hδ
  Fib := fun g => {o | S20cSampleGood (Ecan g).toExtMetric ∧ o ∈ D.fib (Ecan g).toExtMetric}
  Fib_sub := fun _ _ ho => D.fib_sub_cls _ ho.2
  hnsm := fun _ _ ho => D.anchor_nonsingular _ ho.2 false
  hnsp := fun _ _ ho => D.anchor_nonsingular _ ho.2 true
  anchor_m := fun g o ho T hT hoT ε hε =>
    (s20_code_anchor_conv (Ecan g) ho.1.1 D.hKp D.hKpO (fun x hx => D.hχ x (D.hKpK₂ hx)) D.hβ
      D.hh ho.2 false T hT hoT hε).filter_mono (nhdsWithin_mono o fun _ ho' => ho'.2)
  anchor_p := fun g o ho T hT hoT ε hε => by
    have h := (s20_code_anchor_conv (Ecan g) ho.1.1 D.hKp D.hKpO
      (fun x hx => D.hχ x (D.hKpK₂ hx)) D.hβ D.hh ho.2 true T hT hoT hε).filter_mono
      (nhdsWithin_mono o (show {o | S20cSampleGood (Ecan g).toExtMetric ∧
        o ∈ D.fib (Ecan g).toExtMetric} ⊆ D.fib (Ecan g).toExtMetric from fun _ h => h.2))
    filter_upwards [h] with o' ⟨h', hlt⟩
    exact ⟨h', by rw [ExtMetric.internal_comm]; exact hlt⟩

theorem frame_fib {p : Parameters} (D : S20cCodeData p.d) (Ecan : Rule p) (g : Distribution p.d)
    (hg : S20cSampleGood (Ecan g).toExtMetric) :
    (D.frame Ecan).Fib g = D.fib (Ecan g).toExtMetric := by
  ext o
  exact ⟨fun ho => ho.2, fun ho => ⟨hg, ho⟩⟩

/-- **The frame is valid**: `Ω` is open, connected and inside `obox 0 4`, and the class is
compact (`isCompact_obstacleClass`). -/
theorem frame_valid {p : Parameters} (D : S20cCodeData p.d) (Ecan : Rule p) :
    S20cFrameValid (D.frame Ecan) := by
  refine ⟨D.hΩ, D.hΩc, ?_, D.isCompact_cls⟩
  intro x hx i
  have hxO := (D.Ω_sub_annulus hx).2
  have hi : |x i| ≤ ‖WithLp.ofLp x‖ := norm_le_pi_norm (WithLp.ofLp x) i
  show |x i - (0 : Space p.d) i| < 4
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-! ### Locality of the window fibre -/

/-- The open annulus `s20Annulus` as an open set. -/
abbrev s20AnnOpens (d : ℕ) : TopologicalSpace.Opens (Space d) :=
  ⟨s20Annulus d, isOpen_s20Annulus d⟩

/-- Almost surely the sample satisfies Lemma 12.10 and Proposition 12.7 (canonical rules). -/
theorem ae_sampleGood {p : Parameters} {Ecan : Rule p} (hcan : Canonical p Ecan) (hQ : 0 < Q p) :
    ∀ᵐ g ∂normLGFLaw p.d, S20cSampleGood (Ecan g).toExtMetric := by
  have H := t18pdbc_xferA p hQ
  filter_upwards [s20ch_ae_germ H hcan, I13CanonicalBoundedBallsInput_holdsA H Ecan hcan]
    with g h1 h2
  exact ⟨h1, h2⟩

/-- **Locality of the window fibre.** Outside a null set the window fibre is a function of the
field modulo constants on the open annulus `s20Annulus`: it reads only the actual internal metric
on the annulus, which is local by PreStrong locality (`s20l_sameInternal`). -/
theorem frame_fib_local {p : Parameters} (D : S20cCodeData p.d) {Ecan : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) :
    ∃ Good : Distribution p.d → Prop, (∀ᵐ g ∂normLGFLaw p.d, Good g) ∧
      (∀ g, Good g → S20cSampleGood (Ecan g).toExtMetric) ∧
      ∀ g g', Good g → Good g' →
        e24Recentered (s20AnnOpens p.d) 0 1 g = e24Recentered (s20AnnOpens p.d) 0 1 g' →
          (D.frame Ecan).Fib g = (D.frame Ecan).Fib g' := by
  have hid := i11_isNormalizedLGF_id p
  obtain ⟨FE, -, hFE⟩ := hE.2.1.locality (i11Law p) id hid.1.isLGFPlusCont (s20AnnOpens p.d)
  refine ⟨fun g => S20cSampleGood (Ecan g).toExtMetric ∧ sphereAvg g 1 0 = 0 ∧
    ∀ z : s20AnnOpens p.d × s20AnnOpens p.d,
      internal (Ecan g) (s20AnnOpens p.d) z.1 z.2 = FE (restrictTo (s20AnnOpens p.d) g) z,
    ?_, fun g hg => hg.1, ?_⟩
  · filter_upwards [ae_sampleGood hcan hE.1, hid.2, hFE] with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro g g' hg hg' hrec
    have hres : restrictTo (s20AnnOpens p.d) g = restrictTo (s20AnnOpens p.d) g' := by
      have h0 := hrec
      simp only [e24Recentered, hg.2.1, hg'.2.1, neg_zero, addConst_zero] at h0
      exact h0
    have sE := s20l_sameInternal p Ecan (s20AnnOpens p.d) FE hg.2.2 hg'.2.2 hres
    have hD : obstaclePortInternal (Ecan g).toExtMetric D.hKp D.hKpO =
        obstaclePortInternal (Ecan g').toExtMetric D.hKp D.hKpO := by
      funext x y
      unfold obstaclePortInternal ExtMetric.internal
      exact sE _ (annulusPortLift D.hKp D.hKpO x).2 _ (annulusPortLift D.hKp D.hKpO y).2
    rw [D.frame_fib Ecan g hg.1, D.frame_fib Ecan g' hg'.1]
    unfold fib s20Fiber
    rw [hD]

/-! ### Borel structure -/

/-- The class as a type (PR-SV-20's `GeometricObstacle`). -/
abbrev GeoObs {d : ℕ} (D : S20cCodeData d) : Type :=
  GeometricObstacle (A := D.A) (M := D.M) (a := D.α) (β := D.β) (h := D.h) (τ := D.τ)
    (hA := D.hA) (χ := D.χ) (B := annulusPort D.Kp)

/-- The countable rational window tests of a class code against a metric
(`obstacleWindowFiber_iff_rational`). -/
def ratTest {d : ℕ} (D : S20cCodeData d) (E : ExtMetric (Space d)) (c : D.GeoObs) : Prop :=
  ∀ (i : Bool) (s t : Appendix.rationalTimes (-1) 1), (s : ℝ) ∈ Icc (-1 : ℝ) 1 →
    (t : ℝ) ∈ Icc (-1 : ℝ) 1 →
      obstaclePortInternal E D.hKp D.hKpO (obstaclePortCurve c i s) (obstaclePortCurve c i t) ≤
        ENNReal.ofReal (D.h * dist (s : ℝ) (t : ℝ))

/-- On good samples the window fibre is cut out by the countable rational tests. -/
theorem mem_fib_iff {d : ℕ} (D : S20cCodeData d) (E : LSCMetric (Space d))
    (hg : S20cSampleGood E.toExtMetric) (o : D.Code) :
    o ∈ D.fib E.toExtMetric ↔ ∃ c : D.GeoObs, c.1 = o ∧ D.ratTest E.toExtMetric c := by
  have hlsc := lowerSemicontinuous_obstaclePortInternal E hg.2 hg.1 D.hKp D.hKpO
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, rfl, (obstacleWindowFiber_iff_rational _ D.hh.le hlsc c).mp hc⟩
  · rintro ⟨c, rfl, hc⟩
    exact ⟨c, (obstacleWindowFiber_iff_rational _ D.hh.le hlsc c).mpr hc, rfl⟩

/-- The window test reads the actual internal distance of A.2's tested model. -/
theorem obstaclePortInternal_eq_tested {d : ℕ} (D : S20cCodeData d) (E : ExtMetric (Space d))
    (x y : annulusPort D.Kp) :
    obstaclePortInternal E D.hKp D.hKpO x y =
      Appendix.testedInternalDistance (inferInstanceAs (EMetricSpace E.Space)) (s20Annulus d)
        (annulusPortLift D.hKp D.hKpO x) (annulusPortLift D.hKp D.hKpO y) := by
  unfold obstaclePortInternal ExtMetric.internal Appendix.testedInternalDistance
  rw [show E.pt '' s20Annulus d = s20Annulus d from Set.image_id _]
  rfl

/-- The closure of the sup-norm annulus is compact. -/
theorem isCompact_closure_s20Annulus (d : ℕ) : IsCompact (closure (s20Annulus d)) := by
  let K : Set (Space d) := {x | ‖WithLp.ofLp x‖ ≤ 4}
  have hK : IsCompact K := by
    have heq : K = WithLp.toLp 2 '' (Metric.closedBall (0 : Fin d → ℝ) 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨WithLp.ofLp x, by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx,
          WithLp.toLp_ofLp 2 x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
    rw [heq]
    exact (isCompact_closedBall (0 : Fin d → ℝ) 4).image (PiLp.continuous_toLp _ _)
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => hx.2.le) hK.isClosed)

theorem countable_rationalTimes : (Appendix.rationalTimes (-1) 1).Countable :=
  ((countable_range ((↑) : ℚ → ℝ)).insert _).insert _

/-- **Joint Borel graph of the rational window tests** in (field, code): Appendix A.2's joint
Borel internal distances on the relatively compact annulus
(`Appendix.lemmaA2_bounded_open_curve_measurable`), evaluated along the Borel rule. -/
theorem measurableSet_ratTestGraph {p : Parameters} (D : S20cCodeData p.d) {Ecan : Rule p}
    (hB : BorelRule Ecan) :
    MeasurableSet {q : Distribution p.d × D.Code |
      ∃ c : D.GeoObs, c.1 = q.2 ∧ D.ratTest (Ecan q.1).toExtMetric c} := by
  let tM : TopologicalSpace (MetricValue p) :=
    TopologicalSpace.induced (epi (p := p)) inferInstance
  let mM : MeasurableSpace (MetricValue p) := borel _
  have : BorelSpace (MetricValue p) := ⟨rfl⟩
  have hepi : Continuous (fun E : MetricValue p => epi E) := continuous_induced_dom
  have hEm : Measurable Ecan := by
    change @Measurable _ _ _ (borel (MetricValue p)) Ecan
    rw [borel_comap]
    exact measurable_comap_iff.mpr hB
  let m : MetricValue p × D.GeoObs → EMetricSpace (Space p.d) :=
    fun q => inferInstanceAs (EMetricSpace q.1.toExtMetric.Space)
  have hm : LowerSemicontinuous
      (fun q : (MetricValue p × D.GeoObs) × (Space p.d × Space p.d) =>
        Appendix.testedDistance (m q.1) q.2.1 q.2.2) :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      ((hepi.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have : LocallyCompactSpace (s20Annulus p.d) := (isOpen_s20Annulus p.d).locallyCompactSpace
  let H : CompactExhaustion (s20Annulus p.d) := CompactExhaustion.choice _
  have hcomp : Measurable (fun q : Distribution p.d × D.GeoObs =>
      ((Ecan q.1 : MetricValue p), q.2)) :=
    (hEm.comp measurable_fst).prodMk measurable_snd
  have hone : ∀ (i : Bool) (s t : ℝ) (c0 : ℝ≥0∞), MeasurableSet
      {q : Distribution p.d × D.GeoObs |
        obstaclePortInternal (Ecan q.1).toExtMetric D.hKp D.hKpO (obstaclePortCurve q.2 i s)
          (obstaclePortCurve q.2 i t) ≤ c0} := by
    intro i s t c0
    have ha : Continuous (fun q : (MetricValue p × D.GeoObs) × Unit =>
        (annulusPortLift D.hKp D.hKpO (obstaclePortCurve q.1.2 i s) : Space p.d)) :=
      continuous_subtype_val.comp ((continuous_annulusPortLift D.hKp D.hKpO).comp
        ((continuous_obstaclePortCurve i).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_const)))
    have hb : Continuous (fun q : (MetricValue p × D.GeoObs) × Unit =>
        (annulusPortLift D.hKp D.hKpO (obstaclePortCurve q.1.2 i t) : Space p.d)) :=
      continuous_subtype_val.comp ((continuous_annulusPortLift D.hKp D.hKpO).comp
        ((continuous_obstaclePortCurve i).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_const)))
    have hψ := Appendix.lemmaA2_bounded_open_curve_measurable m hm
      (isCompact_closure_s20Annulus p.d) H _ _ ha hb
    have h2 := (hψ.comp hcomp) (measurableSet_Iic (a := c0))
    convert h2 using 1
    ext q
    simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Iic, iInf_const]
    rw [D.obstaclePortInternal_eq_tested]
    exact Iff.rfl
  have hT : MeasurableSet {q : Distribution p.d × D.GeoObs |
      D.ratTest (Ecan q.1).toExtMetric q.2} := by
    have : Countable (Appendix.rationalTimes (-1) 1) := countable_rationalTimes.to_subtype
    have : {q : Distribution p.d × D.GeoObs | D.ratTest (Ecan q.1).toExtMetric q.2} =
        ⋂ (i : Bool) (s : Appendix.rationalTimes (-1) 1) (t : Appendix.rationalTimes (-1) 1),
          {q : Distribution p.d × D.GeoObs | (s : ℝ) ∈ Icc (-1 : ℝ) 1 →
            (t : ℝ) ∈ Icc (-1 : ℝ) 1 →
              obstaclePortInternal (Ecan q.1).toExtMetric D.hKp D.hKpO
                (obstaclePortCurve q.2 i s) (obstaclePortCurve q.2 i t) ≤
                  ENNReal.ofReal (D.h * dist (s : ℝ) (t : ℝ))} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, ratTest]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun s =>
      MeasurableSet.iInter fun t => ?_
    by_cases hs : (s : ℝ) ∈ Icc (-1 : ℝ) 1
    · by_cases ht : (t : ℝ) ∈ Icc (-1 : ℝ) 1
      · simpa only [hs, ht, forall_const] using hone i s t (ENNReal.ofReal (D.h * dist (s : ℝ) t))
      · simp only [ht, IsEmpty.forall_iff, imp_true_iff, ofPred_true, MeasurableSet.univ]
    · simp only [hs, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]
  have hemb : MeasurableEmbedding (Prod.map (id : Distribution p.d → Distribution p.d)
      (Subtype.val : D.GeoObs → D.Code)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe
      D.isCompact_cls.isClosed.measurableSet)
  have heq : {q : Distribution p.d × D.Code |
      ∃ c : D.GeoObs, c.1 = q.2 ∧ D.ratTest (Ecan q.1).toExtMetric c} =
      Prod.map id Subtype.val '' {q : Distribution p.d × D.GeoObs |
        D.ratTest (Ecan q.1).toExtMetric q.2} := by
    ext ⟨g, o⟩
    constructor
    · rintro ⟨c, rfl, hc⟩
      exact ⟨(g, c), hc, rfl⟩
    · rintro ⟨⟨g', c⟩, hc, heq⟩
      simp only [Prod.map, id, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨c, rfl, hc⟩
  rw [heq]
  exact hemb.measurableSet_image.mpr hT

/-- The trace graph is closed. -/
theorem isClosed_traceGraph {d : ℕ} (D : S20cCodeData d) :
    IsClosed {q : D.Code × Space d | q.2 ∈ s20CodeTrace D.K₂ q.1} := by
  have h1 : IsClosed {q : D.Code × Space d | q.2 ∈ D.K₂} :=
    D.hK₂.isClosed.preimage continuous_snd
  have h2 : IsClosed {q : D.Code × Space d | annulusQuotient q.2 ∈ range q.1.1} := by
    have heq : {q : D.Code × Space d | annulusQuotient q.2 ∈ range q.1.1} =
        Prod.fst '' {r : (D.Code × Space d) × Icc (0 : ℝ) D.A |
          r.1.1.1 r.2 = annulusQuotient r.1.2} := by
      ext q
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨(q, s), hs, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r.2, hr⟩
    rw [heq]
    apply isClosedMap_fst_of_compactSpace
    exact isClosed_eq (continuous_eval.comp
      ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
      ((collapseMap_lipschitz _).continuous.comp (continuous_snd.comp continuous_fst))
  exact h1.inter h2

/-- The window graphs are Fσ (countable unions of closed sets). -/
theorem measurableSet_windowGraph {d : ℕ} (D : S20cCodeData d) (i : Bool) :
    MeasurableSet {q : D.Code × Space d | q.2 ∈ s20CodeWindow D.A D.h D.K₂ q.1 i} := by
  have hclosed : ∀ n : ℕ, IsClosed {q : D.Code × Space d | q.2 ∈ D.K₂ ∧
      ∃ s : Icc (0 : ℝ) D.A, |(s : ℝ) - obstacleCenter q.1 i| ≤ D.h - 1 / ((n : ℝ) + 1) ∧
        q.1.1 s = annulusQuotient q.2} := by
    intro n
    have h1 : IsClosed {q : D.Code × Space d | q.2 ∈ D.K₂} :=
      D.hK₂.isClosed.preimage continuous_snd
    have heq : {q : D.Code × Space d | ∃ s : Icc (0 : ℝ) D.A,
        |(s : ℝ) - obstacleCenter q.1 i| ≤ D.h - 1 / ((n : ℝ) + 1) ∧
          q.1.1 s = annulusQuotient q.2} =
        Prod.fst '' {r : (D.Code × Space d) × Icc (0 : ℝ) D.A |
          |(r.2 : ℝ) - obstacleCenter r.1.1 i| ≤ D.h - 1 / ((n : ℝ) + 1) ∧
            r.1.1.1 r.2 = annulusQuotient r.1.2} := by
      ext q
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨(q, s), hs, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r.2, hr⟩
    have h2 : IsClosed {q : D.Code × Space d | ∃ s : Icc (0 : ℝ) D.A,
        |(s : ℝ) - obstacleCenter q.1 i| ≤ D.h - 1 / ((n : ℝ) + 1) ∧
          q.1.1 s = annulusQuotient q.2} := by
      rw [heq]
      apply isClosedMap_fst_of_compactSpace
      exact (isClosed_le
        ((continuous_subtype_val.comp continuous_snd).sub
          ((continuous_obstacleCenter i).comp (continuous_fst.comp continuous_fst))).abs
        continuous_const).inter (isClosed_eq (continuous_eval.comp
          ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
        ((collapseMap_lipschitz _).continuous.comp (continuous_snd.comp continuous_fst)))
    exact h1.inter h2
  have heq : {q : D.Code × Space d | q.2 ∈ s20CodeWindow D.A D.h D.K₂ q.1 i} =
      ⋃ n : ℕ, {q : D.Code × Space d | q.2 ∈ D.K₂ ∧
        ∃ s : Icc (0 : ℝ) D.A, |(s : ℝ) - obstacleCenter q.1 i| ≤ D.h - 1 / ((n : ℝ) + 1) ∧
          q.1.1 s = annulusQuotient q.2} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hK, s, hsW, hs⟩
      simp only [s20WinTimes, mem_ofPred_eq] at hsW
      have hpos : 0 < D.h - |(s : ℝ) - obstacleCenter q.1 i| := by
        rw [sub_pos, abs_lt]
        constructor <;> linarith [hsW.1, hsW.2]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, hK, s, by linarith, hs⟩
    · rintro ⟨n, hK, s, hsW, hs⟩
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h2 := abs_lt.mp (show |(s : ℝ) - obstacleCenter q.1 i| < D.h by linarith)
      exact ⟨hK, s, ⟨by linarith [h2.1], by linarith [h2.2]⟩, hs⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => (hclosed n).measurableSet

/-- The anchors are Borel: the lift of the window center on the closed set where it lies in the
port, `0` elsewhere. -/
theorem measurable_anchor {d : ℕ} (D : S20cCodeData d) (i : Bool) :
    Measurable (fun o : D.Code => s20CodeAnchor D.hKp D.hKpO D.hA D.h o i) := by
  classical
  let P : Set D.Code := {o | obstacleWindowEval D.hA D.h o i 0 ∈ annulusPort D.Kp}
  have hPc : IsClosed P :=
    (isClosed_annulusPort D.hKp).preimage (continuous_obstacleWindowEval D.hA D.h i 0)
  have heq : (fun o : D.Code => s20CodeAnchor D.hKp D.hKpO D.hA D.h o i) =
      P.piecewise (fun o => s20CodeAnchor D.hKp D.hKpO D.hA D.h o i) (fun _ => 0) := by
    funext o
    by_cases ho : o ∈ P
    · simp only [Set.piecewise, ho, ite_true]
    · simp only [Set.piecewise, ho, ite_false]
      unfold s20CodeAnchor
      have ho' : ¬ obstacleWindowEval D.hA D.h o i 0 ∈ annulusPort D.Kp := ho
      simp only [ho', dite_false]
  rw [heq]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hPc.measurableSet
  rw [continuousOn_iff_continuous_domRestrict]
  have hr : P.domRestrict (fun o => s20CodeAnchor D.hKp D.hKpO D.hA D.h o i) =
      fun o : P => (annulusPortLift D.hKp D.hKpO ⟨_, o.2⟩ : Space d) := by
    funext o
    show s20CodeAnchor D.hKp D.hKpO D.hA D.h o.1 i = _
    unfold s20CodeAnchor
    have ho' : obstacleWindowEval D.hA D.h o.1 i 0 ∈ annulusPort D.Kp := o.2
    simp only [ho', dite_true]
  rw [hr]
  exact continuous_subtype_val.comp ((continuous_annulusPortLift D.hKp D.hKpO).comp
    (Continuous.subtype_mk ((continuous_obstacleWindowEval D.hA D.h i 0).comp
      continuous_subtype_val) _))

/-- **Locality and Borel structure of the code frame** at any annulus `ann 0 a b` containing
`s20Annulus` (CoreSplit's part (b)). -/
theorem frame_local {p : Parameters} (D : S20cCodeData p.d) {Ecan : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {a b : ℝ}
    (hab : s20Annulus p.d ⊆ ann 0 a b) :
    S20cFrameLocal (D.frame Ecan) a b := by
  obtain ⟨Good, hGood, hGS, hfib⟩ := D.frame_fib_local hcan hE
  refine ⟨⟨s20AnnOpens p.d, Good, hab, D.Ω_sub_annulus, hGood, hfib⟩,
    (show BorelSpace D.Code from inferInstance), (show PolishSpace D.Code from inferInstance),
    ⟨_, D.measurableSet_ratTestGraph hE.2.1.borel, ?_⟩,
    D.isClosed_traceGraph.measurableSet, D.measurableSet_windowGraph false,
    D.measurableSet_windowGraph true, D.measurable_anchor false, D.measurable_anchor true⟩
  filter_upwards [hGood] with g hg o
  rw [D.frame_fib Ecan g (hGS g hg)]
  exact D.mem_fib_iff (Ecan g) (hGS g hg) o

end S20cCodeData

#print axioms S20cCodeData.frame
#print axioms S20cCodeData.frame_valid
#print axioms S20cCodeData.frame_fib_local
#print axioms S20cCodeData.measurableSet_ratTestGraph
#print axioms S20cCodeData.frame_local

end PositiveQMetric
