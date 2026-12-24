import ChargeContinuity.SkelSDef
import ChargeContinuity.StatementCheckAssignment
import NonposCharge.Proofs.S15Sca
import NonposCharge.Proofs.S15Sep

/-!
# Scalar multiples; the clause `curves` (used in the Main theorem, Corollary 8.3)

* `lscConverges_scal`: `c_n → c > 0`, `D_n → D` give `c_n D_n → c D`; `continuous_scal`: jointly continuous.
* `IsModOn.scal`: if `D̂` is a continuous modification of `D` on `J` and `c > 0` is continuous on `J`, then `c D̂` is one of `c D`.
* `curves_of_limit`: the limit of length metrics with `Curves` has `Curves`. `IsModOn.curves`: the clause `curves` for a modification on an interval. No circle: only Definition 1.1 at countably many parameters is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

variable {d : ℕ}

theorem scal_eq {c : ℝ} (hc : 0 < c) (D : LSCMetric (Space d)) : scal c D = ST.smul c hc D := dite_eq_left hc

theorem lsc_ext {D E : LSCMetric (Space d)} (h : ∀ x y, D (x, y) = E (x, y)) : D = E := Subtype.ext (funext fun p => h p.1 p.2)

theorem scal_scal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (D : LSCMetric (Space d)) : scal a (scal b D) = scal (a * b) D := lsc_ext fun x y => by
  rw [scal_apply ha, scal_apply hb, scal_apply (mul_pos ha hb), ENNReal.ofReal_mul ha.le, mul_assoc]

theorem scal_one (D : LSCMetric (Space d)) : scal 1 D = D := lsc_ext fun x y => by rw [scal_apply one_pos, ENNReal.ofReal_one, one_mul]

theorem isLength_scal {c : ℝ} (hc : 0 < c) {D : LSCMetric (Space d)} (h : D.toExtMetric.IsLength) : (scal c D).toExtMetric.IsLength := by
  rw [scal_eq hc]
  have h1 := NonposCharge.Proofs.isLength_smulMet h ⟨c, hc⟩
  rw [← NonposCharge.Proofs.smulLSCMet_toExtMetric] at h1
  exact h1

theorem lscConverges_scal {cn : ℕ → ℝ} {c : ℝ} (hcn : ∀ n, 0 < cn n) (hc : 0 < c) (h : Tendsto cn atTop (𝓝 c)) {Dn : ℕ → LSCMetric (Space d)} {D : LSCMetric (Space d)} (hD : LscConverges Dn D) :
    LscConverges (fun n => scal (cn n) (Dn n)) (scal c D) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (cn n)) atTop (𝓝 (ENNReal.ofReal c)) := (ENNReal.continuous_ofReal.tendsto c).comp h
  constructor
  · intro x y xn yn hx hy
    simp only [scal_apply hc, scal_apply (hcn _)]
    calc ENNReal.ofReal c * D (x, y) ≤ liminf (fun n => ENNReal.ofReal (cn n)) atTop * liminf (fun n => Dn n (xn n, yn n)) atTop := by
          rw [h1.liminf_eq]; gcongr; exact hD.lower x y xn yn hx hy
      _ ≤ _ := ENNReal.le_liminf_mul
  · intro x y
    obtain ⟨xn, yn, hx, hy, h2⟩ := hD.recovery x y
    refine ⟨xn, yn, hx, hy, ?_⟩
    simp only [scal_apply hc, scal_apply (hcn _)]
    exact ENNReal.Tendsto.mul h1 (Or.inl (ENNReal.ofReal_pos.2 hc).ne') h2 (Or.inr ENNReal.ofReal_ne_top)

theorem continuous_scal : Continuous fun q : Ioi (0 : ℝ) × LSCMetric (Space d) => scal (q.1 : ℝ) q.2 := by
  refine continuous_iff_seqContinuous.2 fun u p hu => ?_
  have h1 := (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hu
  have h2 := continuous_snd.continuousAt.tendsto.comp hu
  exact (ST.lscConverges_iff _ _).1 (lscConverges_scal (fun n => (u n).1.2) p.1.2 h1 ((ST.lscConverges_iff _ _).2 h2))

/-- **the scaled modification** -/
theorem _root_.ChargeContinuity.Skel.IsModOn.scal {J : Set ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {Dhat : Distr d → ℝ → LSCMetric (Space d)} (h : IsModOn J D Dhat) {c : ℝ → ℝ} (hc : ∀ t, 0 < c t) (hcont : ContinuousOn c J) :
    IsModOn J (scalF c D) fun g t => Skel.scal (c t) (Dhat g t) where
  measurable := by
    have h1 : Measurable[(AllChargeCovariance.cylinder ⊤).prod inferInstance] fun p : Distr d × J => (⟨c p.2, hc p.2⟩ : Ioi (0 : ℝ)) := by
      have h2 : Measurable fun t : J => (⟨c t, hc t⟩ : Ioi (0 : ℝ)) := ((continuousOn_iff_continuous_domRestrict.1 hcont).measurable).subtype_mk
      exact h2.comp (@measurable_snd _ _ (AllChargeCovariance.cylinder ⊤) _)
    exact continuous_scal.measurable.comp (h1.prodMk h.measurable)
  modification P _ g hg t ht := (h.modification P g hg t ht).mono fun ω hω => by simp only [scalF, hω]
  length P _ g hg := (h.length P g hg).mono fun ω hω t ht => isLength_scal (hc t) (hω t ht)
  continuous P _ g hg := (h.continuous P g hg).mono fun ω hω ψn ψ hψn hψ hlim =>
    lscConverges_scal (fun n => hc _) (hc _) ((hcont ψ hψ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hψn⟩)) (hω ψn ψ hψn hψ hlim)

/-! ### The clause `curves` -/

theorem exists_sphere {Dn : ℕ → LSCMetric (Space d)} {D : LSCMetric (Space d)} (h : LscConverges Dn D)
    (hl : ∀ n, (Dn n).toExtMetric.IsLength) (hc : ∀ n, Curves (Dn n)) {x y : Space d} {ε : ℝ} (hε : 0 < ε) (hy : ε < dist y x) {c : ℝ≥0∞} (hxy : D (x, y) < c) :
    ∃ z ∈ Metric.sphere x ε, D (x, z) ≤ c := by
  obtain ⟨xn, yn, hx, hyn, hlim⟩ := h.recovery x y
  have h1 : ∀ᶠ n in atTop, ∃ z ∈ Metric.sphere x ε, Dn n (xn n, z) ≤ c := by
    have ha : ∀ᶠ n in atTop, dist (xn n) x < ε := (hx.dist tendsto_const_nhds).eventually_lt_const (by simpa using hε)
    have hb : ∀ᶠ n in atTop, ε < dist (yn n) x := (hyn.dist tendsto_const_nhds).eventually_const_lt hy
    filter_upwards [hlim.eventually_lt_const hxy, ha, hb] with n h2 h3 h4
    obtain ⟨P, a, b, hP, rfl' , hb', hlen⟩ := NonposCharge.Proofs.exists_isCurve_len_lt (hl n) h2
    have hcont := hc n P a b hP hlen.ne_top
    have h5 : ContinuousOn (fun t => dist (P t) x) (Icc a b) := (continuous_id.dist continuous_const).comp_continuousOn hcont
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hP.1 h5 (show ε ∈ Icc _ _ from ⟨by simpa only [rfl'] using h3.le, by simpa only [hb'] using h4.le⟩)
    refine ⟨P t, hte, ?_⟩
    have h6 := (Dn n).toExtMetric.le_len P ht.1
    have h7 := (Dn n).toExtMetric.len_add P ht.1 ht.2
    rw [rfl'] at h6
    exact (h6.trans (le_self_add.trans h7.le)).trans hlen.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  choose! z hz hzc using hN
  obtain ⟨w, hw, φ, hφ, hlimz⟩ := (isCompact_sphere x ε).tendsto_subseq fun n => hz (n + N) (by omega)
  refine ⟨w, hw, ?_⟩
  have hψ : Tendsto (fun n => φ n + N) atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have h8 := (ST.lscConverges_iff _ _).2 (((ST.lscConverges_iff _ _).1 h).comp hψ)
  refine (h8.lower x w _ _ (hx.comp hψ) hlimz).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun n => hzc (φ n + N) (by omega))).trans (by simp)

/-- The limit in the lsc topology of length metrics whose rectifiable curves are Euclidean continuous has Euclidean continuous curves. -/
theorem curves_of_limit {Dn : ℕ → LSCMetric (Space d)} {D : LSCMetric (Space d)} (h : LscConverges Dn D)
    (hl : ∀ n, (Dn n).toExtMetric.IsLength) (hc : ∀ n, Curves (Dn n)) : Curves D := by
  intro γ a b hγ _ s hs
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨m, hm, hmz⟩ : ∃ m : ℝ≥0∞, 0 < m ∧ ∀ z ∈ Metric.sphere (γ s) (ε / 2), m ≤ D (γ s, z) := by
    rcases (Metric.sphere (γ s) (ε / 2)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · have hlsc : LowerSemicontinuous fun z => D (γ s, z) := D.lowerSemicontinuous.comp (by fun_prop)
      obtain ⟨z, hz, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn hne (isCompact_sphere _ _)
      refine ⟨D (γ s, z), pos_iff_ne_zero.2 fun h0 => ?_, fun w hw => hmin hw⟩
      have h1 := (D.toExtMetric.eq_zero_iff _ _).1 h0
      rw [← h1, Metric.mem_sphere, dist_self] at hz
      linarith
  have h2 : ∀ᶠ t in 𝓝[Icc a b] s, D (γ t, γ s) < m := by
    have h1 : Tendsto (fun t => edist (D.toExtMetric.pt (γ t)) (D.toExtMetric.pt (γ s))) (𝓝[Icc a b] s) (𝓝 0) := tendsto_iff_edist_tendsto_0.1 (hγ.2 s hs)
    exact h1.eventually_lt_const hm
  filter_upwards [h2] with t ht
  by_contra hcon
  have h3 : ε / 2 < dist (γ t) (γ s) := by linarith [not_lt.1 hcon]
  obtain ⟨c, hc1, hc2⟩ := exists_between ht
  have h4 : D (γ s, γ t) < c := by have := D.toExtMetric.comm (γ s) (γ t); exact this.trans_lt hc1
  obtain ⟨z, hz, hzc⟩ := exists_sphere h hl hc hε' h3 h4
  exact absurd ((hmz z hz).trans hzc) (not_le.2 hc2)

/-- **the clause `curves` for a modification on `J`**, if the rational points of `J` are dense in `J` -/
theorem _root_.ChargeContinuity.Skel.IsModOn.curves [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {J S : Set ℝ} (hS : S.Countable) (hSJ : S ⊆ J) (hJ : J ⊆ closure S)
    (hpos : ∀ t ∈ J, 0 < t) {Dhat : Distr d → ℝ → LSCMetric (Space d)} (h : IsModOn J D Dhat) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (hg : IsSpherePinnedField g P) :
    ∀ᵐ ω ∂P, ∀ t ∈ J, Curves (Dhat (g ω) t) := by
  have h1 : ∀ᵐ ω ∂P, ∀ s ∈ S, Curves (Dhat (g ω) s) := (ae_ball_iff hS).2 fun s hs => by
    filter_upwards [h.modification P g hg s (hSJ hs), (hD s (hpos s (hSJ hs))).curves P g (ST.isAdmissible_of_field hg.field)] with ω a b
    rw [a]; exact b
  filter_upwards [h1, h.length P g hg, h.continuous P g hg] with ω a b c t ht
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hJ ht)
  exact curves_of_limit (c u t (fun n => hSJ (hu n)) ht hlim) (fun n => b _ (hSJ (hu n))) fun n => a _ (hu n)

end ChargeContinuity.SkelS
