import AlmostSureLFPP.SkelC2
import AlmostSureLFPP.MdnTight
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.NerNrm

/-!
# C3 (`d ≥ 3`), part 3: the units, up to constants

No continuity of the shell costs in the levels and no uniqueness of the median (D1, D2) is used: units are compared up to a factor only.

* `cost ψ s φ`: the crossing cost of `{s ≤ |x| ≤ 2s}` for the path metric of `e^{ψφ}`; `In L x`: `1/L ≤ x ≤ L`.
* `conv_bounds`: there is `L`, which depends on the law of `D` only, such that `cost φ_n ∈ [1/L,L]` off probability `1/8` for `n` large, for every sequence of fields whose metrics tend to `D` in probability.
* `med_comp`: the median of a cost `X'` which is within a factor `e` of a cost `X`, with `X/a ∈ [1/L,L]`, is within the factor `eL` of `a`.
* `base_bounds`: `cost / median ∈ [1/L,L]` off probability `1/4`, for ALL depths `v ≥ 0`, for one cutoff which converges to `D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Pfa
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-- the crossing cost of `{s ≤ |x| ≤ 2s}` -/
def cost (ψ s : ℝ) (φ : C(Space d, ℝ)) : ℝ≥0∞ := crossT (lfppDist ψ φ) s (2 * s)

theorem measurable_cost (ψ s : ℝ) : Measurable (cost (d := d) ψ s) := ST.measurable_setDist_lfppDist ψ _ _

/-- `1/L ≤ x ≤ L` -/
def In (L : ℝ) (x : ℝ≥0∞) : Prop := ENNReal.ofReal L⁻¹ ≤ x ∧ x ≤ ENNReal.ofReal L

theorem In.mono {L L' : ℝ} {x : ℝ≥0∞} (h : In L x) (h0 : 0 < L) (hL : L ≤ L') : In L' x :=
  ⟨(ENNReal.ofReal_le_ofReal (inv_anti₀ h0 hL)).trans h.1, h.2.trans (ENNReal.ofReal_le_ofReal hL)⟩

theorem measurableSet_In (L : ℝ) : MeasurableSet {x | In L x} := measurableSet_Ici.inter measurableSet_Iic

theorem cost_nfld {ψ a : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (s : ℝ) (φ : C(Space d, ℝ)) : cost ψ s (nfld ψ a φ) = ENNReal.ofReal a⁻¹ * cost ψ s φ := by
  have : lfppDist ψ (nfld ψ a φ) = fun p => ENNReal.ofReal a⁻¹ * lfppDist ψ φ p := funext fun p => Skel.lfppDist_nfld hψ ha φ p
  rw [cost, this]
  exact setDist_mul _ (ENNReal.ofReal_pos.2 (inv_pos.2 ha)).ne' ENNReal.ofReal_ne_top _ _ _

/-! ### Limits -/

section
variable [NeZero d]

/-- one sample -/
theorem lim_bounds {ψ s : ℝ} (hs : 0 < s) {φ : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => lfppDist ψ (φ n) p) D) {L : ℝ}
    (h1 : ENNReal.ofReal L⁻¹ < crossT D s (2 * s)) (h2 : crossT D (s / 2) (3 * s) < ENNReal.ofReal L) : ∀ᶠ n in atTop, In L (cost ψ s (φ n)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h' : Tendsto (fun n => pLSC ψ (φ n)) atTop (𝓝 D.toEpigraph) := by
    refine (lsc_tendsto_iff _ _).2 ?_
    simp only [pLSC_apply]; exact h
  have he : ∀ n, crossT (pLSC ψ (φ n)) s (2 * s) = cost ψ s (φ n) := fun n => by
    rw [cost]; exact congrArg (fun F => crossT F s (2 * s)) (funext fun p => pLSC_apply ψ (φ n) p)
  have h3 : crossT D s (2 * s) ≤ liminf (fun n => cost ψ s (φ n)) atTop := by
    simp only [← he]
    exact NonposCharge.Proofs.setDist_le_liminf h' (isCompact_cbox (0 : Space d) _) (isCompact_lsph (0 : Space d) _)
  have h4 : limsup (fun n => cost ψ s (φ n)) atTop ≤ crossT D (s / 2) (3 * s) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_setDist_eq D.lowerSemicontinuous (isCompact_cbox (0 : Space d) (s / 2)) (isCompact_lsph (0 : Space d) (3 * s)) (cbox_nonempty (by linarith)) (lsph_nonempty hd (by linarith))
    change _ ≤ setDist D _ _
    rw [hxy]
    have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
    refine NonposCharge.Proofs.limsup_le_of_epigraph h' (W := {x | ‖WithLp.ofLp x‖ < s} ×ˢ {y | 2 * s < ‖WithLp.ofLp y‖}) ((isOpen_lt hn continuous_const).prod (isOpen_lt continuous_const hn)) (fun n p hp => ?_) ⟨?_, ?_⟩
    · rw [pLSC_apply]
      exact crossT_lfppDist_le ψ (φ n) hs (by linarith) ((NonposCharge.Proofs.mem_cbox_zero_iff hs.le).2 (le_of_lt hp.1)) fun hq => not_le.2 (show 2 * s < ‖WithLp.ofLp p.2‖ from hp.2) ((NonposCharge.Proofs.mem_cbox_zero_iff (by linarith)).1 hq)
    · exact ((NonposCharge.Proofs.mem_cbox_zero_iff (by linarith)).1 hx).trans_lt (by linarith)
    · have := (NonposCharge.Proofs.mem_lsph_zero_iff (by linarith)).1 hy
      change 2 * s < ‖WithLp.ofLp y‖
      rw [this]; linarith
  filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le h3), eventually_lt_of_limsup_lt (h4.trans_lt h2)] with n h5 h6
  exact ⟨h5.le, h6.le⟩

variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [NeZero d] in
theorem ae_lt_top (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂P, crossT (D (h ω)) (s / 2) (3 * s) < ∞ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let z : Space d := EuclideanSpace.single i₀ (4 * s)
  have hz : dist (0 : Space d) z = 4 * s := by rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hdis : Disjoint (Metric.closedBall (0 : Space d) (s / 2)) (Metric.closedBall z s) := Metric.closedBall_disjoint_closedBall (by rw [hz]; linarith)
  have hf : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
  filter_upwards [Nzr.ae_exists_balls P h hD hh (U := ⊤) (by simpa using (isConnected_univ (α := Space d))) (half_pos hs) hs (subset_univ _) (subset_univ _) hdis, Nzr.ae_continuous_val P h hD hh] with ω ⟨x, hx, y, hy, hxy⟩ hc
  have h1 : ‖WithLp.ofLp x‖ ≤ s / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (PiLp.norm_apply_le x i).trans ?_
    simpa using hx
  have h2 : 3 * s ≤ ‖WithLp.ofLp y‖ := by
    refine le_trans ?_ (norm_le_pi_norm (WithLp.ofLp y) i₀)
    have h3 : ‖(y - z) i₀‖ ≤ s := (PiLp.norm_apply_le (y - z) i₀).trans (by simpa [dist_eq_norm] using hy)
    have h4 : (y - z) i₀ = y i₀ - 4 * s := by simp [z]
    rw [h4, Real.norm_eq_abs, abs_le] at h3
    exact le_trans (by linarith [h3.1]) (le_abs_self _)
  obtain ⟨x', y', hx', hy', h5⟩ := Nzr.exists_crossing hc hf (by linarith : s / 2 < 3 * s) h1 h2 hxy
  refine (iInf₂_le_of_le x' ((NonposCharge.Proofs.mem_cbox_zero_iff (by positivity)).2 hx'.le) (iInf₂_le y' ((NonposCharge.Proofs.mem_lsph_zero_iff (by positivity)).2 hy'))).trans_lt ?_
  exact (AllChargeCovariance.Plane.le_intDist_self (D (h ω)).toExtMetric _ x' y').trans_lt h5

omit [NeZero d] in
theorem exists_level (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {s : ℝ} (hs : 0 < s) : ∃ L : ℝ, 1 ≤ L ∧
    P {ω | ¬ (ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L)} < 8⁻¹ := by
  have m1 : AEMeasurable (fun ω => crossT (D (h ω)) s (2 * s)) P := ((Nzr.measurable_setDist hD (isCompact_cbox _ _) (isCompact_lsph _ _)).comp hh.1.measurable).aemeasurable
  have m2 : AEMeasurable (fun ω => crossT (D (h ω)) (s / 2) (3 * s)) P := ((Nzr.measurable_setDist hD (isCompact_cbox _ _) (isCompact_lsph _ _)).comp hh.1.measurable).aemeasurable
  have h1 : Tendsto (fun n : ℕ => P {ω | ¬ (ENNReal.ofReal ((n : ℝ) + 1)⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal ((n : ℝ) + 1))}) atTop (𝓝 0) := by
    refine Ner.tendsto_measure_zero (fun n => ((nullMeasurableSet_lt aemeasurable_const m1).inter (nullMeasurableSet_lt m2 aemeasurable_const)).compl) ?_
    filter_upwards [ae_lt_top hd hD hh hs] with ω hω
    have h2 : 0 < crossT (D (h ω)) s (2 * s) := NonposCharge.Proofs.setDist_pos_of_disjoint _ (isCompact_cbox _ _) (isCompact_lsph _ _) (disjoint_left.2 fun x hx hy => hy.2 fun i => (hx i).trans_lt (by linarith))
    have t1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have t2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp t1)
      rwa [ENNReal.ofReal_zero] at this
    filter_upwards [t2.eventually (gt_mem_nhds h2), (ENNReal.tendsto_ofReal_atTop.comp t1).eventually (lt_mem_nhds hω)] with n h3 h4
    exact not_not.2 ⟨h3, h4⟩
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < 8⁻¹))).exists
  exact ⟨n + 1, by linarith [n.cast_nonneg (α := ℝ)], hn⟩

/-- **costs along sequences which converge to `D`** -/
theorem conv_bounds (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {s : ℝ} (hs : 0 < s) : ∃ L : ℝ, 1 ≤ L ∧ ∀ φ : ℕ → Ω → C(Space d, ℝ), (∀ᶠ n in atTop, AEMeasurable (φ n) P) →
    ConvSeq P ψ φ (fun ω => D (h ω)) → ∀ᶠ n in atTop, P {ω | ¬ In L (cost ψ s (φ n ω))} ≤ 8⁻¹ := by
  obtain ⟨L, hL, h0⟩ := exists_level hd hD hh hs
  refine ⟨L, hL, fun φ hm H => ?_⟩
  by_contra hcon
  obtain ⟨u, hu, hu'⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually hm)
  obtain ⟨t, ht, H⟩ := H u hu
  have h1 : Tendsto (fun n => P ({ω | ¬ In L (cost ψ s (φ (u (t n)) ω))} ∩ {ω | ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L})) atTop (𝓝 0) := by
    have m1 : AEMeasurable (fun ω => crossT (D (h ω)) s (2 * s)) P := ((Nzr.measurable_setDist hD (isCompact_cbox _ _) (isCompact_lsph _ _)).comp hh.1.measurable).aemeasurable
    have m2 : AEMeasurable (fun ω => crossT (D (h ω)) (s / 2) (3 * s)) P := ((Nzr.measurable_setDist hD (isCompact_cbox _ _) (isCompact_lsph _ _)).comp hh.1.measurable).aemeasurable
    refine Ner.tendsto_measure_zero (fun n => ?_) ?_
    · exact (((measurable_cost ψ s).comp_aemeasurable (hu' (t n)).2).nullMeasurableSet_preimage (measurableSet_In L)).compl.inter ((nullMeasurableSet_lt aemeasurable_const m1).inter (nullMeasurableSet_lt m2 aemeasurable_const))
    · filter_upwards [H] with ω hω
      by_cases h2 : ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L
      · filter_upwards [lim_bounds hs hω h2.1 h2.2] with n hn h3
        exact h3.1 hn
      · exact Eventually.of_forall fun n h3 => h2 h3.2
  have h2 : (0 : ℝ≥0∞) < 8⁻¹ - P {ω | ¬ (ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L)} := tsub_pos_of_lt h0
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds h2)).exists
  refine (hu' (t n)).1 ?_
  calc _ ≤ P (({ω | ¬ In L (cost ψ s (φ (u (t n)) ω))} ∩ {ω | ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L}) ∪
        {ω | ¬ (ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L)}) :=
        measure_mono fun ω hω => (em (ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L)).imp (fun h' => ⟨hω, h'⟩) id
    _ ≤ (8⁻¹ - P {ω | ¬ (ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L)}) + P {ω | ¬ (ENNReal.ofReal L⁻¹ < crossT (D (h ω)) s (2 * s) ∧ crossT (D (h ω)) (s / 2) (3 * s) < ENNReal.ofReal L)} :=
        (measure_union_le _ _).trans (add_le_add_left hn.le _)
    _ = 8⁻¹ := tsub_add_cancel_of_le h0.le

end

/-! ### Medians -/

/-- **comparison of a median with a unit** -/
theorem med_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → ℝ≥0∞} {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (h1 : P {ω | ¬ In L (ENNReal.ofReal a⁻¹ * X ω)} ≤ 4⁻¹)
    (h2 : P {ω | ¬ (X' ω ≤ ENNReal.ofReal (Real.exp 1) * X ω ∧ X ω ≤ ENNReal.ofReal (Real.exp 1) * X' ω)} ≤ 8⁻¹) :
    a ≤ (Real.exp 1 * L) * (lowerMed P X').toReal ∧ (lowerMed P X').toReal ≤ (Real.exp 1 * L) * a := by
  have he := Real.exp_pos 1
  have hL0 : 0 < L := by linarith
  have h3 : P {ω | ¬ (ENNReal.ofReal ((Real.exp 1 * L)⁻¹ * a) ≤ X' ω ∧ X' ω ≤ ENNReal.ofReal (Real.exp 1 * L * a))} < 2⁻¹ := by
    refine lt_of_le_of_lt ((measure_mono (t := {ω | ¬ In L (ENNReal.ofReal a⁻¹ * X ω)} ∪ {ω | ¬ (X' ω ≤ ENNReal.ofReal (Real.exp 1) * X ω ∧ X ω ≤ ENNReal.ofReal (Real.exp 1) * X' ω)}) fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))) ?_
    · by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc hω
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hc
      have e1 : ∀ x : ℝ≥0∞, x = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * x) := fun x => by rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
      have e2 : ∀ x : ℝ≥0∞, x = ENNReal.ofReal (Real.exp 1)⁻¹ * (ENNReal.ofReal (Real.exp 1) * x) := fun x => by rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 he).le, inv_mul_cancel₀ he.ne', ENNReal.ofReal_one, one_mul]
      refine hω ⟨?_, ?_⟩
      · rw [e2 (X' ω)]
        refine le_trans ?_ (mul_le_mul_right h7 _)
        rw [e1 (X ω)]
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul_right h4 _) _)
        rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (inv_pos.2 he).le]; congr 1; rw [mul_inv]; ring
      · refine h6.trans ?_
        rw [e1 (X ω)]
        refine (mul_le_mul_right (mul_le_mul_right h5 _) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul he.le]; congr 1; ring
    · have h8 : (4⁻¹ : ℝ≥0∞) + 8⁻¹ < 2⁻¹ := by
        rw [← ENNReal.toReal_lt_toReal (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]; norm_num
      exact h8
  have h4 : ENNReal.ofReal ((Real.exp 1 * L)⁻¹ * a) ≤ lowerMed P X' := Exp.le_lowerMed (lt_of_le_of_lt (measure_mono (t := {ω | ¬ (ENNReal.ofReal ((Real.exp 1 * L)⁻¹ * a) ≤ X' ω ∧ X' ω ≤ ENNReal.ofReal (Real.exp 1 * L * a))}) fun ω hω h => (not_le.2 hω) h.1) h3)
  have h5 : lowerMed P X' ≤ ENNReal.ofReal (Real.exp 1 * L * a) := Exp.lowerMed_le (lt_of_le_of_lt (measure_mono (t := {ω | ¬ (ENNReal.ofReal ((Real.exp 1 * L)⁻¹ * a) ≤ X' ω ∧ X' ω ≤ ENNReal.ofReal (Real.exp 1 * L * a))}) fun ω hω h => (not_le.2 hω) h.2) h3)
  refine ⟨?_, ENNReal.toReal_le_of_le_ofReal (by positivity) h5⟩
  have h6 := (ENNReal.ofReal_le_iff_le_toReal (h5.trans_lt ENNReal.ofReal_lt_top).ne).1 h4
  rwa [inv_mul_le_iff₀ (by positivity)] at h6

/-- close fields have close costs -/
theorem cost_close {ψ s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) {f g : C(Space d, ℝ)} (h : ∀ x ∈ cbox (0 : Space d) 3, |ψ * f x - ψ * g x| ≤ 1) :
    cost ψ s f ≤ ENNReal.ofReal (Real.exp 1) * cost ψ s g ∧ cost ψ s g ≤ ENNReal.ofReal (Real.exp 1) * cost ψ s f :=
  have h' : ∀ x ∈ cbox (0 : Space d) (2 * s), |ψ * f x - ψ * g x| ≤ 1 := fun x hx => h x fun i => (hx i).trans (by linarith)
  ⟨Mdn.cross_le_mul hs fun x hx => by linarith [(abs_le.1 (h' x hx)).2], Mdn.cross_le_mul hs fun x hx => by linarith [(abs_le.1 (h' x hx)).1]⟩

section
variable [NeZero d] {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem aemeas_cut (hd : 2 ≤ d) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {v : ℝ} (hv : 0 ≤ v) : AEMeasurable (W.cut o (dep v)) P :=
  (Slf.main_law d hd P P W W rfl o ρ₀ ho (dep v) (.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))).1.snd

theorem aemeas_φ (hd : 2 ≤ d) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ψ : ℝ) (a : Scale → ℝ) {v : ℝ} (hv : 0 ≤ v) : AEMeasurable (W.φ o ψ a v) P :=
  ((continuous_id.sub continuous_const).measurable (f := fun φ : C(Space d, ℝ) => φ - ContinuousMap.const _ (Real.log (a (dep v)) / ψ))).comp_aemeasurable (aemeas_cut hd W ho hv)

omit [IsProbabilityMeasure P] in
/-- from `ConvP` to sequences -/
theorem convSeq_of_convP (hψ : 0 < ψ) {W : World (d := d) P} {o : Option (Mollifier d)} {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (H : ConvP P ψ a (W.cut o) fun ω => D (W.h ω)) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    ConvSeq P ψ (fun n => W.φ o ψ a (v n)) fun ω => D (W.h ω) := fun s hs => by
  obtain ⟨t, ht, H⟩ := H (fun n => dep (v (s n))) (tendsto_dep (hv.comp hs.tendsto_atTop))
  refine ⟨t, ht, H.mono fun ω hω => ?_⟩
  simp only [World.φ, Skel.lfppDist_nfld hψ (ha _)]; exact hω

/-- **cost / median at all depths `v ≥ 0`**, for one cutoff which converges -/
theorem base_bounds (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (hψ : 0 < ψ) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {s : ℝ} (hs : 0 < s)
    (H : ConvP P ψ (W.med o ψ s) (W.cut o) fun ω => D (W.h ω)) : ∃ L : ℝ, 1 ≤ L ∧ ∀ v : ℝ, 0 ≤ v → P {ω | ¬ In L (cost ψ s (W.φ o ψ (W.med o ψ s) v ω))} ≤ 4⁻¹ := by
  have hh : IsNormalizedLGF W.h P := W.isNormalizedLGF
  have ha := (Mdn.main_a d hd ψ s hs P W o ρ₀ ho).1
  obtain ⟨L, hL, h1⟩ := conv_bounds hd hD hh hs
  obtain ⟨V, hV⟩ : ∃ V : ℕ, ∀ v : ℝ, (V : ℝ) ≤ v → P {ω | ¬ In L (cost ψ s (W.φ o ψ (W.med o ψ s) v ω))} ≤ 8⁻¹ := by
    by_contra hcon
    push Not at hcon
    choose v hv hbad using hcon
    have ht : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
    obtain ⟨n, hn⟩ := (h1 _ (ht.eventually (eventually_ge_atTop 0) |>.mono fun n hn => aemeas_φ hd W ho ψ _ hn) (convSeq_of_convP hψ ha H ht)).exists
    exact absurd hn (not_le.2 (hbad n))
  obtain ⟨B, hB⟩ := Mdn.exists_bound W ho 0 V (2 * s)
  obtain ⟨C, hC, h2⟩ := Mdn.cross_bounds (d := d) ψ B hs
  obtain ⟨C', hC', h3⟩ := Mdn.exists_med W ho ψ hs 0 V
  refine ⟨max L (C * C'), hL.trans (le_max_left _ _), fun v hv => ?_⟩
  rcases le_total (V : ℝ) v with h | h
  · refine (Mdn.out_le (hV v h) fun ω h' => h'.mono (by linarith) (le_max_left _ _)).trans ?_
    exact ENNReal.inv_le_inv.2 (by norm_num)
  · refine Mdn.out_le hB fun ω h' => ?_
    obtain ⟨h4, h5⟩ := h2 _ (h' v ⟨hv, h⟩)
    obtain ⟨h6, h7⟩ := h3 v ⟨hv, h⟩
    have h8 := ha (dep v)
    refine In.mono (L := C * C') ?_ (by positivity) (le_max_right _ _)
    rw [World.φ, cost_nfld hψ h8]
    constructor
    · refine le_trans ?_ (mul_le_mul_right h4 _)
      rw [← ENNReal.ofReal_mul (inv_pos.2 h8).le, mul_inv, mul_comm C⁻¹]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ h8 h7) (inv_pos.2 hC).le)
    · refine (mul_le_mul_right h5 _).trans ?_
      rw [← ENNReal.ofReal_mul (inv_pos.2 h8).le, mul_comm C]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hC' h6) hC.le)

end

end AlmostSureLFPP.Pfa
