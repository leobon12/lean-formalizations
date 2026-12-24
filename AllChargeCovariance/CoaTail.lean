import AllChargeCovariance.CoaVec
import AllChargeCovariance.AdmLaw
import AllChargeCovariance.PlaneInternal
import NonposCharge.Proofs.S10SysC
import NonposCharge.Proofs.S04LawCube
import NonposCharge.Proofs.S16RooFld
import NonposCharge.Proofs.S16Crs

/-!
# Tails of the ingredients, at every exponential rate `a`, with one constant for all setups

* `G_tail`: `sup_V |G|`; `fine_tail`: `⟨H_{0,∞}, χ⟩` for bumps `χ` at `0` of scale `1` (from the coarse average); `bar_tail`: the escape distance of `D̄` (from the inverse tail).
* `exists_shell`: the first exit of a path from a box; `esc_transfer`: an escape event of a random metric on `Ω` has at most the probability of its preimage in an extension of `Ω`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Coa

variable {d : ℕ}

theorem exp_of_log {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 ≤ v → Real.exp (-c * v ^ 2 / Real.log (v + 2)) ≤ C * Real.exp (-(a * v)) := by
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ c / (2 * (a + 1)) * ‖x‖ := (Real.isLittleO_log_id_atTop.def (by positivity))
  obtain ⟨x₀, hx⟩ := eventually_atTop.1 h1
  set v₀ := max x₀ 2 with hv₀
  have h2v : 2 ≤ v₀ := le_max_right _ _
  refine ⟨Real.exp (a * v₀), Real.exp_pos _, fun v hv => ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl : 0 < Real.log (v + 2) := Real.log_pos (by linarith)
  have h0 : 0 ≤ c * v ^ 2 / Real.log (v + 2) := by positivity
  rw [neg_mul, neg_div]
  rcases le_total v v₀ with h | h
  · have := mul_le_mul_of_nonneg_left h ha; linarith
  · have h3 := hx (v + 2) (by linarith [le_max_left x₀ 2])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_nonneg (by linarith)] at h3
    have h4 : c / (2 * (a + 1)) * (v + 2) ≤ c / (a + 1) * v := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ c * (a + 1) * (v - 2) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have h5 : a * v ≤ c * v ^ 2 / Real.log (v + 2) := by
      rw [le_div_iff₀ hl]
      have h6 : (a + 1) * Real.log (v + 2) ≤ c * v := by
        have := mul_le_mul_of_nonneg_left (h3.trans h4) (by linarith : 0 ≤ a + 1)
        rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : a + 1 ≠ 0)] at this
      nlinarith
    have : 0 ≤ a * v₀ := by positivity
    linarith

theorem exp_of_gauss {C : ℝ} (hC : 0 < C) (a v : ℝ) : 2 * Real.exp (-v ^ 2 / (2 * C)) ≤ 2 * Real.exp (a ^ 2 * C / 2) * Real.exp (-(a * v)) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (v - a * C)]

section Prob
variable [NeZero d]

theorem G_tail (hd : 3 ≤ d) (K : NoiseKernel d) {V : Set (Space d)} (hV : IsCompact V) {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), P {ω | ¬ ∀ x ∈ V, |S.G ω x| ≤ v} ≤ ENNReal.ofReal (C * Real.exp (-(a * v))) := by
  obtain ⟨C, hC, h⟩ := S16Roo.exists_G_moment hd K hV ha
  refine ⟨C, hC, fun {Ω _ P} S v => ?_⟩
  obtain ⟨N, hN, h1, h2⟩ := h S
  have h3 := mul_meas_ge_le_lintegral₀ (μ := P) ((hN.const_mul a).exp.ennreal_ofReal).aemeasurable (ENNReal.ofReal (Real.exp (a * v)))
  have h4 : P {ω | ¬ ∀ x ∈ V, |S.G ω x| ≤ v} ≤ P {ω | ENNReal.ofReal (Real.exp (a * v)) ≤ ENNReal.ofReal (Real.exp (a * N ω))} := by
    refine measure_mono_ae ?_
    filter_upwards [h1] with ω h5 h6
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha))
    by_contra h7
    exact h6 fun x hx => (h5 x hx).trans (not_le.1 h7).le
  have hp : 0 < Real.exp (a * v) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hp, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hp).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ((mul_le_mul_right h4 _).trans h3).trans h2

theorem fine_tail (K : NoiseKernel d) {A : ℝ} (hA : 0 ≤ A) {a : ℝ} (_ : 0 ≤ a) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (χ : Test d), IsBumpAt A 1 0 χ → ∀ v : ℝ, 0 ≤ v →
      P {ω | v < |S.Hfine ω χ|} ≤ ENNReal.ofReal (C * Real.exp (-(a * v))) := by
  obtain ⟨C, hC, h⟩ := coarseAverage K A hA
  refine ⟨2 * Real.exp (a ^ 2 * C / 2), by positivity, fun {Ω _ P} S χ hχ v hv => ?_⟩
  obtain ⟨w, hw, he⟩ := h S 0 0 χ (by simpa only [Nat.cast_zero, neg_zero, Real.rpow_zero] using hχ)
  have he' : (fun ω => S.Hfine ω χ) =ᵐ[P] S.W w := by
    filter_upwards [he] with ω h1
    have h0 : S.H 0 ((0 : ℕ) : ℝ) 0 ω = 0 := by rw [Nat.cast_zero]; exact S.band_self 0 0 ω
    rw [← h1, h0, sub_zero]
  exact (gauss_tail S.whiteNoise he' hw hv).trans (ENNReal.ofReal_le_ofReal (exp_of_gauss hC a v))

theorem bar_tail {K : NoiseKernel d} {X : Distribution d → LSCMetric (Space d)} (E0 : Cer.InverseTail K X) {V : Set (Space d)} (hV : Bornology.IsBounded V) {ϱ : ℝ} (hϱ : 0 < ϱ)
    {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | ⨅ x ∈ V, ⨅ y ∈ (obox x ϱ)ᶜ, S.barMet X ω (x, y) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-(a * v))) := by
  obtain ⟨c, C, hc, hC, h⟩ := E0 V ϱ hV hϱ
  obtain ⟨C', hC', h'⟩ := exp_of_log hc ha
  refine ⟨C * C', by positivity, fun S v hv => (h S v hv).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h' v hv) hC.le

end Prob

/-! ### Exits -/

/-- A path from `x` to a point outside the box `obox x ϱ` crosses `lsph x ϱ`. -/
theorem exists_shell {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {x y : Space d} {ϱ : ℝ} (hϱ : 0 < ϱ) (hy : y ∉ obox x ϱ) {c : ℝ≥0∞} (hc : D (x, y) < c) :
    ∃ y' ∈ lsph x ϱ, NonposCharge.intDist D (cbox x ϱ) x y' < c := by
  rw [← hD.isLength x y] at hc
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hc
  set Q : ℝ → Space d := D.val ∘ γ.1.extend with hQd
  have hQ : D.IsCurve Q 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  obtain ⟨τ, hτ, -, hτs, hmap⟩ := exists_exit_cube hϱ (isCurve_continuousOn hD hQ) hQ0 (by rwa [hQ1])
  refine ⟨Q τ, hτs, lt_of_le_of_lt ?_ hγ⟩
  have hQ' : D.IsCurve Q 0 τ := ⟨hτ.1, hQ.2.mono (Icc_subset_Icc_right hτ.2)⟩
  have h1 := Proofs.intDist_le_len hQ' hmap
  rw [hQ0] at h1
  exact h1.trans (LQGMetric.MetricGeometry.curveLength_mono (D.pt ∘ Q) le_rfl hτ.2)

theorem not_mem_obox_of_lsph {x y : Space d} {ϱ : ℝ} (h : y ∈ lsph x ϱ) : y ∉ obox x ϱ := h.2

/-- `{(x, y) : x ∈ V, |y - x|_∞ = ϱ}` -/
def shellSet (V : Set (Space d)) (ϱ : ℝ) : Set (Space d × Space d) := {p | p.1 ∈ V ∧ p.2 ∈ lsph p.1 ϱ}

theorem isClosed_shellSet {V : Set (Space d)} (hV : IsClosed V) (ϱ : ℝ) : IsClosed (shellSet V ϱ) := by
  have hc : Continuous fun p : Space d × Space d => p.2 - p.1 := by fun_prop
  have e : shellSet V ϱ = Prod.fst ⁻¹' V ∩ (fun p : Space d × Space d => p.2 - p.1) ⁻¹' lsph 0 ϱ := by
    ext p
    simp only [shellSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_lsph_iff, PiLp.sub_apply, PiLp.zero_apply, sub_zero]
  rw [e]
  exact (hV.preimage continuous_fst).inter ((isCompact_lsph 0 ϱ).isClosed.preimage hc)

theorem isCompact_shellSet (r ϱ : ℝ) : IsCompact (shellSet (cbox (0 : Space d) r) ϱ) := by
  refine ((isCompact_cbox (0 : Space d) r).prod (isCompact_cbox (0 : Space d) (ϱ + r))).of_isClosed_subset (isClosed_shellSet (isCompact_cbox _ _).isClosed ϱ) fun p hp => ⟨hp.1, fun i => ?_⟩
  have h1 := (mem_lsph_iff.1 hp.2).1 i
  exact (abs_sub_le (p.2 i) (p.1 i) ((0 : Space d) i)).trans (add_le_add h1 (hp.1 i))

/-- **Escape events go back from an extension of the probability space.** -/
theorem esc_transfer {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π Q P)
    {M M' : Ω → ExtMetric (Space d)} (hM' : Measurable M') (hreg : ∀ ω, IsLocallyRegular (M' ω)) (he : ∀ᵐ ω ∂P, M ω = M' ω) {r ϱ : ℝ} (hr : 0 ≤ r) (hϱ : 0 < ϱ) (c : ℝ≥0∞) :
    P {ω | ⨅ x ∈ cbox (0 : Space d) r, ⨅ y ∈ (obox x ϱ)ᶜ, M ω (x, y) < c} ≤ Q {ω' | ⨅ x ∈ cbox (0 : Space d) r, ⨅ y ∈ (obox x ϱ)ᶜ, M (π ω') (x, y) < c} := by
  obtain ⟨F, hF, -, -⟩ := exists_polycube (isCompact_cbox (0 : Space d) (ϱ + r)) (Sys.isConnected_cbox (0 : Space d) (by linarith)) isOpen_univ (subset_univ _)
  have hF' := hF.trans interior_subset
  set T : Set (F.1 × F.1) := {p | ((p.1 : Space d), (p.2 : Space d)) ∈ shellSet (cbox (0 : Space d) r) ϱ} with hT
  have hTc : IsClosed T := (isClosed_shellSet (isCompact_cbox _ _).isClosed ϱ).preimage (by fun_prop)
  have : CompactSpace F.1 := isCompact_iff_compactSpace.1 F.isCompact
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isCompact
  have hlsc : LowerSemicontinuous fun q : LSCOn F.1 × T => q.1 q.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hmeas : Measurable fun N : LSCOn F.1 => ⨅ p : T, N p := (Appendix.lowerSemicontinuous_iInf_compact_parameter hlsc).measurable
  set E : Set Ω := {ω | ⨅ p : T, (M' ω).fam F p < c} with hE
  have hEm : MeasurableSet E := measurableSet_lt (hmeas.comp ((measurable_pi_apply F).comp (measurable_fam.comp hM'))) measurable_const
  have h1 : P {ω | ⨅ x ∈ cbox (0 : Space d) r, ⨅ y ∈ (obox x ϱ)ᶜ, M ω (x, y) < c} ≤ P E := by
    refine measure_mono_ae ?_
    filter_upwards [he] with ω h1 h2
    change ⨅ x ∈ cbox (0 : Space d) r, ⨅ y ∈ (obox x ϱ)ᶜ, M ω (x, y) < c at h2
    simp only [iInf_lt_iff, exists_prop] at h2
    obtain ⟨x, hx, y, hy, h2⟩ := h2
    rw [h1] at h2
    obtain ⟨y', hy', h3⟩ := exists_shell (hreg ω) hϱ hy h2
    have hsub : cbox x ϱ ⊆ (F : Set (Space d)) := fun z hz => hF' fun i => (abs_sub_le (z i) (x i) ((0 : Space d) i)).trans (add_le_add (hz i) (hx i))
    have hxF : x ∈ (F : Set (Space d)) := hsub fun i => by simpa using hϱ.le
    have hyF : y' ∈ (F : Set (Space d)) := hsub hy'.1
    change ⨅ p : T, (M' ω).fam F p < c
    refine iInf_lt_iff.2 ⟨(⟨(⟨x, hxF⟩, ⟨y', hyF⟩), ⟨hx, hy'⟩⟩ : T), ?_⟩
    rw [(hreg ω).fam_apply]
    exact (Plane.intDist_anti _ hsub _ _).trans_lt h3
  refine h1.trans ((hπ.measure_preimage hEm.nullMeasurableSet).symm.trans_le (measure_mono_ae ?_))
  filter_upwards [hπ.quasiMeasurePreserving.ae he] with ω' h1 h2
  obtain ⟨⟨p, hp⟩, h3⟩ := iInf_lt_iff.1 (show ⨅ p : T, (M' (π ω')).fam F p < c from h2)
  rw [(hreg _).fam_apply] at h3
  change ⨅ x ∈ cbox (0 : Space d) r, ⨅ y ∈ (obox x ϱ)ᶜ, M (π ω') (x, y) < c
  simp only [iInf_lt_iff, exists_prop]
  refine ⟨p.1, hp.1, p.2, not_mem_obox_of_lsph hp.2, ?_⟩
  rw [h1]
  exact (Plane.le_intDist_self _ _ _ _).trans_lt h3

end AllChargeCovariance.Coa
