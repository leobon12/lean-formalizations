import StrongConfluence.LfpMeas
import PositiveQMetric.S01.StationarySplit
import PositiveQMetric.S17.ProfileBounds
import PositiveQMetric.Interfaces.TranslationLawCore

/-!
# Exact rules of LFPP and the normalizer

* `lfpp_similar`: the exact identity behind the similarity rule for limits, `lfpp(φ(z+r·) - m)(u,v) = r⁻¹ e^{-ξm} lfpp(φ)(z+ru, z+rv)`; `lfpp_add_const`.
* `measurable_lfppEpi`: the epigraph of the LFPP metric is a Borel function of the field.
* `simMetric c hr z D`: the metric `(u,v) ↦ c · D(z+ru, z+rv)`; `tendsto_simMetric`: it is the limit of the rescaled approximations; `scalar_limit`: a scalar which joins two convergent sequences can go neither to `0` nor to `∞`.
* `log_ratio_unique`: if `a_ε = ε^{β+o(1)}` and `a_{rε}/a_ε` converges, the limit is `r^β`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Lfp

variable {d : ℕ}

/-! ### Exact rules -/

theorem lfpp_eq_lib (ξ : ℝ) (φ : C(Space d, ℝ)) (x y : Space d) : lfpp ξ φ (x, y) = weightedDistanceIn ξ φ univ x y := by
  rw [S04.weightedDistanceIn_eq_euclidean_weightedDistOn ξ φ isOpen_univ x y, lfpp_eq]
  rfl

theorem lfpp_add_const (ξ : ℝ) {φ ψ : C(Space d, ℝ)} {c : ℝ} (h : ∀ x, ψ x = φ x + c) (p : Space d × Space d) : lfpp ξ ψ p = ENNReal.ofReal (Real.exp (ξ * c)) * lfpp ξ φ p := by
  rw [lfpp_eq, lfpp_eq]
  have : (fun x => Real.exp (ξ * ψ x)) = fun x => Real.exp (ξ * c) * Real.exp (ξ * φ x) := funext fun x => by rw [h, ← Real.exp_add]; congr 1; ring
  change (eucl (Space d)).weightedDistOn (fun x => Real.exp (ξ * ψ x)) univ p = _ * (eucl (Space d)).weightedDistOn (fun x => Real.exp (ξ * φ x)) univ p
  rw [this]
  exact ExtMetric.weightedDistOn_const_mul _ _ _ _ (Real.exp_pos _)

theorem lfpp_similar (ξ : ℝ) {φ ψ : C(Space d, ℝ)} {z : Space d} {r m : ℝ} (hr : 0 < r) (h : ∀ u, ψ u = φ (z + r • u) + m) (u v : Space d) :
    lfpp ξ ψ (u, v) = ENNReal.ofReal (r⁻¹ * Real.exp (ξ * m)) * lfpp ξ φ (z + r • u, z + r • v) := by
  let φ' : C(Space d, ℝ) := ⟨fun u => φ (z + r • u), by fun_prop⟩
  have h1 := S01.weightedDistanceIn_similarity ξ φ.continuous z hr univ u v
  have himg : (fun w : Space d => z + r • w) '' univ = univ := eq_univ_of_forall fun w => ⟨r⁻¹ • (w - z), mem_univ _, by
    simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]⟩
  rw [himg] at h1
  rw [lfpp_add_const ξ (φ := φ') h, lfpp_eq_lib, lfpp_eq_lib, h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-! ### Measurability in the field -/

/-- The infimum over a compact set of pairs is upper semicontinuous in the field: near-minimal paths live in a compact set. -/
theorem isOpen_lfpp_lt (ξ : ℝ) (p : Space d × Space d) (c : ℝ≥0∞) : IsOpen {φ : C(Space d, ℝ) | lfpp ξ φ p < c} := by
  refine isOpen_iff_mem_nhds.2 fun φ hφ => ?_
  obtain ⟨P, a, b, hP, hL, ha, hb, hlt⟩ := exists_path_of_weyl_lt hφ
  set I := arcIntegral (eucl (Space d)) (fun x => Real.exp (ξ * φ x)) P hP hL
  have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (|ξ| * δ)) * I) (𝓝[>] 0) (𝓝 (1 * I)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (|ξ| * δ))) (𝓝 0) (𝓝 (ENNReal.ofReal (Real.exp (|ξ| * 0)))) := (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [one_mul] at h1
  obtain ⟨δ, hδc, hδ⟩ := ((h1.eventually (gt_mem_nhds hlt)).and self_mem_nhdsWithin).exists
  have hK := isCompact_Icc.image_of_continuousOn (continuousOn_of_eucl hP)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 φ)) _ hK) δ hδ] with ψ hψ
  refine lt_of_le_of_lt ?_ hδc
  rw [← show (P a, P b) = p from Prod.ext ha hb]
  refine (weyl_le (eucl (Space d)) _ hP hL).trans ?_
  unfold I arcIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h2 : |φ (P t) - ψ (P t)| ≤ δ := (hψ (P t) ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩).le
  have h3 : ξ * (ψ (P t) - φ (P t)) ≤ |ξ| * δ := (le_abs_self _).trans (by rw [abs_mul, abs_sub_comm]; gcongr)
  linarith

theorem measurable_lfppEpi (ξ a : ℝ) : Measurable fun φ : C(Space d, ℝ) => lfppEpi ξ a φ := by
  refine S12.measurable_epigraphFun_of_compactMinima _ fun K _ => measurable_of_Iio fun c => IsOpen.measurableSet ?_
  have h : (fun φ : C(Space d, ℝ) => ⨅ p ∈ K, lfppEpi ξ a φ p) ⁻¹' Iio c = ⋃ p ∈ K, {φ | ENNReal.ofReal a⁻¹ * lfpp ξ φ p < c} := by
    ext φ
    simp only [mem_preimage, mem_Iio, iInf_lt_iff, mem_iUnion, mem_ofPred_eq, exists_prop]; rfl
  rw [h]
  refine isOpen_biUnion fun p _ => ?_
  rcases eq_or_ne (ENNReal.ofReal a⁻¹) 0 with h0 | h0
  · simp only [h0, zero_mul]; exact isOpen_const
  · have : {φ : C(Space d, ℝ) | ENNReal.ofReal a⁻¹ * lfpp ξ φ p < c} = {φ | lfpp ξ φ p < c / ENNReal.ofReal a⁻¹} := by
      ext φ; simp only [mem_ofPred_eq]; rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    rw [this]; exact isOpen_lfpp_lt ξ p _

/-! ### Rescaled metrics -/

/-- `x ↦ z + r x` as a homeomorphism -/
def simHomeo {r : ℝ} (hr : 0 < r) (z : Space d) : Space d ≃ₜ Space d := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z)

theorem simHomeo_apply {r : ℝ} (hr : 0 < r) (z x : Space d) : simHomeo hr z x = z + r • x := rfl

def pairHomeo {r : ℝ} (hr : 0 < r) (z : Space d) : Space d × Space d ≃ₜ Space d × Space d := (simHomeo hr z).prodCongr (simHomeo hr z)

theorem pairHomeo_apply {r : ℝ} (hr : 0 < r) (z u v : Space d) : pairHomeo hr z (u, v) = (z + r • u, z + r • v) := rfl

/-- `(u,v) ↦ c · D(z+ru, z+rv)`, for `c > 0`. -/
def simMetric {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) (z : Space d) (D : LSCMetric (Space d)) : LSCMetric (Space d) :=
  ⟨fun p => ENNReal.ofReal c * D (pairHomeo hr z p), by
    have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    refine ⟨fun x => ?_, fun x y h => ?_, fun x y => ?_, fun x y w => ?_⟩
    · change _ * D.toExtMetric (simHomeo hr z x, simHomeo hr z x) = 0
      rw [D.toExtMetric.self, mul_zero]
    · have h1 := (mul_eq_zero.1 h).resolve_left h0
      exact (simHomeo hr z).injective ((D.toExtMetric.eq_zero_iff _ _).1 h1)
    · exact congrArg _ (D.toExtMetric.comm _ _)
    · change _ * _ ≤ _ * _ + _ * _
      rw [← mul_add]; exact mul_le_mul' le_rfl (D.toExtMetric.triangle _ (simHomeo hr z y) _),
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous (D.lowerSemicontinuous.comp (pairHomeo hr z).continuous) fun _ _ h => mul_le_mul' le_rfl h⟩

theorem simMetric_apply {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) (z : Space d) (D : LSCMetric (Space d)) (u v : Space d) : simMetric hc hr z D (u, v) = ENNReal.ofReal c * D (z + r • u, z + r • v) := rfl

theorem tendsto_simMetric {F G : ℕ → Epi d} {D : LSCMetric (Space d)} (hF : Tendsto F atTop (𝓝 D.toEpigraph)) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r) (z : Space d) {s : ℕ → ℝ≥0∞} (hs : Tendsto s atTop (𝓝 (ENNReal.ofReal c)))
    (hG : ∀ n p, G n p = s n * F n (pairHomeo hr z p)) : Tendsto G atTop (𝓝 (simMetric hc hr z D).toEpigraph) := by
  have h := Interfaces.tl_epiConverges_smul_comp ((Appendix.EpigraphFun.tendsto_iff_epiConverges).1 hF) (pairHomeo hr z) hs (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
  refine (LFPP.tendsto_iff _ _).2 ⟨fun p q hp => ?_, fun q => ?_⟩
  · simp only [hG]; exact h.1 p q hp
  · obtain ⟨p, hp, hp'⟩ := h.2 q
    exact ⟨p, hp, by simp only [hG]; exact hp'⟩

/-- limits are unique -/
theorem metric_unique {F : ℕ → Epi d} {D D' : LSCMetric (Space d)} (h : Tendsto F atTop (𝓝 D.toEpigraph)) (h' : Tendsto F atTop (𝓝 D'.toEpigraph)) : D = D' :=
  LSCMetric.toEpigraph_injective (tendsto_nhds_unique h h')

/-- **No subsequence of this scalar can tend to zero.** -/
theorem scalar_ne_zero {F G : ℕ → Epi d} {D D' : LSCMetric (Space d)} (hF : Tendsto F atTop (𝓝 D.toEpigraph)) (hG : Tendsto G atTop (𝓝 D'.toEpigraph)) (T : Space d × Space d ≃ₜ Space d × Space d)
    {s : ℕ → ℝ≥0∞} {s₀ : ℝ≥0∞} (hs : Tendsto s atTop (𝓝 s₀)) (h : ∀ n p, G n p = s n * F n (T p)) {q : Space d × Space d} (hq : (T.symm q).1 ≠ (T.symm q).2) (hfin : D q ≠ ∞) : s₀ ≠ 0 := by
  rintro rfl
  obtain ⟨p, hp, hpD⟩ := ((LFPP.tendsto_iff _ D).1 hF).2 q
  have h1 : D' (T.symm q) ≤ 0 := by
    refine le_of_frequently hG tendsto_id ((T.symm.continuous.tendsto q).comp hp) (v := fun n => s n * F n (p n)) ?_ (Eventually.of_forall fun n => ?_)
    · have := ENNReal.Tendsto.mul hs (Or.inr hfin) hpD (Or.inr ENNReal.zero_ne_top)
      rwa [zero_mul] at this
    · rw [id, h]; simp
  exact hq ((D'.toExtMetric.eq_zero_iff _ _).1 (le_zero_iff.1 h1))

/-! ### The normalizer -/

theorem log_ratio_unique {a : ℝ → ℝ} {β l r : ℝ} (hr : 0 < r) (hβ : Tendsto (fun ε => Real.log (a ε) / Real.log ε) (𝓝[>] 0) (𝓝 β))
    (hl : Tendsto (fun ε => Real.log (a (r * ε)) - Real.log (a ε)) (𝓝[>] 0) (𝓝 l)) : l = β * Real.log r := by
  -- the case `r < 1`
  have key : ∀ {r l : ℝ}, 0 < r → r < 1 → Tendsto (fun ε => Real.log (a (r * ε)) - Real.log (a ε)) (𝓝[>] 0) (𝓝 l) → l = β * Real.log r := by
    intro r l hr hr1 hl
    have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1, Eventually.of_forall fun n => pow_pos hr n⟩
    have h1 : Tendsto (fun n : ℕ => Real.log (a (r ^ (n + 1))) - Real.log (a (r ^ n))) atTop (𝓝 l) := (hl.comp hpow).congr fun n => by
      simp only [Function.comp_apply]; rw [pow_succ']
    have h2 := h1.cesaro
    have h3 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (Real.log (a (r ^ n)) - Real.log (a (r ^ 0)))) atTop (𝓝 l) := h2.congr fun n => by
      rw [Finset.sum_range_sub (fun n => Real.log (a (r ^ n)))]
    have h4 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (a (r ^ 0))) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log (a (r ^ 0)))
    have h5 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (a (r ^ n))) atTop (𝓝 l) := by
      have := h3.add h4
      rw [add_zero] at this
      exact this.congr fun n => by ring
    have h6 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (a (r ^ n))) atTop (𝓝 (β * Real.log r)) := by
      refine ((hβ.comp hpow).mul_const (Real.log r)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hlr : Real.log r ≠ 0 := (Real.log_neg hr hr1).ne
      simp only [Function.comp_apply]
      rw [Real.log_pow]; field_simp
    exact tendsto_nhds_unique h5 h6
  rcases lt_trichotomy r 1 with h | h | h
  · exact key hr h hl
  · subst h
    have : Tendsto (fun ε => Real.log (a (1 * ε)) - Real.log (a ε)) (𝓝[>] 0) (𝓝 0) := by simp
    rw [Real.log_one, mul_zero]; exact tendsto_nhds_unique hl this
  · have hinv : Tendsto (fun ε : ℝ => r⁻¹ * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε => mul_pos (inv_pos.2 hr) hε⟩
      have := ((continuous_const_mul r⁻¹).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h1 := key (l := -l) (inv_pos.2 hr) (inv_lt_one_of_one_lt₀ h) ((hl.comp hinv).neg.congr fun ε => by
      simp only [Function.comp_apply]; rw [mul_inv_cancel_left₀ hr.ne']; ring)
    rw [Real.log_inv] at h1; linarith

end StrongConfluence.Lfp
