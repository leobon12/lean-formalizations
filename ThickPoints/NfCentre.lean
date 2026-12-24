import ThickPoints.NfVar
import ThickPoints.SkelRT1
import ThickPoints.VaSc
import LBMHigherDim.Cone.Growth

/-!
# Step F9b, part 3: the field and its band at one point

`dens φ r z` is the probability measure `r^{-j} φ((x - z)/r) dx` on `ℝ^j`. **`centre_tail`**: if `⟨h, φ⟩ = W(V_φ) - (∫ φ) W(V_θ)`, then `⟨h, r^{-j} φ((· - z)/r)⟩ + W(V_θ) - H_n(ι z)`, `r = 2^{-n}`, is a centred Gaussian
variable with a variance bounded uniformly in `n` and `|z| ≤ R`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLFPP (bandKernel bandVec)
open ThickPoints.Va (sc sc_apply sc_nonneg integral_sc)
open StrongConfluence (PinDensity)
open scoped ENNReal NNReal

namespace ThickPoints.Nf

variable {d j : ℕ} {K : Space d → ℝ}

/-- The probability measure with density `r^{-j} φ((x - z)/r)`. -/
def dens (φ : PinDensity (Space j)) (r : ℝ) (z : Space j) : Measure (Space j) := volume.withDensity fun x => ((sc φ r z x).toNNReal : ℝ≥0∞)

theorem measurable_nn (φ : PinDensity (Space j)) (r : ℝ) (z : Space j) : Measurable fun x => (sc φ r z x).toNNReal := (sc φ r z).continuous.measurable.real_toNNReal

theorem isProb_dens (φ : PinDensity (Space j)) {r : ℝ} (hr : 0 < r) (z : Space j) : IsProbabilityMeasure (dens φ r z) := by
  refine ⟨?_⟩
  rw [dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ENNReal.ofReal_one, ← integral_sc φ hr z]
  exact (ofReal_integral_eq_lintegral_ofReal ((sc φ r z).continuous.integrable_of_hasCompactSupport (sc φ r z).hasCompactSupport) (ae_of_all _ (sc_nonneg φ hr z))).symm

theorem trace_eq (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d) (φ : PinDensity (Space j)) {r : ℝ} (hr : 0 < r) (z : Space j) (p : ℝ × Space d) :
    RT1.traceFun K ι (sc φ r z) p = trM K ι (dens φ r z) p := by
  unfold RT1.traceFun trM dens
  rw [integral_withDensity_eq_integral_smul (measurable_nn φ r z)]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sc_nonneg φ hr z _), smul_eq_mul]

theorem exists_dens_bounds (φ : PinDensity (Space j)) : ∃ M A : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ ∀ (r : ℝ) (z : Space j), 0 < r → (∀ᵐ x ∂dens φ r z, ‖x - z‖ ≤ A * r) ∧
    ∀ (y : Space j) (s : ℝ), 0 < s → dens φ r z (Metric.closedBall y s) ≤ ENNReal.ofReal (M * (s / r) ^ j) := by
  obtain ⟨A, hA, hsupp⟩ := StrongConfluence.Gbd.exists_supp φ.toFun
  obtain ⟨B, hB, hsup⟩ := StrongConfluence.Gbd.exists_sup φ.toFun
  set b := volume.real (Metric.ball (0 : Space j) 1) with hb
  have hb0 : 0 ≤ b := measureReal_nonneg
  refine ⟨B * b, A, by positivity, hA, fun r z hr => ⟨?_, fun y s hs => ?_⟩⟩
  · rw [dens, ae_withDensity_iff (measurable_nn φ r z).coe_nnreal_ennreal]
    refine ae_of_all _ fun x hx => ?_
    by_contra h
    refine hx ?_
    rw [sc_apply φ hr, hsupp, mul_zero]
    · simp
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, lt_div_iff₀ hr]; exact not_le.1 h
  · rw [dens, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
    calc _ ≤ ∫⁻ _ in Metric.closedBall y s, ENNReal.ofReal ((r ^ j)⁻¹ * B) := lintegral_mono fun x => by
          change ENNReal.ofReal _ ≤ _
          rw [sc_apply φ hr]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hsup _)) (by positivity))
      _ = _ := by
          rw [setLIntegral_const, Measure.addHaar_closedBall _ _ hs.le, finrank_euclideanSpace, Fintype.card_fin, ← ofReal_measureReal (measure_ball_lt_top.ne), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← hb]
          congr 1; rw [div_pow]; ring

/-- `⟨h, φ⟩ = W(V_φ) - (∫ φ) W(V_θ)`, the property of the field of F9a. -/
def IsTrace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d) (W : WhiteNoiseIndex d → Ω → ℝ) (θ : PositiveQMetric.Test j) (h : Ω → Distribution j) : Prop :=
  ∀ (φ : PositiveQMetric.Test j) (v v' : WhiteNoiseIndex d), v =ᵐ[volume] RT1.traceFun K ι φ → v' =ᵐ[volume] RT1.traceFun K ι θ → ∀ᵐ ω ∂P, h ω φ = W v ω - (∫ x, φ x) * W v' ω

theorem norm_sq_le {v : WhiteNoiseIndex d} {f : ℝ × Space d → ℝ} (hv : v =ᵐ[volume] f) {V : ℝ} (hV : 0 ≤ V) (hf : ∫⁻ p, ‖f p‖ₑ ^ 2 ≤ ENNReal.ofReal V) : ‖v‖ ^ 2 ≤ V := by
  refine (ENNReal.ofReal_le_ofReal_iff hV).1 (le_trans (le_of_eq ?_) hf)
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (ℝ × Space d))) (f := v) (p := 2) two_ne_zero
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]
  refine Eq.trans ?_ (h1.trans (lintegral_congr_ae ?_))
  · rw [← ENNReal.rpow_natCast]; rfl
  · filter_upwards [hv] with p hp
    rw [hp, ← ENNReal.rpow_natCast]; rfl

/-- The Gaussian tail with a bound for the variance. -/
theorem gauss_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {v V : ℝ} (hX : HasLaw X (gaussianReal 0 v.toNNReal) P) (hV : 0 < V) (hv : v ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (2 * V)) * t ^ 2)) := by
  have hm : MeasurableSet {x : ℝ | t < |x|} := measurableSet_lt measurable_const measurable_id.abs
  have h1 : P {ω | t < |X ω|} = gaussianReal 0 v.toNNReal {x | t < |x|} := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hm]; rfl
  rw [h1, ← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((LBMHigherDim.gaussianReal_real_lt_abs_le hV (Real.coe_toNNReal' v ▸ max_le hv hV.le) ht).trans_eq ?_)
  congr 2; ring

theorem centre_tail (hK : IsBandKernel K) (hj : 1 ≤ j) (ι : Space j →ᵃⁱ[ℝ] Space d) (hL2 : ∀ φ : PositiveQMetric.Test j, MemLp (RT1.traceFun K ι φ) 2 volume) (θ : PositiveQMetric.Test j) (φ : PinDensity (Space j)) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} {h : Ω → Distribution j}, RT1.Model K P W H → IsTrace P K ι W θ h →
      ∀ (n : ℕ) (z : Space j), ‖z‖ ≤ R → ∀ t : ℝ, 0 ≤ t →
        P {ω | t < |h ω (sc φ ((2 : ℝ)⁻¹ ^ n) z) + W ((hL2 θ).toLp _) ω - H n (ι z) ω|} ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2)) := by
  obtain ⟨M, A, hM, hA, hd⟩ := exists_dens_bounds φ
  obtain ⟨V, hV, hvar⟩ := var_le hK hj ι M A (max R 0) hM hA (le_max_right _ _)
  refine ⟨1 / (2 * (V + 1)), by positivity, fun {Ω _ P W H h} hm hh n z hz t ht => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set r : ℝ := 2⁻¹ ^ n
  have := isProb_dens φ hr z
  set v := (hL2 (sc φ r z)).toLp _ with hv
  have hb : IsBand P W K 0 n (H n) := hm.bands n
  have hb1 : (2 : ℝ) ^ (-(n : ℝ)) = r := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← inv_pow]
  rw [IsBand, hb1, neg_zero, Real.rpow_zero] at hb
  have hn : ‖v - bandVec K r 1 (ι z)‖ ^ 2 ≤ V := by
    refine norm_sq_le (f := fun p => trM K ι (dens φ r z) p - bandKernel K r 1 (ι z) p) ?_ hV (hvar _ z r hr hr1 (hz.trans (le_max_left _ _)) (hd r z hr).1 (hd r z hr).2)
    filter_upwards [Lp.coeFn_sub v (bandVec K r 1 (ι z)), MemLp.coeFn_toLp (hL2 (sc φ r z)), ST.coeFn_bandVec hK hr 1 (ι z)] with p h1 h2 h3
    rw [h1, Pi.sub_apply, hv, h2, h3, trace_eq K ι φ hr]
  refine le_trans (le_of_eq (measure_congr ?_)) (gauss_tail (hm.noise.hasLaw_sub v (bandVec K r 1 (ι z))) (by linarith : 0 < V + 1) (by linarith) ht)
  filter_upwards [hh (sc φ r z) v _ (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp (hL2 θ)), hb.ae_eq (ι z)] with ω h1 h2
  have e : h ω (sc φ r z) + W ((hL2 θ).toLp _) ω - H n (ι z) ω = W v ω - W (bandVec K r 1 (ι z)) ω := by
    rw [h1, h2, integral_sc φ hr, one_mul, sub_add_cancel]
  exact propext (by simp only [e] : (t < _) ↔ (t < _))

end ThickPoints.Nf
