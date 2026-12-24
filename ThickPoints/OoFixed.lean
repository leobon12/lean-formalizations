import ThickPoints.SkelRT5
import ThickPoints.StatementBCheckNoise
import ThickPoints.LaConc
import ThickPoints.MeField
import ThickPoints.PiMain
import ConformalDimension.Chaos.SphereGrid

/-!
# D11a and the slope of the field at a fixed point

* `main_D11a : RT5.StD11a`: `H_n(x)/t_n → 0` almost surely, for a fixed `x`.
* `HasSlope ρ g x b`: `(g ∗ ρ_ε)(x)/log(1/ε) → b` as `ε ↓ 0` (a limit, not only a lower limit); `HasSlope.slope_eq`.
* `ae_hasSlope_zero`: for a fixed `x` almost surely `HasSlope ρ g x 0`, `g` with the law `normLGFLaw d`. This is proved with the sphere averages of the field and `Me.ae_near_sc`, without the bands, so D10 is not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLQGMetric (IsNormalizedLGF DistRd normLGFLaw sphereAvg)

namespace ThickPoints.Oo

variable {d : ℕ}

/-! ### Gaussian sequences of logarithmic variance -/

/-- Centered Gaussian variables `X n` of variance at most `n log 2 + C` are almost surely `o(n)`. -/
theorem ae_tendsto_of_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {v : ℕ → NNReal}
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) P) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ n : ℕ, (v n : ℝ) ≤ n * Real.log 2 + C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => X n ω / (n * Real.log 2)) atTop (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hξ : 0 < 1 + C / Real.log 2 := by positivity
  have h := La.ae_tendsto_div_zero (P := P) X (fun _ => 0) (Real.sqrt_pos.2 hξ) fun n t ht => ?_
  · simpa only [sub_zero] using h
  simp only [sub_zero, Real.sq_sqrt hξ.le]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, mul_zero, div_zero, Real.exp_zero, mul_one]
    exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hV : 0 < (1 + C / Real.log 2) * (n * Real.log 2) := by positivity
  have h1 : (v n : ℝ) ≤ (1 + C / Real.log 2) * (n * Real.log 2) := by
    refine (hv n).trans ?_
    have : (1 + C / Real.log 2) * (n * Real.log 2) = n * Real.log 2 + C * n := by field_simp
    rw [this]; nlinarith
  rw [← ofReal_measureReal (measure_ne_top _ _), mul_assoc 2]
  exact ENNReal.ofReal_le_ofReal (LQGMetric.DZZ.tail_abs_le_of_hasLaw_le (hX n) hV h1 ht)

/-! ### D11a -/

/-- A band value is a centered Gaussian variable. -/
theorem hasLaw_isBand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} (hW : IsWhiteNoise P W) {s t : ℝ}
    {H : Space d → Ω → ℝ} (hH : IsBand P W K s t H) (x : Space d) : ∃ v : NNReal, HasLaw (H x) (gaussianReal 0 v) P :=
  ⟨_, (hW.hasLaw_single _).congr (hH.ae_eq x)⟩

/-- **D11a.** A fixed point has slope zero. -/
theorem main_D11a : RT5.StD11a := by
  intro d hd Ω _ P W H hW hH x
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  choose v hv using fun n => hasLaw_isBand hW (hH n) x
  have h1 : ∀ n : ℕ, (v n : ℝ) = n * Real.log 2 := fun n => by
    have e := ST.covariance_isBand (ST.isBandKernel_ballKernel) hW (hH n) x x
    rw [covariance_self (hv n).aemeasurable, (hv n).variance_eq, variance_id_gaussianReal, ST.bandCov_self ST.isBandKernel_ballKernel (Nat.cast_nonneg n), sub_zero] at e
    exact e
  exact ae_tendsto_of_variance hv le_rfl fun n => by rw [h1, add_zero]

/-! ### The limit slope -/

/-- `(g ∗ ρ_ε)(x)/log(1/ε) → b` as `ε ↓ 0`. -/
def HasSlope (ρ : SmoothDensity d) (g : Distribution d) (x : Space d) (b : ℝ) : Prop :=
  Tendsto (fun ε : Scale => smoothed ρ ε g x / Real.log (1 / ε.1)) smallScales (𝓝 b)

theorem HasSlope.slope_eq {ρ : SmoothDensity d} {g : Distribution d} {x : Space d} {b : ℝ} (h : HasSlope ρ g x b) : slope ρ g x = (b : EReal) :=
  ((continuous_coe_real_ereal.tendsto b).comp h).liminf_eq

/-- The deterministic half: the averages at scale `2^{-n}` are close to the sphere average, which is `o(n)`. -/
theorem hasSlope_zero_of_near {ρ : SmoothDensity d} {g : Distribution d} (h1 : Va.Near (fun g r y => g (Va.sc (Me.refl ρ) r y)) g)
    (h2 : Va.Near sphereAvg g) {x : Space d} (h3 : Tendsto (fun n : ℕ => sphereAvg g ((2⁻¹ : ℝ) ^ n) x / (n * Real.log 2)) atTop (𝓝 0)) :
    HasSlope ρ g x 0 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hθ : 0 < η * Real.log 2 / 4 := by positivity
  have hx := StrongConfluence.Gbd.mem_cbox_of_norm_le (le_refl ‖x‖)
  filter_upwards [Pi.eventually_lt one_pos, Pi.tendsto_level.eventually (h1 ‖x‖ 1 2⁻¹ _ (by norm_num) hθ), Pi.tendsto_level.eventually (h2 ‖x‖ 1 2⁻¹ _ (by norm_num) hθ),
    Pi.tendsto_level.eventually (Metric.tendsto_nhds.1 h3 (η / 4) (by positivity)), Pi.tendsto_level.eventually (eventually_ge_atTop 1)] with ε hε e1 e2 e3 hn
  have hb := Pi.level_block hε
  have hlog := Pi.level_log hε
  set n := Pi.level ε
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hp : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  have hsup : NonposCharge.Proofs.supD x x ≤ 1 * (2⁻¹ : ℝ) ^ n := by rw [NonposCharge.Proofs.supD_self]; positivity
  have f1 := e1 x hx (fun _ => false) x hsup ε.1 ⟨by rw [← pow_succ']; exact hb.1, by rw [one_mul]; exact hb.2⟩
  have f2 := e2 x hx (fun _ => false) x hsup ((2⁻¹ : ℝ) ^ n) ⟨by linarith, by rw [one_mul]⟩
  have hnl : 0 < n * Real.log 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnl, div_lt_iff₀ hnl] at e3
  have hL : 0 < Real.log (1 / ε.1) := hnl.trans_le hlog.1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, div_lt_iff₀ hL, Me.smoothed_eq]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hlog.1 hη.le)
  have hpos : 0 < η * (n * Real.log 2) := by positivity
  rw [abs_le] at f1 f2
  rw [abs_lt] at e3 ⊢
  constructor <;> nlinarith [f1.1, f1.2, f2.1, f2.2, e3.1, e3.2]

/-- **The field has slope `0` at a fixed point**, as a limit over all `ε ↓ 0`. -/
theorem ae_hasSlope_zero (hd : 2 ≤ d) (ρ : SmoothDensity d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}
    (hh : IsNormalizedLGF h P) (x : Space d) : ∀ᵐ ω ∂P, HasSlope ρ (h ω) x 0 := by
  have hreg := Va.ae_near_sph hd hh.1
  have hv : ∀ n : ℕ, ((Var[fun ω => sphereAvg (h ω) ((2⁻¹ : ℝ) ^ n) x; P]).toNNReal : ℝ) ≤ n * Real.log 2 + ConformalDimension.Chaos.sphVarConst d ‖x‖ := fun n => by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    refine (ConformalDimension.Chaos.variance_sphereAvg_le hd hh (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) le_rfl).trans (le_of_eq ?_)
    rw [Real.log_pow, Real.log_inv]; ring
  filter_upwards [Me.ae_near_sc hd (Me.refl ρ) hh.1, hreg,
    ae_tendsto_of_variance (fun n => ConformalDimension.Chaos.hasLaw_sphereAvg hd hh (ε := (2⁻¹ : ℝ) ^ n) (by positivity) x)
      (ConformalDimension.Chaos.sphVarConst_nonneg (norm_nonneg x)) hv] with ω h1 h2 h3
  exact hasSlope_zero_of_near h1 h2 h3

end ThickPoints.Oo
