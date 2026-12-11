import MinkowskiContent.Identify.Setup

/-!
# The deterministic factor: stationarity of the fine mollified field and the constant `c_K` (packet MC-7)

For the fine field `X` (law `fieldXLaw d`, MA-1) and GMCTilings' mollifier `ρ_s`:

* `mgfX d γ s = E e^{γ ⟨X, ρ_{s,0}⟩} ∈ (0, ∞)` (`mgfX_pos`, `mgfX_lt_top`: Gaussian pairing);
* **stationarity and scaling** (`lintegral_exp_mollField_fineX`): for every `t ≥ 0`, `δ > 0` and every `x`,
  `E e^{γ ⟨X^{<e^{-t}}, ρ_{δ,x}⟩} = mgfX d γ (e^t δ)` — MA-1's (F3) `law(X^{<e^{-t}}(e^{-t}· + x)) = law(X)` and
  `ρ_{δ,x}` pulled back by `y ↦ e^{-t} y + x` (GMCTilings' `mollField_coneMove`);
* `cKFun d γ s = gmcConst · s^{γ²/2} · mgfX d γ s` and **`cK d γ = lim_{s ↓ 0} cKFun d γ s`** (`limUnder`; existence
  and positivity are proved in `MinkowskiContent.Identify.Limit`). `cK` depends only on `(d, γ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp sphereAvg sphereAvgSeq unitSphereProb)
open MinkowskiContent.Field
open GMCTilings (mollField mollTest gmcDens gmcInt gmcConst)

namespace MinkowskiContent.Identify

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `E e^{γ ⟨X, ρ_{s,0}⟩}` for the fine field `X` (law `fieldXLaw d`). -/
def mgfX (d : ℕ) [NeZero d] (γ s : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (Real.exp (γ * mollField g s 0)) ∂(fieldXLaw d)

/-- `c_K(s) = gmcConst · s^{γ²/2} · E e^{γ ⟨X, ρ_{s,0}⟩}`. -/
def cKFun (d : ℕ) [NeZero d] (γ s : ℝ) : ℝ := gmcConst d γ * s ^ (γ ^ 2 / 2) * (mgfX d γ s).toReal

/-- **The identification constant** `c_K = lim_{s ↓ 0} c_K(s)` (`Limit.lean`: the limit exists and is positive). -/
def cK (d : ℕ) [NeZero d] (γ : ℝ) : ℝ := limUnder (𝓝[>] (0 : ℝ)) (cKFun d γ)

theorem measurable_exp_mollField (γ : ℝ) {s : ℝ} (x : Rd d) :
    Measurable fun g : DistRd d => ENNReal.ofReal (Real.exp (γ * mollField g s x)) :=
  ((GMCTilings.measurable_mollField_left s x).const_mul γ).exp.ennreal_ofReal

theorem mgfX_pos [NeZero d] (γ s : ℝ) : 0 < mgfX d γ s := by
  unfold mgfX
  rw [lintegral_pos_iff_support (measurable_exp_mollField γ 0)]
  have hsupp : Function.support (fun g : DistRd d => ENNReal.ofReal (Real.exp (γ * mollField g s 0))) =
      univ := by
    ext g
    simp [Real.exp_pos]
  rw [hsupp, measure_univ]
  exact one_pos

/-- `mgfX` through any white noise: `E e^{γ ⟨X, ρ_{s,0}⟩}` computed on `(Ω, P)`. -/
theorem mgfX_eq_lintegral [NeZero d] (hW : IsWhiteNoise P W) (γ s : ℝ) :
    mgfX d γ s = ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * mollField (fieldX P W ω) s 0)) ∂P := by
  rw [mgfX, ← map_fieldX hW, lintegral_map (measurable_exp_mollField γ 0) (measurable_fieldX hW)]

theorem mgfX_lt_top [NeZero d] (hW : IsWhiteNoise P W) (γ s : ℝ) : mgfX d γ s < ∞ := by
  have := hW.isProbabilityMeasure
  rw [mgfX_eq_lintegral hW]
  have hm : Measurable fun ω => fieldX P W ω (mollTest s 0) :=
    (HigherDimLQGMetric.measurable_distOn_apply _).comp (measurable_fieldX hW)
  have hint := integrable_exp_mul_abs_of_ae_eq hW hm (fieldX_ae hW (mollTest s 0)) |γ|
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * mollField (fieldX P W ω) s 0)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (|γ| * |fieldX P W ω (mollTest s 0)|)) ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        unfold mollField
        calc γ * fieldX P W ω (mollTest s 0) ≤ |γ * fieldX P W ω (mollTest s 0)| := le_abs_self _
          _ = |γ| * |fieldX P W ω (mollTest s 0)| := abs_mul _ _
    _ < ∞ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_lt_top

theorem cKFun_nonneg [NeZero d] (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cKFun d γ s :=
  mul_nonneg (mul_nonneg (GMCTilings.gmcConst_pos d γ).le (Real.rpow_nonneg hs _)) ENNReal.toReal_nonneg

/-! ## Stationarity and scaling of the fine mollified field -/

/-- `⟨X^{<e^{-t}}, ρ_{δ,x}⟩ = ⟨X'_{t,x}, ρ_{e^t δ, 0}⟩` with `X'_{t,x} = X^{<e^{-t}}(e^{-t}· + x)`. -/
theorem mollField_fineX_eq [NeZero d] (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) (ω : Ω) :
    mollField (fineX P W t ω) δ x = mollField (fineShift P W t x ω) (Real.exp t * δ) 0 := by
  have h := GMCTilings.mollField_coneMove 0 x (Real.exp_pos (-t)) 0 (fineX P W t ω)
    (mul_pos (Real.exp_pos t) hδ) (0 : Rd d)
  have e1 : Real.exp (-t) * (Real.exp t * δ) = δ := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [e1, smul_zero, zero_add, zero_mul, add_zero, add_zero] at h
  rw [← h, GMCTilings.coneMove, zero_mul, add_zero, HigherDimLQGMetric.addConst_zero]
  rfl

/-- **Stationarity**: `E e^{γ ⟨X^{<e^{-t}}, ρ_{δ,x}⟩} = mgfX d γ (e^t δ)` for every `x` (`t ≥ 0`, `δ > 0`). -/
theorem lintegral_exp_mollField_fineX [NeZero d] (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * mollField (fineX P W t ω) δ x)) ∂P = mgfX d γ (Real.exp t * δ) := by
  simp_rw [mollField_fineX_eq t hδ x]
  rw [mgfX, ← map_fineShift_eq_fieldXLaw hW ht x,
    lintegral_map (measurable_exp_mollField γ 0) (measurable_fineShift hW t x)]

/-- `gmcConst · δ^{γ²/2} · mgfX(e^t δ) = e^{−γ² t/2} · cKFun(e^t δ)`. -/
theorem gmcConst_mul_rpow_mul_mgfX [NeZero d] (γ t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    gmcConst d γ * δ ^ (γ ^ 2 / 2) * (mgfX d γ (Real.exp t * δ)).toReal =
      Real.exp (-(γ ^ 2 / 2 * t)) * cKFun d γ (Real.exp t * δ) := by
  unfold cKFun
  rw [Real.mul_rpow (Real.exp_pos t).le hδ.le, ← Real.exp_mul]
  have e : Real.exp (-(γ ^ 2 / 2 * t)) * Real.exp (t * (γ ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc gmcConst d γ * δ ^ (γ ^ 2 / 2) * (mgfX d γ (Real.exp t * δ)).toReal
      = (Real.exp (-(γ ^ 2 / 2 * t)) * Real.exp (t * (γ ^ 2 / 2))) *
          (gmcConst d γ * δ ^ (γ ^ 2 / 2) * (mgfX d γ (Real.exp t * δ)).toReal) := by rw [e, one_mul]
    _ = _ := by ring

end MinkowskiContent.Identify
