import SmallParameterAllDim.G.Unif.Main
import SmallParameterAllDim.G.Dispatch
import SmallParameterAllDim.G.Geometry.ApproxGeod
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGContinuity.Endpoint.Events
import HigherDimLQGContinuity.MarginalEuclid.Grid
import HigherDimLQGContinuity.Norm.PinGauss
import HigherDimLQGContinuity.Windows.Basic

/-!
# G Lemma 4.2: the good event and the uniform moments of `M` (packet PG-L42 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §4, Lemma 4.2 ((4.2), (4.3), "`m_p → 0`", p. 12), and
§4's opening sentence "`sup_{ξ ≤ ξ_p} E M^p < ∞`" (p. 11). Every `d ≥ 2`, one proof (PLAN-G route R3).
`ρ = rho D` (mean-log normalization), `Δ = supDistLU d 3 ρ (euclidDistC d) = sup_{x,y ∈ B̄₃} |ρ(x,y) - |x - y||`,
`L = log(e/ξ)`, `M = STG.maxDev d η` (frozen definition).

Main results (namespace `SmallParameterAllDim.G`):
* `euclid_good_event`: `∀ K > 0, ∃ ξ₃ C > 0, P(Δ > C ξ L) ≤ C ξ^K` for `ξ ≤ ξ₃`, every strong `D` — G (4.2) in the form
  `{Δ ≤ C_K ξ L}` (SIMPLER G1-F3: `ℓ = |1 - a_ξ| ≤ √(2d) ξ`, HDC `phiRate_holds`, so G's `C_K(ξL + ℓ)` is `≤ C ξ L`).
* `GoodEvent.approxGeodRd_of_supDistLU`, `GoodEvent.maxDev_le_of_supDist`: on `{Δ ≤ δ ≤ 1/100}` every constant-speed geodesic
  `0 → e₁` satisfies PG-AG's `ApproxGeodRd` (hence lies in `B₂`, (4.3)), and `M ≤ 2√δ`.
* `maxDev_moment_le`: `E M^p ≤ C_p (ξ L)^{p/2}` (quantitative `m_p → 0`), any probability space carrying the pinned field.
* `maxDev_moment_uniform`: `sup_{ξ ≤ ξ₃} E M^p < ∞`; `tendsto_maxDev_moment`: `E M_ξ^p → 0` as `ξ → 0⁺`.

Proof of (4.2), as in G: a grid (HDC `euclidGrid 3 s`, mesh `s = ξ^m`, `m β ≥ 2`, `β = unifBeta d`); for each grid pair at
distance `r > s`, the similarity covariance (PG-SIM `ae_similarity_eq_rho_all`) gives
`log ρ(u,v) = a_ξ log r + ξ h_r(u) + F(h^{u,r,O})`, `F = log ρ(0,e₁)`; the Gaussian tail of `h_r(u)` (variance
`≤ C L`, HDC `exists_variance_sphereAvg_pinLaw_le`) and the exponential moment (3.21) of `F` (PG-U `expMoment_all`, law
invariance `map_simField`) with a union bound over `O(ξ^{-2dm})` pairs; pairs at distance `≤ s` and the filling step
(HDC `supDistLU_le_gridErr_add_holder`) use the Hölder constant on `B̄₈ ≤ 4 A` (`A = holderGrowth`, PG-U
`uniform_scale_moments_all`, Markov with `p = max K 1`). The moments of `M`: on the good event `M ≤ 2√Δ` (PG-AG); off
it, `M ≤ S = 24 W⁴` (PG-MJ `range_subset_and_pathMeasure_le`) with `E W^{8p}` bounded (`mjW_moments_of_input`), and
`x 1_B ≤ x²/t + t 1_B`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal
open ProbabilityTheory

namespace SmallParameterAllDim.G.GoodEvent

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-! ## Elementary real inequalities -/

/-- `L = log(e/ξ) ≥ 1` for `0 < ξ ≤ 1`. -/
theorem one_le_logE {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : 1 ≤ Real.log (Real.exp 1 / ξ) := by
  rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp]
  have := Real.log_nonpos hξ.le hξ1
  linarith

/-- `ξ log(e/ξ) ≤ 3 √ξ` for `0 < ξ ≤ 1`. -/
theorem mul_logE_le {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : ξ * Real.log (Real.exp 1 / ξ) ≤ 3 * Real.sqrt ξ := by
  have hs : 0 < Real.sqrt ξ := Real.sqrt_pos.2 hξ
  have hss : Real.sqrt ξ * Real.sqrt ξ = ξ := Real.mul_self_sqrt hξ.le
  have hs1 : Real.sqrt ξ ≤ 1 := Real.sqrt_le_one.mpr hξ1
  rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp]
  -- `-log ξ = 2 log (1/√ξ) ≤ 2 (1/√ξ - 1)`
  have hl : Real.log ξ = 2 * Real.log (Real.sqrt ξ) := by
    rw [Real.log_sqrt hξ.le]; ring
  have h1 : Real.log (Real.sqrt ξ)⁻¹ ≤ (Real.sqrt ξ)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
  rw [Real.log_inv] at h1
  have h2 : ξ * (Real.sqrt ξ)⁻¹ = Real.sqrt ξ := by
    rw [eq_comm, eq_mul_inv_iff_mul_eq₀ hs.ne', hss]
  have hξs : ξ ≤ Real.sqrt ξ := by nlinarith
  calc ξ * (1 - Real.log ξ) = ξ + 2 * (ξ * -Real.log (Real.sqrt ξ)) := by rw [hl]; ring
    _ ≤ ξ + 2 * (ξ * ((Real.sqrt ξ)⁻¹ - 1)) := by gcongr
    _ = ξ + 2 * (Real.sqrt ξ - ξ) := by rw [mul_sub, h2, mul_one]
    _ ≤ 3 * Real.sqrt ξ := by linarith

/-- The per-pair deterministic estimate: if `X = r^a e^w` with `0 < r ≤ 16` and `y = (a-1) log r + w`, `|y| ≤ 1`, then
`|X - r| ≤ 32 |y|`. -/
theorem abs_pair_sub_le {r a w X : ℝ} (hr : 0 < r) (hr16 : r ≤ 16) (hX : X = r ^ a * Real.exp w)
    (hy : |(a - 1) * Real.log r + w| ≤ 1) : |X - r| ≤ 32 * |(a - 1) * Real.log r + w| := by
  have hXe : X = r * Real.exp ((a - 1) * Real.log r + w) := by
    rw [hX, Real.rpow_def_of_pos hr]
    conv_rhs => rw [← Real.exp_log hr]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [Real.log_exp]; ring
  rw [hXe, show r * Real.exp ((a - 1) * Real.log r + w) - r = r * (Real.exp ((a - 1) * Real.log r + w) - 1) by ring,
    abs_mul, abs_of_pos hr]
  have := Real.abs_exp_sub_one_le hy
  calc r * |Real.exp ((a - 1) * Real.log r + w) - 1| ≤ 16 * (2 * |(a - 1) * Real.log r + w|) := by
        gcongr
    _ = 32 * |(a - 1) * Real.log r + w| := by ring

/-- A reflection mapping `e₁` to a given unit vector. -/
theorem exists_iso_e₁ (hd : 1 ≤ d) {w : Rd d} (hw : ‖w‖ = 1) : ∃ O : Rd d ≃ₗᵢ[ℝ] Rd d, O (e₁ d) = w := by
  refine ⟨(ℝ ∙ (e₁ d - w))ᗮ.reflection, Submodule.reflection_sub ?_⟩
  rw [hw, HigherDimLFPP.Lower.norm_e₁ hd]

/-- `holderConstRd` is monotone in the set. -/
theorem holderConstRd_mono (F : Rd d × Rd d → ℝ) {K K' : Set (Rd d)} (h : K ⊆ K') (β : ℝ) :
    holderConstRd F K β ≤ holderConstRd F K' β := by
  unfold holderConstRd
  exact iSup₂_le fun x hx => le_iSup₂_of_le x (h hx) (iSup₂_le fun y hy => le_iSup₂_of_le y (h hy) le_rfl)


/-- `e^{-a L} ≤ ξ^a` for `a ≥ 0`, `L = log(e/ξ)`. -/
theorem exp_neg_mul_logE_le {a ξ : ℝ} (ha : 0 ≤ a) (hξ : 0 < ξ) :
    Real.exp (-(a * Real.log (Real.exp 1 / ξ))) ≤ ξ ^ a := by
  rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.rpow_def_of_pos hξ,
    show -(a * (1 - Real.log ξ)) = -a + Real.log ξ * a by ring, Real.exp_add]
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (Real.log ξ * a)
  nlinarith

/-- A rotation (reflection) of `ℝ^d` taking `e₁` to the direction of `w`. -/
def isoTo (w : Rd d) : Rd d ≃ₗᵢ[ℝ] Rd d := (ℝ ∙ (e₁ d - ‖w‖⁻¹ • w))ᗮ.reflection

theorem isoTo_e₁ (hd : 1 ≤ d) {w : Rd d} (hw : w ≠ 0) : isoTo w (e₁ d) = ‖w‖⁻¹ • w := by
  refine Submodule.reflection_sub ?_
  rw [HigherDimLFPP.Lower.norm_e₁ hd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- `u + ‖v - u‖ • O e₁ = v` for `O = isoTo (v - u)`. -/
theorem add_smul_isoTo (hd : 1 ≤ d) {u v : Rd d} (huv : u ≠ v) :
    u + ‖v - u‖ • isoTo (v - u) (e₁ d) = v := by
  have hw : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  rw [isoTo_e₁ hd hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  abel

/-! ## Markov bounds -/

/-- Exponential Markov: if `E e^X ≤ B` then `P(t < X) ≤ B e^{-t}`. -/
theorem meas_lt_le_of_lintegral_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ}
    (hX : AEMeasurable X μ) {t B : ℝ} (hB : ∫⁻ a, ENNReal.ofReal (Real.exp (X a)) ∂μ ≤ ENNReal.ofReal B) :
    μ {a | t < X a} ≤ ENNReal.ofReal (B * Real.exp (-t)) := by
  have hm : AEMeasurable (fun a => ENNReal.ofReal (Real.exp (X a))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable hX)
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Real.exp t))
  have hsub : {a | t < X a} ⊆ {a | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (X a))} :=
    fun a ha => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_lt ha))
  have h2 : ENNReal.ofReal (Real.exp t) * μ {a | t < X a} ≤ ENNReal.ofReal B :=
    calc ENNReal.ofReal (Real.exp t) * μ {a | t < X a}
        ≤ ENNReal.ofReal (Real.exp t) *
            μ {a | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (X a))} := by
          gcongr
      _ ≤ ENNReal.ofReal B := h1.trans hB
  have hne : ENNReal.ofReal (Real.exp t) ≠ 0 := by simpa using Real.exp_pos t
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos t), Real.exp_neg, div_eq_mul_inv]

/-- Gaussian tail of the sphere average under the pinned law: `P(t < |h_r(z)|) ≤ 2 e^{Var/2 - t}`. -/
theorem meas_abs_sphereAvg_gt_le (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (z : Rd d) (t : ℝ) :
    normLGFLaw d {g | t < |sphereAvg g r z|} ≤
      ENNReal.ofReal (2 * Real.exp (Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] / 2) * Real.exp (-t)) := by
  have := (normLGFLaw_spec_holds d hd).1
  set V := Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] with hV
  obtain ⟨hG, h0⟩ := hasGaussianLaw_sphereAvg_pinLaw hd one_pos hr z
  rw [pinLaw_one hd] at hG h0
  have hmap := hG.map_eq_gaussianReal
  rw [h0] at hmap
  have hlaw : ProbabilityTheory.HasLaw (fun g : DistRd d => sphereAvg g r z)
      (ProbabilityTheory.gaussianReal 0 V.toNNReal) (normLGFLaw d) := ⟨hG.aemeasurable, hmap⟩
  have hmeas : Measurable fun g : DistRd d => sphereAvg g r z := measurable_sphereAvg_left r z
  have hexp : ∀ s : ℝ, ∫⁻ g, ENNReal.ofReal (Real.exp (s * sphereAvg g r z)) ∂(normLGFLaw d) =
      ENNReal.ofReal (Real.exp (V / 2 * s ^ 2)) := by
    intro s
    have hi := GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hlaw s
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun g => (Real.exp_pos _).le)]
    have h := integral_exp_mul_sphereAvg_pinLaw hd (s₀ := 1) one_pos hr z s
    rw [pinLaw_one hd] at h
    rw [h]; congr 2; ring
  have hB : ∫⁻ g, ENNReal.ofReal (Real.exp (|sphereAvg g r z|)) ∂(normLGFLaw d) ≤
      ENNReal.ofReal (2 * Real.exp (V / 2)) := by
    calc ∫⁻ g, ENNReal.ofReal (Real.exp (|sphereAvg g r z|)) ∂(normLGFLaw d)
        ≤ ∫⁻ g, (ENNReal.ofReal (Real.exp (1 * sphereAvg g r z)) +
            ENNReal.ofReal (Real.exp ((-1) * sphereAvg g r z))) ∂(normLGFLaw d) := by
          refine lintegral_mono fun g => ?_
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases abs_cases (sphereAvg g r z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp [le_add_iff_nonneg_right, le_add_iff_nonneg_left, (Real.exp_pos _).le]
      _ = ENNReal.ofReal (Real.exp (V / 2 * 1 ^ 2)) + ENNReal.ofReal (Real.exp (V / 2 * (-1) ^ 2)) := by
          rw [lintegral_add_left ((hmeas.const_mul 1).exp.ennreal_ofReal), hexp, hexp]
      _ = ENNReal.ofReal (2 * Real.exp (V / 2)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; norm_num; ring
  exact meas_lt_le_of_lintegral_exp hmeas.abs.aemeasurable hB

/-- Variance bound used on the grid: for `‖z‖ ≤ 8`, `ξ^m < r ≤ 16`, `0 < ξ ≤ 1`,
`Var h_r(z) ≤ (m + 32 + |K|) log(e/ξ)`. -/
theorem variance_le_of_window (hd : 2 ≤ d) {K : ℝ}
    (hK : ∀ {s₀ ρ : ℝ}, 0 < s₀ → 0 < ρ → ∀ z : Rd d,
      (ρ ≤ s₀ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (s₀ / ρ) + 2 * max 0 (Real.log (‖z‖ / s₀)) + K) ∧
      (s₀ ≤ ρ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (ρ / s₀) + 2 * max 0 (Real.log (‖z‖ / ρ)) + K))
    {ξ r : ℝ} {m : ℕ} {z : Rd d} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hz : ‖z‖ ≤ 8) (hr : ξ ^ m < r) (hr16 : r ≤ 16) :
    Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] ≤ (m + 32 + |K|) * Real.log (Real.exp 1 / ξ) := by
  have hL := one_le_logE hξ hξ1
  have hξm : 0 < ξ ^ m := pow_pos hξ m
  have hr0 : 0 < r := hξm.trans hr
  have hLe : Real.log (Real.exp 1 / ξ) = 1 - Real.log ξ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp]
  have hlogξ : Real.log ξ ≤ 0 := Real.log_nonpos hξ.le hξ1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmax : ∀ x : ℝ, 0 ≤ x → x ≤ 8 → max 0 (Real.log x) ≤ 8 := fun x hx0 hx8 =>
    max_le (by norm_num) ((Real.log_le_self hx0).trans hx8)
  have hK' : K ≤ |K| := le_abs_self K
  rw [← pinLaw_one hd]
  rcases le_total r 1 with h1 | h1
  · have hv := (hK one_pos hr0 z).1 h1
    have hlr : Real.log (1 / r) ≤ m * (1 - Real.log ξ) := by
      rw [one_div, Real.log_inv]
      have : Real.log (ξ ^ m) < Real.log r := Real.log_lt_log hξm hr
      rw [Real.log_pow] at this
      nlinarith
    have hz' : max 0 (Real.log (‖z‖ / 1)) ≤ 8 := hmax _ (by positivity) (by rw [div_one]; exact hz)
    rw [hLe] at hL ⊢
    nlinarith [abs_nonneg K]
  · have hv := (hK one_pos hr0 z).2 h1
    have hlr : Real.log (r / 1) ≤ 16 := by rw [div_one]; exact (Real.log_le_self hr0.le).trans hr16
    have hz' : max 0 (Real.log (‖z‖ / r)) ≤ 8 :=
      hmax _ (by positivity) ((div_le_self (norm_nonneg z) h1).trans hz)
    rw [hLe] at hL ⊢
    nlinarith [abs_nonneg K]


/-! ## The deterministic grid step -/

/-- Markov in `[0, ∞]`: `μ{t ≤ f} ≤ B / t^p` from `∫ f^p ≤ B`. -/
theorem meas_ofReal_le_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {t p B : ℝ} (ht : 0 < t) (hp : 0 < p) (hB : ∫⁻ a, f a ^ p ∂μ ≤ ENNReal.ofReal B) :
    μ {a | ENNReal.ofReal t ≤ f a} ≤ ENNReal.ofReal (B / t ^ p) := by
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have h1 := mul_meas_ge_le_lintegral₀ (hf.pow_const p) (ENNReal.ofReal (t ^ p))
  have hsub : {a | ENNReal.ofReal t ≤ f a} ⊆ {a | ENNReal.ofReal (t ^ p) ≤ f a ^ p} := by
    intro a ha
    show ENNReal.ofReal (t ^ p) ≤ f a ^ p
    rw [← ENNReal.ofReal_rpow_of_pos ht]
    exact ENNReal.rpow_le_rpow ha hp.le
  have h2 : ENNReal.ofReal (t ^ p) * μ {a | ENNReal.ofReal t ≤ f a} ≤ ENNReal.ofReal B :=
    calc ENNReal.ofReal (t ^ p) * μ {a | ENNReal.ofReal t ≤ f a}
        ≤ ENNReal.ofReal (t ^ p) * μ {a | ENNReal.ofReal (t ^ p) ≤ f a ^ p} := by gcongr
      _ ≤ ENNReal.ofReal B := h1.trans hB
  have hne : ENNReal.ofReal (t ^ p) ≠ 0 := by simpa using htp
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos htp]

/-- The Hölder constant on `B̄₈` is at most `4 A`, `A = holderGrowth β ρ` (G (3.4), the term `n = 1`). -/
theorem holderConstRd_eight_le (β : ℝ) (ρ : ContMetric d) :
    holderConstRd ρ.1 (Metric.closedBall 0 8) β ≤ 4 * holderGrowth β ρ := by
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ (2 * 1) * holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (1 + 2))) β ≤
      holderGrowth β ρ :=
    le_max_of_le_right (le_iSup (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (2 * n) *
      holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β) 1)
  have h8 : ((2 : ℝ) ^ (1 + 2)) = 8 := by norm_num
  rw [h8] at h1
  calc holderConstRd ρ.1 (Metric.closedBall 0 8) β
      = 4 * ((2 : ℝ≥0∞)⁻¹ ^ (2 * 1) * holderConstRd ρ.1 (Metric.closedBall 0 8) β) := by
        rw [← mul_assoc]
        have : (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (2 * 1) = 1 := by
          rw [show (2 * 1 : ℕ) = 2 by rfl, ← ENNReal.inv_pow]
          norm_num
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        rw [this, one_mul]
    _ ≤ 4 * holderGrowth β ρ := by gcongr

/-- **Grid filling** (the deterministic part of G's proof of (4.2)): if the Hölder constant on `B̄₈` is at most `ξ⁻¹`,
`s ≤ ξ`, `s^β ≤ ξ²`, and every grid pair at distance `> s` has error `≤ M ξ L`, then `Δ ≤ (M + 3) ξ L`. -/
theorem supDist_le_of_good (hd : 1 ≤ d) (ρ : ContMetric d) {ξ β s M L : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hβ0 : 0 < β) (hs0 : 0 < s) (hs1 : s ≤ ξ) (hsβ : s ^ β ≤ ξ ^ 2) (hM : 2 ≤ M) (hL : 1 ≤ L)
    (hH : holderConstRd ρ.1 (Metric.closedBall 0 8) β ≤ ENNReal.ofReal ξ⁻¹)
    (hpair : ∀ u ∈ euclidGrid (d := d) 3 s, ∀ v ∈ euclidGrid (d := d) 3 s, s < ‖u - v‖ →
      |ρ.1 (u, v) - ‖u - v‖| ≤ M * ξ * L) :
    supDistLU d 3 ρ.1 (euclidDistC d) ≤ ENNReal.ofReal ((M + 3) * ξ * L) := by
  have hs1' : s ≤ 1 := hs1.trans hξ1
  have hmain := supDistLU_le_gridErr_add_holder hd ρ (R := 3) (by norm_num) hs0 hs1' hβ0
  have hgrid : ∀ u ∈ euclidGrid (d := d) 3 s, u ∈ Metric.closedBall (0 : Rd d) 8 := by
    intro u hu
    rw [mem_closedBall_zero_iff]
    have := w3b_norm_lt_of_mem_grid hu
    norm_num at this
    linarith
  have hHξ : ∀ x : ℝ≥0∞, x ≤ ENNReal.ofReal ξ⁻¹ → x * ENNReal.ofReal (ξ ^ 2) ≤ ENNReal.ofReal ξ := by
    intro x hx
    calc x * ENNReal.ofReal (ξ ^ 2) ≤ ENNReal.ofReal ξ⁻¹ * ENNReal.ofReal (ξ ^ 2) := by gcongr
      _ = ENNReal.ofReal ξ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hξ0.le)]; congr 1; field_simp
  have hgridErr : euclidGridErr ρ 3 s ≤ ENNReal.ofReal (M * ξ * L) := by
    unfold euclidGridErr
    refine iSup₂_le fun q hq => ?_
    obtain ⟨u, v⟩ := q
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hq
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    show |ρ.1 (u, v) - dist u v| ≤ _
    rw [dist_eq_norm]
    by_cases hr : s < ‖u - v‖
    · exact hpair _ hu _ hv hr
    · replace hr := not_lt.1 hr
      have h1 := n5_ofReal_metric_le_holder_mul ρ hβ0 (hgrid _ hu) (hgrid _ hv)
      have h2 : ENNReal.ofReal (‖u - v‖ ^ β) ≤ ENNReal.ofReal (ξ ^ 2) :=
        ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) hr hβ0.le).trans hsβ)
      have h3 : ENNReal.ofReal (ρ.1 (u, v)) ≤ ENNReal.ofReal ξ :=
        h1.trans ((mul_le_mul' le_rfl h2).trans (hHξ _ hH))
      have h4 := (ENNReal.ofReal_le_ofReal_iff hξ0.le).1 h3
      have h5 := ρ.nonneg u v
      have h6 : ξ ≤ ξ * L := le_mul_of_one_le_right hξ0.le hL
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg (u - v)]
  have hH4 : holderConstRd ρ.1 (Metric.closedBall 0 (3 + 1)) β ≤ ENNReal.ofReal ξ⁻¹ :=
    (holderConstRd_mono _ (Metric.closedBall_subset_closedBall (by norm_num)) β).trans hH
  have hpow : ENNReal.ofReal ((s / 8) ^ β) ≤ ENNReal.ofReal (ξ ^ 2) :=
    ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by positivity) (by linarith) hβ0.le).trans hsβ)
  have hterm : 2 * holderConstRd ρ.1 (Metric.closedBall 0 (3 + 1)) β * ENNReal.ofReal ((s / 8) ^ β) ≤
      ENNReal.ofReal (2 * ξ) := by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    exact (mul_le_mul' le_rfl hpow).trans (hHξ _ hH4)
  have hs4 : ENNReal.ofReal (s / 4) ≤ ENNReal.ofReal ξ := ENNReal.ofReal_le_ofReal (by linarith)
  refine hmain.trans ?_
  calc euclidGridErr ρ 3 s + 2 * holderConstRd ρ.1 (Metric.closedBall 0 (3 + 1)) β *
        ENNReal.ofReal ((s / 8) ^ β) + ENNReal.ofReal (s / 4)
      ≤ ENNReal.ofReal (M * ξ * L) + ENNReal.ofReal (2 * ξ) + ENNReal.ofReal ξ := by gcongr
    _ = ENNReal.ofReal (M * ξ * L + 2 * ξ + ξ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((M + 3) * ξ * L) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : ξ ≤ ξ * L := le_mul_of_one_le_right hξ0.le hL
        nlinarith

/-- **The per-pair estimate** (G p. 12): if `X = r^a e^{ξ Y} e^F` with `ξ^m < r ≤ 16`, `|Y| ≤ T L`, `|F| ≤ T ξ L`,
`|a - 1| ≤ A ξ` and `C₂ ξ L ≤ 1`, `C₂ = A (m + 15) + 2T`, then `|X - r| ≤ 32 C₂ ξ L`. -/
theorem abs_pair_err_le {ξ a r Y F X T A L : ℝ} {m : ℕ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hr : ξ ^ m < r) (hr16 : r ≤ 16)
    (hX : X = r ^ a * Real.exp (ξ * Y) * Real.exp F) (hY : |Y| ≤ T * L) (hF : |F| ≤ T * ξ * L)
    (ha : |a - 1| ≤ A * ξ) (hA : 0 ≤ A) (hLdef : L = Real.log (Real.exp 1 / ξ))
    (hsmall : (A * (m + 15) + 2 * T) * ξ * L ≤ 1) :
    |X - r| ≤ 32 * ((A * (m + 15) + 2 * T) * ξ * L) := by
  have hL1 : 1 ≤ L := hLdef ▸ one_le_logE hξ hξ1
  have hξm : 0 < ξ ^ m := pow_pos hξ m
  have hr0 : 0 < r := hξm.trans hr
  have hLe : L = 1 - Real.log ξ := by
    rw [hLdef, Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp]
  have hlog : |Real.log r| ≤ (m + 15) * L := by
    have h1 : Real.log (ξ ^ m) < Real.log r := Real.log_lt_log hξm hr
    rw [Real.log_pow] at h1
    have h2 : Real.log r ≤ 15 := by linarith [Real.log_le_sub_one_of_pos hr0]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlogξ : Real.log ξ ≤ 0 := Real.log_nonpos hξ.le hξ1
    rw [abs_le]; constructor <;> nlinarith
  have hy : |(a - 1) * Real.log r + (ξ * Y + F)| ≤ (A * (m + 15) + 2 * T) * ξ * L := by
    have e1 : |(a - 1) * Real.log r| ≤ A * ξ * ((m + 15) * L) := by
      rw [abs_mul]; exact mul_le_mul ha hlog (abs_nonneg _) (by positivity)
    have e2 : |ξ * Y| ≤ ξ * (T * L) := by
      rw [abs_mul, abs_of_pos hξ]; exact mul_le_mul_of_nonneg_left hY hξ.le
    calc |(a - 1) * Real.log r + (ξ * Y + F)| ≤ |(a - 1) * Real.log r| + (|ξ * Y| + |F|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ A * ξ * ((m + 15) * L) + (ξ * (T * L) + T * ξ * L) := by gcongr
      _ = (A * (m + 15) + 2 * T) * ξ * L := by ring
  have hX' : X = r ^ a * Real.exp (ξ * Y + F) := by rw [hX, Real.exp_add, mul_assoc]
  exact (abs_pair_sub_le hr0 hr16 hX' (hy.trans hsmall)).trans (by gcongr)


/-! ## The three bad events -/

/-- The Hölder bad event `{ξ⁻¹ < [ρ]_{β, B̄₈}}` has probability at most `C 4^p ξ^K` (Markov with `p ≥ K`). -/
theorem meas_BH_le {D : DistRd d → ContMetric d} (hD : Measurable D) {ξ K p Ca β : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hpK : K ≤ p) (hp1 : 1 ≤ p) (hCa : 0 ≤ Ca)
    (hmom : ∫⁻ g, holderGrowth β (rho D g) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal Ca) :
    normLGFLaw d {g | ENNReal.ofReal ξ⁻¹ < holderConstRd (rho D g).1 (Metric.closedBall 0 8) β} ≤
      ENNReal.ofReal (Ca * 4 ^ p * ξ ^ K) := by
  have hsubH : {g | ENNReal.ofReal ξ⁻¹ < holderConstRd (rho D g).1 (Metric.closedBall 0 8) β} ⊆
      {g | ENNReal.ofReal (ξ⁻¹ / 4) ≤ holderGrowth β (rho D g)} := by
    intro g (hg : ENNReal.ofReal ξ⁻¹ < holderConstRd (rho D g).1 (Metric.closedBall 0 8) β)
    show ENNReal.ofReal (ξ⁻¹ / 4) ≤ holderGrowth β (rho D g)
    by_contra hlt
    replace hlt := not_le.1 hlt
    have h4 := holderConstRd_eight_le β (rho D g)
    have h5 : 4 * holderGrowth β (rho D g) < ENNReal.ofReal ξ⁻¹ := by
      calc 4 * holderGrowth β (rho D g) < 4 * ENNReal.ofReal (ξ⁻¹ / 4) := by
            rw [mul_comm 4 (holderGrowth β (rho D g)), mul_comm 4 (ENNReal.ofReal _)]
            exact ENNReal.mul_lt_mul_left (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) hlt
        _ = ENNReal.ofReal ξ⁻¹ := by
            rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    exact lt_irrefl _ ((hg.trans_le h4).trans h5)
  refine (measure_mono hsubH).trans ((meas_ofReal_le_le
    (measurable_holderGrowth_rho hD β).aemeasurable (by positivity) (by linarith) hmom).trans
      (ENNReal.ofReal_le_ofReal ?_))
  have e1 : (ξ⁻¹ / 4) ^ p = ((4 * ξ) ^ p)⁻¹ := by
    rw [show ξ⁻¹ / 4 = (4 * ξ)⁻¹ by field_simp, Real.inv_rpow (by positivity)]
  rw [e1, div_inv_eq_mul, Real.mul_rpow (by norm_num) hξ0.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 hpK) (by positivity)

/-- The sphere-average bad event `{T L < |h_r(z)|}` on the grid window has probability at most `2 ξ^E` when
`E ≤ T - C₁/2`, `C₁ = m + 32 + |K₀|`. -/
theorem meas_B1_le (hd : 2 ≤ d) {K₀ : ℝ}
    (hK : ∀ {s₀ ρ : ℝ}, 0 < s₀ → 0 < ρ → ∀ z : Rd d,
      (ρ ≤ s₀ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (s₀ / ρ) + 2 * max 0 (Real.log (‖z‖ / s₀)) + K₀) ∧
      (s₀ ≤ ρ → Var[fun g : DistRd d => sphereAvg g ρ z; pinLaw d s₀] ≤
        Real.log (ρ / s₀) + 2 * max 0 (Real.log (‖z‖ / ρ)) + K₀))
    {ξ r T E : ℝ} {m : ℕ} {z : Rd d} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hz : ‖z‖ ≤ 8) (hr : ξ ^ m < r) (hr16 : r ≤ 16)
    (hE : 0 ≤ E) (hTE : E ≤ T - (m + 32 + |K₀|) / 2) :
    normLGFLaw d {g | T * Real.log (Real.exp 1 / ξ) < |sphereAvg g r z|} ≤ ENNReal.ofReal (2 * ξ ^ E) := by
  have hr0 : 0 < r := (pow_pos hξ m).trans hr
  refine (meas_abs_sphereAvg_gt_le hd hr0 z _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hV := variance_le_of_window hd hK hξ hξ1 hz hr hr16
  set V := Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d]
  set L := Real.log (Real.exp 1 / ξ)
  set C₁ : ℝ := m + 32 + |K₀|
  have hC₁ : 0 ≤ C₁ := by positivity
  have hV' : V ≤ C₁ * L := hV
  have h1 : Real.exp (V / 2) * Real.exp (-(T * L)) ≤ ξ ^ E := by
    rw [← Real.exp_add]
    calc Real.exp (V / 2 + -(T * L)) ≤ Real.exp (-((T - C₁ / 2) * L)) := Real.exp_le_exp.2 (by linarith)
      _ ≤ ξ ^ (T - C₁ / 2) := exp_neg_mul_logE_le (by linarith) hξ
      _ ≤ ξ ^ E := Real.rpow_le_rpow_of_exponent_ge hξ hξ1 hTE
  linarith

/-- The bad event of the recentred unit distance `{t ξ < |log ρ_{h^{z,r,O}}(0, e₁)|}` has probability at most
`2 e^{-c t}` (law invariance `map_simField` and the exponential moment (3.21)); with `t = T L`, `E ≤ c T`, at most
`2 ξ^E`. -/
theorem meas_B2_le (hd : 2 ≤ d) {ξ c : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hc : 0 < c) {D : DistRd d → ContMetric d}
    (hD : Measurable D)
    (hce : ∫⁻ g, ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) ≤ 2)
    (z : Rd d) {r : ℝ} (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {T E : ℝ} (hT : 0 ≤ T) (hcT : E ≤ c * T) :
    normLGFLaw d {g | T * Real.log (Real.exp 1 / ξ) * ξ <
        |Real.log ((rho D (simField z r O g)).1 (0, e₁ d))|} ≤ ENNReal.ofReal (2 * ξ ^ E) := by
  have := (normLGFLaw_spec_holds d hd).1
  have hnorm : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  set L := Real.log (Real.exp 1 / ξ) with hL
  set F : DistRd d → ℝ := fun g => Real.log ((rho D g).1 (0, e₁ d)) with hFdef
  have hFm : Measurable F := measurable_log_rho_apply hD (0, e₁ d)
  have hmap : (normLGFLaw d).map (simField z r O) = normLGFLaw d :=
    SmallParameterAllDim.map_simField hd hnorm z hr O
  have hset : MeasurableSet {g : DistRd d | T * L * ξ < |F g|} := measurableSet_lt measurable_const hFm.abs
  have heq : normLGFLaw d {g | T * L * ξ < |F (simField z r O g)|} = normLGFLaw d {g | T * L * ξ < |F g|} := by
    rw [show {g | T * L * ξ < |F (simField z r O g)|} = simField z r O ⁻¹' {g | T * L * ξ < |F g|} from rfl,
      ← Measure.map_apply (SmallParameterAllDim.measurable_simField z O) hset, hmap]
  change normLGFLaw d {g | T * L * ξ < |F (simField z r O g)|} ≤ _
  rw [heq]
  have hsub2 : {g : DistRd d | T * L * ξ < |F g|} ⊆ {g | c * T * L < c * |F g| / ξ} := by
    intro g (hg : T * L * ξ < |F g|)
    show c * T * L < c * |F g| / ξ
    rw [lt_div_iff₀ hξ]
    have := mul_lt_mul_of_pos_left hg hc
    nlinarith
  have hB : ∫⁻ g, ENNReal.ofReal (Real.exp (c * |F g| / ξ)) ∂(normLGFLaw d) ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]; exact hce
  refine (measure_mono hsub2).trans ((meas_lt_le_of_lintegral_exp
    ((hFm.abs.const_mul c).div_const ξ).aemeasurable hB).trans (ENNReal.ofReal_le_ofReal ?_))
  have h1 : Real.exp (-(c * T * L)) ≤ ξ ^ E :=
    (exp_neg_mul_logE_le (by positivity) hξ).trans (Real.rpow_le_rpow_of_exponent_ge hξ hξ1 hcT)
  linarith

/-! ## The good event -/

/-- **G Lemma 4.2, (4.2), core form**: for every `K > 0` there are `ξ₃, C` such that for `ξ ≤ ξ₃` and every strong `D`,
outside a set `B` of probability at most `C ξ^K`, almost surely `Δ = sup_{B̄₃} |ρ - |x - y|| ≤ C ξ log(e/ξ)`. -/
theorem good_event_core (hd : 2 ≤ d) (K : ℝ) (hK : 0 < K) :
    ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 < C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      ∃ B : Set (DistRd d), normLGFLaw d B ≤ ENNReal.ofReal (C * ξ ^ K) ∧
        ∀ᵐ g ∂(normLGFLaw d), g ∉ B →
          supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal (C * ξ * Real.log (Real.exp 1 / ξ)) := by
  have hd1 : 1 ≤ d := by omega
  have hprob := (normLGFLaw_spec_holds d hd).1
  have hnorm : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  set β := unifBeta d with hβdef
  have hβ0 : 0 < β := unifBeta_pos hd
  set m : ℕ := ⌈2 / β⌉₊ + 1 with hmdef
  have hmβ : 2 ≤ (m : ℝ) * β := by
    have h1 : 2 / β ≤ (⌈2 / β⌉₊ : ℝ) := Nat.le_ceil _
    have hm : (m : ℝ) = ⌈2 / β⌉₊ + 1 := by simp [hmdef]
    rw [hm]; rw [div_le_iff₀ hβ0] at h1; nlinarith
  have hm1 : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  set p := max K 1 with hpdef
  have hp1 : 1 ≤ p := le_max_right _ _
  have hpK : K ≤ p := le_max_left _ _
  obtain ⟨ξa, Ca, hξa, hCa⟩ := uniform_scale_moments_all hd p hp1
  obtain ⟨ξe, c, hξe, hc, hce⟩ := expMoment_all hd
  obtain ⟨K₀, hK₀⟩ := exists_variance_sphereAvg_pinLaw_le (d := d) hd
  obtain ⟨ξφ, hξφ, hφ⟩ := phiRate_holds hd
  set A := Real.sqrt (2 * d) with hAdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set C₁ : ℝ := m + 32 + |K₀| with hC₁
  set E : ℝ := K + 2 * d * m with hE
  have hE0 : 0 < E := by positivity
  set T : ℝ := C₁ / 2 + E + E / c with hT
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hT0 : 0 < T := by positivity
  set C₂ : ℝ := A * (m + 15) + 2 * T with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  have hT16 : 16 ≤ T := by
    have h1 := abs_nonneg K₀
    have h2 := div_pos hE0 hc
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [hT, hC₁]
    linarith
  have hC₂2 : 2 ≤ 32 * C₂ := by
    have : 0 ≤ A * (m + 15) := by positivity
    linarith
  set Ng : ℝ := (32 * d + 5) * (3 + 1) with hNg
  have hNg0 : 0 < Ng := by positivity
  set Cb : ℝ := max Ca 0 * 4 ^ p + 4 * Ng ^ (2 * d) with hCb
  set C : ℝ := max (32 * C₂ + 3) Cb with hCdef
  set ξ₃ : ℝ := min (min 1 (unifXi d)) (min (min ξa ξe) (min ξφ ((1 / (3 * C₂)) ^ 2))) with hξ₃
  have hξ₃0 : 0 < ξ₃ := by
    have := unifXi_pos hd
    positivity
  refine ⟨ξ₃, C, hξ₃0, lt_max_of_lt_left (by positivity), fun ξ hξ D hD => ?_⟩
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξX : ξ ≤ unifXi d := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξa' : ξ ≤ ξa := hξ3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hξe' : ξ ≤ ξe := hξ3.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hξφ' : ξ ≤ ξφ := hξ3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξs : ξ ≤ (1 / (3 * C₂)) ^ 2 :=
    hξ3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub : ξ ∈ subcritSet d := (unitScaleInput_unif hd).sub ξ ⟨hξ0, hξX⟩
  set L := Real.log (Real.exp 1 / ξ) with hLdef
  have hL1 : 1 ≤ L := one_le_logE hξ0 hξ1
  have hsmall : C₂ * ξ * L ≤ 1 := by
    have h1 := mul_logE_le hξ0 hξ1
    have h2 : Real.sqrt ξ ≤ 1 / (3 * C₂) := by
      rw [show (1 / (3 * C₂)) = Real.sqrt ((1 / (3 * C₂)) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hξs
    have h3 : 3 * Real.sqrt ξ * C₂ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * C₂)
      rw [mul_one_div_cancel (by positivity)] at this
      linarith
    calc C₂ * ξ * L = C₂ * (ξ * L) := by ring
      _ ≤ C₂ * (3 * Real.sqrt ξ) := by gcongr
      _ ≤ 1 := by linarith
  have ha : |ξ * distExp d ξ - 1| ≤ A * ξ := hφ ξ ⟨hξ0, hξφ'⟩
  -- the grid
  set s : ℝ := ξ ^ m with hsdef
  have hs0 : 0 < s := pow_pos hξ0 m
  have hsξ : s ≤ ξ := by
    rw [hsdef]; exact pow_le_of_le_one hξ0.le hξ1 (by omega)
  have hsβ : s ^ β ≤ ξ ^ 2 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 hmβ
  set G := euclidGrid (d := d) 3 s with hGdef
  set Pr := (G ×ˢ G).filter (fun q : Rd d × Rd d => s < ‖q.1 - q.2‖) with hPr
  have hGnorm : ∀ u ∈ G, ‖u‖ < 8 := by
    intro u hu
    have := w3b_norm_lt_of_mem_grid hu
    norm_num at this
    linarith
  have hPr_mem : ∀ q ∈ Pr, q.1 ∈ G ∧ q.2 ∈ G ∧ s < ‖q.1 - q.2‖ := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    exact ⟨(Finset.mem_product.1 h1).1, (Finset.mem_product.1 h1).2, h2⟩
  have hr_pos : ∀ q ∈ Pr, 0 < ‖q.2 - q.1‖ := by
    intro q hq
    rw [norm_sub_rev]; exact hs0.trans (hPr_mem q hq).2.2
  -- the bad events
  set BH : Set (DistRd d) :=
    {g | ENNReal.ofReal ξ⁻¹ < holderConstRd (rho D g).1 (Metric.closedBall 0 8) β} with hBH
  set B1 : Rd d × Rd d → Set (DistRd d) :=
    fun q => {g | T * L < |sphereAvg g ‖q.2 - q.1‖ q.1|} with hB1
  set B2 : Rd d × Rd d → Set (DistRd d) := fun q =>
    {g | T * L * ξ < |Real.log ((rho D (simField q.1 ‖q.2 - q.1‖ (isoTo (q.2 - q.1)) g)).1 (0, e₁ d))|}
    with hB2
  have hr16 : ∀ q ∈ Pr, ‖q.2 - q.1‖ ≤ 16 := by
    intro q hq
    obtain ⟨hu, hv, -⟩ := hPr_mem q hq
    have := norm_sub_le q.2 q.1
    linarith [hGnorm _ hu, hGnorm _ hv]
  refine ⟨BH ∪ ⋃ q ∈ Pr, (B1 q ∪ B2 q), ?_, ?_⟩
  · -- the measure of the bad set
    have hBHm : normLGFLaw d BH ≤ ENNReal.ofReal (max Ca 0 * 4 ^ p * ξ ^ K) :=
      meas_BH_le hD.measurable hξ0 hξ1 hpK hp1 (le_max_right Ca 0)
        (((hCa ξ ⟨hξ0, hξa'⟩ D hD).1).trans (ENNReal.ofReal_le_ofReal (le_max_left Ca 0)))
    have hEc := div_pos hE0 hc
    have hp1m : ∀ q ∈ Pr, normLGFLaw d (B1 q) ≤ ENNReal.ofReal (2 * ξ ^ E) := by
      intro q hq
      obtain ⟨hu, hv, hqs⟩ := hPr_mem q hq
      exact meas_B1_le hd hK₀ hξ0 hξ1 (hGnorm _ hu).le (by rw [norm_sub_rev]; exact hqs) (hr16 q hq)
        hE0.le (by rw [hT, hC₁]; linarith)
    have hp2m : ∀ q ∈ Pr, normLGFLaw d (B2 q) ≤ ENNReal.ofReal (2 * ξ ^ E) := by
      intro q hq
      have hcT : E ≤ c * T := by
        have : c * (E / c) = E := mul_div_cancel₀ E hc.ne'
        have h2 : c * (E / c) ≤ c * T := mul_le_mul_of_nonneg_left (by linarith) hc.le
        linarith
      exact meas_B2_le hd hξ0 hξ1 hc hD.measurable (hce ξ ⟨hξ0, hξe'⟩ D hD) q.1 (hr_pos q hq) _ hT0.le hcT
    have hcard : (Pr.card : ℝ) ≤ Ng ^ (2 * d) / ξ ^ (m * (2 * d)) := by
      have h1 := euclidGrid_pair_card_le (d := d) hd1 (R := 3) (by norm_num) hs0 (hsξ.trans hξ1)
      have h2 : Pr.card ≤ (G ×ˢ G).card := Finset.card_filter_le _ _
      calc (Pr.card : ℝ) ≤ ((G ×ˢ G).card : ℝ) := by exact_mod_cast h2
        _ ≤ ((32 * d + 5) * (3 + 1) / s) ^ (2 * d) := h1
        _ = Ng ^ (2 * d) / ξ ^ (m * (2 * d)) := by rw [div_pow, hsdef, ← pow_mul]
    have hξE : ξ ^ E = ξ ^ K * ξ ^ (m * (2 * d)) := by
      rw [hE, Real.rpow_add hξ0, ← Real.rpow_natCast]
      congr 2
      push_cast; ring
    have hUnion : normLGFLaw d (⋃ q ∈ Pr, (B1 q ∪ B2 q)) ≤ ENNReal.ofReal (4 * Ng ^ (2 * d) * ξ ^ K) := by
      calc normLGFLaw d (⋃ q ∈ Pr, (B1 q ∪ B2 q)) ≤ ∑ q ∈ Pr, normLGFLaw d (B1 q ∪ B2 q) :=
            measure_biUnion_finset_le Pr _
        _ ≤ ∑ q ∈ Pr, ENNReal.ofReal (4 * ξ ^ E) := by
            refine Finset.sum_le_sum fun q hq => (measure_union_le _ _).trans ?_
            refine (add_le_add (hp1m q hq) (hp2m q hq)).trans (le_of_eq ?_)
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
        _ = ENNReal.ofReal (Pr.card * (4 * ξ ^ E)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (4 * Ng ^ (2 * d) * ξ ^ K) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpos : 0 < ξ ^ (m * (2 * d)) := pow_pos hξ0 _
            calc (Pr.card : ℝ) * (4 * ξ ^ E) ≤ Ng ^ (2 * d) / ξ ^ (m * (2 * d)) * (4 * ξ ^ E) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 4 * Ng ^ (2 * d) * ξ ^ K := by
                  rw [hξE]; field_simp
    calc normLGFLaw d (BH ∪ ⋃ q ∈ Pr, (B1 q ∪ B2 q))
        ≤ normLGFLaw d BH + normLGFLaw d (⋃ q ∈ Pr, (B1 q ∪ B2 q)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (max Ca 0 * 4 ^ p * ξ ^ K) + ENNReal.ofReal (4 * Ng ^ (2 * d) * ξ ^ K) :=
          add_le_add hBHm hUnion
      _ = ENNReal.ofReal (Cb * ξ ^ K) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; rw [hCb]; ring
      _ ≤ ENNReal.ofReal (C * ξ ^ K) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · -- the almost-sure bound outside the bad set
    have hae : ∀ᵐ g ∂(normLGFLaw d), ∀ q ∈ Pr, ∀ x y : Rd d,
        (rho D g).1 (q.1 + ‖q.2 - q.1‖ • isoTo (q.2 - q.1) x, q.1 + ‖q.2 - q.1‖ • isoTo (q.2 - q.1) y) =
          ‖q.2 - q.1‖ ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg g ‖q.2 - q.1‖ q.1) *
            (rho D (simField q.1 ‖q.2 - q.1‖ (isoTo (q.2 - q.1)) g)).1 (x, y) :=
      (Filter.eventually_all_finset Pr).2 fun q hq =>
        ae_similarity_eq_rho_all hd hsub hD (normLGFLaw d) hnorm.1 q.1 (hr_pos q hq) (isoTo (q.2 - q.1))
    filter_upwards [hae] with g hg hgB
    have hgH : g ∉ BH := fun h => hgB (Or.inl h)
    have hgP : ∀ q ∈ Pr, g ∉ B1 q ∧ g ∉ B2 q := fun q hq =>
      ⟨fun h => hgB (Or.inr (mem_iUnion₂.2 ⟨q, hq, Or.inl h⟩)),
        fun h => hgB (Or.inr (mem_iUnion₂.2 ⟨q, hq, Or.inr h⟩))⟩
    have hH : holderConstRd (rho D g).1 (Metric.closedBall 0 8) β ≤ ENNReal.ofReal ξ⁻¹ := not_lt.1 hgH
    have hfin := supDist_le_of_good hd1 (rho D g) hξ0 hξ1 hβ0 hs0 hsξ hsβ hC₂2 hL1 hH ?_
    · refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 32 * C₂ + 3 ≤ C := le_max_left _ _
      have hξL : 0 ≤ ξ * L := by positivity
      calc (32 * C₂ + 3) * ξ * L = (32 * C₂ + 3) * (ξ * L) := by ring
        _ ≤ C * (ξ * L) := mul_le_mul_of_nonneg_right h1 hξL
        _ = C * ξ * L := by ring
    · intro u hu v hv huv
      have hq : (u, v) ∈ Pr := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, huv⟩
      obtain ⟨h1, h2⟩ := hgP (u, v) hq
      have hY : |sphereAvg g ‖v - u‖ u| ≤ T * L := not_lt.1 h1
      have hF : |Real.log ((rho D (simField u ‖v - u‖ (isoTo (v - u)) g)).1 (0, e₁ d))| ≤ T * ξ * L :=
        (not_lt.1 h2).trans (le_of_eq (by ring))
      have hne : u ≠ v := by
        rintro rfl
        simp only [sub_self, norm_zero] at huv
        exact absurd huv (not_lt.2 hs0.le)
      have hid := hg (u, v) hq 0 (e₁ d)
      simp only [map_zero, smul_zero, add_zero] at hid
      rw [add_smul_isoTo hd1 hne] at hid
      have hpos : 0 < (rho D (simField u ‖v - u‖ (isoTo (v - u)) g)).1 (0, e₁ d) :=
        ContMetric.apply_pos _ (p2_zero_ne_e₁ hd1)
      rw [← Real.exp_log hpos] at hid
      have hres := abs_pair_err_le (m := m) hξ0 hξ1 (by rw [norm_sub_rev]; exact huv) (hr16 (u, v) hq) hid hY hF
        (by simpa using ha) hA0 hLdef (by rw [← hC₂]; exact hsmall)
      rw [norm_sub_rev u v]
      exact hres.trans (le_of_eq (by rw [hC₂]; ring))

end SmallParameterAllDim.G.GoodEvent

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open GoodEvent

variable {d : ℕ}

/-- **G Lemma 4.2, (4.2)** (PLAN-G PG-L42, in the form `{Δ ≤ C_K ξ log(e/ξ)}` of findings G1-F3/G1-F16): for every
`K > 0` there are `ξ₃, C > 0` such that for `0 < ξ ≤ ξ₃` and every strong `D`,
`P(Δ > C ξ log(e/ξ)) ≤ C ξ^K`, where `Δ = sup_{x,y ∈ B̄₃} |ρ(x,y) - |x - y||` and `ρ = rho D`. -/
theorem euclid_good_event (hd : 2 ≤ d) : ∀ K : ℝ, 0 < K → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 < C ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      normLGFLaw d {g | ENNReal.ofReal (C * ξ * Real.log (Real.exp 1 / ξ)) <
        supDistLU d 3 (rho D g).1 (euclidDistC d)} ≤ ENNReal.ofReal (C * ξ ^ K) := by
  intro K hK
  obtain ⟨ξ₃, C, hξ₃, hC, hmain⟩ := good_event_core hd K hK
  refine ⟨ξ₃, C, hξ₃, hC, fun ξ hξ D hD => ?_⟩
  obtain ⟨B, hB, hae⟩ := hmain ξ hξ D hD
  refine (measure_mono_ae ?_).trans hB
  filter_upwards [hae] with g hg hlt
  by_contra hgB
  exact absurd (hg hgB) (not_le.2 hlt)

/-! ## Uniform moments of `M` (G Lemma 4.2, last sentence: `m_p → 0`) -/

namespace GoodEvent

theorem maxDev_nonneg (η : C(unitInterval, Rd d)) : 0 ≤ STG.maxDev d η :=
  Real.iSup_nonneg fun _ => Metric.infDist_nonneg

/-- `M(η) ≤ R` when `η` stays in `B̄_R`. -/
theorem maxDev_le_of_norm_le {η : C(unitInterval, Rd d)} {R : ℝ} (hR : ∀ t, ‖η t‖ ≤ R) :
    STG.maxDev d η ≤ R := by
  unfold STG.maxDev
  exact ciSup_le fun t => (Metric.infDist_le_dist_of_mem (left_mem_segment ℝ _ _)).trans
    (by rw [dist_zero_right]; exact hR t)

/-- **Bridge to PG-AG** (G p. 12): on `{Δ ≤ δ}`, `0 ≤ δ ≤ 1/100`, every constant-speed `ρ`-geodesic `0 → e₁` satisfies
the standing hypotheses `ApproxGeodRd d ρ δ` of `G/Geometry/ApproxGeod.lean` (so it lies in `B₂`, satisfies (4.3), etc.). -/
theorem approxGeodRd_of_supDistLU {ρ : ContMetric d} {η : C(unitInterval, Rd d)} {δ : ℝ}
    (hη : IsConstSpeedGeod ρ 0 (e₁ d) η) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100)
    (hΔ : supDistLU d 3 ρ.1 (euclidDistC d) ≤ ENNReal.ofReal δ) : ApproxGeodRd d ρ.1 η δ where
  nonneg := hδ0
  le := hδ
  err := fun z w hz hw => by
    have h1 : edist (ρ.1 (z, w)) (euclidDistC d (z, w)) ≤ supDistLU d 3 ρ.1 (euclidDistC d) :=
      le_iSup₂ (f := fun p (_ : p ∈ Metric.closedBall (0 : Rd d) 3 ×ˢ Metric.closedBall (0 : Rd d) 3) =>
        edist (ρ.1 p) (euclidDistC d p)) (z, w)
        ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 hw⟩
    have h2 := h1.trans hΔ
    rw [edist_dist, Real.dist_eq] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff hδ0).1 h2
    simpa [euclidDistC, dist_eq_norm] using h3
  zero := hη.1
  one := hη.2.1
  geod := fun s t => by rw [hη.2.2 s t, abs_sub_comm]

/-- On `{Δ ≤ δ}`, `δ ≤ 1/100`, every constant-speed geodesic `0 → e₁` has `M ≤ 2√δ` (G p. 12, via PG-AG's
`ApproxGeodRd.iSup_infDist_le_sqrt`). -/
theorem maxDev_le_of_supDist (hd : 1 ≤ d) {ρ : ContMetric d} {η : C(unitInterval, Rd d)} {δ : ℝ}
    (hη : IsConstSpeedGeod ρ 0 (e₁ d) η) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100)
    (hΔ : supDistLU d 3 ρ.1 (euclidDistC d) ≤ ENNReal.ofReal δ) :
    STG.maxDev d η ≤ 2 * Real.sqrt δ :=
  (approxGeodRd_of_supDistLU hη hδ0 hδ hΔ).iSup_infDist_le_sqrt hd

/-- `y ≤ y² t⁻¹ + t` for `y ≥ 0`, `t > 0`. -/
theorem le_sq_div_add {y t : ℝ} (ht : 0 < t) : y ≤ y ^ 2 * t⁻¹ + t := by
  have key : y * t ≤ y ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (y - t)]
  have : y ^ 2 * t⁻¹ + t = (y ^ 2 + t ^ 2) / t := by field_simp
  rw [this, le_div_iff₀ ht]
  linarith

end GoodEvent

/-- **Quantitative form of `m_p → 0`** (G Lemma 4.2, last sentence): for every `p ≥ 1`,
`E M^p ≤ C (ξ log(e/ξ))^{p/2}` for small `ξ`, every strong `D`, every probability space carrying the pinned field and
every a.s. constant-speed geodesic `0 → e₁` of `D_h`. (G2: on `G_K`, `M ≤ 2√Δ`; off `G_K`, the uniform `2p`-th
moment of the confinement radius, PG-MJ.) -/
theorem maxDev_moment_le (hd : 2 ≤ d) : ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 ≤ C ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
      (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P ≤
          ENNReal.ofReal (C * (ξ * Real.log (Real.exp 1 / ξ)) ^ (p / 2)) := by
  intro p hp
  have hd1 : 1 ≤ d := by omega
  have hp0 : 0 < p := by linarith
  obtain ⟨ξg, Cg, hξg, hCg, hgood⟩ := euclid_good_event hd p hp0
  obtain ⟨ξw, Cw, hξw, hCw0, hW⟩ := mjW_moments_of_input hd (unitScaleInput_unif hd) (8 * p) (by linarith)
  set ξ₃ := min (min ξg ξw) (min 1 ((1 / (300 * Cg)) ^ 2)) with hξ₃def
  have hξ₃ : 0 < ξ₃ := by positivity
  refine ⟨ξ₃, (4 * Cg) ^ (p / 2) + 24 ^ (2 * p) * Cw + Cg, hξ₃, by positivity, ?_⟩
  intro ξ hξ D hD Ω _ P _ h hh η hη
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξg' : ξ ≤ ξg := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξw' : ξ ≤ ξw := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξs : ξ ≤ (1 / (300 * Cg)) ^ 2 := hξ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  set L := Real.log (Real.exp 1 / ξ) with hLdef
  have hL1 : 1 ≤ L := one_le_logE hξ0 hξ1
  set δ := Cg * ξ * L with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ ≤ 1 / 100 := by
    have h1 := mul_logE_le hξ0 hξ1
    have h2 : Real.sqrt ξ ≤ 1 / (300 * Cg) := by
      rw [show (1 / (300 * Cg)) = Real.sqrt ((1 / (300 * Cg)) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hξs
    have h3 : 300 * Cg * Real.sqrt ξ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 300 * Cg)
      rwa [mul_one_div_cancel (by positivity)] at this
    calc δ = Cg * (ξ * L) := by rw [hδdef]; ring
      _ ≤ Cg * (3 * Real.sqrt ξ) := by gcongr
      _ ≤ 1 / 100 := by nlinarith
  set β := unifBeta d with hβdef
  have hβ0 : 0 < β := unifBeta_pos hd
  have hβ1 : β < 1 := unifBeta_lt_one hd
  set B : Set (DistRd d) := {g | ENNReal.ofReal δ < supDistLU d 3 (rho D g).1 (euclidDistC d)} with hBdef
  have hBm : MeasurableSet B :=
    measurableSet_lt measurable_const (endpt_measurable_supDistLU_rho hD.measurable 3)
  have hμB : normLGFLaw d B ≤ ENNReal.ofReal (Cg * ξ ^ p) := hgood ξ ⟨hξ0, hξg'⟩ D hD
  obtain ⟨hmomW, hgoodW⟩ := hW ξ ⟨hξ0, hξw'⟩ D hD
  have hWm : Measurable fun g => mjW β (rho D g) := measurable_mjW hD.measurable β
  set t : ℝ := ξ ^ (-(p / 2)) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hξ0 _
  have htinv : t⁻¹ = ξ ^ (p / 2) := by rw [htdef, Real.rpow_neg hξ0.le, inv_inv]
  set a : ℝ := (4 * Cg) ^ (p / 2) * (ξ * L) ^ (p / 2) with hadef
  set F : DistRd d → ℝ≥0∞ := fun g => ENNReal.ofReal a +
    ENNReal.ofReal (ξ ^ (p / 2) * 24 ^ (2 * p)) * ENNReal.ofReal (mjW β (rho D g) ^ (8 * p)) +
    B.indicator (fun _ => ENNReal.ofReal t) g with hFdef
  have hFm : Measurable F :=
    ((measurable_const.add (measurable_const.mul (hWm.pow_const _).ennreal_ofReal))).add
      (measurable_const.indicator hBm)
  have hhm : Measurable h := hh.1.measurable
  have hlaw : P.map h = normLGFLaw d := (normLGFLaw_spec_holds d hd).2.2 _ inferInstance hh.map_id
  have hgoodP : ∀ᵐ ω ∂P, MjGood β (rho D (h ω)) := ae_of_ae_map hhm.aemeasurable (hlaw ▸ hgoodW)
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ≤ F (h ω) := by
    filter_upwards [hη, hgoodP] with ω hηω hGω
    have hgeo : IsConstSpeedGeod (rho D (h ω)) 0 (e₁ d) (η ω) :=
      (isConstSpeedGeod_rho_iff D (h ω) 0 (e₁ d) (η ω)).2 hηω
    have hmd0 := maxDev_nonneg (η ω)
    rw [ENNReal.ofReal_rpow_of_nonneg hmd0 hp0.le]
    by_cases hB : h ω ∈ B
    · have hR := (range_subset_and_pathMeasure_le hd1 hβ0 hβ1.le hGω hgeo).1
      set w := mjW β (rho D (h ω)) with hwdef
      have hw1 : 1 ≤ w := one_le_mjW β _
      have hM : STG.maxDev d (η ω) ≤ confR w :=
        maxDev_le_of_norm_le fun t => mem_closedBall_zero_iff.1 (hR (mem_range_self t))
      have hy : STG.maxDev d (η ω) ^ p ≤ confR w ^ p := Real.rpow_le_rpow hmd0 hM hp0.le
      have hsq : (confR w ^ p) ^ 2 = 24 ^ (2 * p) * w ^ (8 * p) := by
        unfold confR
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast w 4, ← Real.rpow_mul (by linarith)]
        push_cast; ring_nf
      have hkey := le_sq_div_add (y := confR w ^ p) ht0
      rw [hsq, htinv] at hkey
      have hF : F (h ω) = ENNReal.ofReal a + ENNReal.ofReal (ξ ^ (p / 2) * 24 ^ (2 * p)) *
          ENNReal.ofReal (w ^ (8 * p)) + ENNReal.ofReal t := by
        simp only [hFdef, Set.indicator_of_mem hB, hwdef]
      rw [hF, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) ht0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha0 : 0 ≤ a := by positivity
      nlinarith
    · have hΔ : supDistLU d 3 (rho D (h ω)).1 (euclidDistC d) ≤ ENNReal.ofReal δ := not_lt.1 hB
      have hM := maxDev_le_of_supDist hd1 hgeo hδ0 hδ hΔ
      have hF : ENNReal.ofReal a ≤ F (h ω) := le_add_right (le_add_right le_rfl)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hF
      calc STG.maxDev d (η ω) ^ p ≤ (2 * Real.sqrt δ) ^ p := Real.rpow_le_rpow hmd0 hM hp0.le
        _ = a := by
          rw [hadef, ← Real.mul_rpow (by positivity) (by positivity),
            show (2 : ℝ) * Real.sqrt δ = Real.sqrt (4 * Cg * (ξ * L)) by
              rw [show 4 * Cg * (ξ * L) = 2 ^ 2 * δ by rw [hδdef]; ring,
                Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) δ, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)],
            Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          ring_nf
  calc ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P ≤ ∫⁻ ω, F (h ω) ∂P := lintegral_mono_ae hpt
    _ = ∫⁻ g, F g ∂(normLGFLaw d) := by rw [← hlaw, lintegral_map hFm hhm]
    _ = ENNReal.ofReal a + ENNReal.ofReal (ξ ^ (p / 2) * 24 ^ (2 * p)) *
          ∫⁻ g, ENNReal.ofReal (mjW β (rho D g) ^ (8 * p)) ∂(normLGFLaw d) +
          ENNReal.ofReal t * normLGFLaw d B := by
        have hprob := (normLGFLaw_spec_holds d hd).1
        simp only [hFdef]
        rw [lintegral_add_left (f := fun g => ENNReal.ofReal a + ENNReal.ofReal (ξ ^ (p / 2) * 24 ^ (2 * p)) *
            ENNReal.ofReal (mjW β (rho D g) ^ (8 * p)))
            (measurable_const.add (measurable_const.mul (hWm.pow_const _).ennreal_ofReal)),
          lintegral_add_left (f := fun _ => ENNReal.ofReal a) measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (hWm.pow_const _).ennreal_ofReal, lintegral_indicator_const hBm]
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal (ξ ^ (p / 2) * 24 ^ (2 * p)) * ENNReal.ofReal Cw +
          ENNReal.ofReal t * ENNReal.ofReal (Cg * ξ ^ p) := by gcongr
    _ = ENNReal.ofReal (a + ξ ^ (p / 2) * 24 ^ (2 * p) * Cw + t * (Cg * ξ ^ p)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ht0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (((4 * Cg) ^ (p / 2) + 24 ^ (2 * p) * Cw + Cg) * (ξ * L) ^ (p / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have htp : t * ξ ^ p = ξ ^ (p / 2) := by
          rw [htdef, ← Real.rpow_add hξ0]; congr 1; ring
        have hmono : ξ ^ (p / 2) ≤ (ξ * L) ^ (p / 2) :=
          Real.rpow_le_rpow hξ0.le (le_mul_of_one_le_right hξ0.le hL1) (by positivity)
        have e1 : t * (Cg * ξ ^ p) = Cg * ξ ^ (p / 2) := by rw [← htp]; ring
        rw [e1, hadef]
        have h24 : 0 ≤ 24 ^ (2 * p) * Cw := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hmono h24, mul_le_mul_of_nonneg_left hmono hCg.le]

/-- **Uniform moments of `M`** (PLAN-G PG-L42 `maxDev_moment_uniform`; G §4: "`sup_{ξ ≤ ξ_p} E M^p < ∞`"): for every
`p ≥ 1` there are `ξ₃ > 0`, `C` with `E M^p ≤ C` for `0 < ξ ≤ ξ₃`, every strong `D`, every probability space carrying
the pinned field and every a.s. constant-speed geodesic `0 → e₁`. -/
theorem maxDev_moment_uniform (hd : 2 ≤ d) : ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
      (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P ≤ ENNReal.ofReal C := by
  intro p hp
  obtain ⟨ξ₃, C, hξ₃, hC, hmain⟩ := maxDev_moment_le hd p hp
  refine ⟨min ξ₃ (1 / 9), C, lt_min hξ₃ (by norm_num), fun ξ hξ D hD Ω _ P _ h hh η hη => ?_⟩
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξ1 : ξ ≤ 1 / 9 := hξ3.trans (min_le_right _ _)
  refine (hmain ξ ⟨hξ0, hξ3.trans (min_le_left _ _)⟩ D hD P h hh η hη).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := mul_logE_le hξ0 (by linarith)
  have h2 : Real.sqrt ξ ≤ 1 / 3 := by
    rw [show (1 / 3 : ℝ) = Real.sqrt ((1 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hL : 0 ≤ ξ * Real.log (Real.exp 1 / ξ) :=
    mul_nonneg hξ0.le (by linarith [one_le_logE hξ0 (by linarith)])
  have h3 : (ξ * Real.log (Real.exp 1 / ξ)) ^ (p / 2) ≤ 1 :=
    Real.rpow_le_one hL (by linarith) (by positivity)
  calc C * (ξ * Real.log (Real.exp 1 / ξ)) ^ (p / 2) ≤ C * 1 := mul_le_mul_of_nonneg_left h3 hC
    _ = C := mul_one C

/-- **`m_p → 0`** (G Lemma 4.2, last sentence; PLAN-G PG-L42 `tendsto_maxDev_moment`): for a family `D ξ` of strong
assignments on `(0, ξ₀)` and a.s. constant-speed geodesics `η ξ` of `D ξ (h)`, `E M_ξ^p → 0` as `ξ → 0⁺`, every
`p ≥ 1`. (Rate: `maxDev_moment_le`.) -/
theorem tendsto_maxDev_moment (hd : 2 ≤ d) (p : ℝ) (hp : 1 ≤ p) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    (D : ℝ → DistRd d → ContMetric d) (hD : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) (η : ℝ → Ω → C(unitInterval, Rd d))
    (hη : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) :
    Tendsto (fun ξ => ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ξ ω)) ^ p ∂P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ξ₃, C, hξ₃, hC, hmain⟩ := maxDev_moment_le hd p hp
  have hp2 : 0 < p / 2 := by linarith
  set ub : ℝ → ℝ := fun ξ => C * (3 * Real.sqrt ξ) ^ (p / 2) with hub
  have hcont : Tendsto ub (𝓝 0) (𝓝 0) := by
    have hc : Continuous ub :=
      continuous_const.mul ((continuous_const.mul Real.continuous_sqrt).rpow_const fun _ => Or.inr hp2.le)
    have := hc.tendsto 0
    simpa [hub, Real.zero_rpow hp2.ne'] using this
  have hlim : Tendsto (fun ξ => ENNReal.ofReal (ub ξ)) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal hcont).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  have hmem : Ioo (0 : ℝ) (min (min ξ₀ ξ₃) 1) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (lt_min hξ₀ hξ₃) one_pos)
  filter_upwards [hmem] with ξ hξ
  obtain ⟨hξ0, hξm⟩ := hξ
  have hξ0' : ξ < ξ₀ := hξm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hξ3 : ξ ≤ ξ₃ := hξm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ1 : ξ ≤ 1 := hξm.le.trans (min_le_right _ _)
  refine (hmain ξ ⟨hξ0, hξ3⟩ (D ξ) (hD ξ ⟨hξ0, hξ0'⟩) P h hh (η ξ) (hη ξ ⟨hξ0, hξ0'⟩)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hL : 0 ≤ ξ * Real.log (Real.exp 1 / ξ) :=
    mul_nonneg hξ0.le (by linarith [one_le_logE hξ0 hξ1])
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL (mul_logE_le hξ0 hξ1) hp2.le) hC

end SmallParameterAllDim.G
