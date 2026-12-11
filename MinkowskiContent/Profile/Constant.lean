import MinkowskiContent.Profile.Star
import InteractingSLE.Spec.Sec7.ContinuityReferences

/-!
# The constants `c_φ`, `c^{[L]}` and their comparison (blueprint C §C.12.G (G*4); packet MC-5)

For a mark law `ν` and a characteristic `φ` with **(12.1)–(12.2)** at exponent `1` (`ProfChar ν φ γ η κ C 1`):

* `cPhi ℓ γ μ ν φ = (2/ℓ) ∫ e^{γu} ∫∫ φ(u, g, z) ν(dz) μ(dg) du`; `c_φ = cPhi ℓ γ (profLaw d ρ γ) ν φ` (the law of
  `g_*`), `c^{[L]} = cPhi ℓ γ (winLaw d ρ γ L) ν φ` (the law of `g^{[L]}_*`);
* `integrable_cPhi_integrand`: the `u`-integrand `e^{γu} ∫∫ φ` is integrable (absolute convergence of `c_φ`) for every
  law `μ` with `∫ e^{C‖g‖} dμ < ∞`;
* `abs_cPhi_sub_le` (coupling bound): for `G₁, G₂` on one probability space,
  `|cPhi(law G₁) − cPhi(law G₂)| ≤ |2/ℓ| · C · E[‖G₁ − G₂‖^κ e^{C(‖G₁‖+‖G₂‖)}] · ∫ e^{−η|u|} du`;
* **(G*4)** `exists_abs_cPhi_winLaw_sub_le`: `|c^{[L]} − c_φ| ≤ C' e^{−κL}` for all `L ≥ 0` (coupling `g^{[L]}_*`, `g_*` on
  the standard white noise: `‖g_* − g^{[L]}_*‖ ≤ e^{−L}(|γ|Cρ²/2 + e^L‖refPast L‖)` and the uniform exponential moments of
  `e^L ‖refPast L‖`, `‖Ỹ_∞‖`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace MinkowskiContent.Profile

variable {d : ℕ}

/-- `c_φ(μ) = (2/ℓ) ∫ e^{γu} ∫∫ φ(u, g, z) ν(dz) μ(dg) du`. -/
def cPhi {𝒵 : Type*} [MeasurableSpace 𝒵] (ℓ γ : ℝ) {ρ : ℝ} (μ : Measure C(PBall d ρ, ℝ)) (ν : Measure 𝒵)
    (φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ) : ℝ :=
  2 / ℓ * ∫ u, Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂μ

/-- `u ↦ e^{−η|u|}` is integrable on `ℝ` (InteractingSLE's `integrable_exp_neg_mul_abs`, in the form used here). -/
theorem integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) : Integrable fun u : ℝ => Real.exp (-(η * |u|)) := by
  simpa only [neg_mul] using InteractingSLE.Sec7.integrable_exp_neg_mul_abs hη

/-- A nonnegative measurable function with `∫⁻ ofReal f ≤ ofReal B` is integrable with `∫ f ≤ B`. -/
theorem integrable_and_integral_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ a, ENNReal.ofReal (f a) ∂μ ≤ ENNReal.ofReal B) : Integrable f μ ∧ ∫ a, f a ∂μ ≤ B := by
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h

section Abstract

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {ν : Measure 𝒵} {ρ γ η κ C : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}

theorem ProfChar.measurable_apply (hφ : ProfChar ν φ γ η κ C 1) (u : ℝ) (g : C(PBall d ρ, ℝ)) :
    Measurable (φ u g) :=
  hφ.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem ProfChar.lintegral_le (hφ : ProfChar ν φ γ η κ C 1) (u : ℝ) (g : C(PBall d ρ, ℝ)) :
    ∫⁻ z, ENNReal.ofReal ‖φ u g z‖ ∂ν ≤ ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
  have h := hφ.bound u g
  simp only [Real.rpow_one] at h
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) h
  rw [Real.norm_eq_abs]

theorem ProfChar.integrable (hφ : ProfChar ν φ γ η κ C 1) (u : ℝ) (g : C(PBall d ρ, ℝ)) :
    Integrable (φ u g) ν :=
  ⟨(hφ.measurable_apply u g).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).2 ((hφ.lintegral_le u g).trans_lt ENNReal.ofReal_lt_top)⟩

/-- `|∫ φ(u, g, ·) dν| ≤ C e^{C‖g‖} e^{−γu − η|u|}` (`C ≥ 0`). -/
theorem ProfChar.abs_integral_le (hφ : ProfChar ν φ γ η κ C 1) (hC : 0 ≤ C) (u : ℝ) (g : C(PBall d ρ, ℝ)) :
    |∫ z, φ u g z ∂ν| ≤ C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|) := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hφ.lintegral_le u g))

/-- `|∫ φ(u, g, ·) dν − ∫ φ(u, g', ·) dν| ≤ C ‖g − g'‖^κ e^{C(‖g‖+‖g'‖)} e^{−γu − η|u|}` (`C ≥ 0`). -/
theorem ProfChar.abs_integral_sub_le (hφ : ProfChar ν φ γ η κ C 1) (hC : 0 ≤ C) (u : ℝ)
    (g g' : C(PBall d ρ, ℝ)) :
    |∫ z, φ u g z ∂ν - ∫ z, φ u g' z ∂ν| ≤
      C * ‖g - g'‖ ^ κ * Real.exp (C * (‖g‖ + ‖g'‖)) * Real.exp (-(γ * u) - η * |u|) := by
  rw [← integral_sub (hφ.integrable u g) (hφ.integrable u g'), ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have h := hφ.lip u g g'
  simp only [Real.rpow_one] at h
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) h
  rw [Real.norm_eq_abs]

/-- The inner integral `(u, g) ↦ ∫ φ(u, g, ·) dν` is strongly measurable. -/
theorem ProfChar.stronglyMeasurable_integral [SFinite ν] (hφ : ProfChar ν φ γ η κ C 1) :
    StronglyMeasurable fun p : ℝ × C(PBall d ρ, ℝ) => ∫ z, φ p.1 p.2 z ∂ν := by
  have hm : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × 𝒵 => φ q.1.1 q.1.2 q.2 :=
    hφ.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For a random profile `G` with `E e^{C‖G‖} < ∞`: `u ↦ ∫ φ(u, G, z) ν(dz) P(dω)` is the `u`-integrand of `cPhi` for the
law of `G`, it is strongly measurable and bounded by `C E[e^{C‖G‖}] e^{−γu−η|u|}`. -/
theorem ProfChar.integral_map_eq [SFinite ν] (hφ : ProfChar ν φ γ η κ C 1) {G : Ω → C(PBall d ρ, ℝ)}
    (hG : Measurable G) (u : ℝ) :
    ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G) = ∫ ω, ∫ z, φ u (G ω) z ∂ν ∂P := by
  have hsm : StronglyMeasurable fun g : C(PBall d ρ, ℝ) => ∫ z, φ u g z ∂ν :=
    hφ.stronglyMeasurable_integral.comp_measurable (measurable_const.prodMk measurable_id)
  exact integral_map hG.aemeasurable hsm.aestronglyMeasurable

theorem ProfChar.integrable_inner [SFinite ν] [IsFiniteMeasure P] (hφ : ProfChar ν φ γ η κ C 1) (hC : 0 ≤ C)
    {G : Ω → C(PBall d ρ, ℝ)} (hG : Measurable G) (hint : Integrable (fun ω => Real.exp (C * ‖G ω‖)) P) (u : ℝ) :
    Integrable (fun ω => ∫ z, φ u (G ω) z ∂ν) P := by
  refine (hint.const_mul (C * Real.exp (-(γ * u) - η * |u|))).mono'
    ((hφ.stronglyMeasurable_integral.comp_measurable (measurable_const.prodMk hG)).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (hφ.abs_integral_le hC u (G ω)).trans_eq ?_
  ring

theorem ProfChar.stronglyMeasurable_outer [SFinite ν] [SFinite P] (hφ : ProfChar ν φ γ η κ C 1)
    {G : Ω → C(PBall d ρ, ℝ)} (hG : Measurable G) :
    StronglyMeasurable fun u : ℝ => ∫ ω, ∫ z, φ u (G ω) z ∂ν ∂P := by
  have h : StronglyMeasurable fun q : ℝ × Ω => ∫ z, φ q.1 (G q.2) z ∂ν :=
    hφ.stronglyMeasurable_integral.comp_measurable (measurable_fst.prodMk (hG.comp measurable_snd))
  exact h.integral_prod_right'

/-- **Absolute convergence of `c_φ`**: for a random profile `G` with `E e^{C‖G‖} < ∞`, the integrand
`u ↦ e^{γu} ∫∫ φ(u, g, z) ν(dz) (law G)(dg)` is integrable. -/
theorem ProfChar.integrable_cPhi_integrand [SFinite ν] [IsProbabilityMeasure P] (hφ : ProfChar ν φ γ η κ C 1)
    (hC : 0 ≤ C) (hη : 0 < η) {G : Ω → C(PBall d ρ, ℝ)} (hG : Measurable G)
    (hint : Integrable (fun ω => Real.exp (C * ‖G ω‖)) P) :
    Integrable (fun u => Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G)) := by
  simp_rw [hφ.integral_map_eq hG]
  refine ((integrable_exp_neg_mul_abs hη).const_mul (C * ∫ ω, Real.exp (C * ‖G ω‖) ∂P)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (hφ.stronglyMeasurable_outer hG).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |∫ ω, ∫ z, φ u (G ω) z ∂ν ∂P| ≤ ∫ ω, C * Real.exp (-(γ * u) - η * |u|) * Real.exp (C * ‖G ω‖) ∂P := by
    refine (abs_integral_le_integral_abs).trans (integral_mono (hφ.integrable_inner hC hG hint u).abs
      (hint.const_mul _) fun ω => ?_)
    refine (hφ.abs_integral_le hC u (G ω)).trans_eq ?_
    ring
  rw [integral_const_mul] at h1
  have h2 : Real.exp (γ * u) * (C * Real.exp (-(γ * u) - η * |u|)) = C * Real.exp (-(η * |u|)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  calc Real.exp (γ * u) * |∫ ω, ∫ z, φ u (G ω) z ∂ν ∂P|
      ≤ Real.exp (γ * u) * (C * Real.exp (-(γ * u) - η * |u|) * ∫ ω, Real.exp (C * ‖G ω‖) ∂P) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C * (∫ ω, Real.exp (C * ‖G ω‖) ∂P) * Real.exp (-(η * |u|)) := by
        rw [← mul_assoc, h2]
        ring

/-- **The coupling bound**: for random profiles `G₁, G₂` on one probability space,
`|cPhi(law G₁) − cPhi(law G₂)| ≤ |2/ℓ| · C · E[‖G₁ − G₂‖^κ e^{C(‖G₁‖+‖G₂‖)}] · ∫ e^{−η|u|} du`. -/
theorem ProfChar.abs_cPhi_sub_le [SFinite ν] [IsProbabilityMeasure P] (hφ : ProfChar ν φ γ η κ C 1)
    (hC : 0 ≤ C) (hη : 0 < η) (ℓ : ℝ) {G₁ G₂ : Ω → C(PBall d ρ, ℝ)} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    (hint₁ : Integrable (fun ω => Real.exp (C * ‖G₁ ω‖)) P) (hint₂ : Integrable (fun ω => Real.exp (C * ‖G₂ ω‖)) P)
    (hK : Integrable (fun ω => ‖G₁ ω - G₂ ω‖ ^ κ * Real.exp (C * (‖G₁ ω‖ + ‖G₂ ω‖))) P) :
    |cPhi ℓ γ (P.map G₁) ν φ - cPhi ℓ γ (P.map G₂) ν φ| ≤
      |2 / ℓ| * (C * ∫ ω, ‖G₁ ω - G₂ ω‖ ^ κ * Real.exp (C * (‖G₁ ω‖ + ‖G₂ ω‖)) ∂P) *
        ∫ u, Real.exp (-(η * |u|)) := by
  set K : ℝ := ∫ ω, ‖G₁ ω - G₂ ω‖ ^ κ * Real.exp (C * (‖G₁ ω‖ + ‖G₂ ω‖)) ∂P with hKdef
  have hi₁ := hφ.integrable_cPhi_integrand hC hη hG₁ hint₁
  have hi₂ := hφ.integrable_cPhi_integrand hC hη hG₂ hint₂
  rw [cPhi, cPhi, ← mul_sub, ← integral_sub hi₁ hi₂, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  -- pointwise in `u`
  have hpt : ∀ u, |Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G₁) -
      Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G₂)| ≤ C * K * Real.exp (-(η * |u|)) := by
    intro u
    rw [hφ.integral_map_eq hG₁, hφ.integral_map_eq hG₂, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
      ← integral_sub (hφ.integrable_inner hC hG₁ hint₁ u) (hφ.integrable_inner hC hG₂ hint₂ u)]
    have h1 : |∫ ω, (∫ z, φ u (G₁ ω) z ∂ν - ∫ z, φ u (G₂ ω) z ∂ν) ∂P| ≤
        ∫ ω, C * Real.exp (-(γ * u) - η * |u|) *
          (‖G₁ ω - G₂ ω‖ ^ κ * Real.exp (C * (‖G₁ ω‖ + ‖G₂ ω‖))) ∂P := by
      refine (abs_integral_le_integral_abs).trans (integral_mono
        ((hφ.integrable_inner hC hG₁ hint₁ u).sub (hφ.integrable_inner hC hG₂ hint₂ u)).abs
        (hK.const_mul _) fun ω => ?_)
      refine (hφ.abs_integral_sub_le hC u (G₁ ω) (G₂ ω)).trans_eq ?_
      ring
    rw [integral_const_mul] at h1
    have h2 : Real.exp (γ * u) * (C * Real.exp (-(γ * u) - η * |u|)) = C * Real.exp (-(η * |u|)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    calc Real.exp (γ * u) * |∫ ω, (∫ z, φ u (G₁ ω) z ∂ν - ∫ z, φ u (G₂ ω) z ∂ν) ∂P|
        ≤ Real.exp (γ * u) * (C * Real.exp (-(γ * u) - η * |u|) * K) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * K * Real.exp (-(η * |u|)) := by
          rw [← mul_assoc, h2]
          ring
  calc |∫ u, (Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G₁) -
        Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G₂))|
      ≤ ∫ u, |Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G₁) -
        Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(P.map G₂)| := abs_integral_le_integral_abs
    _ ≤ ∫ u, C * K * Real.exp (-(η * |u|)) :=
        integral_mono (hi₁.sub hi₂).abs ((integrable_exp_neg_mul_abs hη).const_mul _) hpt
    _ = C * K * ∫ u, Real.exp (-(η * |u|)) := integral_const_mul _ _

end Abstract


/-! ## (G*4) -/

/-- `x^κ ≤ e^{κ x}` for `x ≥ 0`, `κ > 0`. -/
theorem rpow_le_exp_mul {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) : x ^ κ ≤ Real.exp (κ * x) := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, Real.zero_rpow hκ.ne', mul_zero, Real.exp_zero]
    exact zero_le_one
  · rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log x)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hκ.le)
    linarith [Real.log_le_sub_one_of_pos hpos]

/-- **(G*4)**: `|c^{[L]} − c_φ| ≤ C' e^{−κL}` for all `L ≥ 0`, where `c^{[L]} = cPhi ℓ γ (winLaw d ρ γ L) ν φ` and
`c_φ = cPhi ℓ γ (profLaw d ρ γ) ν φ` (characteristic with (12.1)–(12.2) at exponent `1`, `C ≥ 0`, `η, κ > 0`). -/
theorem ProfChar.exists_abs_cPhi_winLaw_sub_le [NeZero d] {𝒵 : Type*} [MeasurableSpace 𝒵] {ν : Measure 𝒵}
    [SFinite ν] {ρ γ η κ C : ℝ} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} (hφ : ProfChar ν φ γ η κ C 1) (hC : 0 ≤ C)
    (hη : 0 < η) (hκ : 0 < κ) (hρ : 0 < ρ) (ℓ : ℝ) :
    ∃ C' : ℝ, ∀ L : ℝ, 0 ≤ L →
      |cPhi ℓ γ (winLaw d ρ γ L) ν φ - cPhi ℓ γ (profLaw d ρ γ) ν φ| ≤ C' * Real.exp (-(κ * L)) := by
  have hW := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  set W := ConformalDimension.Field.stdWN d with hWdef
  set a : ℝ := |γ| * (kkC d * ρ ^ 2 / 2) with hadef
  have ha : 0 ≤ a := by have := kkC_nonneg (d := d); positivity
  set B : ℝ := Real.exp ((κ + 2 * C) * a) * (gsupConst d (wnsL d) (2 * (κ + C) * ρ) +
    gsupConst d (wnsL d) (4 * C * ρ)) with hBdef
  have hB : 0 ≤ B := by
    have := gsupConst_nonneg d (wnsL d) (2 * (κ + C) * ρ)
    have := gsupConst_nonneg d (wnsL d) (4 * C * ρ)
    positivity
  set I : ℝ := ∫ u, Real.exp (-(η * |u|)) with hIdef
  have hI : 0 ≤ I := integral_nonneg fun u => (Real.exp_pos _).le
  refine ⟨|2 / ℓ| * (C * B) * I, fun L hL => ?_⟩
  set G₁ := gWin stdP W ρ γ L with hG₁
  set G₂ := gStar stdP W ρ γ with hG₂
  have hm₁ : Measurable G₁ := measurable_gWin ρ γ L
  have hm₂ : Measurable G₂ := measurable_gStar ρ γ
  -- exponential moments of `‖G₁‖`, `‖G₂‖`
  have hint₁ : Integrable (fun ω => Real.exp (C * ‖G₁ ω‖)) stdP :=
    (integrable_and_integral_le_of_lintegral (Real.measurable_exp.comp (measurable_const.mul
      (continuous_norm.measurable.comp hm₁))) (fun ω => (Real.exp_pos _).le) (by
        have := gsupConst_nonneg d (wnsL d) (2 * C * ρ); positivity)
      (lintegral_exp_norm_gWin_le hW hρ γ hC hL)).1
  have hint₂ : Integrable (fun ω => Real.exp (C * ‖G₂ ω‖)) stdP :=
    (integrable_and_integral_le_of_lintegral (Real.measurable_exp.comp (measurable_const.mul
      (continuous_norm.measurable.comp hm₂))) (fun ω => (Real.exp_pos _).le) (by
        have := gsupConst_nonneg d (wnsL d) (C * ρ); positivity)
      (lintegral_exp_norm_gStar_le hW hρ γ hC)).1
  -- the coupling term
  set f : (ℕ → ℝ) → ℝ := fun ω => ‖G₁ ω - G₂ ω‖ ^ κ * Real.exp (C * (‖G₁ ω‖ + ‖G₂ ω‖)) with hfdef
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  have hfm : Measurable f :=
    ((continuous_norm.measurable.comp (hm₁.sub hm₂)).pow_const κ).mul (Real.measurable_exp.comp
      (measurable_const.mul ((continuous_norm.measurable.comp hm₁).add (continuous_norm.measurable.comp hm₂))))
  have hpt : ∀ ω, f ω ≤ Real.exp (-(κ * L)) * Real.exp ((κ + 2 * C) * a) *
      (Real.exp (2 * (κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖)) +
        Real.exp (4 * C * ‖refInf stdP W ρ ω‖)) := by
    intro ω
    set Y : ℝ := a + Real.exp L * ‖refPast stdP W ρ L ω‖ with hYdef
    have hY : 0 ≤ Y := by positivity
    have hd : ‖G₁ ω - G₂ ω‖ ≤ Real.exp (-L) * Y := by
      rw [norm_sub_rev]
      exact norm_gStar_sub_gWin_le stdP W ρ γ hL ω
    have h1 : ‖G₁ ω - G₂ ω‖ ^ κ ≤ Real.exp (-(κ * L)) * Real.exp (κ * Y) := by
      calc ‖G₁ ω - G₂ ω‖ ^ κ ≤ (Real.exp (-L) * Y) ^ κ :=
            Real.rpow_le_rpow (norm_nonneg _) hd hκ.le
        _ = Real.exp (-L) ^ κ * Y ^ κ := Real.mul_rpow (Real.exp_pos _).le hY
        _ ≤ Real.exp (-L) ^ κ * Real.exp (κ * Y) :=
            mul_le_mul_of_nonneg_left (rpow_le_exp_mul hY hκ) (Real.rpow_nonneg (Real.exp_pos _).le _)
        _ = Real.exp (-(κ * L)) * Real.exp (κ * Y) := by
            rw [← Real.exp_mul]
            congr 2
            ring
    have hn₁ : ‖G₁ ω‖ ≤ a + ‖refInf stdP W ρ ω‖ + Real.exp L * ‖refPast stdP W ρ L ω‖ := by
      have := norm_gWin_le stdP W ρ γ hL ω
      have := norm_refWin_le stdP W ρ hL ω
      linarith
    have hn₂ : ‖G₂ ω‖ ≤ a + ‖refInf stdP W ρ ω‖ := norm_gStar_le stdP W ρ γ ω
    have h2 : Real.exp (C * (‖G₁ ω‖ + ‖G₂ ω‖)) ≤
        Real.exp (C * (2 * a + 2 * ‖refInf stdP W ρ ω‖ + Real.exp L * ‖refPast stdP W ρ L ω‖)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hC)
    have h3 := exp_add_le_exp_two_mul_add ((κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖))
      (2 * C * ‖refInf stdP W ρ ω‖)
    have e : κ * Y + C * (2 * a + 2 * ‖refInf stdP W ρ ω‖ + Real.exp L * ‖refPast stdP W ρ L ω‖) =
        (κ + 2 * C) * a + ((κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖) + 2 * C * ‖refInf stdP W ρ ω‖) := by
      rw [hYdef]
      ring
    calc f ω ≤ Real.exp (-(κ * L)) * Real.exp (κ * Y) *
          Real.exp (C * (2 * a + 2 * ‖refInf stdP W ρ ω‖ + Real.exp L * ‖refPast stdP W ρ L ω‖)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-(κ * L)) * Real.exp ((κ + 2 * C) * a) *
          Real.exp ((κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖) + 2 * C * ‖refInf stdP W ρ ω‖) := by
          rw [mul_assoc, ← Real.exp_add, e, Real.exp_add]
          ring
      _ ≤ Real.exp (-(κ * L)) * Real.exp ((κ + 2 * C) * a) *
          (Real.exp (2 * ((κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖))) +
            Real.exp (2 * (2 * C * ‖refInf stdP W ρ ω‖))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Real.exp (-(κ * L)) * Real.exp ((κ + 2 * C) * a) *
          (Real.exp (2 * (κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖)) +
            Real.exp (4 * C * ‖refInf stdP W ρ ω‖)) := by ring_nf
  have hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂stdP ≤ ENNReal.ofReal (Real.exp (-(κ * L)) * B) := by
    have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * (κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul
        (continuous_norm.measurable.comp (measurable_refPast ρ L)))))
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂stdP
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(κ * L)) * Real.exp ((κ + 2 * C) * a)) *
            (ENNReal.ofReal (Real.exp (2 * (κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖))) +
              ENNReal.ofReal (Real.exp (4 * C * ‖refInf stdP W ρ ω‖))) ∂stdP := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt ω)
      _ = ENNReal.ofReal (Real.exp (-(κ * L)) * Real.exp ((κ + 2 * C) * a)) *
            (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * (κ + C) * (Real.exp L * ‖refPast stdP W ρ L ω‖))) ∂stdP +
              ∫⁻ ω, ENNReal.ofReal (Real.exp (4 * C * ‖refInf stdP W ρ ω‖)) ∂stdP) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
      _ ≤ ENNReal.ofReal (Real.exp (-(κ * L)) * Real.exp ((κ + 2 * C) * a)) *
            (ENNReal.ofReal (gsupConst d (wnsL d) (2 * (κ + C) * ρ)) +
              ENNReal.ofReal (gsupConst d (wnsL d) (4 * C * ρ))) := by
          gcongr
          · exact lintegral_exp_norm_refPast_le hW hρ (by positivity) L
          · exact lintegral_exp_norm_refInf_le hW hρ (by positivity)
      _ = ENNReal.ofReal (Real.exp (-(κ * L)) * B) := by
          rw [← ENNReal.ofReal_add (gsupConst_nonneg _ _ _) (gsupConst_nonneg _ _ _),
            ← ENNReal.ofReal_mul (by positivity), hBdef]
          congr 1
          ring
  obtain ⟨hK, hKle⟩ := integrable_and_integral_le_of_lintegral hfm hf0 (by positivity) hlint
  have h := hφ.abs_cPhi_sub_le hC hη ℓ hm₁ hm₂ hint₁ hint₂ hK
  refine h.trans ?_
  calc |2 / ℓ| * (C * ∫ ω, f ω ∂stdP) * I ≤ |2 / ℓ| * (C * (Real.exp (-(κ * L)) * B)) * I := by
        gcongr
    _ = |2 / ℓ| * (C * B) * I * Real.exp (-(κ * L)) := by ring

end MinkowskiContent.Profile
