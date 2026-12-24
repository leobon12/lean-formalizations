import ThickPoints.NhLimit
import ThickPoints.SkelX
import ThickPoints.StatementCheckKernel
import AlmostSureLFPP.StatementCheckField

/-!
# S1 and S2: the slope of the annular heights from path lengths

Both follow from L8a (`RT6.StL8a`, exponents of path lengths of the bands) and F8 (iv) (`RT1.StF8as`, oscillation of the bands). The deterministic part is `NhLimit`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist)
open scoped unitInterval ENNReal

namespace ThickPoints.Nh

variable {d : ℕ}

/-- There is a charge at every `ξ`. -/
theorem exists_isCharge (hd : 1 ≤ d) (ξ : ℝ) : ∃ q, RT6.IsCharge d ξ q := by
  obtain ⟨ϱ⟩ := AlmostSureLFPP.ST.nonempty_mollifier hd
  have h : (0 : ℝ) < 1 / (100 * √d) := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                          positivity
  exact ⟨_, ϱ, 1 / (100 * √d) / 2, half_pos h, half_lt_self h, rfl⟩

/-- There is a model, on a probability space in `Type`. -/
theorem exists_model {K : Space d → ℝ} (hK : IsBandKernel K) :
    ∃ (P : Measure (ℕ → ℝ)) (W : WhiteNoiseIndex d → (ℕ → ℝ) → ℝ) (H : ℕ → Space d → (ℕ → ℝ) → ℝ), IsProbabilityMeasure P ∧ IsWhiteNoise P W ∧ IsBandSequence P W K H := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  exact ⟨_, W, H, hW.isProbabilityMeasure, hW, hH⟩

/-- Almost surely all similar copies `x ↦ H_n(c + r x)` of the bands have small oscillation. -/
theorem ae_smallOsc (hF : RT1.StF8as) {K : Space d → ℝ} (hK : IsBandKernel K) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, ∀ (c : Space d) (r : ℝ), 0 ≤ r → SmallOsc fun n x => H n (c + r • x) ω := by
  filter_upwards [hF K hK P W H ⟨hW, hH⟩] with ω h c r hr
  refine smallOsc_of_modulus (f := fun n x => H n x ω) (fun R κ => ?_) c hr
  obtain ⟨C, hC⟩ := h R κ
  exact ⟨C, fun n x hx => (hC n x hx).2⟩

/-- `∀ᵐ`, `A_n^ξ / t_n → -q` in the shell `(c; r, 2r)`. -/
theorem ae_passageHeight (h8 : RT6.StL8a.{0}) (hd : 2 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) {K : Space d → ℝ} (hK : IsBandKernel K)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H)
    (c : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun x => H n (c + r • x) ω) (crossings d) / bandTime n) atTop (𝓝 (-q)) := by
  filter_upwards [(h8 hd hξ hq K hK P W H hW hH).1 c r hr] with ω h
  exact tendsto_passageHeight_shell (by omega) hξ (f := fun n x => H n x ω) (fun n => (hH n).continuous ω) c hr h

/-- The comparison (10.1) for the slope: `a - d/ξ ≤ -q(ξ) ≤ a`. -/
theorem bandSlope_charge (h8 : RT6.StL8a.{0}) (hF : RT1.StF8as) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a)
    {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) : a - d / ξ ≤ -q ∧ -q ≤ a := by
  obtain ⟨P, W, H, hP, hW, hH⟩ := exists_model hK
  obtain ⟨ω, h1, h2, h3⟩ := (((ae_smallOsc hF hK hW hH).and ((h8 hd hξ hq K hK P W H hW hH).2.and (ha P W H hW hH)))).exists
  have h1' : SmallOsc fun n x => H n x ω := by simpa using h1 0 1 zero_le_one
  exact bounds (by omega) hξ (fun n => (hH n).continuous ω) h1' h2 h3

/-- **S2 for one shell**: for fixed `c` and `r > 0` (every real `r`), almost surely the slope in the shell `(c; r, 2r)` is `a`, whenever the numbers `-q_k` for a sequence `ξ_k → ∞` satisfy `a - d/ξ_k ≤ -q_k ≤ a`. -/
theorem ae_slope_shell (h8 : RT6.StL8a.{0}) (hF : RT1.StF8as) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} {ξ q : ℕ → ℝ} (hξ : ∀ k, 0 < ξ k)
    (hξ' : Tendsto ξ atTop atTop) (hq : ∀ k, RT6.IsCharge d (ξ k) (q k)) (haq : ∀ k, a - d / ξ k ≤ -q k ∧ -q k ≤ a)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H)
    (c : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n (c + r • x) ω) / bandTime n) atTop (𝓝 a) := by
  filter_upwards [ae_smallOsc hF hK hW hH, ae_all_iff.2 fun k => ae_passageHeight h8 hd (hξ k) (hq k) hK hW hH c hr] with ω h1 h2
  exact tendsto_of_charges (by omega) hξ hξ' haq (G := fun n x => H n (c + r • x) ω) (fun n => ((hH n).continuous ω).comp (by fun_prop)) (h1 c r hr.le) h2

/-- **S1.** The slope exists, and `a - d/ξ ≤ -q(ξ) ≤ a`. -/
theorem main_S1 (h8 : RT6.StL8a.{0}) (hF : RT1.StF8as) : X.StS1 := by
  intro d hd K hK
  have hξ : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  have hξ' : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose q hq using fun k : ℕ => exists_isCharge (d := d) (by omega) ((k : ℝ) + 1)
  have hle : ∀ j k : ℕ, -q j ≤ -q k + d / ((k : ℝ) + 1) := by
    obtain ⟨P, W, H, hP, hW, hH⟩ := exists_model hK
    obtain ⟨ω, h1, h2⟩ := ((ae_smallOsc hF hK hW hH).and (ae_all_iff.2 fun k => (h8 hd (hξ k) (hq k) K hK P W H hW hH).2)).exists
    have h1' : SmallOsc fun n x => H n x ω := by simpa using h1 0 1 zero_le_one
    exact fun j k => charge_le (by omega) (hξ k) (hξ j) (fun n => (hH n).continuous ω) h1' (h2 k) (h2 j)
  have haq : ∀ k : ℕ, (⨆ j, -q j) - d / ((k : ℝ) + 1) ≤ -q k ∧ -q k ≤ ⨆ j, -q j := fun k =>
    ⟨sub_le_iff_le_add.2 (ciSup_le fun j => hle j k), le_ciSup (f := fun j => -q j) ⟨_, forall_mem_range.2 fun j => hle j 0⟩ k⟩
  have ha : RT4.BandSlope d K (⨆ j, -q j) := by
    intro Ω _ P W H hW hH
    filter_upwards [ae_slope_shell h8 hF hd hK hξ hξ' hq haq hW hH 0 one_pos] with ω h
    simpa [bandTime] using h
  exact ⟨_, ha, fun h1 h2 => bandSlope_charge h8 hF hd hK ha h1 h2⟩

/-- **The slope in one fixed shell** with any centre `c` and any radius `r > 0`. -/
theorem ae_slope (h8 : RT6.StL8a.{0}) (hF : RT1.StF8as) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H)
    (c : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n (c + r • x) ω) / bandTime n) atTop (𝓝 a) := by
  have hξ : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  choose q hq using fun k : ℕ => exists_isCharge (d := d) (by omega) ((k : ℝ) + 1)
  exact ae_slope_shell h8 hF hd hK hξ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) hq (fun k => bandSlope_charge h8 hF hd hK ha (hξ k) (hq k)) hW hH c hr

/-- **S2.** Almost surely the slope is `a` for all dyadic annuli with rational centre. -/
theorem main_S2 (h8 : RT6.StL8a.{0}) (hF : RT1.StF8as) : X.StS2 := by
  intro d K a hd hK ha Ω _ P W H hW hH
  have hc : {q : Space d | ∀ i, ∃ c : ℚ, q i = c}.Countable := by
    refine (countable_range fun v : Fin d → ℚ => (WithLp.toLp 2 fun i => (v i : ℝ) : Space d)).mono fun q hq => ?_
    choose v hv using hq
    exact ⟨v, by ext i; simp [hv i]⟩
  refine ae_all_iff.2 fun m => ?_
  filter_upwards [(ae_ball_iff hc).2 fun q _ => ae_slope h8 hF hd hK ha hW hH q (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ m by positivity)] with ω h q hq
  exact h q hq

/-- L8b, which is contained in S1. -/
theorem main_L8b (h8 : RT6.StL8a.{0}) (hF : RT1.StF8as) : RT6.StL8b := fun hd _ _ _ hξ hq _ hK ha => bandSlope_charge h8 hF hd hK ha hξ hq

end ThickPoints.Nh
