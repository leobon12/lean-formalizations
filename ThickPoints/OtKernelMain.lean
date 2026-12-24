import ThickPoints.OtKernel
import ThickPoints.OtFinal
import ThickPoints.OfUniv
import ThickPoints.OjSlope
import ThickPoints.NfMain
import ThickPoints.OmMain

/-!
# Corollary 9.1 for every kernel of Section 2, and the field of the bands

`main_endpoint_strengths_kernel`, `main_endpoint_strengths_fixed_kernel`, `main_exists_field_of_bands_kernel`: the theorems of `Proofs.lean` without `main_`, on probability spaces in every universe. No hypotheses besides those of the statements.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Ot

variable {d : ℕ}

/-- `α_c(d)` is positive and is the slope of the bands of every kernel, `d ≥ 3`. -/
theorem alphaC_slope_kernel (hd : 3 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) : 0 < alphaC d ∧ RT4.BandSlope d K (alphaC d) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s1, g, p, -, -⟩ := suppliers Nf.main_F9b Om.main_G10
  obtain ⟨h0, h⟩ := alphaC_slope s1 g p hd
  exact ⟨h0, Oj.main_P15 s1 (ballKernel d) K _ (by omega) ST.isBandKernel_ballKernel hK h⟩

/-- Almost surely the bands of `K` are good with slope `α_c(d)` and have the upper bound by annuli; every universe. -/
theorem ae_good_upper (hd : 3 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P, RT4.GoodBands (fun n z => H n z ω) (alphaC d) ∧ Upper (fun n z => H n z ω) (alphaC d) := by
  obtain ⟨-, hsl⟩ := alphaC_slope_kernel hd hK
  obtain ⟨s1, g, p, s2, -⟩ := suppliers Nf.main_F9b Om.main_G10
  refine Of.ae_every_universe (K := K) (Φ := fun f => RT4.GoodBands f (alphaC d) ∧ Upper f (alphaC d)) (fun P W H hW hH => ?_) P W H hW hH
  filter_upwards [Os.aeGood s1 g p Od.main_E6b Nf.main_F9b hd hK P W H hW hH, s2 K _ (by omega) hK hsl P W H hW hH] with ω hg hω
  refine ⟨hg, Os.main_D18a (by omega) (fun n z => H n z ω) _ hg.cont fun c s hs η hη => ?_⟩
  refine annular_of_dyadic (by omega) (H := fun n z => H n z ω) hg.cont (fun m q hq => ?_) _ (fun i => ⟨c i, rfl⟩) (Rat.cast_pos.2 hs)
  filter_upwards [(hω m q hq).eventually_lt_const (show alphaC d < alphaC d + η by linarith), Lh.tendsto_bandTime.eventually_gt_atTop 0] with n h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le

/-- **D11a for every kernel**: a fixed point has slope zero. -/
theorem ae_slope_zero {K : Space d → ℝ} (hK : IsBandKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) (x : Space d) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => H n x ω / bandTime n) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  choose v hv using fun n => Oo.hasLaw_isBand hW (hH n) x
  have h1 : ∀ n : ℕ, (v n : ℝ) = n * Real.log 2 := fun n => by
    have e := ST.covariance_isBand hK hW (hH n) x x
    rw [ProbabilityTheory.covariance_self (hv n).aemeasurable, (hv n).variance_eq, ProbabilityTheory.variance_id_gaussianReal, ST.bandCov_self hK (Nat.cast_nonneg n), sub_zero] at e
    exact e
  exact Oo.ae_tendsto_of_variance hv le_rfl fun n => by rw [h1, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Corollary 9.1, (9.1), for every admissible `K`.** -/
theorem main_endpoint_strengths_kernel (hd : 3 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeightK K β x y U j (fun z => H j z ω) / bandTime j : ℝ) : EReal)) atTop =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))) ∧
      ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z ω + β * insertionK K j x y z) γ =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β)) := by
  filter_upwards [ae_good_upper hd hK hW hH] with ω ⟨hg, hup⟩ U hU hUc x hx y hy hxy
  obtain ⟨h1, γ, hγ, -, h2⟩ := exists_curve_kernel (by omega) hK hg hup hU hUc hx hy hxy
  exact ⟨h1, γ, hγ, h2⟩

/-- **Corollary 9.1, (9.2), for every admissible `K`.** -/
theorem main_endpoint_strengths_fixed_kernel (hd : 3 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) {x y : Space d} (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, ∀ U : Set (Space d), IsOpen U → IsConnected U → x ∈ U → y ∈ U →
      Tendsto (fun j : ℕ => insertedHeightK K β x y U j (fun z => H j z ω) / bandTime j) atTop (𝓝 (min (alphaC d) β)) := by
  filter_upwards [ae_good_upper hd hK hW hH, ae_slope_zero hK hW hH x, ae_slope_zero hK hW hH y] with ω ⟨hg, hup⟩ h0x h0y β U hU hUc hx hy
  exact tendsto_fixed_kernel (by omega) hK (alphaC_slope_kernel hd hK).1 hg hup hU hUc hx hy hxy h0x h0y β

/-- **The `ℓ` of Corollary 9.1 is the `ℓ` of page 2** (Lemma 2.2), for every admissible `K`. -/
theorem main_exists_field_of_bands_kernel (hd : 2 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ x, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) x := by
  obtain ⟨h, hh, H1⟩ := Nf.exists_field_band hK (by omega : 1 ≤ d) AffineIsometry.id ⟨hW, hH⟩
  have H2 : ∀ᵐ ω ∂P, ∀ R : ℝ, ∃ C : ℝ, ∀ (n : ℕ) (x : Space d), ‖x‖ ≤ R → |H n x ω| ≤ C * (n + 1) :=
    Of.ae_every_universe (K := K) (Φ := fun f => ∀ R : ℝ, ∃ C : ℝ, ∀ (n : ℕ) (x : Space d), ‖x‖ ≤ R → |f n x| ≤ C * (n + 1)) (fun P W H hW hH => by
      filter_upwards [Nc.main_F8as K hK P W H ⟨hW, hH⟩] with ω hω R
      obtain ⟨R', hR'⟩ := exists_nat_ge R
      obtain ⟨C, hC⟩ := hω R' 0
      exact ⟨C, fun n x hx => (hC n x (hx.trans hR')).1⟩) P W H hW hH
  refine ⟨h, hh, fun ρ => ?_⟩
  filter_upwards [H1 ρ, H2] with ω h1 h2 x
  refine Pi.slope_eq_lowSlope (c := 0) (H := fun n z => H n z ω) (fun R => ?_) h2 x
  obtain ⟨B, -, hB⟩ := h1 R 2⁻¹ 1 (by norm_num)
  refine ⟨fun n => B * √((n : ℝ) + 1), Nf.tendsto_sqrt_div B, 0, fun n _ ε e1 e2 x hx => ?_⟩
  rw [sub_zero]
  exact hB n ε x x hx (by simp) ⟨by rwa [← pow_succ'], by rwa [one_mul]⟩

/-! ### The steps D18, D18c, without hypotheses -/

/-- D18. -/
theorem thm_D18 : RT5.StD18 := D18_of Nf.main_F9b Om.main_G10

/-- D18c. -/
theorem thm_D18c : RT5.StD18c := D18c_of Nf.main_F9b Om.main_G10

end ThickPoints.Ot
