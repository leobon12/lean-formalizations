import CriticalCase.MK.Cube.Limit

/-! # CUBE0 (δ = 0): `c_ρ ≥ 0` and (13.5) through all radii

* `cRhoCrit_nonneg` (**(13.6) sign, `eq13.6#c-rho-nonnegative`**): `c_ρ ≥ 0` (the averages are `≥ 0` and, by
  `hM.pos`, `∫ w dM > 0` with positive probability). Copy of `MinkowskiContent.Cube.cRho_nonneg` with `hM.pos` in place
  of `Chaos.measure_lintegral_chaosMeasure_pos` (`g = ofReal ∘ wlim 1 0 1`, `K = cube 0 2`, `g ≤ 1`).
* `ae_tendsto_average_crit` (**(13.5)**, all radii): a.s. `ε^Δ ∫_{Z₀} N̄_ε(cube z L) dz → c_ρ ∫_{Z₀} M(cube z L) dz`
  (`ℝ≥0∞`, `Δ = γ/ξ`). Copy of `MinkowskiContent.Cube.ae_tendsto_average`; the monotone interpolation
  `Cube.tendsto_of_seq_antitone` and the Tonelli identity `Cube.ofReal_integral_wlim` are reused, the latter with the
  instance `hM.locFin ω`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Cube (BTollStatement profR IsRadDensity vbar wlim scount)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ} [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **`c_ρ ≥ 0` at δ = 0** (blueprint A §A13.7, MK l. 2045–2046). -/
theorem cRhoCrit_nonneg (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hM : CubeChaosFacts P W γ M H)
    (hOcc : BOccAt P W γ (profR d) H) {m : ℕ} (hm : 2 ≤ m) (hToll : BTollStatement d ξ γ D m)
    (hShr : ShrinkAt P W D) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) :
    0 ≤ cRhoCrit ξ γ D ρ m := by
  have := hW.isProbabilityMeasure
  have h := ae_tendsto_vbar_seq_crit hD hW hM hOcc hm hToll hShr hρ (L := 1) one_pos le_rfl (0 : Fin d → ℝ)
    one_pos le_rfl
  have hlen := Field.ae_isLength_fieldX hD hW
  have hg : Measurable fun x : Rd d => ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) :=
    (Cube.continuous_wlim _ _ _).measurable.ennreal_ofReal
  have hpos := hM.pos (fun x : Rd d => ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x)) (cube 0 (1 + 1))
    (Scale.isCompact_cube _ _) hg (fun x => ENNReal.ofReal_le_one.2 (Cube.wlim_le_one 1 0 le_rfl x))
    (fun x hx => by rw [Cube.wlim_eq_zero hx, ENNReal.ofReal_zero])
    (Cube.lintegral_wlim_volume_pos 1 one_pos 0 one_pos)
  obtain ⟨ω, hω1, hω2, hω3⟩ : ∃ ω, 0 < ∫⁻ x, ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) ∂(M ω) ∧
      ((∀ j : ℕ, Integrable (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) 1
        (Real.exp (-(ξ * Real.sqrt j)))) (volume.restrict (cube 0 1))) ∧
      Tendsto (fun j : ℕ => Real.exp (-(γ * Real.sqrt j)) *
        ∫ z in cube 0 1, vbar ρ (D (fieldX P W ω)) (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j))))
      atTop (𝓝 (cRhoCrit ξ γ D ρ m * ∫ x, wlim 1 0 1 x ∂(M ω)))) ∧
      (D (fieldX P W ω)).IsLength := by
    by_contra hc
    push Not at hc
    have h0 : P {ω | 0 < ∫⁻ x, ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) ∂(M ω)} = 0 :=
      measure_mono_null (fun ω hω => fun hgood => hc ω hω hgood.1 hgood.2) (ae_iff.1 (h.and hlen))
    exact hpos.ne' h0
  have := hM.locFin ω
  have hnn : ∀ j : ℕ, 0 ≤ Real.exp (-(γ * Real.sqrt j)) *
      ∫ z in cube 0 1, vbar ρ (D (fieldX P W ω)) (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j))) := fun j =>
    mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg (Scale.isCompact_cube _ _).isClosed.measurableSet
      fun z _ => Cube.vbar_nonneg hρ hω3 _ one_pos (Real.exp_pos _))
  have hlimnn := ge_of_tendsto' hω2.2 hnn
  have hI : 0 < ∫ x, wlim 1 (0 : Fin d → ℝ) 1 x ∂(M ω) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Cube.wlim_nonneg 1 0 1 x)
      (Cube.continuous_wlim _ _ _).aestronglyMeasurable]
    exact ENNReal.toReal_pos hω1.ne' (Cube.lintegral_wlim_lt_top _ 1 0 le_rfl).ne
  exact (mul_nonneg_iff_of_pos_right hI).1 hlimnn

/-- **(13.5) at δ = 0**: a.s., `ε^Δ ∫_{Z₀} N̄_ε(cube z L) dz → c_ρ ∫_{Z₀} M(cube z L) dz` as `ε ↓ 0`
(`Δ = γ/ξ`). -/
theorem ae_tendsto_average_crit (hξ : 0 < ξ) (hγ : 0 < γ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ}
    (hM : CubeChaosFacts P W γ M H) (hOcc : BOccAt P W γ (profR d) H) {m : ℕ} (hm : 2 ≤ m)
    (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : IsRadDensity ρ vl vu) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (b : Fin d → ℝ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
        ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (cRhoCrit ξ γ D ρ m) * ∫⁻ z in cube b η, M ω (cube (fun i => z i) L))) := by
  have hc := cRhoCrit_nonneg hD hW hM hOcc hm hToll hShr hρ
  filter_upwards [ae_tendsto_vbar_seq_crit hD hW hM hOcc hm hToll hShr hρ hL hL1 b hη hη1,
    Field.ae_isLength_fieldX hD hW] with ω ⟨hint, hlim⟩ hlen
  have := hM.locFin ω
  have hanti : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' →
      ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε' ≤
        ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε :=
    fun ε ε' _ hεε' => lintegral_mono fun z => Cube.scount_anti hρ _ _ _ hεε'
  refine Cube.tendsto_of_seq_antitone
    (F := fun ε => ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε) hanti hξ (div_pos hγ hξ) ?_
  have hZ : volume (cube b η) ≠ ⊤ := Cube.volume_cube_ne_top b η
  have hseq : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(ξ * (γ / ξ) * Real.sqrt j))) *
      ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))) =
      ENNReal.ofReal (Real.exp (-(γ * Real.sqrt j)) *
        (∫ z in cube b η, vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j)))) +
        Real.exp (-(γ * Real.sqrt j)) * volume.real (cube b η)) := fun j => by
    have hint1 : Integrable (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) L
        (Real.exp (-(ξ * Real.sqrt j))) + 1) (volume.restrict (cube b η)) :=
      (hint j).add ((integrableOn_const_iff).2 (Or.inr hZ.lt_top))
    rw [mul_div_cancel₀ _ hξ.ne']
    rw [setLIntegral_congr_fun (Scale.isCompact_cube b η).isClosed.measurableSet
      (fun z _ => Cube.scount_eq_ofReal hρ hlen _ hL (Real.exp_pos _)),
      ← ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun z => by
        have := Cube.vbar_nonneg hρ hlen (fun i => z i) hL (Real.exp_pos (-(ξ * Real.sqrt j)))
        show (0 : ℝ) ≤ vbar ρ (D (fieldX P W ω)) (fun i => z i) L (Real.exp (-(ξ * Real.sqrt j))) + 1
        linarith),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, integral_add (hint j) ((integrableOn_const_iff).2 (Or.inr hZ.lt_top)),
      setIntegral_const, smul_eq_mul, mul_one, mul_add]
  simp only [hseq]
  have hexp : Tendsto (fun j : ℕ => Real.exp (-(γ * Real.sqrt j))) atTop (𝓝 0) := by
    have : Tendsto (fun j : ℕ => γ * Real.sqrt j) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hγ
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp this)
  have h2 := ENNReal.tendsto_ofReal (hlim.add (hexp.mul_const (volume.real (cube b η))))
  rw [zero_mul, add_zero, ENNReal.ofReal_mul hc, Cube.ofReal_integral_wlim _ L b hη1] at h2
  exact h2

end CriticalCase.MK.Crit
