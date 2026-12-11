import MinkowskiContent.Cube.Limit

/-!
# Cube assembly (packet MA-6): `c_ρ ≥ 0` and (13.5) through all radii

* `volume_cube'`: `|cube a s| = s^d`;
* `cRho_nonneg` (**A13.7, sign part**): `c_ρ ≥ 0` (the averages are `≥ 0` and `P(∫ w dM_X > 0) > 0`);
* `tendsto_of_seq_antitone`: monotone interpolation from `ε_j = e^{−ξ√j}` to all `ε ↓ 0` (`ε_j/ε_{j+1} → 1`);
* `ae_tendsto_average` (**(13.5)**): a.s. `ε^Δ ∫_{Z₀} N̄_ε(cube z L) dz → c_ρ ∫_{Z₀} M_X(cube z L) dz` (`ℝ≥0∞`,
  `Δ = γ/ξ`, all radii).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Chaos (IsParam chaosMeasure)

variable {d : ℕ}

theorem volume_cube' (a : Fin d → ℝ) (s : ℝ) : volume (cube a s) = ENNReal.ofReal s ^ d := by
  have e : cube a s = (fun z : Rd d => z.ofLp) ⁻¹' (univ.pi fun i => Icc (a i) (a i + s)) := by
    ext z; simp only [cube, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, mem_Icc, true_imp_iff]
  rw [e, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet,
    Set.pi_univ_Icc (fun i => a i) (fun i => a i + s), Real.volume_Icc_pi]
  simp

theorem volume_cube_ne_top (a : Fin d → ℝ) (s : ℝ) : volume (cube a s) ≠ ⊤ :=
  (Scale.isCompact_cube a s).measure_lt_top.ne

theorem lintegral_wlim_volume_pos (L : ℝ) (hL : 0 < L) (b : Fin d → ℝ) {η : ℝ} (hη : 0 < η) :
    0 < ∫⁻ x, ENNReal.ofReal (wlim L b η x) := by
  rw [lintegral_wlim_eq]
  simp only [volume_cube' _ L]
  rw [setLIntegral_const, volume_cube' _ η]
  positivity

theorem lintegral_wlim_lt_top (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] (L : ℝ) (b : Fin d → ℝ) {η : ℝ}
    (hη : η ≤ 1) : ∫⁻ x, ENNReal.ofReal (wlim L b η x) ∂μ < ⊤ := by
  have hK : IsCompact (cube b (η + L)) := Scale.isCompact_cube _ _
  calc ∫⁻ x, ENNReal.ofReal (wlim L b η x) ∂μ ≤ ∫⁻ x, (cube b (η + L)).indicator 1 x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ cube b (η + L)
        · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one]; exact wlim_le_one L b hη x
        · rw [wlim_eq_zero hx, ENNReal.ofReal_zero]; exact zero_le
    _ = μ (cube b (η + L)) := lintegral_indicator_one hK.isClosed.measurableSet
    _ < ⊤ := hK.measure_lt_top

theorem integrable_wlim (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] (L : ℝ) (b : Fin d → ℝ) {η : ℝ}
    (hη : η ≤ 1) : Integrable (wlim L b η) μ := by
  refine ⟨(continuous_wlim L b η).aestronglyMeasurable, ?_⟩
  show ∫⁻ x, ‖wlim L b η x‖ₑ ∂μ < ⊤
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (wlim_nonneg L b η _)]
  exact lintegral_wlim_lt_top μ L b hη

theorem ofReal_integral_wlim (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] (L : ℝ) (b : Fin d → ℝ) {η : ℝ}
    (hη : η ≤ 1) : ENNReal.ofReal (∫ x, wlim L b η x ∂μ) = ∫⁻ z in cube b η, μ (cube (fun i => z i) L) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_wlim μ L b hη)
    (Eventually.of_forall fun x => wlim_nonneg L b η x), lintegral_wlim_eq]

/-! ## Monotone interpolation -/

theorem tendsto_sqrt_succ_sub_sqrt : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) atTop (𝓝 0) := by
  have h : ∀ k : ℕ, Real.sqrt ((k : ℝ) + 1) - Real.sqrt k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := fun k => by
    have h1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : Real.sqrt k ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) by positivity)
    rw [le_div_iff₀ h1]
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have h0 : ∀ k : ℕ, 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt k := fun k =>
    sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  refine squeeze_zero h0 h ?_
  have : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine (this.inv_tendsto_atTop).congr' (Eventually.of_forall fun k => ?_)
  simp [one_div]

/-- **Monotone interpolation**: an antitone `F` with `e^{−ξΔ√j} F(e^{−ξ√j}) → ℓ` satisfies `ε^Δ F(ε) → ℓ` as
`ε ↓ 0`. -/
theorem tendsto_of_seq_antitone {F : ℝ → ℝ≥0∞} (hF : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' → F ε' ≤ F ε) {ξ Δ : ℝ}
    (hξ : 0 < ξ) (hΔ : 0 < Δ) {ℓ : ℝ≥0∞}
    (h : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(ξ * Δ * Real.sqrt j))) * F (Real.exp (-(ξ * Real.sqrt j))))
      atTop (𝓝 ℓ)) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * F ε) (𝓝[>] 0) (𝓝 ℓ) := by
  set a : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (-(ξ * Δ * Real.sqrt j))) * F (Real.exp (-(ξ * Real.sqrt j)))
  let T : ℝ → ℝ := fun ε => -Real.log ε / ξ
  let J : ℝ → ℕ := fun ε => ⌊T ε ^ 2⌋₊
  have hT : Tendsto T (𝓝[>] 0) atTop := by
    exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hξ
  have hJ : Tendsto J (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp hT)
  have hgap := tendsto_sqrt_succ_sub_sqrt.comp hJ
  have hfac : ∀ c : ℝ, Tendsto (fun ε => ENNReal.ofReal (Real.exp (c * (Real.sqrt ((J ε : ℝ) + 1) - Real.sqrt (J ε)))))
      (𝓝[>] 0) (𝓝 1) := fun c => by
    have h1 : Tendsto (fun ε => Real.exp (c * (Real.sqrt ((J ε : ℝ) + 1) - Real.sqrt (J ε)))) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun ε => c * (Real.sqrt ((J ε : ℝ) + 1) - Real.sqrt (J ε))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hgap.const_mul c
      have := (Real.continuous_exp.tendsto 0).comp h0
      rw [Real.exp_zero] at this
      exact this
    have h2 := ENNReal.tendsto_ofReal h1
    simpa using h2
  have hup := ENNReal.Tendsto.mul (hfac (ξ * Δ)) (Or.inl one_ne_zero) ((h.comp (tendsto_add_atTop_nat 1)).comp hJ)
    (Or.inr ENNReal.one_ne_top)
  have hlow := ENNReal.Tendsto.mul (hfac (-(ξ * Δ))) (Or.inl one_ne_zero) (h.comp hJ) (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hup hlow
  -- the sandwich on `(0, 1)`
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < T ε := by
    filter_upwards [self_mem_nhdsWithin, hT.eventually (eventually_gt_atTop 0)] with ε h1 h2 using ⟨h1, h2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hev] with ε ⟨hε, hTε⟩
    set j := J ε
    have hj1 : Real.sqrt j ≤ T ε := by
      rw [← Real.sqrt_sq hTε.le]; exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
    have hj2 : T ε < Real.sqrt ((j : ℝ) + 1) := by
      rw [← Real.sqrt_sq hTε.le]; exact Real.sqrt_lt_sqrt (by positivity) (Nat.lt_floor_add_one _)
    have hlog : Real.log ε = -(ξ * T ε) := by simp only [T]; field_simp
    have hεT : ε = Real.exp (-(ξ * T ε)) := by rw [← hlog, Real.exp_log hε]
    have hεΔ : ε ^ Δ = Real.exp (-(ξ * Δ * T ε)) := by
      rw [Real.rpow_def_of_pos hε, hlog]; ring_nf
    simp only [Function.comp, a]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul ?_ (hF _ _ hε ?_) zero_le zero_le
    · rw [hεΔ]; refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      nlinarith [mul_pos hξ hΔ]
    · have : Real.exp (-(ξ * T ε)) ≤ Real.exp (-(ξ * Real.sqrt j)) := Real.exp_le_exp.2 (by nlinarith)
      rwa [← hεT] at this
  · filter_upwards [hev] with ε ⟨hε, hTε⟩
    set j := J ε
    have hj1 : Real.sqrt j ≤ T ε := by
      rw [← Real.sqrt_sq hTε.le]; exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
    have hj2 : T ε < Real.sqrt ((j : ℝ) + 1) := by
      rw [← Real.sqrt_sq hTε.le]; exact Real.sqrt_lt_sqrt (by positivity) (Nat.lt_floor_add_one _)
    have hlog : Real.log ε = -(ξ * T ε) := by simp only [T]; field_simp
    have hεT : ε = Real.exp (-(ξ * T ε)) := by rw [← hlog, Real.exp_log hε]
    have hεΔ : ε ^ Δ = Real.exp (-(ξ * Δ * T ε)) := by
      rw [Real.rpow_def_of_pos hε, hlog]; ring_nf
    simp only [Function.comp, a]
    have hsq : Real.sqrt ((j + 1 : ℕ) : ℝ) = Real.sqrt ((j : ℝ) + 1) := by push_cast; rfl
    rw [hsq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul ?_ (hF _ _ (Real.exp_pos _) ?_) zero_le zero_le
    · rw [hεΔ]; refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      nlinarith [mul_pos hξ hΔ]
    · have : Real.exp (-(ξ * Real.sqrt ((j : ℝ) + 1))) ≤ Real.exp (-(ξ * T ε)) :=
        Real.exp_le_exp.2 (by nlinarith)
      rwa [← hεT] at this

/-! ## `c_ρ ≥ 0` and (13.5) through all radii -/

theorem vbar_nonneg {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength)
    (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : 0 ≤ vbar ρ D a s ε := by
  have h := ENNReal.toReal_mono (scount_lt_top hρ hD a hs hε).ne (one_le_scount hρ D a hs.le ε)
  rw [ENNReal.toReal_one] at h
  unfold vbar; linarith

theorem scount_eq_ofReal {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength)
    (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    scount ρ D a s ε = ENNReal.ofReal (vbar ρ D a s ε + 1) := by
  rw [vbar, sub_add_cancel, ENNReal.ofReal_toReal (scount_lt_top hρ hD a hs hε).ne]

section Prob

variable [NeZero d] {ξ Q γ δ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **`c_ρ ≥ 0`** (blueprint A §A13.7). -/
theorem cRho_nonneg (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (hp : IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m) (hOcc : BOccStatement d γ δ Q (profR d))
    (hToll : BTollStatement d ξ γ D m) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) :
    0 ≤ cRho ξ γ δ D ρ m := by
  have := hW.isProbabilityMeasure
  have h := ae_tendsto_vbar_seq hd hξ hD hW hp hm hOcc hToll hρ (L := 1) one_pos le_rfl (0 : Fin d → ℝ)
    one_pos le_rfl
  have hlen := Field.ae_isLength_fieldX hD hW
  have hg : Measurable fun x : Rd d => ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) :=
    (continuous_wlim _ _ _).measurable.ennreal_ofReal
  have hpos := Chaos.measure_lintegral_chaosMeasure_pos hW hp hg (lintegral_wlim_volume_pos 1 one_pos 0 one_pos)
  obtain ⟨ω, hω1, hω2, hω3⟩ : ∃ ω, 0 < ∫⁻ x, ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) ∂(chaosMeasure P W γ ω) ∧
      ((∀ j : ℕ, Integrable (fun z : Rd d => vbar ρ (D (fieldX P W ω)) (fun i => z i) 1
        (Real.exp (-(ξ * Real.sqrt j)))) (volume.restrict (cube 0 1))) ∧
      Tendsto (fun j : ℕ => Real.exp (-(γ * Real.sqrt j)) *
        ∫ z in cube 0 1, vbar ρ (D (fieldX P W ω)) (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j))))
      atTop (𝓝 (cRho ξ γ δ D ρ m * ∫ x, wlim 1 0 1 x ∂(chaosMeasure P W γ ω)))) ∧
      (D (fieldX P W ω)).IsLength := by
    by_contra hc
    push Not at hc
    have h0 : P {ω | 0 < ∫⁻ x, ENNReal.ofReal (wlim 1 (0 : Fin d → ℝ) 1 x) ∂(chaosMeasure P W γ ω)} = 0 :=
      measure_mono_null (fun ω hω => fun hgood => hc ω hω hgood.1 hgood.2) (ae_iff.1 (h.and hlen))
    exact hpos.ne' h0
  have hnn : ∀ j : ℕ, 0 ≤ Real.exp (-(γ * Real.sqrt j)) *
      ∫ z in cube 0 1, vbar ρ (D (fieldX P W ω)) (fun i => z i) 1 (Real.exp (-(ξ * Real.sqrt j))) := fun j =>
    mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg (Scale.isCompact_cube _ _).isClosed.measurableSet
      fun z _ => vbar_nonneg hρ hω3 _ one_pos (Real.exp_pos _))
  have hlimnn := ge_of_tendsto' hω2.2 hnn
  have hI : 0 < ∫ x, wlim 1 (0 : Fin d → ℝ) 1 x ∂(chaosMeasure P W γ ω) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => wlim_nonneg 1 0 1 x)
      (continuous_wlim _ _ _).aestronglyMeasurable]
    exact ENNReal.toReal_pos hω1.ne' (lintegral_wlim_lt_top _ 1 0 le_rfl).ne
  exact (mul_nonneg_iff_of_pos_right hI).1 hlimnn

/-- **(13.5)**: a.s., `ε^Δ ∫_{Z₀} N̄_ε(cube z L) dz → c_ρ ∫_{Z₀} M_X(cube z L) dz` as `ε ↓ 0` (`Δ = γ/ξ`). -/
theorem ae_tendsto_average (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (hp : IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m) (hOcc : BOccStatement d γ δ Q (profR d))
    (hToll : BTollStatement d ξ γ D m) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (b : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
        ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (cRho ξ γ δ D ρ m) * ∫⁻ z in cube b η, chaosMeasure P W γ ω (cube (fun i => z i) L))) := by
  have hc := cRho_nonneg hd hξ hD hW hp hm hOcc hToll hρ
  have hγ := hp.γ_pos
  filter_upwards [ae_tendsto_vbar_seq hd hξ hD hW hp hm hOcc hToll hρ hL hL1 b hη hη1,
    Field.ae_isLength_fieldX hD hW] with ω ⟨hint, hlim⟩ hlen
  have hanti : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' →
      ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε' ≤
        ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε :=
    fun ε ε' _ hεε' => lintegral_mono fun z => scount_anti hρ _ _ _ hεε'
  refine tendsto_of_seq_antitone (F := fun ε => ∫⁻ z in cube b η, scount ρ (D (fieldX P W ω)) (fun i => z i) L ε)
    hanti hξ (div_pos hγ hξ) ?_
  have hZ : volume (cube b η) ≠ ⊤ := volume_cube_ne_top b η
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
      (fun z _ => scount_eq_ofReal hρ hlen _ hL (Real.exp_pos _)),
      ← ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun z => by
        have := vbar_nonneg hρ hlen (fun i => z i) hL (Real.exp_pos (-(ξ * Real.sqrt j)))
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
  rw [zero_mul, add_zero, ENNReal.ofReal_mul hc, ofReal_integral_wlim _ L b hη1] at h2
  exact h2

end Prob

end MinkowskiContent.Cube
