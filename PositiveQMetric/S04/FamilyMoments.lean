import PositiveQMetric.S04.PointMomentsUniform
import PositiveQMetric.S04.SharpMoments

/-!
# SV-04.15 uniformly over buffered families, both models

Lemma 4.5, (4.10), paper pp. 21–22, source text lines 1113–1172; blueprint SV-04.15 ("For a
family, all route/tube/core constants were chosen from its common quantitative data, so the
bound is uniform"). The moment-root bound (4.10) holds with one constant for all buffered
point geometries with a common working radius `R`, clearance `β` and Euclidean-distance
bound `L` (open domain, connected buffer), in the convolution model
(`point_moment_root_source_uniform`) and in the sharp model
(`point_moment_root_sharp_uniform`), with no named input.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLQGMetric
open HigherDimLQGMetric.DGZ (IsDyadicRealization)

namespace PositiveQMetric

section Uniform

variable {d : ℕ} [NeZero d]

/-- SV-04.15 for F-0's convolution field, uniformly over geometries with common `R, β, L`. -/
theorem point_moment_upper_source_uniform (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) {R β L : ℝ} (hR : 0 < R) (hβ : 0 < β) (hL : 0 ≤ L) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * (1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ ^ 2 →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ G : BufferedPointGeometry d, G.R = R → G.β = β →
        IsPreconnected G.V → lfppDistOn ξ (fun _ => (0 : ℝ)) G.U G.x G.y ≤ L → ∀ n : ℕ,
        ∫⁻ ω, weightedDistanceIn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y ^ p ∂P ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (p * (upperPointExponent P
            (fun k => sourceStationary ρ Fd k) ξ q + δ) * n)) := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨q₀, hq₀, hq₀1, h⟩ := point_moment_upper_of_mesh_uniform hd P hW K
    (H := sourceSharp Hs fun k => (hH k).continuous) (X := sourceStationary ρ Fd)
    (F := sourceFine ρ Fd Hs fun k => (hH k).continuous)
    (measurable_sourceStationary ρ hF.measurable) hRρ hρ (fun k => hH k)
    (e21LocalSupMomentInput_holds hW K ρ hF (fun k => hH k))
    (e21TerminalGlobalSupInput_holds hW K ρ hF) hξ hR hβ hL
    (good_mesh_event_unconditional hd hW K hF ρ hH hK hRρ hρ 0 R)
  exact ⟨q₀, hq₀, hq₀1, fun q hq hq1 =>
    h q hq hq1 (pointQuantile_normalized_bdd_source hd hW K hF ρ hξ (hq₀.trans hq) hq1)⟩

/-- SV-04.15, real moment-root form, convolution model, uniform over geometries. -/
theorem point_moment_root_source_uniform (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) {R β L : ℝ} (hR : 0 < R) (hβ : 0 < β) (hL : 0 ≤ L) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ) / ξ →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ G : BufferedPointGeometry d, G.R = R → G.β = β →
        IsPreconnected G.V → IsOpen G.U → lfppDistOn ξ (fun _ => (0 : ℝ)) G.U G.x G.y ≤ L →
        ∀ n : ℕ,
        Integrable (fun ω =>
          (lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y) ^ p) P ∧
        (∫ ω, (lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y) ^ p ∂P) ^ (1 / p) ≤
          C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P
            (fun k => sourceStationary ρ Fd k) ξ q) / ξ) - δ) * (n : ℝ)) := by
  obtain ⟨q₀, hq₀, hq₀1, h⟩ :=
    point_moment_upper_source_uniform hd hW K hF ρ hH hK hRρ hρ hξ hR hβ hL
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγ p hp hpQ δ hδ => ?_⟩
  set γ := upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q with hγdef
  have hpQ' : p < 2 * (1 + γ) / ξ ^ 2 := by
    have he : 2 * ((1 + γ) / ξ) / ξ = 2 * (1 + γ) / ξ ^ 2 := by field_simp
    rwa [he] at hpQ
  obtain ⟨C₁, hC₁, hb⟩ := h q hq hq1 hγ p hp hpQ' δ hδ
  refine ⟨C₁ ^ (1 / p), Real.rpow_pos_of_pos hC₁ _, fun G hGR hGβ hGc hGU hGL n => ?_⟩
  have hVU : G.V ⊆ G.U := fun w hw => G.buffer w hw (fun i => by simp [G.β_pos.le])
  have hj : PcwJoined G.U G.x G.y :=
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected G.isOpen_V hGc G.x_mem_V
      G.y_mem_V).mono hVU
  have hDm : Measurable fun ω => lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y :=
    (measurable_lfppDistOn_continuousMap hGU ξ G.x G.y).comp
      (measurable_sourceStationary ρ hF.measurable n)
  have hK0 : 0 ≤ C₁ * (2 : ℝ) ^ (p * (γ + δ) * n) := by positivity
  have hlin : ∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y) ^ p
      ∂P ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (p * (γ + δ) * n)) := by
    refine le_trans (le_of_eq ?_) (hb G hGR hGβ hGc hGL n)
    apply lintegral_congr
    intro ω
    rw [weightedDistanceIn_eq_ofReal ξ (sourceStationary ρ Fd n ω).continuous hj]
  obtain ⟨hint, hroot⟩ := moment_root_of_lintegral_le hDm
    (fun ω => lfppDistOn_nonneg _ _ _ _ _) hp hK0 hlin
  refine ⟨hint, hroot.trans (le_of_eq ?_)⟩
  have he : -(1 - ξ * ((1 + γ) / ξ) - δ) * (n : ℝ) = p * (γ + δ) * n * (1 / p) := by
    field_simp
    ring
  rw [he, Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- SV-04.15, real moment-root form, sharp model, uniform over geometries. -/
theorem point_moment_root_sharp_uniform (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d) (ρ : Mollifier d)
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {ξ : ℝ} (hξ : 0 < ξ) {R β L : ℝ} (hR : 0 < R) (hβ : 0 < β) (hL : 0 ≤ L) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * ((1 + upperPointExponent P
          (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) / ξ →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ G : BufferedPointGeometry d, G.R = R → G.β = β →
        IsPreconnected G.V → IsOpen G.U → lfppDistOn ξ (fun _ => (0 : ℝ)) G.U G.x G.y ≤ L →
        ∀ n : ℕ,
        Integrable (fun ω => (lfppDistOn ξ
          (sharpPointField Y (dyadicRealization_continuous hY) n ω) G.U G.x G.y) ^ p) P ∧
        (∫ ω, (lfppDistOn ξ (sharpPointField Y (dyadicRealization_continuous hY) n ω)
          G.U G.x G.y) ^ p ∂P) ^ (1 / p) ≤
          C * (2 : ℝ) ^ (-(1 - ξ * ((1 + upperPointExponent P
            (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) - δ) * (n : ℝ)) := by
  have hW := hY.whiteNoise
  haveI := hW.isProbabilityMeasure
  obtain ⟨Fd, g, hF, -, hg, hpre, hh⟩ := exists_source_field (by omega) hW K
  have hmeas : Measurable (spherePinnedField Fd g) := hh.1.measurable
  choose Hs hHs using fun t : ℝ≥0 => exists_sharpVersion hW K t
  obtain ⟨RK, hRK, hRKb⟩ := K.2.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  have hK : ∀ v, RK + 1 ≤ ‖v‖ → K.1 v = 0 := fun v hv => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hRKb v hmem
    linarith
  obtain ⟨Rρ, hRρ, hRρb⟩ := ρ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  have hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ := fun v hv => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hRρb v hv
  obtain ⟨q₀, hq₀, hq₀1, hconv⟩ :=
    point_moment_upper_source_uniform hd hW K hF ρ hHs hK hRρ.le hρ hξ hR hβ hL
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγS p hp hpQ δ hδ => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq
  have hγ := sharp_upperPointExponent_eq_conv hd K ρ hY hF hg hpre hmeas hξ hq0 hq1
  rw [hγ] at hγS hpQ ⊢
  set γ := upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q with hγdef
  set Xs := sharpPointField Y (dyadicRealization_continuous hY) with hXs
  -- exponents
  set pmax := 2 * (1 + γ) / ξ ^ 2 with hpmax_def
  have hpmax : p < pmax := by
    have he : 2 * ((1 + γ) / ξ) / ξ = pmax := by rw [hpmax_def]; field_simp
    rwa [he] at hpQ
  set p' := (p + pmax) / 2 with hp'_def
  have hpp' : p < p' := by rw [hp'_def]; linarith
  have hp'max : p' < pmax := by rw [hp'_def]; linarith
  have hp'0 : 0 < p' := hp.trans hpp'
  set r' := p' / p with hr'_def
  have hr' : 1 < r' := by rw [hr'_def, one_lt_div hp]; exact hpp'
  set r := Real.conjExponent r' with hr_def
  have hconj : r.HolderConjugate r' := (Real.HolderConjugate.conjExponent hr').symm
  have hr0 : 0 < r := hconj.pos
  have hr'0 : 0 < r' := by linarith
  have hpr' : p * r' = p' := by rw [hr'_def]; field_simp
  obtain ⟨C₂, hC₂, hX⟩ := hconv q hq hq1 hγS p' hp'0
    (by rw [← hpmax_def]; exact hp'max) (δ / 2) (by positivity)
  obtain ⟨C₁, hC₁, hS⟩ := sharp_stationary_sup_diff_exp_moment K ρ hR.le
    (u := p * r * ξ) (by positivity) (ε := p * r * δ / 2) (by positivity)
  refine ⟨(C₁ ^ (1 / r) * C₂ ^ (1 / r')) ^ (1 / p), by positivity,
    fun G hGR hGβ hGc hGU hGL n => ?_⟩
  subst hGR
  -- the three random variables
  let DS : Ω → ℝ := fun ω => lfppDistOn ξ (Xs n ω) G.U G.x G.y
  let DX : Ω → ℝ := fun ω => lfppDistOn ξ (sourceStationary ρ Fd n ω) G.U G.x G.y
  let S : Ω → ℝ := fun ω => ⨆ z : Osc.box (0 : Space d) G.R,
    |Y n z ω - stationaryField ρ (n : ℝ≥0) (Fd ω) z|
  have hXsm : Measurable (Xs n) :=
    measurable_contField (fun ω => (hY.band n).continuous ω) (hY.band n).measurable
  have hDSm : Measurable DS :=
    (measurable_lfppDistOn_continuousMap hGU ξ G.x G.y).comp hXsm
  have hDXm : Measurable DX :=
    (measurable_lfppDistOn_continuousMap hGU ξ G.x G.y).comp
      (measurable_sourceStationary ρ hF.measurable n)
  have hSm : Measurable S := by
    let f : Ω → C(Space d, ℝ) := fun ω =>
      ⟨fun z => |Y n z ω - stationaryField ρ (n : ℝ≥0) (Fd ω) z|,
        (((hY.band n).continuous ω).sub (continuous_stationaryField ρ _ _)).abs⟩
    exact measurable_iSup_box f (fun z => (((hY.band n).measurable z).sub
      ((measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const))).abs)
      0 G.R_pos.le
  have hDS0 : ∀ ω, 0 ≤ DS ω := fun ω => lfppDistOn_nonneg _ _ _ _ _
  have hDX0 : ∀ ω, 0 ≤ DX ω := fun ω => lfppDistOn_nonneg _ _ _ _ _
  -- pathwise comparison
  have hpath : ∀ ω, DS ω ≤ Real.exp (ξ * S ω) * DX ω := fun ω =>
    lfppDistOn_le_exp_sup_diff hξ.le (Xs n ω) (sourceStationary ρ Fd n ω) G.U_sub G.x G.y
  -- joinedness converts the convolution moment bound
  have hVU : G.V ⊆ G.U := fun w hw => G.buffer w hw (fun i => by simp [G.β_pos.le])
  have hj : PcwJoined G.U G.x G.y :=
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected G.isOpen_V hGc G.x_mem_V
      G.y_mem_V).mono hVU
  have hXb : ∫⁻ ω, ENNReal.ofReal (DX ω) ^ p' ∂P ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ (p' * (γ + δ / 2) * n)) := by
    refine le_trans (le_of_eq ?_) (hX G rfl hGβ hGc hGL n)
    apply lintegral_congr
    intro ω
    rw [weightedDistanceIn_eq_ofReal ξ (sourceStationary ρ Fd n ω).continuous hj]
  -- the exponential factor
  obtain ⟨hSi, hSb⟩ := hS hW hF n (isSharpVersion_of_dyadicRealization hY n)
  have hSb' : ∫⁻ ω, ENNReal.ofReal (Real.exp (p * r * ξ * S ω)) ∂P ≤
      ENNReal.ofReal (C₁ * (2 : ℝ) ^ (p * r * δ / 2 * n)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hSi
      (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hSb
  -- Hölder
  set A : ℝ := C₁ * (2 : ℝ) ^ (p * r * δ / 2 * n) with hAdef
  set B : ℝ := C₂ * (2 : ℝ) ^ (p' * (γ + δ / 2) * n) with hBdef
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hmain : ∫⁻ ω, ENNReal.ofReal (DS ω) ^ p ∂P ≤
      ENNReal.ofReal (A ^ (1 / r) * B ^ (1 / r')) := by
    let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * S ω)) ^ p
    let g' : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (DX ω) ^ p
    have hfm : AEMeasurable f P :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (hSm.const_mul ξ))).pow_const p).aemeasurable
    have hgm : AEMeasurable g' P :=
      ((ENNReal.measurable_ofReal.comp hDXm).pow_const p).aemeasurable
    have hstep1 : ∫⁻ ω, ENNReal.ofReal (DS ω) ^ p ∂P ≤ ∫⁻ ω, (f * g') ω ∂P := by
      apply lintegral_mono
      intro ω
      simp only [Pi.mul_apply, f, g']
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpath ω)) hp.le
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hfm hgm
    have hf' : ∫⁻ ω, f ω ^ r ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (p * r * ξ * S ω)) ∂P := by
      apply lintegral_congr
      intro ω
      simp only [f]
      rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
        (by positivity), ← Real.exp_mul]
      congr 2
      ring
    have hg'' : ∫⁻ ω, g' ω ^ r' ∂P = ∫⁻ ω, ENNReal.ofReal (DX ω) ^ p' ∂P := by
      apply lintegral_congr
      intro ω
      simp only [g']
      rw [← ENNReal.rpow_mul, hpr']
    rw [hf', hg''] at hH
    calc ∫⁻ ω, ENNReal.ofReal (DS ω) ^ p ∂P ≤ ∫⁻ ω, (f * g') ω ∂P := hstep1
      _ ≤ _ := hH
      _ ≤ ENNReal.ofReal A ^ (1 / r) * ENNReal.ofReal B ^ (1 / r') := by
          gcongr
      _ = ENNReal.ofReal (A ^ (1 / r) * B ^ (1 / r')) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hA0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hB0 (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hK0 : 0 ≤ A ^ (1 / r) * B ^ (1 / r') := by positivity
  obtain ⟨hint, hroot⟩ := moment_root_of_lintegral_le hDSm hDS0 hp hK0 hmain
  refine ⟨hint, hroot.trans (le_of_eq ?_)⟩
  -- exponent bookkeeping
  have hAr : A ^ (1 / r) = C₁ ^ (1 / r) * (2 : ℝ) ^ (p * δ / 2 * n) := by
    rw [hAdef, Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 2
    field_simp
  have hBr : B ^ (1 / r') = C₂ ^ (1 / r') * (2 : ℝ) ^ (p * (γ + δ / 2) * n) := by
    rw [hBdef, Real.mul_rpow hC₂.le (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 2
    rw [← hpr']
    field_simp
  rw [hAr, hBr]
  have hprod : C₁ ^ (1 / r) * (2 : ℝ) ^ (p * δ / 2 * n) *
      (C₂ ^ (1 / r') * (2 : ℝ) ^ (p * (γ + δ / 2) * n)) =
      (C₁ ^ (1 / r) * C₂ ^ (1 / r')) * (2 : ℝ) ^ (p * (γ + δ) * n) := by
    have h2 : (2 : ℝ) ^ (p * δ / 2 * n) * (2 : ℝ) ^ (p * (γ + δ / 2) * n) =
        (2 : ℝ) ^ (p * (γ + δ) * n) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [← h2]
    ring
  rw [hprod, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
  congr 2
  field_simp
  ring

end Uniform

end PositiveQMetric

#print axioms PositiveQMetric.point_moment_upper_source_uniform
#print axioms PositiveQMetric.point_moment_root_source_uniform
#print axioms PositiveQMetric.point_moment_root_sharp_uniform
