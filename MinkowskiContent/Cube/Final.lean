import MinkowskiContent.Cube.Single
import MinkowskiContent.Endgame.Borel

/-!
# Cube assembly (packet MA-6): removing the smoothing (13.9) and dyadic unions (A13.10)

* `rhoSeq j`: smooth probability densities supported in `[e^{-a_j}, e^{a_j}]`, `a_j = 1/(j+1)` (normed bumps);
* `cStar ξ γ δ D m = lim_j c_{ρ_j}` (deterministic);
* `cube_content` (**A13.9**): `0 ≤ c_*`, `e^{−Δ} c_{ρ_0} ≤ c_*` (`ρ_0` is supported in `[e^{-1}, e]`, the blueprint's
  `ρ₁`), and a.s., for every cube `C` with rational corner and rational side in `(0, 1)`, `HasContent D_X Δ c_* M_X C`;
* `dyadic_content` (**A13.10**): a.s., `HasContent D_X Δ c_* M_X A` for every finite union `A` of closed dyadic cubes
  (MA-5's `hasContent_dyadicUnion_of_ratCube`; dyadic hyperplanes are `M_X`-null).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Cube

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube HasContent IsDyadicUnion dyPlane)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Chaos (IsParam chaosMeasure)

variable {d : ℕ}

/-! ## Smooth densities near `1` -/

theorem exists_radDensity {a : ℝ} (ha : 0 < a) : ∃ ρ : ℝ → ℝ, IsRadDensity ρ (Real.exp (-a)) (Real.exp a) := by
  set r := 1 - Real.exp (-a)
  have hr : 0 < r := by
    have : Real.exp (-a) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_zero] at this
    simp only [r]; linarith
  let f : ContDiffBump (1 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h2 : 1 + r ≤ Real.exp a := by
    have h1 := Real.add_one_le_exp a
    have h3 := Real.add_one_le_exp (-a)
    simp only [r]; linarith
  refine ⟨f.normed volume, ⟨Real.exp_pos _, Real.exp_le_exp.2 (by linarith), f.contDiff_normed,
    f.nonneg_normed, fun v hv => ?_, f.integral_normed⟩⟩
  have hmem : v ∈ Function.support (f.normed volume) := hv
  rw [f.support_normed_eq, Real.ball_eq_Ioo] at hmem
  have hr' : 1 - r = Real.exp (-a) := by simp only [r]; ring
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- `a_j = 1/(j+1)`. -/
def aSeq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem aSeq_pos (j : ℕ) : 0 < aSeq j := by unfold aSeq; positivity

theorem tendsto_aSeq : Tendsto aSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The densities `ρ_j`, supported in `[e^{-a_j}, e^{a_j}]`. -/
def rhoSeq (j : ℕ) : ℝ → ℝ := (exists_radDensity (aSeq_pos j)).choose

theorem isRadDensity_rhoSeq (j : ℕ) : IsRadDensity (rhoSeq j) (Real.exp (-aSeq j)) (Real.exp (aSeq j)) :=
  (exists_radDensity (aSeq_pos j)).choose_spec

/-- **The constant** `c_* = lim_j c_{ρ_j}`. -/
def cStar [NeZero d] (ξ γ δ : ℝ) (D : DistRd d → ContMetric d) (m : ℕ) : ℝ :=
  limUnder atTop fun j => cRho ξ γ δ D (rhoSeq j) m

/-! ## Sandwich between radii -/

theorem coverNum_le_ascount {ρ : ℝ → ℝ} {a : ℝ} (hρ : IsRadDensity ρ (Real.exp (-a)) (Real.exp a))
    (D : ContMetric d) (A : Set (Rd d)) {ε : ℝ} (hε : 0 ≤ ε) :
    (coverNum D ε A : ℝ≥0∞) ≤ ascount ρ D A (Real.exp (-a) * ε) := by
  calc (coverNum D ε A : ℝ≥0∞) = ∫⁻ v, ENNReal.ofReal (ρ v) * (coverNum D ε A : ℝ≥0∞) :=
        (hρ.lintegral_mul_const_on fun _ _ => rfl).symm
    _ ≤ ascount ρ D A (Real.exp (-a) * ε) := hρ.lintegral_mono_on fun v hv => by
        refine ENat.toENNReal_le.2 (Endgame.coverNum_anti D ?_ A)
        calc v * (Real.exp (-a) * ε) ≤ Real.exp a * (Real.exp (-a) * ε) :=
              mul_le_mul_of_nonneg_right hv.2 (by positivity)
          _ = ε := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem ascount_le_coverNum {ρ : ℝ → ℝ} {a : ℝ} (hρ : IsRadDensity ρ (Real.exp (-a)) (Real.exp a))
    (D : ContMetric d) (A : Set (Rd d)) {ε : ℝ} (hε : 0 ≤ ε) :
    ascount ρ D A (Real.exp a * ε) ≤ (coverNum D ε A : ℝ≥0∞) := by
  calc ascount ρ D A (Real.exp a * ε) ≤ ∫⁻ v, ENNReal.ofReal (ρ v) * (coverNum D ε A : ℝ≥0∞) :=
        hρ.lintegral_mono_on fun v hv => by
          refine ENat.toENNReal_le.2 (Endgame.coverNum_anti D ?_ A)
          calc ε = Real.exp (-a) * (Real.exp a * ε) := by
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            _ ≤ v * (Real.exp a * ε) := mul_le_mul_of_nonneg_right hv.1 (by positivity)
    _ = coverNum D ε A := hρ.lintegral_mul_const_on fun _ _ => rfl

/-- Radius change in a smoothed content limit. -/
theorem tendsto_ascount_mul_exp {ρ : ℝ → ℝ} {D : ContMetric d} {A : Set (Rd d)} {Δ : ℝ} {ℓ : ℝ≥0∞}
    (h : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount ρ D A ε) (𝓝[>] 0) (𝓝 ℓ)) (b : ℝ) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount ρ D A (Real.exp b * ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (Real.exp (-(Δ * b))) * ℓ)) := by
  have hmap : Tendsto (fun ε : ℝ => Real.exp b * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun ε : ℝ => Real.exp b * ε) (𝓝 0) (𝓝 0) := by
        have := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (Real.exp b)
        simpa using this
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos (Real.exp_pos _) hε
  have h2 := ENNReal.Tendsto.const_mul (h.comp hmap) (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp (-(Δ * b)))))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le hε.le,
    ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  congr 3
  have : -(Δ * b) + b * Δ = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

/-! ## Squeezes -/

theorem tendsto_of_bounds_family {F : Filter ℝ} {f : ℝ → ℝ≥0∞} {u l : ℕ → ℝ → ℝ≥0∞} {U L : ℕ → ℝ≥0∞}
    {ℓ : ℝ≥0∞} (hu : ∀ j, Tendsto (u j) F (𝓝 (U j))) (hl : ∀ j, Tendsto (l j) F (𝓝 (L j)))
    (hfu : ∀ j, ∀ᶠ ε in F, f ε ≤ u j ε) (hlf : ∀ j, ∀ᶠ ε in F, l j ε ≤ f ε)
    (hU : Tendsto U atTop (𝓝 ℓ)) (hL : Tendsto L atTop (𝓝 ℓ)) : Tendsto f F (𝓝 ℓ) := by
  refine tendsto_order.2 ⟨fun A hA => ?_, fun B hB => ?_⟩
  · obtain ⟨j, hj⟩ := (hL.eventually (lt_mem_nhds hA)).exists
    filter_upwards [(hl j).eventually (lt_mem_nhds hj), hlf j] with ε h1 h2 using h1.trans_le h2
  · obtain ⟨j, hj⟩ := (hU.eventually (gt_mem_nhds hB)).exists
    filter_upwards [(hu j).eventually (gt_mem_nhds hj), hfu j] with ε h1 h2 using h2.trans_lt h1

theorem tendsto_ofReal_exp_aSeq (c : ℝ) : Tendsto (fun j => ENNReal.ofReal (Real.exp (c * aSeq j))) atTop (𝓝 1) := by
  have h : Tendsto (fun j => Real.exp (c * aSeq j)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun j => c * aSeq j) atTop (𝓝 0) := by simpa using tendsto_aSeq.const_mul c
    have := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at this
    exact this
  simpa using ENNReal.tendsto_ofReal h

/-- The constants of the smoothed limits converge, once one cube has `0 < M < ∞`. -/
theorem tendsto_of_liminf_limsup_bounds {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) {M : ℝ≥0∞} (hM0 : M ≠ 0) (hMT : M ≠ ⊤)
    {Δ : ℝ} {f : ℝ → ℝ≥0∞}
    (hL : ∀ j, ENNReal.ofReal (Real.exp (-Δ * aSeq j)) * (ENNReal.ofReal (c j) * M) ≤ liminf f (𝓝[>] (0 : ℝ)))
    (hU : ∀ j, limsup f (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal (Real.exp (Δ * aSeq j)) * (ENNReal.ofReal (c j) * M)) :
    Tendsto c atTop (𝓝 ((liminf f (𝓝[>] (0 : ℝ))).toReal / M.toReal)) ∧
      ∀ j, c j ≤ Real.exp (Δ * aSeq j) * ((liminf f (𝓝[>] (0 : ℝ))).toReal / M.toReal) := by
  have hle : liminf f (𝓝[>] (0 : ℝ)) ≤ limsup f (𝓝[>] (0 : ℝ)) := liminf_le_limsup
  have hfin : limsup f (𝓝[>] (0 : ℝ)) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMT)) (hU 0)
  have hfin' : liminf f (𝓝[>] (0 : ℝ)) ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  set x := (liminf f (𝓝[>] (0 : ℝ))).toReal
  set x' := (limsup f (𝓝[>] (0 : ℝ))).toReal
  set mr := M.toReal
  have hm : 0 < mr := ENNReal.toReal_pos hM0 hMT
  have hxx' : x ≤ x' := ENNReal.toReal_mono hfin hle
  have hR : ∀ (a : ℝ) (j : ℕ), (ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal (c j) * M)).toReal =
      Real.exp a * (c j * mr) := fun a j => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (hc j)]
  have h1 : ∀ j, Real.exp (-Δ * aSeq j) * (c j * mr) ≤ x := fun j => by
    rw [← hR]; exact ENNReal.toReal_mono hfin' (hL j)
  have h2 : ∀ j, x' ≤ Real.exp (Δ * aSeq j) * (c j * mr) := fun j => by
    rw [← hR]; exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMT)) (hU j)
  have hup : ∀ j, c j ≤ Real.exp (Δ * aSeq j) * (x / mr) := fun j => by
    have := h1 j
    have e : Real.exp (-Δ * aSeq j) * Real.exp (Δ * aSeq j) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [mul_div_assoc', le_div_iff₀ hm]
    calc c j * mr = Real.exp (Δ * aSeq j) * (Real.exp (-Δ * aSeq j) * (c j * mr)) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (Real.exp _), e, one_mul]
      _ ≤ Real.exp (Δ * aSeq j) * x := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hlow : ∀ j, Real.exp (-Δ * aSeq j) * (x / mr) ≤ c j := fun j => by
    have := (hxx'.trans (h2 j))
    have e : Real.exp (-Δ * aSeq j) * Real.exp (Δ * aSeq j) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [mul_div_assoc', div_le_iff₀ hm]
    calc Real.exp (-Δ * aSeq j) * x ≤ Real.exp (-Δ * aSeq j) * (Real.exp (Δ * aSeq j) * (c j * mr)) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = c j * mr := by rw [← mul_assoc, e, one_mul]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlow hup, hup⟩
  · have h0 : Tendsto (fun j => -Δ * aSeq j) atTop (𝓝 0) := by simpa using tendsto_aSeq.const_mul (-Δ)
    have := ((Real.continuous_exp.tendsto 0).comp h0).mul_const (x / mr)
    simpa using this
  · have h0 : Tendsto (fun j => Δ * aSeq j) atTop (𝓝 0) := by simpa using tendsto_aSeq.const_mul Δ
    have := ((Real.continuous_exp.tendsto 0).comp h0).mul_const (x / mr)
    simpa using this

/-! ## Dyadic hyperplanes are Lebesgue-null -/

theorem volume_coord_eq (i : Fin d) (c : ℝ) : volume {x : Rd d | x i = c} = 0 := by
  classical
  have e : {x : Rd d | x i = c} = (fun z : Rd d => z.ofLp) ⁻¹' (univ.pi fun k => if k = i then {c} else univ) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff]
    constructor
    · intro h k; split_ifs with hk
      · subst hk; exact h
      · exact mem_univ _
    · intro h; have := h i; simpa using this
  rw [e, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun k => by split_ifs <;> simp).nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem measurableSet_dyPlane (i : Fin d) (j : ℕ) (m : ℤ) : MeasurableSet (dyPlane i j m) :=
  (isClosed_eq ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))) continuous_const).measurableSet

/-! ## The final statements -/

section Prob

variable [NeZero d] {ξ Q γ δ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(13.9)** (A13.9): `c_* ≥ 0`, `c_* ≥ e^{−Δ} c_{ρ_0}`, and a.s. `ε^Δ N_ε(C; D_X) → c_* M_X(C)` for every cube `C`
with rational corner and rational side in `(0, 1)`. -/
theorem cube_content (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (hp : IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m) (hOcc : BOccStatement d γ δ Q (profR d))
    (hToll : BTollStatement d ξ γ D m) :
    0 ≤ cStar ξ γ δ D m ∧ Real.exp (-(γ / ξ)) * cRho ξ γ δ D (rhoSeq 0) m ≤ cStar ξ γ δ D m ∧
      ∀ᵐ ω ∂P, ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
        HasContent (D (fieldX P W ω)) (γ / ξ) (cStar ξ γ δ D m) (chaosMeasure P W γ ω)
          (cube (fun i => (a i : ℝ)) (s : ℝ)) := by
  have := hW.isProbabilityMeasure
  set Δ := γ / ξ
  have hΔ : 0 < Δ := div_pos hp.γ_pos hξ
  have hcj : ∀ j, 0 ≤ cRho ξ γ δ D (rhoSeq j) m := fun j =>
    cRho_nonneg hd hξ hD hW hp hm hOcc hToll (isRadDensity_rhoSeq j)
  have hev := ae_all_iff.2 fun j => ae_tendsto_ascount_ratCube hd hξ hD hW hp hm hOcc hToll (isRadDensity_rhoSeq j)
  -- bounds for one cube and one `ω`
  have hbounds : ∀ (D₀ : ContMetric d) (A : Set (Rd d)) (M : ℝ≥0∞),
      (∀ j, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A ε) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (cRho ξ γ δ D (rhoSeq j) m) * M))) →
      (∀ j, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (-aSeq j) * ε)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.exp (Δ * aSeq j)) * (ENNReal.ofReal (cRho ξ γ δ D (rhoSeq j) m) * M)))) ∧
      (∀ j, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (aSeq j) * ε)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.exp (-Δ * aSeq j)) * (ENNReal.ofReal (cRho ξ γ δ D (rhoSeq j) m) * M)))) ∧
      (∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (ε ^ Δ) * (coverNum D₀ ε A : ℝ≥0∞) ≤
        ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (-aSeq j) * ε)) ∧
      (∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (aSeq j) * ε) ≤
        ENNReal.ofReal (ε ^ Δ) * (coverNum D₀ ε A : ℝ≥0∞)) := by
    intro D₀ A M hlim
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · have := tendsto_ascount_mul_exp (hlim j) (-aSeq j)
      rwa [show -(Δ * -aSeq j) = Δ * aSeq j by ring] at this
    · have := tendsto_ascount_mul_exp (hlim j) (aSeq j)
      rwa [show -(Δ * aSeq j) = -Δ * aSeq j by ring] at this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_le_mul_right (coverNum_le_ascount (isRadDensity_rhoSeq j) D₀ A (le_of_lt hε)) _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_le_mul_right (ascount_le_coverNum (isRadDensity_rhoSeq j) D₀ A (le_of_lt hε)) _
  -- the reference cube `C₁ = [0, 1/2]^d` and a sample with `0 < M_X(C₁) < ∞`
  set C₁ : Set (Rd d) := cube (fun i => ((fun _ : Fin d => (0 : ℚ)) i : ℝ)) (((1 / 2 : ℚ)) : ℝ)
  have hC₁m : MeasurableSet C₁ := (Scale.isCompact_cube _ _).isClosed.measurableSet
  have hpos := Chaos.measure_lintegral_chaosMeasure_pos (P := P) hW hp (g := C₁.indicator 1)
    (measurable_one.indicator hC₁m) (by rw [lintegral_indicator_one hC₁m, volume_cube']; positivity)
  obtain ⟨ω₁, hω₁pos, hω₁⟩ : ∃ ω, 0 < ∫⁻ x, C₁.indicator 1 x ∂(chaosMeasure P W γ ω) ∧
      ∀ j, ∀ (x₀ : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
          ascount (rhoSeq j) (D (fieldX P W ω)) (cube (fun i => (x₀ i : ℝ)) (s : ℝ)) ε) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (cRho ξ γ δ D (rhoSeq j) m) *
            chaosMeasure P W γ ω (cube (fun i => (x₀ i : ℝ)) (s : ℝ)))) := by
    by_contra hc
    exact hpos.ne' (measure_mono_null (fun ω hω hgood => hc ⟨ω, hω, hgood⟩) (ae_iff.1 hev))
  rw [lintegral_indicator_one hC₁m] at hω₁pos
  have hMT : chaosMeasure P W γ ω₁ C₁ ≠ ⊤ := (Scale.isCompact_cube _ _).measure_lt_top.ne
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbounds (D (fieldX P W ω₁)) C₁ _ fun j =>
    hω₁ j (fun _ => 0) (1 / 2) (by norm_num) (by norm_num)
  set f₁ : ℝ → ℝ≥0∞ := fun ε => ENNReal.ofReal (ε ^ Δ) * (coverNum (D (fieldX P W ω₁)) ε C₁ : ℝ≥0∞)
  have hL : ∀ j, ENNReal.ofReal (Real.exp (-Δ * aSeq j)) * (ENNReal.ofReal (cRho ξ γ δ D (rhoSeq j) m) *
      chaosMeasure P W γ ω₁ C₁) ≤ liminf f₁ (𝓝[>] (0 : ℝ)) := fun j => by
    rw [← (hb2 j).liminf_eq]; exact liminf_le_liminf (hb4 j)
  have hU : ∀ j, limsup f₁ (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal (Real.exp (Δ * aSeq j)) *
      (ENNReal.ofReal (cRho ξ γ δ D (rhoSeq j) m) * chaosMeasure P W γ ω₁ C₁) := fun j => by
    rw [← (hb1 j).limsup_eq]; exact limsup_le_limsup (hb3 j)
  obtain ⟨hconv, hcup⟩ := tendsto_of_liminf_limsup_bounds hcj hω₁pos.ne' hMT hL hU
  have hstar : Tendsto (fun j => cRho ξ γ δ D (rhoSeq j) m) atTop (𝓝 (cStar ξ γ δ D m)) :=
    tendsto_nhds_limUnder ⟨_, hconv⟩
  have heq : cStar ξ γ δ D m = (liminf f₁ (𝓝[>] (0 : ℝ))).toReal / (chaosMeasure P W γ ω₁ C₁).toReal :=
    tendsto_nhds_unique hstar hconv
  refine ⟨ge_of_tendsto' hstar hcj, ?_, ?_⟩
  · have h0 := hcup 0
    rw [← heq] at h0
    have ha0 : aSeq 0 = 1 := by simp [aSeq]
    rw [ha0, mul_one] at h0
    calc Real.exp (-(γ / ξ)) * cRho ξ γ δ D (rhoSeq 0) m ≤ Real.exp (-Δ) * (Real.exp Δ * cStar ξ γ δ D m) :=
          mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      _ = cStar ξ γ δ D m := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · filter_upwards [hev] with ω hω a s hs hs1
    have hMTω : chaosMeasure P W γ ω (cube (fun i => (a i : ℝ)) (s : ℝ)) ≠ ⊤ :=
      (Scale.isCompact_cube _ _).measure_lt_top.ne
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hbounds (D (fieldX P W ω)) _ _ fun j => hω j a s hs hs1
    have hlimc : Tendsto (fun j => ENNReal.ofReal (cRho ξ γ δ D (rhoSeq j) m) *
        chaosMeasure P W γ ω (cube (fun i => (a i : ℝ)) (s : ℝ))) atTop
        (𝓝 (ENNReal.ofReal (cStar ξ γ δ D m) * chaosMeasure P W γ ω (cube (fun i => (a i : ℝ)) (s : ℝ)))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hstar) (Or.inr hMTω)
    have hU' := ENNReal.Tendsto.mul (tendsto_ofReal_exp_aSeq Δ) (Or.inl one_ne_zero) hlimc (Or.inr ENNReal.one_ne_top)
    have hL' := ENNReal.Tendsto.mul (tendsto_ofReal_exp_aSeq (-Δ)) (Or.inl one_ne_zero) hlimc
      (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at hU' hL'
    exact tendsto_of_bounds_family hb1 hb2 hb3 hb4 hU' hL'

/-- **A13.10**: a.s., `ε^Δ N_ε(A; D_X) → c_* M_X(A)` for every finite union `A` of closed dyadic cubes. -/
theorem dyadic_content (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (hp : IsParam d γ δ Q) {m : ℕ} (hm : 2 ≤ m) (hOcc : BOccStatement d γ δ Q (profR d))
    (hToll : BTollStatement d ξ γ D m) :
    ∀ᵐ ω ∂P, ∀ A : Set (Rd d), IsDyadicUnion A →
      HasContent (D (fieldX P W ω)) (γ / ξ) (cStar ξ γ δ D m) (chaosMeasure P W γ ω) A := by
  have hpl : ∀ᵐ ω ∂P, ∀ i j k, chaosMeasure P W γ ω (dyPlane i j k) = 0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      Chaos.ae_chaosMeasure_null hW hp (measurableSet_dyPlane i j k) (volume_coord_eq i _)
  filter_upwards [(cube_content hd hξ hD hW hp hm hOcc hToll).2.2, Field.ae_isLength_fieldX hD hW, hpl]
    with ω hcube hlen hplω A hA
  exact Endgame.hasContent_dyadicUnion_of_ratCube hlen (div_pos hp.γ_pos hξ) hplω hcube hA

end Prob

end MinkowskiContent.Cube
