import CriticalCase.MK.Cube.Cubes

/-! # CUBE0 (δ = 0): individual cubes (13.6), removing the smoothing (13.9) and dyadic unions

* `ae_tendsto_ascount_ratCube_crit` (**(13.6)**): a.s., for every rational cube of side in `(0, 1)`,
  `ε^Δ N̄_ε(C; D_X) → c_ρ M(C)` (ambient smoothed counts). Copy of `MinkowskiContent.Cube.ae_tendsto_ascount_ratCube`:
  the deterministic sandwich `Cube.tendsto_ascount_cube` is reused, the boundary nullity comes from `hM.null`.
* `cube_content_crit` (**(13.9), ρ_j sandwich**): `0 ≤ c_*`, `e^{−Δ} c_{ρ_0} ≤ c_*` and a.s. `HasContent D_X Δ c_* M C`
  for every rational cube `C` of side in `(0, 1)`. Copy of `MinkowskiContent.Cube.cube_content` with `hM.pos`
  (`g = 1_{C₁}`, `K = C₁ = [0, 1/2]^d`) for the reference sample.
* `dyadic_content_crit` (**CUBE0 headline**): a.s. `HasContent D_X Δ c_* M A` for every finite union `A` of closed
  dyadic cubes (`Endgame.hasContent_dyadicUnion_of_ratCube`; dyadic hyperplanes are `M`-null by `hM.null`).

`c_* > 0` ((13.9) strict) and (14.1) are FIN's (plan note A24).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube openCube tripleCube HasContent IsDyadicUnion dyPlane)
open MinkowskiContent.Cube (BTollStatement profR IsRadDensity rhoSeq isRadDensity_rhoSeq ascount aSeq etaK)
open MinkowskiContent.Field (fieldX)

section Prob

variable {d : ℕ} [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(13.6) at δ = 0**: a.s., for every cube with rational corner and rational side `s ∈ (0, 1)`,
`ε^Δ N̄_ε(C; D_X) → c_ρ M(C)` (ambient smoothed counts). -/
theorem ae_tendsto_ascount_ratCube_crit (hξ : 0 < ξ) (hγ : 0 < γ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ}
    (hM : CubeChaosFacts P W γ M H) (hOcc : BOccAt P W γ (profR d) H) {m : ℕ} (hm : 2 ≤ m)
    (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : IsRadDensity ρ vl vu) :
    ∀ᵐ ω ∂P, ∀ (x₀ : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
      Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
          ascount ρ (D (fieldX P W ω)) (cube (fun i => (x₀ i : ℝ)) (s : ℝ)) ε) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (cRhoCrit ξ γ D ρ m) * M ω (cube (fun i => (x₀ i : ℝ)) (s : ℝ)))) := by
  refine ae_all_iff.2 fun x₀ => ae_all_iff.2 fun s => ?_
  by_cases h : 0 < s ∧ s < 1
  · have hs : (0 : ℝ) < s := by exact_mod_cast h.1
    have hs1 : (s : ℝ) < 1 := by exact_mod_cast h.2
    have hη := Cube.etaK_pos hs hs1
    have h8 := Cube.etaK_le hs hs1
    have hmin1 := min_le_left (s : ℝ) (1 - s)
    have hmin2 := min_le_right (s : ℝ) (1 - s)
    have hup := ae_all_iff.2 fun k : ℕ => ae_tendsto_average_crit hξ hγ hD hW hM hOcc hm hToll hShr hρ
      (L := (s : ℝ) + 2 * etaK s k) (by linarith [hη k]) (by linarith [hη k, h8 k])
      (fun i => (x₀ i : ℝ) - 2 * etaK s k) (η := 2 * etaK s k) (by linarith [hη k]) (by linarith [hη k, h8 k])
    have hlow := ae_all_iff.2 fun k : ℕ => ae_tendsto_average_crit hξ hγ hD hW hM hOcc hm hToll hShr hρ
      (L := (s : ℝ) - 2 * etaK s k) (by linarith [hη k, h8 k]) (by linarith [hη k, h8 k])
      (fun i => (x₀ i : ℝ)) (η := 2 * etaK s k) (by linarith [hη k]) (by linarith [hη k, h8 k])
    have hbd := hM.null _ ((Scale.isCompact_cube (fun i => (x₀ i : ℝ)) (s : ℝ)).isClosed.measurableSet.diff
        (Cube.measurableSet_openCube _ _)) (Cube.volume_cube_diff_openCube _ _)
    filter_upwards [Field.ae_isLength_fieldX hD hW, hup, hlow, hbd] with ω hlen hupω hlowω hbdω _ _
    have := hM.locFin ω
    exact Cube.tendsto_ascount_cube hρ hlen _ hs hs1 (Cube.measure_openCube_eq_of_null hbdω) hupω hlowω
  · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ h

/-- **(13.9) at δ = 0** (A13.9): `c_* ≥ 0`, `c_* ≥ e^{−Δ} c_{ρ_0}`, and a.s. `ε^Δ N_ε(C; D_X) → c_* M(C)` for every
cube `C` with rational corner and rational side in `(0, 1)`. -/
theorem cube_content_crit (hξ : 0 < ξ) (hγ : 0 < γ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ}
    (hM : CubeChaosFacts P W γ M H) (hOcc : BOccAt P W γ (profR d) H) {m : ℕ} (hm : 2 ≤ m)
    (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D) :
    0 ≤ cStarCrit ξ γ D m ∧ Real.exp (-(γ / ξ)) * cRhoCrit ξ γ D (rhoSeq 0) m ≤ cStarCrit ξ γ D m ∧
      ∀ᵐ ω ∂P, ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
        HasContent (D (fieldX P W ω)) (γ / ξ) (cStarCrit ξ γ D m) (M ω)
          (cube (fun i => (a i : ℝ)) (s : ℝ)) := by
  have := hW.isProbabilityMeasure
  set Δ := γ / ξ
  have hcj : ∀ j, 0 ≤ cRhoCrit ξ γ D (rhoSeq j) m := fun j =>
    cRhoCrit_nonneg hD hW hM hOcc hm hToll hShr (isRadDensity_rhoSeq j)
  have hev := ae_all_iff.2 fun j =>
    ae_tendsto_ascount_ratCube_crit hξ hγ hD hW hM hOcc hm hToll hShr (isRadDensity_rhoSeq j)
  -- bounds for one cube and one `ω`
  have hbounds : ∀ (D₀ : ContMetric d) (A : Set (Rd d)) (μA : ℝ≥0∞),
      (∀ j, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A ε) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (cRhoCrit ξ γ D (rhoSeq j) m) * μA))) →
      (∀ j, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (-aSeq j) * ε))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (Δ * aSeq j)) * (ENNReal.ofReal (cRhoCrit ξ γ D (rhoSeq j) m) * μA)))) ∧
      (∀ j, Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (aSeq j) * ε))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (-Δ * aSeq j)) *
          (ENNReal.ofReal (cRhoCrit ξ γ D (rhoSeq j) m) * μA)))) ∧
      (∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (ε ^ Δ) * (coverNum D₀ ε A : ℝ≥0∞) ≤
        ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (-aSeq j) * ε)) ∧
      (∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (ε ^ Δ) * ascount (rhoSeq j) D₀ A (Real.exp (aSeq j) * ε) ≤
        ENNReal.ofReal (ε ^ Δ) * (coverNum D₀ ε A : ℝ≥0∞)) := by
    intro D₀ A μA hlim
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · have := Cube.tendsto_ascount_mul_exp (hlim j) (-aSeq j)
      rwa [show -(Δ * -aSeq j) = Δ * aSeq j by ring] at this
    · have := Cube.tendsto_ascount_mul_exp (hlim j) (aSeq j)
      rwa [show -(Δ * aSeq j) = -Δ * aSeq j by ring] at this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_le_mul_right (Cube.coverNum_le_ascount (isRadDensity_rhoSeq j) D₀ A (le_of_lt hε)) _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_le_mul_right (Cube.ascount_le_coverNum (isRadDensity_rhoSeq j) D₀ A (le_of_lt hε)) _
  -- the reference cube `C₁ = [0, 1/2]^d` and a sample with `0 < M(C₁) < ∞`
  set C₁ : Set (Rd d) := cube (fun i => ((fun _ : Fin d => (0 : ℚ)) i : ℝ)) (((1 / 2 : ℚ)) : ℝ)
  have hC₁c : IsCompact C₁ := Scale.isCompact_cube _ _
  have hC₁m : MeasurableSet C₁ := hC₁c.isClosed.measurableSet
  have hpos := hM.pos (C₁.indicator 1) C₁ hC₁c (measurable_one.indicator hC₁m)
    (fun x => by by_cases hx : x ∈ C₁ <;> simp [hx])
    (fun x hx => indicator_of_notMem hx _)
    (by rw [lintegral_indicator_one hC₁m, Cube.volume_cube']; positivity)
  obtain ⟨ω₁, hω₁pos, hω₁⟩ : ∃ ω, 0 < ∫⁻ x, C₁.indicator 1 x ∂(M ω) ∧
      ∀ j, ∀ (x₀ : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
        Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
          ascount (rhoSeq j) (D (fieldX P W ω)) (cube (fun i => (x₀ i : ℝ)) (s : ℝ)) ε) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (cRhoCrit ξ γ D (rhoSeq j) m) *
            M ω (cube (fun i => (x₀ i : ℝ)) (s : ℝ)))) := by
    by_contra hc
    exact hpos.ne' (measure_mono_null (fun ω hω hgood => hc ⟨ω, hω, hgood⟩) (ae_iff.1 hev))
  rw [lintegral_indicator_one hC₁m] at hω₁pos
  have := hM.locFin ω₁
  have hMT : M ω₁ C₁ ≠ ⊤ := hC₁c.measure_lt_top.ne
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbounds (D (fieldX P W ω₁)) C₁ _ fun j =>
    hω₁ j (fun _ => 0) (1 / 2) (by norm_num) (by norm_num)
  set f₁ : ℝ → ℝ≥0∞ := fun ε => ENNReal.ofReal (ε ^ Δ) * (coverNum (D (fieldX P W ω₁)) ε C₁ : ℝ≥0∞)
  have hL : ∀ j, ENNReal.ofReal (Real.exp (-Δ * aSeq j)) * (ENNReal.ofReal (cRhoCrit ξ γ D (rhoSeq j) m) *
      M ω₁ C₁) ≤ liminf f₁ (𝓝[>] (0 : ℝ)) := fun j => by
    rw [← (hb2 j).liminf_eq]; exact liminf_le_liminf (hb4 j)
  have hU : ∀ j, limsup f₁ (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal (Real.exp (Δ * aSeq j)) *
      (ENNReal.ofReal (cRhoCrit ξ γ D (rhoSeq j) m) * M ω₁ C₁) := fun j => by
    rw [← (hb1 j).limsup_eq]; exact limsup_le_limsup (hb3 j)
  obtain ⟨hconv, hcup⟩ := Cube.tendsto_of_liminf_limsup_bounds hcj hω₁pos.ne' hMT hL hU
  have hstar : Tendsto (fun j => cRhoCrit ξ γ D (rhoSeq j) m) atTop (𝓝 (cStarCrit ξ γ D m)) :=
    tendsto_nhds_limUnder ⟨_, hconv⟩
  have heq : cStarCrit ξ γ D m = (liminf f₁ (𝓝[>] (0 : ℝ))).toReal / (M ω₁ C₁).toReal :=
    tendsto_nhds_unique hstar hconv
  refine ⟨ge_of_tendsto' hstar hcj, ?_, ?_⟩
  · have h0 := hcup 0
    rw [← heq] at h0
    have ha0 : aSeq 0 = 1 := by simp [aSeq]
    rw [ha0, mul_one] at h0
    calc Real.exp (-(γ / ξ)) * cRhoCrit ξ γ D (rhoSeq 0) m ≤ Real.exp (-Δ) * (Real.exp Δ * cStarCrit ξ γ D m) :=
          mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      _ = cStarCrit ξ γ D m := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · filter_upwards [hev] with ω hω a s hs hs1
    have := hM.locFin ω
    have hMTω : M ω (cube (fun i => (a i : ℝ)) (s : ℝ)) ≠ ⊤ :=
      (Scale.isCompact_cube _ _).measure_lt_top.ne
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hbounds (D (fieldX P W ω)) _ _ fun j => hω j a s hs hs1
    have hlimc : Tendsto (fun j => ENNReal.ofReal (cRhoCrit ξ γ D (rhoSeq j) m) *
        M ω (cube (fun i => (a i : ℝ)) (s : ℝ))) atTop
        (𝓝 (ENNReal.ofReal (cStarCrit ξ γ D m) * M ω (cube (fun i => (a i : ℝ)) (s : ℝ)))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hstar) (Or.inr hMTω)
    have hU' := ENNReal.Tendsto.mul (Cube.tendsto_ofReal_exp_aSeq Δ) (Or.inl one_ne_zero) hlimc
      (Or.inr ENNReal.one_ne_top)
    have hL' := ENNReal.Tendsto.mul (Cube.tendsto_ofReal_exp_aSeq (-Δ)) (Or.inl one_ne_zero) hlimc
      (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at hU' hL'
    exact Cube.tendsto_of_bounds_family hb1 hb2 hb3 hb4 hU' hL'

omit [NeZero d] in
/-- The countable family of dyadic hyperplanes is `M`-null almost surely (from `hM.null`). -/
theorem CubeChaosFacts.ae_dyPlane {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ} {γ : ℝ}
    (hM : CubeChaosFacts P W γ M H) : ∀ᵐ ω ∂P, ∀ i j k, M ω (dyPlane i j k) = 0 :=
  ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
    hM.null _ (Cube.measurableSet_dyPlane i j k) (Cube.volume_coord_eq i _)

end Prob

section Headlines

variable {d : ℕ}
variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- CUBE0 headline ((13.1)–(13.6), (13.9), finite dyadic unions). -/
theorem dyadic_content_crit (hd : 2 ≤ d) (hξ : 0 < ξ) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hM : CubeChaosFacts P W γ M H)
    (hOcc : BOccAt P W γ (profR d) H) (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D) :
    0 ≤ cStarCrit ξ γ D m ∧ Real.exp (-(γ / ξ)) * cRhoCrit ξ γ D (rhoSeq 0) m ≤ cStarCrit ξ γ D m ∧
      ∀ᵐ ω ∂P, ∀ A : Set (Rd d), IsDyadicUnion A →
        HasContent (D (fieldX P W ω)) (γ / ξ) (cStarCrit ξ γ D m) (M ω) A := by
  obtain ⟨h1, h2, h3⟩ := cube_content_crit hξ hγ hD hW hM hOcc hm hToll hShr
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3, Field.ae_isLength_fieldX hD hW, hM.ae_dyPlane] with ω hcube hlen hplω A hA
  have := hM.locFin ω
  exact Endgame.hasContent_dyadicUnion_of_ratCube hlen (div_pos hγ hξ) hplω hcube hA

end Headlines

end CriticalCase.MK.Crit
