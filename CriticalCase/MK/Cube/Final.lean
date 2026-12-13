import CriticalCase.MK.Cube.Single
import CriticalCase.MK.Positivity.Compare

/-! # FIN (δ = 0): the deterministic constant `c_* > 0`, (13.9), dyadic unions (§13.4) and (14.1)

Packet FIN of `planning/PACKETS-MK.md` (plan note A24: (13.9) with `c_* > 0`, s13.4 and (14.1) moved from CUBE0 to FIN,
because `c_* > 0` needs POS0, which comes after CUBE0). Source: MK l. 2153–2189.

* `tendsto_cRhoCrit_rhoSeq_crit` (**`eq13.9#deterministic-limit`**, convergence): `c_{ρ_j} → c_*` on any white-noise
  space carrying the cube inputs. Copy of the first half of CUBE0's `cube_content_crit` (where the limit is internal):
  one sample with `0 < M(C₁) < ∞` (`hM.pos`) traps every `c_{ρ_j}` in `[e^{−Δ a_j} ℓ, e^{Δ a_j} ℓ]`
  (`MinkowskiContent.Cube.tendsto_of_liminf_limsup_bounds`).
* `cStarCrit_pos_crit` (**(13.9), `c_* > 0`**): CUBE0's sandwich `e^{−Δ} c_{ρ_0} ≤ c_*` and POS0's `c_{ρ_0} > 0`, on the
  standard white noise (POS0's form); `c_*` is a number, so positivity holds for every white-noise space.
* `deterministic_limit_crit` (**`eq13.9#deterministic-limit`**): `c_{ρ_j} → c_*` and `0 < c_*`.
* `ae_cube_content_crit_of_pos` (**`eq13.9`**, with `hc := cStarCrit_pos_crit …`): a.s., for every rational cube of side in `(0, 1)`, the
  ambient limit `ε^Δ N_ε(C; D_X) → c_* M(C)` and the internal limits `ε^Δ N_ε(C; D_X^V) → c_* M(C)` for every open
  `V ⊇ C` (`MinkowskiContent.Endgame.HasContent.tendsto_internalCoverNum`).
* `le_liminf_of_ratCube` (**`s13.4-dyadic-unions#trimmed-core-lower-bound`**, deterministic): on the (13.9) event,
  `c_* M(A) ≤ liminf ε^Δ N_ε(A)` for every finite union `A` of dyadic cubes (the trimmed cores are
  `MinkowskiContent.Endgame.dyCore`, inside `Endgame.hasContent_dyadicUnion_of_ratCube`).
* `ae_dyadic_content_crit_of_pos` (**`s13.4-dyadic-unions`**): a.s., `ε^Δ N_ε(A; D_X) → c_* M(A)` for every
  finite union `A` of dyadic cubes, with `c_* > 0`.
* `ae_eq14_1_crit_of_pos` (**`eq14.1`**): one event carrying local finiteness, the nullity of every
  dyadic hyperplane, and for every finite dyadic union `A` the ambient limit and the internal limit in every open
  `V ⊇ A`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube HasContent IsDyadicUnion dyPlane internalCoverNum)
open MinkowskiContent.Cube (BTollStatement profR IsRadDensity rhoSeq isRadDensity_rhoSeq ascount aSeq)
open MinkowskiContent.Field (fieldX)

section Prob

variable {d : ℕ} [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The deterministic limit** (node `eq13.9#deterministic-limit`, convergence half; MK l. 2159–2163): on any
white-noise space carrying the cube inputs, `c_{ρ_j} → c_*` (`c_* = cStarCrit`, the `limUnder` of the `c_{ρ_j}`).
Proof as in CUBE0's `cube_content_crit`: one sample `ω₁` of the (13.6) event with `0 < M(C₁) < ∞` (`hM.pos`,
`C₁ = [0, 1/2]^d`) traps every `c_{ρ_j}` between `e^{∓Δ a_j}` times one number. -/
theorem tendsto_cRhoCrit_rhoSeq_crit (hξ : 0 < ξ) (hγ : 0 < γ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ}
    (hM : CubeChaosFacts P W γ M H) (hOcc : BOccAt P W γ (profR d) H) {m : ℕ} (hm : 2 ≤ m)
    (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D) :
    Tendsto (fun j => cRhoCrit ξ γ D (rhoSeq j) m) atTop (𝓝 (cStarCrit ξ γ D m)) := by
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
  obtain ⟨hconv, -⟩ := Cube.tendsto_of_liminf_limsup_bounds hcj hω₁pos.ne' hMT hL hU
  exact tendsto_nhds_limUnder ⟨_, hconv⟩

/-- **(13.9) on any white-noise space, given `c_* > 0`** (node `eq13.9`; MK l. 2163–2172): `c_{ρ_j} → c_*`, `0 < c_*`,
and almost surely, for every cube `C` with rational corner and rational side in `(0, 1)`, `ε^Δ N_ε(C; D_X) → c_* M(C)`
and, for every open `V ⊇ C`, `ε^Δ N_ε(C; D_X^V) → c_* M(C)` (the internal domain clause, by eventual localization). The
positivity `hc` is a statement about a number; `cStarCrit_pos_crit` proves it. -/
theorem ae_cube_content_crit_of_pos (hξ : 0 < ξ) (hγ : 0 < γ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ}
    (hM : CubeChaosFacts P W γ M H) (hOcc : BOccAt P W γ (profR d) H) {m : ℕ} (hm : 2 ≤ m)
    (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D) (hc : 0 < cStarCrit ξ γ D m) :
    Tendsto (fun j => cRhoCrit ξ γ D (rhoSeq j) m) atTop (𝓝 (cStarCrit ξ γ D m)) ∧ 0 < cStarCrit ξ γ D m ∧
      ∀ᵐ ω ∂P, ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 →
        HasContent (D (fieldX P W ω)) (γ / ξ) (cStarCrit ξ γ D m) (M ω) (cube (fun i => (a i : ℝ)) (s : ℝ)) ∧
        ∀ V : Set (Rd d), IsOpen V → cube (fun i => (a i : ℝ)) (s : ℝ) ⊆ V →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (internalCoverNum (D (fieldX P W ω)) V ε (cube (fun i => (a i : ℝ)) (s : ℝ)) : ℝ≥0∞)) (𝓝[>] 0)
            (𝓝 (ENNReal.ofReal (cStarCrit ξ γ D m) * M ω (cube (fun i => (a i : ℝ)) (s : ℝ)))) := by
  refine ⟨tendsto_cRhoCrit_rhoSeq_crit hξ hγ hD hW hM hOcc hm hToll hShr, hc, ?_⟩
  filter_upwards [(cube_content_crit hξ hγ hD hW hM hOcc hm hToll hShr).2.2, Field.ae_isLength_fieldX hD hW]
    with ω hcube hlen a s hs hs1
  exact ⟨hcube a s hs hs1, fun V hV hCV =>
    (hcube a s hs hs1).tendsto_internalCoverNum hlen (Scale.isCompact_cube _ _) hV hCV⟩

omit [NeZero d] in
/-- **`s13.4-dyadic-unions#trimmed-core-lower-bound`** (MK l. 2173–2177; deterministic, on the (13.9) event): if `D` is a
length metric, `µ` is locally finite with null dyadic hyperplanes and `ε^Δ N_ε(C; D) → c µ(C)` for every rational cube of
side in `(0, 1)`, then `c µ(A) ≤ liminf_{ε ↓ 0} ε^Δ N_ε(A; D)` for every finite union `A` of dyadic cubes. The trimmed
compact cores of the source are `MinkowskiContent.Endgame.dyCore` (used inside `Endgame.hasContent_dyadicUnion_of_ratCube`,
through `Endgame.hasContent_weyl`); the lower bound is the `liminf` half of that limit. -/
theorem le_liminf_of_ratCube {D₀ : ContMetric d} (hL : D₀.IsLength) {Δ c : ℝ} (hΔ : 0 < Δ)
    {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] (hplane : ∀ i j k, μ (dyPlane i j k) = 0)
    (hcube : ∀ (a : Fin d → ℚ) (s : ℚ), 0 < s → s < 1 → HasContent D₀ Δ c μ (cube (fun i => (a i : ℝ)) (s : ℝ)))
    {A : Set (Rd d)} (hA : IsDyadicUnion A) :
    ENNReal.ofReal c * μ A ≤
      liminf (fun ε : ℝ => ENNReal.ofReal (ε ^ Δ) * (coverNum D₀ ε A : ℝ≥0∞)) (𝓝[>] (0 : ℝ)) :=
  (Endgame.hasContent_dyadicUnion_of_ratCube hL hΔ hplane hcube hA).liminf_eq.ge

/-- **Dyadic unions (§13.4) on any white-noise space, given `c_* > 0`** (node `s13.4-dyadic-unions`; MK l. 2173–2178):
`0 < c_*` and almost surely, `ε^Δ N_ε(A; D_X) → c_* M(A)` for every finite union `A` of dyadic cubes. -/
theorem ae_dyadic_content_crit_of_pos (hd : 2 ≤ d) (hξ : 0 < ξ) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hM : CubeChaosFacts P W γ M H)
    (hOcc : BOccAt P W γ (profR d) H) (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D)
    (hc : 0 < cStarCrit ξ γ D m) :
    0 < cStarCrit ξ γ D m ∧ ∀ᵐ ω ∂P, ∀ A : Set (Rd d), IsDyadicUnion A →
      HasContent (D (fieldX P W ω)) (γ / ξ) (cStarCrit ξ γ D m) (M ω) A :=
  ⟨hc, (dyadic_content_crit hd hξ hγ hγd hD hm hW hM hOcc hToll hShr).2.2⟩

/-- **(14.1) on any white-noise space, given `c_* > 0`** (node `eq14.1`; MK l. 2182–2189): `0 < c_*` and one
probability-one event on which `M` is locally finite, every dyadic hyperplane is `M`-null, and for every finite union `A`
of dyadic cubes `ε^Δ N_ε(A; D_X) → c_* M(A)` and, for every open `V ⊇ A`, `ε^Δ N_ε(A; D_X^V) → c_* M(A)`. -/
theorem ae_eq14_1_crit_of_pos (hd : 2 ≤ d) (hξ : 0 < ξ) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m) (hW : IsWhiteNoise P W)
    {M : Ω → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hM : CubeChaosFacts P W γ M H)
    (hOcc : BOccAt P W γ (profR d) H) (hToll : BTollStatement d ξ γ D m) (hShr : ShrinkAt P W D)
    (hc : 0 < cStarCrit ξ γ D m) :
    0 < cStarCrit ξ γ D m ∧ ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (M ω) ∧ (∀ i j k, M ω (dyPlane i j k) = 0) ∧
      ∀ A : Set (Rd d), IsDyadicUnion A →
        HasContent (D (fieldX P W ω)) (γ / ξ) (cStarCrit ξ γ D m) (M ω) A ∧
        ∀ V : Set (Rd d), IsOpen V → A ⊆ V →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) * (internalCoverNum (D (fieldX P W ω)) V ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (cStarCrit ξ γ D m) * M ω A)) := by
  refine ⟨hc, ?_⟩
  filter_upwards [(dyadic_content_crit hd hξ hγ hγd hD hm hW hM hOcc hToll hShr).2.2, Field.ae_isLength_fieldX hD hW,
    hM.ae_dyPlane] with ω hdy hlen hpl
  exact ⟨hM.locFin ω, hpl, fun A hA => ⟨hdy A hA, fun V hV hAV =>
    (hdy A hA).tendsto_internalCoverNum hlen hA.isCompact hV hAV⟩⟩

end Prob

section Std

variable {d : ℕ} [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- **(13.9), strict positivity** (`c_* > 0`, MK l. 2159–2163): CUBE0's sandwich `e^{−Δ} c_{ρ_0} ≤ c_*`
(`dyadic_content_crit`) and POS0's `c_{ρ_0} > 0` (`cRhoCrit_pos`), with the inputs on the standard white noise (POS0's
form). `c_* = cStarCrit ξ γ D m` is a number determined by `(d, ξ, γ, D, m)`. -/
theorem cStarCrit_pos_crit (hd : 2 ≤ d) (hξ : 0 < ξ) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m)
    {M : (ℕ → ℝ) → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → (ℕ → ℝ) → ℝ}
    (hM : CubeChaosFacts LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ M H)
    (hOcc : BOccAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ (profR d) H)
    (hToll : BTollStatement d ξ γ D m)
    (hShr : ShrinkAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D)
    (hFrac : FracHalfAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D) :
    0 < cStarCrit ξ γ D m :=
  lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (cRhoCrit_pos hd hξ hγ hγd hD hm hM hOcc hToll hShr hFrac (isRadDensity_rhoSeq 0)))
    (dyadic_content_crit hd hξ hγ hγd hD hm ConformalDimension.Field.isWhiteNoise_stdWN hM hOcc hToll hShr).2.1

/-- **Node `eq13.9#deterministic-limit`** (MK l. 2159–2163): the deterministic constants `c_{ρ_j}` converge to
`c_* ∈ (0, ∞)` (inputs on the standard white noise, POS0's form). -/
theorem deterministic_limit_crit (hd : 2 ≤ d) (hξ : 0 < ξ) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m)
    {M : (ℕ → ℝ) → Measure (Rd d)} {H : ℝ → (Rd d → ℝ) → (ℕ → ℝ) → ℝ}
    (hM : CubeChaosFacts LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ M H)
    (hOcc : BOccAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) γ (profR d) H)
    (hToll : BTollStatement d ξ γ D m)
    (hShr : ShrinkAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D)
    (hFrac : FracHalfAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D) :
    Tendsto (fun j => cRhoCrit ξ γ D (rhoSeq j) m) atTop (𝓝 (cStarCrit ξ γ D m)) ∧ 0 < cStarCrit ξ γ D m :=
  ⟨tendsto_cRhoCrit_rhoSeq_crit hξ hγ hD ConformalDimension.Field.isWhiteNoise_stdWN hM hOcc hm hToll hShr,
    cStarCrit_pos_crit hd hξ hγ hγd hD hm hM hOcc hToll hShr hFrac⟩

end Std

end CriticalCase.MK.Crit
