import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGContinuity.Param.Prop18

/-!
# G: the γ-parameterization transfer (packet G2-P10d `gammaTransfer`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, p. 3 l. 133–137 (ξ_γ with Q_{ξ_γ} = d/γ + γ/2) and
p. 4 / p. 31 ("(1.5) gives precisely the same conclusions"; see SV-G2's F10.2 IMPRECISE: the same conclusions *in form*,
with constants changed by factors depending only on `d`).

Contents (namespace `SmallParameterAllDim.G.Gamma`, every `d ≥ 2`):
* parameter facts for any `ξγ` with `∀ᶠ γ in 𝓝[>] 0, 0 < ξγ γ ∧ distExp d (ξγ γ) = d/γ + γ/2`:
  `eventuallyEq_xiOfGamma` (ξγ is eventually HDC's `xiOfGamma d`), `tendsto_nhdsGT` (ξγ → 0⁺),
  `tendsto_div` (γ/ξγ → d), `eventually_bounds` (eventually `0 < ξγ γ < γ < 2d·ξγ γ`), `exists_window`
  (for every ξ₁ > 0 a γ₁ > 0 with these bounds and `ξγ γ < ξ₁` on `(0, γ₁)`) and `forall_window` (pull back any
  property holding on `(0, ξ₁)` to `(0, γ₁)` — e.g. the AEMeasurable conjunct of `geodesic_ae_unique`);
* pointwise scalar transfers on any probability space (`M : Ω → ℝ`, `0 < ξ < γ < L ξ`);
* the seven statement-level transfers `*_gamma_of_xi`: hypothesis = the body of a frozen ξ-anchor of G, conclusion = the
  body of its γ twin, both word for word (`moment_bound`, `tight_separation_upper/lower`, `upper_tail_limsup/liminf`,
  `small_height`, `neg_moments`). Constants: the same for (1.6), (1.8) upper and the (1.9) limsup; `a/(2d)^{2/3}` for
  (1.8) lower; `C (2d)²` for the (1.9) liminf; `max C 1 ((2d)^{2/3})^{d−1}` for (1.7); `max K 0 ((2d)^{2/3})^q` for
  the negative moments;
* `SmallParameterAllDim.G.Assembly.gamma_param_nonempty`: the frozen anchor `STG.gamma_param_nonempty`, statement byte
  for byte (proof of ST-G-R / AUD-G2's probe).

The γ limit-law anchors are not transfers of the ξ limit laws (different families); their providers apply
`SmallParameterAllDim.G.Scalar.limitLaw_*` (G2-P10a) to the γ tails produced here, with measurability from
`forall_window`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Gamma

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric
open HigherDimLQGContinuity (xiOfGamma xiOfGamma_pos xiOfGamma_spec distExp_eq_gammaQ_iff
  tendsto_xiOfGamma_zero tendsto_div_xiOfGamma)
open SmallParameterAllDim.STG (maxDev)

/-! ## Parameter facts -/

section Param

variable {d : ℕ}

theorem sqrt_two_mul_pos (hd : 2 ≤ d) : (0 : ℝ) < Real.sqrt (2 * d) :=
  Real.sqrt_pos.2 (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)

/-- Any γ-parameterization agrees eventually with HDC's `xiOfGamma d` (uniqueness of `ξ_γ`, AUD-G1/G-A3). -/
theorem eventuallyEq_xiOfGamma (hd : 2 ≤ d) {ξγ : ℝ → ℝ}
    (hξγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) :
    ξγ =ᶠ[𝓝[>] (0 : ℝ)] xiOfGamma d := by
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioo 0 (Real.sqrt (2 * d)) :=
    Ioo_mem_nhdsGT (sqrt_two_mul_pos hd)
  exact (hξγ.and hev).mono fun γ ⟨⟨hpos, hQ⟩, hγ⟩ => (distExp_eq_gammaQ_iff hd hγ hpos).1 hQ

/-- `ξ_γ → 0⁺` as `γ → 0⁺`. -/
theorem tendsto_nhdsGT (hd : 2 ≤ d) {ξγ : ℝ → ℝ}
    (hξγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) :
    Tendsto ξγ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have h0 : Tendsto ξγ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_xiOfGamma_zero hd).congr' (eventuallyEq_xiOfGamma hd hξγ).symm
  exact tendsto_nhdsWithin_iff.2 ⟨h0, hξγ.mono fun γ h => h.1⟩

/-- `γ / ξ_γ → d` as `γ → 0⁺` (G (1.5); HDC `tendsto_div_xiOfGamma`). -/
theorem tendsto_div (hd : 2 ≤ d) {ξγ : ℝ → ℝ}
    (hξγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) :
    Tendsto (fun γ => γ / ξγ γ) (𝓝[>] (0 : ℝ)) (𝓝 (d : ℝ)) :=
  (tendsto_div_xiOfGamma hd).congr' ((eventuallyEq_xiOfGamma hd hξγ).mono fun γ h => by simp [h])

/-- Eventually `0 < γ`, `0 < ξ_γ < γ < 2d ξ_γ`. -/
theorem eventually_bounds (hd : 2 ≤ d) {ξγ : ℝ → ℝ}
    (hξγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ ∧ 0 < ξγ γ ∧ ξγ γ < γ ∧ γ < 2 * d * ξγ γ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hI : Ioo (1 : ℝ) (2 * d) ∈ 𝓝 (d : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [tendsto_div hd hξγ hI, hξγ, self_mem_nhdsWithin] with γ hr hp hγ
  have hpos := hp.1
  refine ⟨hγ, hpos, ?_, ?_⟩
  · have := hr.1
    rwa [lt_div_iff₀ hpos, one_mul] at this
  · have := hr.2
    rwa [div_lt_iff₀ hpos] at this

/-- For every `ξ₁ > 0` there is `γ₁ > 0` such that on `(0, γ₁)`: `ξ_γ ∈ (0, ξ₁)`, `ξ_γ < γ < 2d ξ_γ`. -/
theorem exists_window (hd : 2 ≤ d) {ξγ : ℝ → ℝ}
    (hξγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2)
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ξγ γ ∈ Ioo (0 : ℝ) ξ₁ ∧ ξγ γ < γ ∧ γ < 2 * d * ξγ γ := by
  have h1 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ξγ γ < ξ₁ :=
    (tendsto_nhdsWithin_iff.1 (tendsto_nhdsGT hd hξγ)).1 (Iio_mem_nhds hξ₁)
  have h2 := (eventually_bounds hd hξγ).and h1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨u, hu, fun γ hγ => ?_⟩
  obtain ⟨⟨-, hp, hlt, hL⟩, h1⟩ := hsub hγ
  exact ⟨⟨hp, h1⟩, hlt, hL⟩

/-- Pull a property holding on `(0, ξ₁)` back along `ξ_γ` to some `(0, γ₁)`. -/
theorem forall_window (hd : 2 ≤ d) {ξγ : ℝ → ℝ}
    (hξγ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2)
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) {Q : ℝ → Prop} (hQ : ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, Q ξ) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ ∈ Ioo (0 : ℝ) γ₁, Q (ξγ γ) := by
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_window hd hξγ hξ₁
  exact ⟨γ₁, hγ₁, fun γ hγ => hQ _ (hw γ hγ).1⟩

end Param

/-! ## Pointwise scalar transfers -/

section Pointwise

variable {Ω : Type*}

theorem rpow_two_thirds_le {ξ γ : ℝ} (hξ : 0 < ξ) (hlt : ξ < γ) :
    ξ ^ (2 / 3 : ℝ) ≤ γ ^ (2 / 3 : ℝ) :=
  Real.rpow_le_rpow hξ.le hlt.le (by norm_num)

/-- `γ^{2/3} ≤ L^{2/3} ξ^{2/3}` when `γ < L ξ`. -/
theorem rpow_two_thirds_le_mul {ξ γ L : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ) (hL : γ < L * ξ) :
    γ ^ (2 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ) := by
  have hL0 : 0 < L := by
    by_contra h
    have : L * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hξ.le
    linarith
  rw [← Real.mul_rpow hL0.le hξ.le]
  exact Real.rpow_le_rpow hγ.le hL.le (by norm_num)

/-- (1.6): `M ≥ 0`-free moment transfer. -/
theorem moment_le [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ} {p C ξ γ : ℝ} (hp : 0 < p) (hξ : 0 < ξ) (hlt : ξ < γ)
    (h : ∫⁻ ω, ENNReal.ofReal (M ω) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3))) :
    ∫⁻ ω, ENNReal.ofReal (M ω) ^ p ∂P ≤ ENNReal.ofReal (max C 0 * γ ^ (2 * p / 3)) := by
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc C * ξ ^ (2 * p / 3) ≤ max C 0 * ξ ^ (2 * p / 3) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ.le _)
    _ ≤ max C 0 * γ ^ (2 * p / 3) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hξ.le hlt.le (by positivity))
          (le_max_right _ _)

/-- (1.8) upper: `{A < M/γ^{2/3}} ⊆ {A < M/ξ^{2/3}}` for `A > 0`, `0 < ξ < γ`. -/
theorem setOf_lt_div_subset {M : Ω → ℝ} {A ξ γ : ℝ} (hA : 0 < A) (hξ : 0 < ξ) (hlt : ξ < γ) :
    {ω | A < M ω / γ ^ (2 / 3 : ℝ)} ⊆ {ω | A < M ω / ξ ^ (2 / 3 : ℝ)} := by
  intro ω (hω : A < M ω / γ ^ (2 / 3 : ℝ))
  show A < M ω / ξ ^ (2 / 3 : ℝ)
  have hγ : 0 < γ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (hξ.trans hlt) _
  have hM : 0 < M ω := by
    have := hA.trans hω
    exact (div_pos_iff_of_pos_right hγ).1 this
  exact hω.trans_le (div_le_div_of_nonneg_left hM.le (Real.rpow_pos_of_pos hξ _)
    (rpow_two_thirds_le hξ hlt))

/-- (1.8) lower: `{M/γ^{2/3} < a/L^{2/3}} ⊆ {M/ξ^{2/3} < a}` for `a ≥ 0`, `0 < ξ`, `0 < γ < L ξ`. -/
theorem setOf_div_lt_subset {M : Ω → ℝ} {a ξ γ L : ℝ} (ha : 0 ≤ a) (hξ : 0 < ξ) (hγ : 0 < γ)
    (hL : γ < L * ξ) :
    {ω | M ω / γ ^ (2 / 3 : ℝ) < a / L ^ (2 / 3 : ℝ)} ⊆ {ω | M ω / ξ ^ (2 / 3 : ℝ) < a} := by
  have hL0 : 0 < L := by
    by_contra h
    have : L * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hξ.le
    linarith
  have hLr : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hγr : 0 < γ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hγ _
  have hξr : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ _
  intro ω (hω : M ω / γ ^ (2 / 3 : ℝ) < a / L ^ (2 / 3 : ℝ))
  show M ω / ξ ^ (2 / 3 : ℝ) < a
  rw [div_lt_iff₀ hγr] at hω
  rw [div_lt_iff₀ hξr]
  calc M ω < a / L ^ (2 / 3 : ℝ) * γ ^ (2 / 3 : ℝ) := hω
    _ ≤ a / L ^ (2 / 3 : ℝ) * (L ^ (2 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_two_thirds_le_mul hξ hγ hL) (div_nonneg ha hLr.le)
    _ = a * ξ ^ (2 / 3 : ℝ) := by field_simp

/-- (1.9) limsup: `{A γ^{2/3} < M} ⊆ {A ξ^{2/3} < M}` for `A ≥ 0`, `0 < ξ < γ`. -/
theorem setOf_mul_lt_subset {M : Ω → ℝ} {A ξ γ : ℝ} (hA : 0 ≤ A) (hξ : 0 < ξ) (hlt : ξ < γ) :
    {ω | A * γ ^ (2 / 3 : ℝ) < M ω} ⊆ {ω | A * ξ ^ (2 / 3 : ℝ) < M ω} := fun _ hω =>
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rpow_two_thirds_le hξ hlt) hA) hω

/-- (1.9) liminf: `{(A L^{2/3}) ξ^{2/3} < M} ⊆ {A γ^{2/3} < M}` for `A ≥ 0`, `0 < ξ`, `0 < γ < L ξ`. -/
theorem setOf_mul_lt_subset' {M : Ω → ℝ} {A ξ γ L : ℝ} (hA : 0 ≤ A) (hξ : 0 < ξ) (hγ : 0 < γ)
    (hL : γ < L * ξ) :
    {ω | A * L ^ (2 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ) < M ω} ⊆ {ω | A * γ ^ (2 / 3 : ℝ) < M ω} :=
  fun _ hω => lt_of_le_of_lt (show A * γ ^ (2 / 3 : ℝ) ≤ A * L ^ (2 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ) by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_two_thirds_le_mul hξ hγ hL) hA) hω

/-- (1.7): small-ball transfer. If `P{M ≤ b ξ^{2/3}} ≤ C b^κ` for all `b ∈ (0,1]`, then for `0 < ξ`, `0 < γ < L ξ`,
`P{M ≤ a γ^{2/3}} ≤ max C 1 (L^{2/3})^κ a^κ` for all `a ∈ (0,1]`. -/
theorem measure_le_mul_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    {C κ ξ γ L : ℝ} (hκ : 0 ≤ κ) (hξ : 0 < ξ) (hγ : 0 < γ) (hL : γ < L * ξ)
    (hsb : ∀ b ∈ Ioc (0 : ℝ) 1,
      P {ω | M ω ≤ b * ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * b ^ κ))
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    P {ω | M ω ≤ a * γ ^ (2 / 3 : ℝ)} ≤
      ENNReal.ofReal (max C 1 * (L ^ (2 / 3 : ℝ)) ^ κ * a ^ κ) := by
  have hξr : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ _
  have hγr : 0 < γ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hγ _
  set r := γ ^ (2 / 3 : ℝ) / ξ ^ (2 / 3 : ℝ) with hr_def
  have hr0 : 0 < r := div_pos hγr hξr
  have hrL : r ≤ L ^ (2 / 3 : ℝ) := by
    rw [hr_def, div_le_iff₀ hξr]
    exact rpow_two_thirds_le_mul hξ hγ hL
  set b := a * r with hb_def
  have hb0 : 0 < b := mul_pos ha.1 hr0
  have hset : {ω | M ω ≤ a * γ ^ (2 / 3 : ℝ)} = {ω | M ω ≤ b * ξ ^ (2 / 3 : ℝ)} := by
    have : a * γ ^ (2 / 3 : ℝ) = b * ξ ^ (2 / 3 : ℝ) := by
      rw [hb_def, hr_def]; field_simp
    rw [this]
  have hkey : b ^ κ ≤ (L ^ (2 / 3 : ℝ)) ^ κ * a ^ κ := by
    rw [hb_def, Real.mul_rpow ha.1.le hr0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr0.le hrL hκ)
      (Real.rpow_nonneg ha.1.le _)
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hbk : 0 ≤ b ^ κ := Real.rpow_nonneg hb0.le _
  rw [hset, show max C 1 * (L ^ (2 / 3 : ℝ)) ^ κ * a ^ κ =
    max C 1 * ((L ^ (2 / 3 : ℝ)) ^ κ * a ^ κ) by ring]
  rcases le_or_gt b 1 with hb1 | hb1
  · refine (hsb b ⟨hb0, hb1⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * b ^ κ ≤ max C 1 * b ^ κ := mul_le_mul_of_nonneg_right (le_max_left _ _) hbk
      _ ≤ max C 1 * ((L ^ (2 / 3 : ℝ)) ^ κ * a ^ κ) :=
          mul_le_mul_of_nonneg_left hkey (by linarith)
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ b ^ κ := Real.one_le_rpow hb1.le hκ
    calc (1 : ℝ) ≤ (L ^ (2 / 3 : ℝ)) ^ κ * a ^ κ := h1.trans hkey
      _ ≤ max C 1 * ((L ^ (2 / 3 : ℝ)) ^ κ * a ^ κ) :=
          le_mul_of_one_le_left (by linarith) hC1

/-- Negative moments transfer: from `∫⁻ (M/ξ^{2/3})^{−q} ≤ K` to
`∫⁻ (M/γ^{2/3})^{−q} ≤ max K 0 (L^{2/3})^q` for `0 < ξ`, `0 < γ < L ξ`, `0 ≤ q`. -/
theorem lintegral_neg_le [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ} {K q ξ γ L : ℝ}
    (hq : 0 ≤ q) (hξ : 0 < ξ) (hγ : 0 < γ) (hL : γ < L * ξ)
    (h : ∫⁻ ω, ENNReal.ofReal (M ω / ξ ^ (2 / 3 : ℝ)) ^ (-q) ∂P ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (M ω / γ ^ (2 / 3 : ℝ)) ^ (-q) ∂P ≤
      ENNReal.ofReal (max K 0 * (L ^ (2 / 3 : ℝ)) ^ q) := by
  have hξr : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ _
  have hγr : 0 < γ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hγ _
  set s := ξ ^ (2 / 3 : ℝ) / γ ^ (2 / 3 : ℝ) with hs_def
  have hs0 : 0 < s := div_pos hξr hγr
  have hsinv : s⁻¹ ≤ L ^ (2 / 3 : ℝ) := by
    rw [hs_def, inv_div, div_le_iff₀ hξr]
    exact rpow_two_thirds_le_mul hξ hγ hL
  have hc : s ^ (-q) ≤ (L ^ (2 / 3 : ℝ)) ^ q := by
    rw [Real.rpow_neg hs0.le, ← Real.inv_rpow hs0.le]
    exact Real.rpow_le_rpow (inv_nonneg.2 hs0.le) hsinv hq
  have hpt : ∀ ω, ENNReal.ofReal (M ω / γ ^ (2 / 3 : ℝ)) ^ (-q) =
      ENNReal.ofReal (M ω / ξ ^ (2 / 3 : ℝ)) ^ (-q) * ENNReal.ofReal (s ^ (-q)) := by
    intro ω
    have : M ω / γ ^ (2 / 3 : ℝ) = M ω / ξ ^ (2 / 3 : ℝ) * s := by
      rw [hs_def]; field_simp
    rw [this, ENNReal.ofReal_mul' hs0.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos hs0]
  simp_rw [hpt]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc (∫⁻ ω, ENNReal.ofReal (M ω / ξ ^ (2 / 3 : ℝ)) ^ (-q) ∂P) * ENNReal.ofReal (s ^ (-q))
      ≤ ENNReal.ofReal (max K 0) * ENNReal.ofReal ((L ^ (2 / 3 : ℝ)) ^ q) :=
        mul_le_mul' (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          (ENNReal.ofReal_le_ofReal hc)
    _ = ENNReal.ofReal (max K 0 * (L ^ (2 / 3 : ℝ)) ^ q) :=
        (ENNReal.ofReal_mul (le_max_right _ _)).symm

end Pointwise

/-! ## limsup / liminf along `ξ_γ` -/

theorem limsup_le_of_comp {f g : ℝ → ℝ≥0∞} {ξγ : ℝ → ℝ}
    (hξγ : Tendsto ξγ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)))
    (h : ∀ᶠ γ in 𝓝[>] (0 : ℝ), g γ ≤ f (ξγ γ)) :
    limsup g (𝓝[>] (0 : ℝ)) ≤ limsup f (𝓝[>] (0 : ℝ)) :=
  (limsup_le_limsup h).trans (hξγ.limsup_comp_le_limsup (u := f))

theorem le_liminf_of_comp {f g : ℝ → ℝ≥0∞} {ξγ : ℝ → ℝ}
    (hξγ : Tendsto ξγ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)))
    (h : ∀ᶠ γ in 𝓝[>] (0 : ℝ), f (ξγ γ) ≤ g γ) :
    liminf f (𝓝[>] (0 : ℝ)) ≤ liminf g (𝓝[>] (0 : ℝ)) :=
  (hξγ.liminf_le_liminf_comp (u := f)).trans (liminf_le_liminf h)


/-! ## Statement-level transfers: frozen ξ-anchor body ⟹ frozen γ-anchor body (word for word) -/

/-- (1.6): `moment_bound` ⟹ `moment_bound_gamma` (same constant up to `max C 0`). -/
theorem moment_bound_gamma_of_xi
    (H :
      ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
        ∫⁻ ω, ENNReal.ofReal (maxDev d (η ξ ω)) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3))) :
    ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η (ξγ γ) ω)) ^ p ∂P ≤ ENNReal.ofReal (C * γ ^ (2 * p / 3)) := by
  intro d hd p hp
  obtain ⟨C, hC⟩ := H d hd p hp
  refine ⟨max C 0, fun ξ₀ hξ₀ D hD ξγ hξγ => ?_⟩
  obtain ⟨ξ₁, hξ₁, H1⟩ := hC ξ₀ hξ₀ D hD
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_window hd hξγ hξ₁
  refine ⟨γ₁, hγ₁, ?_⟩
  intro Ω _ P _ h hh η hη γ hγ
  obtain ⟨hξ, hlt, -⟩ := hw γ hγ
  exact moment_le hp hξ.1 hlt (H1 P h hh η hη _ hξ)

/-- (1.8) upper: `tight_separation_upper` ⟹ `tight_separation_gamma_upper` (same `A`). -/
theorem tight_separation_gamma_upper_of_xi
    (H :
      ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
        P {ω | A < maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal ε) :
    ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      P {ω | A < maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal ε := by
  intro d hd ε hε
  obtain ⟨A, hA, hC⟩ := H d hd ε hε
  refine ⟨A, hA, fun ξ₀ hξ₀ D hD ξγ hξγ => ?_⟩
  obtain ⟨ξ₁, hξ₁, H1⟩ := hC ξ₀ hξ₀ D hD
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_window hd hξγ hξ₁
  refine ⟨γ₁, hγ₁, ?_⟩
  intro Ω _ P _ h hh η hη γ hγ
  obtain ⟨hξ, hlt, -⟩ := hw γ hγ
  exact (measure_mono (setOf_lt_div_subset (M := fun ω => maxDev d (η (ξγ γ) ω)) hA hξ.1 hlt)).trans
    (H1 P h hh η hη _ hξ)

/-- (1.8) lower: `tight_separation_lower` ⟹ `tight_separation_gamma_lower` (`a/(2d)^{2/3}`). -/
theorem tight_separation_gamma_lower_of_xi
    (H :
      ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
        P {ω | maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ) < a} ≤ ENNReal.ofReal ε) :
    ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      P {ω | maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ) < a} ≤ ENNReal.ofReal ε := by
  intro d hd ε hε
  obtain ⟨a, ha, hC⟩ := H d hd ε hε
  have hd' : (0 : ℝ) < 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨a / (2 * (d : ℝ)) ^ (2 / 3 : ℝ), div_pos ha (Real.rpow_pos_of_pos hd' _),
    fun ξ₀ hξ₀ D hD ξγ hξγ => ?_⟩
  obtain ⟨ξ₁, hξ₁, H1⟩ := hC ξ₀ hξ₀ D hD
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_window hd hξγ hξ₁
  refine ⟨γ₁, hγ₁, ?_⟩
  intro Ω _ P _ h hh η hη γ hγ
  obtain ⟨hξ, -, hL⟩ := hw γ hγ
  exact (measure_mono (setOf_div_lt_subset (M := fun ω => maxDev d (η (ξγ γ) ω)) ha.le hξ.1 hγ.1
    hL)).trans (H1 P h hh η hη _ hξ)

/-- (1.9) upper: `upper_tail_limsup` ⟹ `upper_tail_gamma_limsup` (same `c, C`). -/
theorem upper_tail_gamma_limsup_of_xi
    (H :
      ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ A : ℝ, 1 ≤ A →
        limsup (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) ≤
          ENNReal.ofReal (C * Real.exp (-c * A ^ 3))) :
    ∀ (d : ℕ), 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      limsup (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)) ≤
        ENNReal.ofReal (C * Real.exp (-c * A ^ 3)) := by
  intro d hd
  obtain ⟨c, C, hc, hC, H1⟩ := H d hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro ξ₀ hξ₀ D hD ξγ hξγ Ω _ P _ h hh η hη A hA
  refine le_trans ?_ (H1 ξ₀ hξ₀ D hD P h hh η hη A hA)
  refine limsup_le_of_comp (f := fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)})
    (tendsto_nhdsGT hd hξγ) ?_
  filter_upwards [eventually_bounds hd hξγ] with γ hγ
  exact measure_mono (setOf_mul_lt_subset (M := fun ω => maxDev d (η (ξγ γ) ω)) (by linarith)
    hγ.2.1 hγ.2.2.1)

/-- (1.9) lower: `upper_tail_liminf` ⟹ `upper_tail_gamma_liminf` (`C (2d)²`). -/
theorem upper_tail_gamma_liminf_of_xi
    (H :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ A : ℝ, 1 ≤ A →
        ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
          liminf (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ))) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
        liminf (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)) := by
  intro d hd
  obtain ⟨C, hC, H1⟩ := H d hd
  have hd1 : (1 : ℝ) ≤ 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd0 : (0 : ℝ) ≤ 2 * d := by linarith
  refine ⟨C * (2 * (d : ℝ)) ^ 2, mul_pos hC (by positivity), ?_⟩
  intro ξ₀ hξ₀ D hD ξγ hξγ Ω _ P _ h hh η hη A hA
  have hA' : 1 ≤ A * (2 * (d : ℝ)) ^ (2 / 3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hd1 (by norm_num))
  have hpow : (A * (2 * (d : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 = A ^ 3 * (2 * (d : ℝ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * (d : ℝ)) ^ (2 / 3 : ℝ)), ← Real.rpow_mul hd0]
    norm_num
  have key := H1 ξ₀ hξ₀ D hD P h hh η hη _ hA'
  rw [hpow] at key
  rw [show -(C * (2 * (d : ℝ)) ^ 2) * A ^ 3 = -C * (A ^ 3 * (2 * (d : ℝ)) ^ 2) by ring]
  refine key.trans ?_
  refine le_liminf_of_comp
    (f := fun ξ : ℝ => P {ω | A * (2 * (d : ℝ)) ^ (2 / 3 : ℝ) * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)})
    (tendsto_nhdsGT hd hξγ) ?_
  filter_upwards [eventually_bounds hd hξγ] with γ hγ
  exact measure_mono (setOf_mul_lt_subset' (M := fun ω => maxDev d (η (ξγ γ) ω)) (by linarith)
    hγ.2.1 hγ.1 hγ.2.2.2)

/-- (1.7): `small_height` ⟹ `small_height_gamma` (`max C 1 ((2d)^{2/3})^{d−1}`). -/
theorem small_height_gamma_of_xi
    (H :
      ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ,
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
        P {ω | maxDev d (η ξ ω) ≤ a * ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
      P {ω | maxDev d (η (ξγ γ) ω) ≤ a * γ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1)) := by
  intro d hd
  obtain ⟨C, hC⟩ := H d hd
  have hκ : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨max C 1 * ((2 * (d : ℝ)) ^ (2 / 3 : ℝ)) ^ ((d : ℝ) - 1), fun ξ₀ hξ₀ D hD ξγ hξγ => ?_⟩
  obtain ⟨ξ₁, hξ₁, H1⟩ := hC ξ₀ hξ₀ D hD
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_window hd hξγ hξ₁
  refine ⟨γ₁, hγ₁, ?_⟩
  intro Ω _ P _ h hh η hη γ hγ a ha
  obtain ⟨hξ, -, hL⟩ := hw γ hγ
  exact measure_le_mul_le (M := fun ω => maxDev d (η (ξγ γ) ω)) hκ hξ.1 hγ.1 hL
    (fun b hb => H1 P h hh η hη _ hξ b hb) ha

/-- Negative moments: `neg_moments` ⟹ `neg_moments_gamma` (`max K 0 ((2d)^{2/3})^q`). -/
theorem neg_moments_gamma_of_xi
    (H :
      ∀ (d : ℕ), 2 ≤ d → ∀ q : ℝ, 0 < q → q < (d : ℝ) - 1 → ∃ K : ℝ,
      ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
      ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : ℝ → Ω → C(unitInterval, Rd d),
        (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
        ∫⁻ ω, ENNReal.ofReal (maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ^ (-q) ∂P ≤ ENNReal.ofReal K) :
    ∀ (d : ℕ), 2 ≤ d → ∀ q : ℝ, 0 < q → q < (d : ℝ) - 1 → ∃ K : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  intro d hd q hq hqd
  obtain ⟨K, hK⟩ := H d hd q hq hqd
  refine ⟨max K 0 * ((2 * (d : ℝ)) ^ (2 / 3 : ℝ)) ^ q, fun ξ₀ hξ₀ D hD ξγ hξγ => ?_⟩
  obtain ⟨ξ₁, hξ₁, H1⟩ := hK ξ₀ hξ₀ D hD
  obtain ⟨γ₁, hγ₁, hw⟩ := exists_window hd hξγ hξ₁
  refine ⟨γ₁, hγ₁, ?_⟩
  intro Ω _ P _ h hh η hη γ hγ
  obtain ⟨hξ, -, hL⟩ := hw γ hγ
  exact lintegral_neg_le (M := fun ω => maxDev d (η (ξγ γ) ω)) hq.le hξ.1 hγ.1 hL
    (H1 P h hh η hη _ hξ)

end SmallParameterAllDim.G.Gamma

/-! ## Provider of the frozen anchor `STG.gamma_param_nonempty`

Statement byte for byte that of `SmallParameterAllDim/Frozen/G/GammaParamNonempty.lean` (same `open`s); proof of
ST-G-R (`planning/drafts/ST-G-R/GammaParamNonempty.lean`, from AUD-G2's probe), via the parameter facts above. -/

namespace SmallParameterAllDim.G.Assembly

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric

/-- Non-vacuity of the γ-parameterization hypothesis. -/
theorem gamma_param_nonempty :
    ∀ (d : ℕ), 2 ≤ d →
      (∃ ξγ : ℝ → ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) ∧
      ∀ ξγ : ℝ → ℝ, (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
        Tendsto ξγ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  intro d hd
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioo 0 (Real.sqrt (2 * d)) :=
    Ioo_mem_nhdsGT (Gamma.sqrt_two_mul_pos hd)
  refine ⟨⟨HigherDimLQGContinuity.xiOfGamma d, hev.mono fun γ hγ =>
    ⟨HigherDimLQGContinuity.xiOfGamma_pos hd hγ, (HigherDimLQGContinuity.xiOfGamma_spec hd hγ).2⟩⟩,
    fun ξγ hξγ => Gamma.tendsto_nhdsGT hd hξγ⟩

end SmallParameterAllDim.G.Assembly
