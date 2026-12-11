import MinkowskiContent.Prop92.Defs

/-!
# Proposition 9.2′ (packet MB-4): the smoothed toll (deterministic)

Blueprint B §5 (setting: "A general `[a₀, b₀]` splits into dyadic intervals") and §5.4 (`|χ̄_ε| ≤ ‖ρ‖_∞ A_ε`). For a
length metric `D`, a radius density `ρ` supported in `[vl, vu] ⊂ (0, ∞)` and `ε > 0`:

* `chiBar_eq_integral_toll`: `χ̄_ε = ∫ ρ(v) χ_{vε} dv` (MA-6's `chiBar` is the smoothed toll);
* `ofReal_abs_chiBar_le_sum_tollA`: `|χ̄_ε| ≤ ‖ρ‖_∞ Σ_{j<N} vl 2^j A_{vl 2^j ε}` whenever `vu ≤ vl 2^N`, `N ≥ 1`
  (dyadic splitting of `[vl, vu]` and the substitution `v = a u` on `[a, 2a]`);
* `ofReal_abs_chiBar_le_uSum`: the trivial bound `|χ̄_ε| ≤ U(vl ε) = Σ_{C ∈ {A, A_κ}} V_{vl ε}(C)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun diamIn)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Cube (tcount scount vbar chiBar IsRadDensity tcount_lt_top tcount_anti one_le_tcount
  one_le_scount scount_le_tcount scount_lt_top)
open MinkowskiContent.Scale (cubeExcess)

variable {d : ℕ}

/-- `U(r) = V_r(A) + Σ_κ V_r(A_κ)` (so `excessU m D ε = uSum m D (ε/4)`). -/
def uSum (m : ℕ) (D : ContMetric d) (r : ℝ) : ℝ≥0∞ :=
  cubeExcess D r 0 1 + ∑ κ ∈ descIdx d m 1, cubeExcess D r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)

theorem excessU_eq_uSum (m : ℕ) (D : ContMetric d) (ε : ℝ) : excessU m D ε = uSum m D (ε / 4) := rfl

theorem uSum_anti (m : ℕ) (D : ContMetric d) {r r' : ℝ} (h : r ≤ r') : uSum m D r' ≤ uSum m D r := by
  unfold uSum cubeExcess MinkowskiContent.Scale.cubeCount
  gcongr with κ hκ
  · exact MinkowskiContent.Coarse.internalCoverNum_anti_radius _ _ _ h
  · exact MinkowskiContent.Coarse.internalCoverNum_anti_radius _ _ _ h

/-! ## Lebesgue integrals on the line -/

/-- Substitution `x ↦ c x` (`c > 0`) in a lower integral over `ℝ`. -/
theorem lintegral_comp_mul_left_pos (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, f (c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ x, f x := by
  have hemb : MeasurableEmbedding fun x : ℝ => c * x := measurableEmbedding_mulLeft₀ hc.ne'
  rw [← hemb.lintegral_map, Real.map_volume_mul_left hc.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hc)]
  rfl

/-- **Substitution on a dyadic interval**: `∫_{[a, 2a]} f = a ∫_{[1, 2]} f(a u) du` (`a > 0`). -/
theorem setLIntegral_Icc_two_mul (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ∫⁻ v in Icc a (2 * a), f v = ENNReal.ofReal a * ∫⁻ u in Icc (1 : ℝ) 2, f (a * u) := by
  have hiff : ∀ u : ℝ, a * u ∈ Icc a (2 * a) ↔ u ∈ Icc (1 : ℝ) 2 := fun u => by
    simp only [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_mul_le_mul_left (by linarith) ha, le_of_mul_le_mul_left (by linarith) ha⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hind : (Icc (1 : ℝ) 2).indicator (fun u => f (a * u)) = fun u => (Icc a (2 * a)).indicator f (a * u) := by
    ext u
    by_cases hu : u ∈ Icc (1 : ℝ) 2
    · rw [indicator_of_mem hu, indicator_of_mem ((hiff u).2 hu)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu ((hiff u).1 h))]
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, hind,
    lintegral_comp_mul_left_pos _ ha, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

/-- A dyadic cover of `[vl, vu]`: `Icc vl vu ⊆ ⋃_{j<N} [vl 2^j, vl 2^{j+1}]` if `vu ≤ vl 2^N`, `N ≥ 1`, `vl > 0`. -/
theorem Icc_subset_iUnion_dyadic {vl vu : ℝ} (_hvl : 0 < vl) {N : ℕ} (hN1 : 1 ≤ N) (hN : vu ≤ vl * 2 ^ N) :
    Icc vl vu ⊆ ⋃ j : Fin N, Icc (vl * 2 ^ (j : ℕ)) (vl * 2 ^ ((j : ℕ) + 1)) := by
  classical
  intro v hv
  have hex : ∃ j : ℕ, v ≤ vl * 2 ^ (j + 1) := ⟨N - 1, by rw [Nat.sub_add_cancel hN1]; exact hv.2.trans hN⟩
  set j₀ := Nat.find hex with hj₀
  have hj₀N : j₀ < N := by
    have := Nat.find_min' hex (show v ≤ vl * 2 ^ (N - 1 + 1) by rw [Nat.sub_add_cancel hN1]; exact hv.2.trans hN)
    omega
  refine mem_iUnion.2 ⟨⟨j₀, hj₀N⟩, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
  · simp only [h0, pow_zero, mul_one]; exact hv.1
  · have hmin := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
    rw [Nat.sub_add_cancel hpos] at hmin
    exact (not_le.1 hmin).le

/-- `∫_{[vl, vu]} f ≤ Σ_{j<N} ∫_{[vl 2^j, vl 2^{j+1}]} f`. -/
theorem setLIntegral_Icc_le_sum_dyadic (f : ℝ → ℝ≥0∞) {vl vu : ℝ} (hvl : 0 < vl) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : vu ≤ vl * 2 ^ N) :
    ∫⁻ v in Icc vl vu, f v ≤ ∑ j ∈ Finset.range N, ∫⁻ v in Icc (vl * 2 ^ j) (vl * 2 ^ (j + 1)), f v := by
  calc ∫⁻ v in Icc vl vu, f v
      ≤ ∫⁻ v in ⋃ j : Fin N, Icc (vl * 2 ^ (j : ℕ)) (vl * 2 ^ ((j : ℕ) + 1)), f v :=
        lintegral_mono_set (Icc_subset_iUnion_dyadic hvl hN1 hN)
    _ ≤ ∑' j : Fin N, ∫⁻ v in Icc (vl * 2 ^ (j : ℕ)) (vl * 2 ^ ((j : ℕ) + 1)), f v := lintegral_iUnion_le _ _
    _ = ∑ j : Fin N, ∫⁻ v in Icc (vl * 2 ^ (j : ℕ)) (vl * 2 ^ ((j : ℕ) + 1)), f v := tsum_fintype _
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => ∫⁻ v in Icc (vl * 2 ^ j) (vl * 2 ^ (j + 1)), f v) N

/-- A dyadic exponent covering `[vl, vu]`. -/
theorem exists_dyadic_cover {vl vu : ℝ} (hvl : 0 < vl) : ∃ N : ℕ, 1 ≤ N ∧ vu ≤ vl * 2 ^ N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (vu / vl) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N + 1, by omega, ?_⟩
  rw [div_lt_iff₀ hvl] at hN
  have : (2 : ℝ) ^ N ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

/-! ## The smoothed counts as integrals -/

section Smoothed

variable {ρ : ℝ → ℝ} {vl vu : ℝ}

theorem measurable_tcount_mul (D : ContMetric d) (a : Fin d → ℝ) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measurable fun v : ℝ => (tcount D a s (v * ε) : ℝ≥0∞) := by
  refine Antitone.measurable fun v w hvw => ?_
  exact ENat.toENNReal_le.2 (tcount_anti D a s (mul_le_mul_of_nonneg_right hvw hε))

theorem rho_mul_tcount_lt_top (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (v : ℝ) :
    ENNReal.ofReal (ρ v) * (tcount D a s (v * ε) : ℝ≥0∞) < ⊤ := by
  by_cases hv : v ∈ Icc vl vu
  · have h := tcount_lt_top hD a hs (mul_pos (hρ.pos.trans_le hv.1) hε)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENat.toENNReal_lt_top.2 h)
  · rw [hρ.eq_zero_of_notMem hv, ENNReal.ofReal_zero, zero_mul]; exact ENNReal.zero_lt_top

theorem integrable_rho_mul_tcount (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength)
    (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    Integrable fun v => ρ v * ((tcount D a s (v * ε) : ℝ≥0∞).toReal - 1) := by
  have hFm : Measurable fun v => ENNReal.ofReal (ρ v) * (tcount D a s (v * ε) : ℝ≥0∞) :=
    hρ.measurable.ennreal_ofReal.mul (measurable_tcount_mul D a s hε.le)
  have h1 := integrable_toReal_of_lintegral_ne_top hFm.aemeasurable (scount_lt_top hρ hD a hs hε).ne
  have h2 : Integrable fun v => ρ v * (tcount D a s (v * ε) : ℝ≥0∞).toReal :=
    h1.congr (ae_of_all _ fun v => by
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ.nonneg v)])
  refine (h2.sub hρ.integrable).congr (ae_of_all _ fun v => ?_)
  simp only [Pi.sub_apply]; ring

/-- **`V̄_ε(C) = ∫ ρ(v) V_{vε}(C) dv`** for a length metric (`ε > 0`). -/
theorem vbar_eq_integral (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    vbar ρ D a s ε = ∫ v, ρ v * ((tcount D a s (v * ε) : ℝ≥0∞).toReal - 1) := by
  have hFm : Measurable fun v => ENNReal.ofReal (ρ v) * (tcount D a s (v * ε) : ℝ≥0∞) :=
    hρ.measurable.ennreal_ofReal.mul (measurable_tcount_mul D a s hε.le)
  have h1 : (scount ρ D a s ε).toReal = ∫ v, ρ v * (tcount D a s (v * ε) : ℝ≥0∞).toReal := by
    rw [MinkowskiContent.Cube.scount, ← integral_toReal hFm.aemeasurable
      (ae_of_all _ (rho_mul_tcount_lt_top hρ hD a hs hε))]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ.nonneg v)]
  have hI : Integrable fun v => ρ v * (tcount D a s (v * ε) : ℝ≥0∞).toReal := by
    have := (integrable_rho_mul_tcount hρ hD a hs hε).add hρ.integrable
    refine this.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply]; ring
  rw [vbar, h1]
  calc (∫ v, ρ v * (tcount D a s (v * ε) : ℝ≥0∞).toReal) - 1 =
      (∫ v, ρ v * (tcount D a s (v * ε) : ℝ≥0∞).toReal) - ∫ v, ρ v := by rw [hρ.integral]
    _ = ∫ v, (ρ v * (tcount D a s (v * ε) : ℝ≥0∞).toReal - ρ v) := (integral_sub hI hρ.integrable).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun v => by ring)

/-- **The smoothed toll is the `ρ`-average of the toll**: `χ̄_ε = ∫ ρ(v) χ_{vε} dv` (length metric, `m ≥ 1`,
`ε > 0`). -/
theorem chiBar_eq_integral_toll (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 1 ≤ m) {D : ContMetric d}
    (hD : D.IsLength) {ε : ℝ} (hε : 0 < ε) :
    chiBar ρ m D 0 1 ε = ∫ v, ρ v * toll m D (v * ε) := by
  have hcs : (0 : ℝ) < 1 / (m : ℝ) ^ 1 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  unfold chiBar
  rw [vbar_eq_integral hρ hD 0 one_pos hε,
    Finset.sum_congr rfl fun κ _ => vbar_eq_integral hρ hD (descCorner 0 1 m 1 κ) hcs hε,
    ← integral_finsetSum _ fun κ _ => integrable_rho_mul_tcount hρ hD _ hcs hε,
    ← integral_sub (integrable_rho_mul_tcount hρ hD 0 one_pos hε)
      (integrable_finsetSum _ fun κ _ => integrable_rho_mul_tcount hρ hD _ hcs hε)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [toll, mul_sub, Finset.mul_sum]

/-- `|χ̄_ε| ≤ ∫ ρ(v) |χ_{vε}| dv`. -/
theorem ofReal_abs_chiBar_le_lintegral (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 1 ≤ m) {D : ContMetric d}
    (hD : D.IsLength) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal |chiBar ρ m D 0 1 ε| ≤ ∫⁻ v, ENNReal.ofReal (ρ v) * ENNReal.ofReal |toll m D (v * ε)| := by
  rw [chiBar_eq_integral_toll hρ hm hD hε, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun v => ?_))
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hρ.nonneg v), ENNReal.ofReal_mul (hρ.nonneg v)]

/-- `∫ ρ f ≤ ‖ρ‖_∞ ∫_{[vl, vu]} f`. -/
theorem lintegral_rho_mul_le (hρ : IsRadDensity ρ vl vu) {M : ℝ} (hM : ∀ v, ρ v ≤ M) (f : ℝ → ℝ≥0∞) :
    ∫⁻ v, ENNReal.ofReal (ρ v) * f v ≤ ENNReal.ofReal M * ∫⁻ v in Icc vl vu, f v := by
  calc ∫⁻ v, ENNReal.ofReal (ρ v) * f v ≤ ∫⁻ v, (Icc vl vu).indicator (fun v => ENNReal.ofReal M * f v) v := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ Icc vl vu
        · rw [indicator_of_mem hv]; gcongr; exact hM v
        · rw [hρ.eq_zero_of_notMem hv, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    _ = ∫⁻ v in Icc vl vu, ENNReal.ofReal M * f v := lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal M * ∫⁻ v in Icc vl vu, f v := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Dyadic splitting** (blueprint B §5 setting): for a length metric, `ε > 0`, `ρ ≤ M`, `vu ≤ vl 2^N`, `N ≥ 1`:
`|χ̄_ε| ≤ M Σ_{j<N} vl 2^j A_{vl 2^j ε}`. -/
theorem ofReal_abs_chiBar_le_sum_tollA (hρ : IsRadDensity ρ vl vu) {M : ℝ} (hM : ∀ v, ρ v ≤ M) {m : ℕ}
    (hm : 1 ≤ m) {D : ContMetric d} (hD : D.IsLength) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : vu ≤ vl * 2 ^ N) :
    ENNReal.ofReal |chiBar ρ m D 0 1 ε| ≤
      ENNReal.ofReal M * ∑ j ∈ Finset.range N, ENNReal.ofReal (vl * 2 ^ j) * tollA m D (vl * 2 ^ j * ε) := by
  refine (ofReal_abs_chiBar_le_lintegral hρ hm hD hε).trans ((lintegral_rho_mul_le hρ hM _).trans ?_)
  gcongr
  refine (setLIntegral_Icc_le_sum_dyadic _ hρ.pos hN1 hN).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  have ha : 0 < vl * 2 ^ j := by have := hρ.pos; positivity
  have e : vl * 2 ^ (j + 1) = 2 * (vl * 2 ^ j) := by ring
  rw [e, setLIntegral_Icc_two_mul _ ha, tollA]
  congr 1
  refine lintegral_congr fun u => ?_
  congr 3
  ring

/-- `V̄_ε(C) ≥ 0` for a length metric. -/
theorem vbar_nonneg (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength) (a : Fin d → ℝ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : 0 ≤ vbar ρ D a s ε := by
  have h1 := one_le_scount hρ D a hs.le ε
  have h2 := scount_lt_top hρ hD a hs hε
  unfold vbar
  have : (1 : ℝ) ≤ (scount ρ D a s ε).toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono h2.ne h1
  linarith

/-- `V̄_ε(C) ≤ V_{vl ε}(C)` (as `ℝ≥0∞`). -/
theorem ofReal_vbar_le_cubeExcess (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength)
    (a : Fin d → ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ENNReal.ofReal (vbar ρ D a s ε) ≤ cubeExcess D (vl * ε) a s := by
  have h1 := scount_le_tcount hρ D a s hε.le
  have hfin : (tcount D a s (vl * ε) : ℝ≥0∞) ≠ ⊤ :=
    ENat.toENNReal_ne_top.2 (tcount_lt_top hD a hs (mul_pos hρ.pos hε)).ne
  unfold vbar cubeExcess
  calc ENNReal.ofReal ((scount ρ D a s ε).toReal - 1)
      ≤ ENNReal.ofReal ((tcount D a s (vl * ε) : ℝ≥0∞).toReal - 1) := by
        gcongr
    _ = (tcount D a s (vl * ε) : ℝ≥0∞) - 1 := by
        rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_one]
    _ = _ := rfl

/-- **The trivial bound** `|χ̄_ε| ≤ U(vl ε)` (length metric, `m ≥ 1`, `ε > 0`). -/
theorem ofReal_abs_chiBar_le_uSum (hρ : IsRadDensity ρ vl vu) {m : ℕ} (hm : 1 ≤ m) {D : ContMetric d}
    (hD : D.IsLength) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal |chiBar ρ m D 0 1 ε| ≤ uSum m D (vl * ε) := by
  have hcs : (0 : ℝ) < 1 / (m : ℝ) ^ 1 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hA := vbar_nonneg hρ hD 0 one_pos hε
  have hK : ∀ κ ∈ descIdx d m 1, 0 ≤ vbar ρ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε :=
    fun κ _ => vbar_nonneg hρ hD _ hcs hε
  have hS := Finset.sum_nonneg hK
  have habs : |chiBar ρ m D 0 1 ε| ≤ vbar ρ D 0 1 ε +
      ∑ κ ∈ descIdx d m 1, vbar ρ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε := by
    unfold chiBar
    rw [abs_le]; constructor <;> linarith
  calc ENNReal.ofReal |chiBar ρ m D 0 1 ε|
      ≤ ENNReal.ofReal (vbar ρ D 0 1 ε +
          ∑ κ ∈ descIdx d m 1, vbar ρ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε) :=
        ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal (vbar ρ D 0 1 ε) +
          ∑ κ ∈ descIdx d m 1, ENNReal.ofReal (vbar ρ D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε) := by
        rw [ENNReal.ofReal_add hA hS, ENNReal.ofReal_sum_of_nonneg hK]
    _ ≤ uSum m D (vl * ε) := by
        unfold uSum
        gcongr with κ hκ
        · exact ofReal_vbar_le_cubeExcess hρ hD 0 one_pos hε
        · exact ofReal_vbar_le_cubeExcess hρ hD _ hcs hε

end Smoothed

end MinkowskiContent.Prop92
