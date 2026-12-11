import LBMHigherDim.PCAF.Energy
import ParameterizedWalk.Brownian.ContinuousMartingale

/-!
# The maximal form of the energy inequality (blueprint L2, Lemma L2.8(b))

`IsEnergyPair.lintegral_iSup_sq_sub_le`: `E sup_t |A_t − A'_t|² ≤ 16 c_D (c + c') + 2 c_D²`. The martingale
`M_t = E[A_∞ − A'_∞ | 𝓕_t] = (A_t − A'_t) + (U_t − U'_t)` (a.s., by the Markov identity) and Doob's `L²` inequality on
dyadic grids (ParameterizedWalk's `integral_runningMax_sq_le`) give the bound on the grids; path continuity and Fatou pass
to all times.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m0}

theorem lintegral_ofReal_sq_eq_eLpNorm (g : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P = eLpNorm g 2 P ^ (2 : ℝ) := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := g) (p := 2) two_ne_zero
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := rfl
  rw [h2] at this
  push_cast at this
  rw [this]
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]

theorem memLp_two_of_lintegral {g : Ω → ℝ} (hg : AEStronglyMeasurable g P)
    (hfin : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≠ ⊤) : MemLp g 2 P := by
  refine ⟨hg, ?_⟩
  rw [lintegral_ofReal_sq_eq_eLpNorm] at hfin
  exact lt_top_iff_ne_top.mpr fun h => hfin (by rw [h]; exact ENNReal.top_rpow_of_pos (by norm_num))

/-- `L²` contraction of the conditional expectation. -/
theorem lintegral_sq_condExp_le {m : MeasurableSpace Ω} (X : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((P[X | m] ω) ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
  rw [lintegral_ofReal_sq_eq_eLpNorm, lintegral_ofReal_sq_eq_eLpNorm]
  exact ENNReal.rpow_le_rpow (eLpNorm_condExp_le_eLpNorm X (by norm_num)) (by norm_num)

/-- The filtration along the grid of mesh `h`. -/
def gridFilt (𝓕 : Filtration ℝ≥0 m0) (h : ℝ≥0) : Filtration ℕ m0 where
  seq k := 𝓕 ((k : ℝ≥0) * h)
  mono' := fun _ _ hij => 𝓕.mono (by gcongr)
  le' := fun _ => 𝓕.le _

/-- **Doob's `L²` inequality on a grid** for the martingale `E[X | 𝓕_{kh}]`. -/
theorem lintegral_iSup_grid_condExp_sq_le [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P) (h : ℝ≥0)
    (K : ℕ) :
    ∫⁻ ω, ⨆ k ∈ Finset.range (K + 1), ENNReal.ofReal ((P[X | 𝓕 ((k : ℝ≥0) * h)] ω) ^ 2) ∂P ≤
      4 * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
  set f : ℕ → Ω → ℝ := fun k => P[X | gridFilt 𝓕 h k] with hf
  have hmart : Martingale f (gridFilt 𝓕 h) P := martingale_condExp X _ P
  have hL : ∀ k, MemLp (f k) 2 P := fun k => hX.condExp (by norm_num)
  have hDoob := ParameterizedWalk.integral_runningMax_sq_le hmart hL K
  set S : Ω → ℝ := fun ω => ParameterizedWalk.runningMax (fun k => |f k ω|) K with hS
  have hSL : MemLp S 2 P := ParameterizedWalk.memLp_runningMax (𝒢 := gridFilt 𝓕 h) (a := fun k ω => |f k ω|)
    (fun k => (hmart.1 k).norm) (fun _ _ => abs_nonneg _) (fun k => (hL k).norm) K
  have hpt : ∀ ω, ⨆ k ∈ Finset.range (K + 1), ENNReal.ofReal ((P[X | 𝓕 ((k : ℝ≥0) * h)] ω) ^ 2) ≤
      ENNReal.ofReal (S ω ^ 2) := by
    intro ω
    refine iSup₂_le fun k hk => ENNReal.ofReal_le_ofReal ?_
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : |f k ω| ≤ S ω := ParameterizedWalk.le_runningMax (fun k => |f k ω|) hk'
    have h2 : (P[X | 𝓕 ((k : ℝ≥0) * h)] ω) ^ 2 = |f k ω| ^ 2 := by rw [sq_abs]; rfl
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∫⁻ ω, ⨆ k ∈ Finset.range (K + 1), ENNReal.ofReal ((P[X | 𝓕 ((k : ℝ≥0) * h)] ω) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (S ω ^ 2) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ ω, S ω ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hSL.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (4 * ∫ ω, f K ω ^ 2 ∂P) := ENNReal.ofReal_le_ofReal hDoob
    _ = 4 * ∫⁻ ω, ENNReal.ofReal (f K ω ^ 2) ∂P := by
        rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal (hL K).integrable_sq
          (Eventually.of_forall fun ω => sq_nonneg _)]
        norm_num
    _ ≤ 4 * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P :=
        mul_le_mul_of_nonneg_left (lintegral_sq_condExp_le X) (by positivity)

namespace IsEnergyPair

variable {A A' : Ω → ℝ≥0 → ℝ≥0∞} {U U' : ℝ≥0 → Ω → ℝ≥0∞} {c c' : ℝ≥0}

theorem ae_lt_top (hA : IsEnergyPair 𝓕 P A U c) : ∀ᵐ ω ∂P, ∀ t, A ω t < ⊤ := by
  filter_upwards [hA.path] with ω hω t
  exact lt_of_le_of_lt (le_totalMass hω.2.1 t) (lt_top_iff_ne_top.mpr hω.2.2.2)

theorem integrable_toReal_totalMass [IsProbabilityMeasure P] (hA : IsEnergyPair 𝓕 P A U c) :
    Integrable (fun ω => (totalMass (A ω)).toReal) P :=
  integrable_toReal_of_lintegral_ne_top hA.measurable_totalMass.aemeasurable
    (ne_top_of_le_ne_top ENNReal.coe_ne_top hA.lintegral_totalMass_le)

theorem integrable_toReal_apply [IsProbabilityMeasure P] (hA : IsEnergyPair 𝓕 P A U c) (t : ℝ≥0) :
    Integrable (fun ω => (A ω t).toReal) P := by
  refine integrable_toReal_of_lintegral_ne_top (hA.measurable_apply t).aemeasurable ?_
  refine ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hA.lintegral_totalMass_le) ?_
  refine lintegral_mono_ae ?_
  filter_upwards [hA.path] with ω hω
  exact le_totalMass hω.2.1 t

theorem integrable_toReal_U [IsProbabilityMeasure P] (hA : IsEnergyPair 𝓕 P A U c) (t : ℝ≥0) :
    Integrable (fun ω => (U t ω).toReal) P := by
  refine Integrable.of_bound (((hA.measU t).mono (𝓕.le t) le_rfl).ennreal_toReal.aestronglyMeasurable) (c : ℝ)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_coe_of_le_coe (hA.le t ω)

/-- `∫_s A_∞ = ∫_s A_t + ∫_s U_t` for `s ∈ 𝓕_t` (real form of the Markov identity). -/
theorem setIntegral_totalMass_eq [IsProbabilityMeasure P] (hA : IsEnergyPair 𝓕 P A U c) (t : ℝ≥0) {s : Set Ω}
    (hs : MeasurableSet[𝓕 t] s) :
    ∫ ω in s, (totalMass (A ω)).toReal ∂P = ∫ ω in s, (A ω t).toReal ∂P + ∫ ω in s, (U t ω).toReal ∂P := by
  have hs0 : MeasurableSet s := 𝓕.le t s hs
  have hind : ∀ f : Ω → ℝ≥0∞, (fun ω => s.indicator 1 ω * f ω) = s.indicator f := fun f =>
    funext fun ω => by by_cases h : ω ∈ s <;> simp [h]
  have hm := hA.markov t (s.indicator 1) (Measurable.indicator (m := 𝓕 t) measurable_const hs)
  rw [hind, hind, lintegral_indicator hs0, lintegral_indicator hs0] at hm
  have hm1 : Measurable fun ω => totalMass (A ω) - A ω t := hA.measurable_totalMass.sub (hA.measurable_apply t)
  have hm2 : Measurable fun ω => U t ω := (hA.measU t).mono (𝓕.le t) le_rfl
  have hrem : ∫ ω in s, (totalMass (A ω) - A ω t).toReal ∂P = ∫ ω in s, (U t ω).toReal ∂P := by
    rw [integral_toReal hm1.aemeasurable, integral_toReal hm2.aemeasurable, hm]
    · exact ae_restrict_of_ae (Eventually.of_forall fun ω =>
        lt_of_le_of_lt (hA.le t ω) ENNReal.coe_lt_top)
    · refine ae_restrict_of_ae ?_
      filter_upwards [hA.path] with ω hω
      exact lt_of_le_of_lt tsub_le_self (lt_top_iff_ne_top.mpr hω.2.2.2)
  rw [← hrem, ← integral_add (hA.integrable_toReal_apply t).integrableOn]
  · refine setIntegral_congr_ae hs0 ?_
    filter_upwards [hA.path] with ω hω _
    have h1 := le_totalMass hω.2.1 t
    have h2 : A ω t ≠ ⊤ := ne_top_of_le_ne_top hω.2.2.2 h1
    rw [← ENNReal.toReal_add h2 (ne_top_of_le_ne_top hω.2.2.2 tsub_le_self), add_tsub_cancel_of_le h1]
  · refine Integrable.integrableOn ?_
    exact (hA.integrable_toReal_totalMass.sub (hA.integrable_toReal_apply t)).congr (by
      filter_upwards [hA.path] with ω hω
      have h1 := le_totalMass hω.2.1 t
      exact (ENNReal.toReal_sub_of_le h1 hω.2.2.2).symm)

/-- **The martingale of Lemma L2.8(b)**: `E[A_∞ − A'_∞ | 𝓕_t] = (A_t − A'_t) + (U_t − U'_t)` a.s. -/
theorem ae_eq_condExp [IsProbabilityMeasure P] (hA : IsEnergyPair 𝓕 P A U c) (hA' : IsEnergyPair 𝓕 P A' U' c')
    (t : ℝ≥0) :
    (fun ω => (A ω t).toReal - (A' ω t).toReal + ((U t ω).toReal - (U' t ω).toReal)) =ᵐ[P]
      P[fun ω => (totalMass (A ω)).toReal - (totalMass (A' ω)).toReal | 𝓕 t] := by
  have hXint : Integrable (fun ω => (totalMass (A ω)).toReal - (totalMass (A' ω)).toReal) P :=
    hA.integrable_toReal_totalMass.sub hA'.integrable_toReal_totalMass
  have hgint : Integrable (fun ω => (A ω t).toReal - (A' ω t).toReal + ((U t ω).toReal - (U' t ω).toReal)) P :=
    ((hA.integrable_toReal_apply t).sub (hA'.integrable_toReal_apply t)).add
      ((hA.integrable_toReal_U t).sub (hA'.integrable_toReal_U t))
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hXint (fun s _ _ => hgint.integrableOn) ?_ ?_
  · intro s hs _
    have i1 : Integrable (fun ω => (A ω t).toReal - (A' ω t).toReal) P :=
      (hA.integrable_toReal_apply t).sub (hA'.integrable_toReal_apply t)
    have i2 : Integrable (fun ω => (U t ω).toReal - (U' t ω).toReal) P :=
      (hA.integrable_toReal_U t).sub (hA'.integrable_toReal_U t)
    rw [integral_add i1.integrableOn i2.integrableOn,
      integral_sub (hA.integrable_toReal_apply t).integrableOn (hA'.integrable_toReal_apply t).integrableOn,
      integral_sub (hA.integrable_toReal_U t).integrableOn (hA'.integrable_toReal_U t).integrableOn,
      integral_sub hA.integrable_toReal_totalMass.integrableOn hA'.integrable_toReal_totalMass.integrableOn,
      hA.setIntegral_totalMass_eq t hs, hA'.setIntegral_totalMass_eq t hs]
    ring
  · have hm : Measurable[𝓕 t] fun ω => (A ω t).toReal - (A' ω t).toReal + ((U t ω).toReal - (U' t ω).toReal) :=
      ((hA.meas t).ennreal_toReal.sub (hA'.meas t).ennreal_toReal).add
        ((hA.measU t).ennreal_toReal.sub (hA'.measU t).ennreal_toReal)
    exact (hm.stronglyMeasurable (mα := 𝓕 t)).aestronglyMeasurable

end IsEnergyPair

theorem abs_toReal_sub_le {x y : ℝ≥0∞} {e : ℝ≥0} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (h1 : x ≤ y + e) (h2 : y ≤ x + e) :
    |x.toReal - y.toReal| ≤ e := by
  have a1 : x.toReal ≤ y.toReal + e := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy, ENNReal.coe_ne_top⟩) h1
    rwa [ENNReal.toReal_add hy ENNReal.coe_ne_top, ENNReal.coe_toReal] at this
  have a2 : y.toReal ≤ x.toReal + e := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, ENNReal.coe_ne_top⟩) h2
    rwa [ENNReal.toReal_add hx ENNReal.coe_ne_top, ENNReal.coe_toReal] at this
  rw [abs_le]
  constructor <;> linarith

/-- Dyadic approximation from below: `⌊t 2ⁿ⌋ 2⁻ⁿ → t`, with `⌊t 2ⁿ⌋ ≤ n 2ⁿ` once `t ≤ n`. -/
theorem tendsto_floor_dyadic (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hup : ∀ n : ℕ, (((⌊(t : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) ≤ (t : ℝ) := by
    intro n
    push_cast
    have h1 : ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    calc ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) * (1 / 2) ^ n ≤ t * 2 ^ n * (1 / 2) ^ n := by gcongr
      _ = t := by rw [mul_assoc, ← mul_pow]; norm_num
  have hlow : ∀ n : ℕ, (t : ℝ) - (1 / 2) ^ n ≤ (((⌊(t : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) := by
    intro n
    push_cast
    have h1 : (t : ℝ) * 2 ^ n < ((⌊(t : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have h3 : (t : ℝ) = t * 2 ^ n * (1 / 2) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
    nlinarith
  have hz : Tendsto (fun n : ℕ => (t : ℝ) - (1 / 2) ^ n) atTop (𝓝 t) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_sub (t : ℝ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds hlow hup

theorem floor_dyadic_le {t : ℝ≥0} {n : ℕ} (htn : t ≤ n) : ⌊(t : ℝ) * 2 ^ n⌋₊ ≤ n * 2 ^ n := by
  have : (t : ℝ) * 2 ^ n ≤ ((n * 2 ^ n : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact_mod_cast htn
  exact Nat.floor_le_of_le this

namespace IsEnergyPair

variable {A A' : Ω → ℝ≥0 → ℝ≥0∞} {U U' : ℝ≥0 → Ω → ℝ≥0∞} {c c' : ℝ≥0}

/-- **Lemma L2.8(b)**: `E sup_t |A_t − A'_t|² ≤ 16 c_D (c + c') + 2 c_D²` if `|U − U'| ≤ c_D`. -/
theorem lintegral_iSup_sq_sub_le [IsProbabilityMeasure P] (hA : IsEnergyPair 𝓕 P A U c)
    (hA' : IsEnergyPair 𝓕 P A' U' c') {cD : ℝ≥0} (hD : ∀ t ω, U t ω ≤ U' t ω + cD)
    (hD' : ∀ t ω, U' t ω ≤ U t ω + cD) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (((A ω t).toReal - (A' ω t).toReal) ^ 2) ∂P ≤ 16 * cD * (c + c') + 2 * cD ^ 2 := by
  set X : Ω → ℝ := fun ω => (totalMass (A ω)).toReal - (totalMass (A' ω)).toReal with hXdef
  set Dp : ℝ≥0 → Ω → ℝ := fun t ω => (A ω t).toReal - (A' ω t).toReal with hDp
  have hX2 := hA.lintegral_sq_sub_le hA' hD hD'
  have hXm : Measurable X := hA.measurable_totalMass.ennreal_toReal.sub hA'.measurable_totalMass.ennreal_toReal
  have hfin2 : (2 * (cD : ℝ≥0∞) * (c + c')) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top) ?_
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩
  have hXL : MemLp X 2 P := memLp_two_of_lintegral hXm.aestronglyMeasurable (ne_top_of_le_ne_top hfin2 hX2)
  set h : ℕ → ℝ≥0 := fun n => (1 / 2 : ℝ≥0) ^ n with hh
  set M : ℕ → ℕ → Ω → ℝ := fun n k => P[X | 𝓕 ((k : ℝ≥0) * h n)] with hM
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ k ∈ Finset.range (n * 2 ^ n + 1), ENNReal.ofReal (Dp ((k : ℝ≥0) * h n) ω ^ 2) with hG
  have hDm : ∀ t, Measurable (Dp t) := fun t =>
    (hA.measurable_apply t).ennreal_toReal.sub (hA'.measurable_apply t).ennreal_toReal
  have hGm : ∀ n, Measurable (G n) := fun n =>
    Measurable.iSup fun k => Measurable.iSup fun _ => ((hDm _).pow_const 2).ennreal_ofReal
  -- the identification at all grid points
  have hid : ∀ᵐ ω ∂P, ∀ n k : ℕ, Dp ((k : ℝ≥0) * h n) ω =
      M n k ω - ((U ((k : ℝ≥0) * h n) ω).toReal - (U' ((k : ℝ≥0) * h n) ω).toReal) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    filter_upwards [hA.ae_eq_condExp hA' ((k : ℝ≥0) * h n)] with ω hω
    simp only [hM, hDp, hXdef]
    rw [← hω]
    ring
  -- the grid bound
  have hGn : ∀ n, ∫⁻ ω, G n ω ∂P ≤ 8 * (2 * cD * (c + c')) + 2 * cD ^ 2 := by
    intro n
    have hpt : ∀ᵐ ω ∂P, G n ω ≤
        2 * (⨆ k ∈ Finset.range (n * 2 ^ n + 1), ENNReal.ofReal ((M n k ω) ^ 2)) + 2 * cD ^ 2 := by
      filter_upwards [hid] with ω hω
      refine iSup₂_le fun k hk => ?_
      have hU : |(U ((k : ℝ≥0) * h n) ω).toReal - (U' ((k : ℝ≥0) * h n) ω).toReal| ≤ cD :=
        abs_toReal_sub_le (ne_top_of_le_ne_top ENNReal.coe_ne_top (hA.le _ ω))
          (ne_top_of_le_ne_top ENNReal.coe_ne_top (hA'.le _ ω)) (hD _ ω) (hD' _ ω)
      have hsq : Dp ((k : ℝ≥0) * h n) ω ^ 2 ≤ 2 * (M n k ω) ^ 2 + 2 * (cD : ℝ) ^ 2 := by
        rw [hω n k]
        have := abs_le.mp hU
        nlinarith [sq_nonneg (M n k ω + ((U ((k : ℝ≥0) * h n) ω).toReal - (U' ((k : ℝ≥0) * h n) ω).toReal))]
      calc ENNReal.ofReal (Dp ((k : ℝ≥0) * h n) ω ^ 2) ≤ ENNReal.ofReal (2 * (M n k ω) ^ 2 + 2 * (cD : ℝ) ^ 2) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = 2 * ENNReal.ofReal ((M n k ω) ^ 2) + 2 * cD ^ 2 := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
            simp
        _ ≤ _ := by
            gcongr
            exact le_iSup₂_of_le k hk le_rfl
    have hMm : Measurable fun ω => ⨆ k ∈ Finset.range (n * 2 ^ n + 1), ENNReal.ofReal ((M n k ω) ^ 2) :=
      Measurable.iSup fun k => Measurable.iSup fun _ =>
        ((stronglyMeasurable_condExp.mono (𝓕.le _)).measurable.pow_const 2).ennreal_ofReal
    calc ∫⁻ ω, G n ω ∂P
        ≤ ∫⁻ ω, (2 * (⨆ k ∈ Finset.range (n * 2 ^ n + 1), ENNReal.ofReal ((M n k ω) ^ 2)) + 2 * cD ^ 2) ∂P :=
          lintegral_mono_ae hpt
      _ = 2 * ∫⁻ ω, ⨆ k ∈ Finset.range (n * 2 ^ n + 1), ENNReal.ofReal ((M n k ω) ^ 2) ∂P + 2 * cD ^ 2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hMm, lintegral_const, measure_univ,
            mul_one]
      _ ≤ 2 * (4 * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) + 2 * cD ^ 2 := by
          gcongr
          exact lintegral_iSup_grid_condExp_sq_le X hXL (h n) (n * 2 ^ n)
      _ ≤ 8 * (2 * cD * (c + c')) + 2 * cD ^ 2 := by
          rw [← mul_assoc]
          norm_num
          gcongr
  -- pathwise: the supremum over all times is below `liminf G`
  have hpath : ∀ᵐ ω ∂P, ⨆ t, ENNReal.ofReal (Dp t ω ^ 2) ≤ liminf (fun n => G n ω) atTop := by
    filter_upwards [hA.path, hA'.path] with ω ha hb
    refine iSup_le fun t => ?_
    have hfa : ∀ s, A ω s ≠ ⊤ := fun s => ne_top_of_le_ne_top ha.2.2.2 (le_totalMass ha.2.1 s)
    have hfb : ∀ s, A' ω s ≠ ⊤ := fun s => ne_top_of_le_ne_top hb.2.2.2 (le_totalMass hb.2.1 s)
    have hc : Continuous fun s => Dp s ω :=
      (ENNReal.continuousOn_toReal.comp_continuous ha.2.2.1 hfa).sub
        (ENNReal.continuousOn_toReal.comp_continuous hb.2.2.1 hfb)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Dp (((⌊(t : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * h n) ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (Dp t ω ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (((hc.tendsto t).comp (tendsto_floor_dyadic t)).pow 2)
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop N] with n hn
    refine le_iSup₂_of_le ⌊(t : ℝ) * 2 ^ n⌋₊ ?_ le_rfl
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (floor_dyadic_le (hN.trans (by exact_mod_cast hn))))
  calc ∫⁻ ω, ⨆ t, ENNReal.ofReal (((A ω t).toReal - (A' ω t).toReal) ^ 2) ∂P
      ≤ ∫⁻ ω, liminf (fun n => G n ω) atTop ∂P := lintegral_mono_ae hpath
    _ ≤ liminf (fun n => ∫⁻ ω, G n ω ∂P) atTop := lintegral_liminf_le hGm
    _ ≤ 8 * (2 * cD * (c + c')) + 2 * cD ^ 2 := liminf_le_of_frequently_le' (Frequently.of_forall hGn)
    _ = 16 * cD * (c + c') + 2 * cD ^ 2 := by ring

end IsEnergyPair

end LBMHigherDim.PCAF
