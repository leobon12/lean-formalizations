import SmallParameterAllDim.G.Height.Lemma73
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.G.Geodesic.Unique
import SmallParameterAllDim.R2.Inputs.Strong
import SmallParameterAllDim.Frozen.G.Defs.AXi
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGMetric.Select.GeodSelector
import HigherDimLQGMetric.Sec4.Lemma41Uniform

/-!
# G: Theorem B — (1.11) and (1.6) (packet G2-P7f of PLAN-G)

Source: G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Theorem B (p. 4), proof p. 21, from
Proposition 7.2 (7.3) (p. 18), Lemma 7.3 (7.6) (p. 19) and Lemma 7.4 (7.7) (p. 20).

Notation: `λ = 1 − ξ Q_ξ` (`Q_ξ = distExp d ξ`), `ℓ = |λ|`, `δ = ξ^{2/3}`, `M = maxDev d η`,
`m_p = ‖M‖_{L^p(normLGFLaw d)}` (`mpNormTB`, the body of PG-L43's planned `mpNorm`).

Inputs:
* Lemma 7.3: landed, `SmallParameterAllDim.G.lemma73_exponentLower` (G2-P7d).
* Proposition 7.2 (G2-P7c) and Lemma 7.4 (G2-P7e): still being proved; taken as the named hypotheses `Prop72Stmt d`
  and `Lemma74Stmt d` below (G2.md §7.2(a), §7.4(a), with PLAN-G's conventions for G §§6–8: `normLGFLaw d`, every
  strong assignment at `ξ ∈ (0, ξ₃]`, every a.s. constant-speed geodesic family `η`).

Main results:
* `theoremB`: for every `d ≥ 2`, from `Prop72Stmt d` and `Lemma74Stmt d`: (1.11) `−Cξ² ≤ λ ≤ Cξ^{4/3}` for small `ξ`
  and every strong `D`, and (1.6) `E M^p ≤ C_p ξ^{2p/3}` for every `p > 0`, on every probability space carrying the
  pinned field and every a.s. geodesic family.
* `theoremB_exponent_bound`, `theoremB_moment_bound`: the exact statements of the frozen anchors
  `SmallParameterAllDim.STG.exponent_bound` and `SmallParameterAllDim.STG.moment_bound`, from
  `∀ d, 2 ≤ d → Prop72Stmt d` and `∀ d, 2 ≤ d → Lemma74Stmt d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-! ## The inputs still being proved (planned statements, as named hypotheses) -/

/-- `m_p = ‖M‖_{L^p}` on `normLGFLaw d`, `M = maxDev d (η g)` (G (4.1); the body of PG-L43's planned `mpNorm` and of
G2-P6c's `mpNormL61`). -/
def mpNormTB (d : ℕ) (p : ℝ) (η : DistRd d → C(unitInterval, Rd d)) : ℝ :=
  (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p)

/-- **G2-P7c `prop72_firstHeightBound`, (7.3)** (G Proposition 7.2, p. 18): for every fixed `p ≥ 4(d+1)` there is
`C_p` with `m_p ≤ C_p (δ + √ℓ)` for small `ξ` (every strong assignment, every a.s. geodesic family). -/
def Prop72Stmt (d : ℕ) : Prop :=
  ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d),
      (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      mpNormTB d p η ≤ C * (ξ ^ ((2 : ℝ) / 3) + Real.sqrt |1 - ξ * distExp d ξ|)

/-- **G2-P7e `lemma74_midpoint`, (7.7)** (G Lemma 7.4, p. 20): fix `p ≥ 4(d+1)`; for every `ε > 0` (G's `η`) there
is `C_{p,ε}` such that, whenever `λ ≥ 0` and `ξ` is small, `λ ≤ ε m_p² + C ξ √m_p + C δ²`. -/
def Lemma74Stmt (d : ℕ) : Prop :=
  ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∀ ε : ℝ, 0 < ε → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d),
      (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      0 ≤ 1 - ξ * distExp d ξ →
      1 - ξ * distExp d ξ ≤
        ε * mpNormTB d p η ^ 2 + C * ξ * Real.sqrt (mpNormTB d p η) + C * (ξ ^ ((2 : ℝ) / 3)) ^ 2

/-! ## Elementary facts -/

theorem mpNormTB_nonneg (p : ℝ) (η : DistRd d → C(unitInterval, Rd d)) : 0 ≤ mpNormTB d p η :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

theorem maxDev_le_add_dist (η η' : C(unitInterval, Rd d)) :
    STG.maxDev d η ≤ STG.maxDev d η' + dist η η' := by
  have hb : ∀ ζ : C(unitInterval, Rd d),
      BddAbove (range fun t : unitInterval => Metric.infDist (ζ t) (segment ℝ (0 : Rd d) (e₁ d))) :=
    fun ζ => (isCompact_range ((Metric.continuous_infDist_pt _).comp ζ.continuous)).bddAbove
  unfold STG.maxDev
  refine ciSup_le fun t => ?_
  calc Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d))
      ≤ Metric.infDist (η' t) (segment ℝ (0 : Rd d) (e₁ d)) + dist (η t) (η' t) :=
        Metric.infDist_le_infDist_add_dist
    _ ≤ (⨆ s : unitInterval, Metric.infDist (η' s) (segment ℝ (0 : Rd d) (e₁ d))) + dist η η' :=
        add_le_add (le_ciSup (hb η') t) (ContinuousMap.dist_apply_le_dist t)

/-- `maxDev d` is 1-Lipschitz on `C([0,1], ℝ^d)`, hence continuous. -/
theorem continuous_maxDevTB : Continuous (STG.maxDev d) :=
  (LipschitzWith.of_le_add (maxDev_le_add_dist (d := d))).continuous

/-- `(ξ^{1/3})^n = ξ^{n/3}`. -/
theorem rpow_third_pow {ξ : ℝ} (hξ : 0 ≤ ξ) (n : ℕ) : (ξ ^ ((1 : ℝ) / 3)) ^ n = ξ ^ ((n : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hξ]; congr 1; ring

/-- `(λ^{1/4})^n = λ^{n/4}`. -/
theorem rpow_quarter_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ ((1 : ℝ) / 4)) ^ n = x ^ ((n : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring

/-- The absorption constant of the proof of Theorem B. -/
def tbK (c C₄ : ℝ) : ℝ := 2 * (1 / 4 + C₄ * c + C₄ * c * max 1 (4 * C₄ * c) + C₄)

theorem tbK_nonneg {c C₄ : ℝ} (hc : 0 ≤ c) (hC₄ : 0 ≤ C₄) : 0 ≤ tbK c C₄ := by
  unfold tbK; have : 0 ≤ max 1 (4 * C₄ * c) := le_max_of_le_left zero_le_one; positivity

/-- **The absorption step of the proof of Theorem B** (G p. 21), in the variables `s = ξ^{1/3}` (`δ = s²`, `ξ = s³`,
`δ² = s⁴`), `u = λ^{1/4}` (`√λ = u²`, `λ = u⁴`), `w = √m`: from `m ≤ c² (δ + √λ)` (Prop 7.2) and
`λ ≤ ε m² + C₄ ξ √m + C₄ δ²` with `ε = 1/(4(2c⁴+1))` (Lemma 7.4), `λ ≤ tbK c C₄ · δ²`. -/
theorem tb_absorb {s u w c C₄ : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hw : 0 ≤ w) (hc : 0 ≤ c) (hC₄ : 0 ≤ C₄)
    (hw2 : w ^ 2 ≤ c ^ 2 * (s ^ 2 + u ^ 2))
    (h74 : u ^ 4 ≤ 1 / (4 * (2 * c ^ 4 + 1)) * (w ^ 2) ^ 2 + C₄ * s ^ 3 * w + C₄ * s ^ 4) :
    u ^ 4 ≤ tbK c C₄ * s ^ 4 := by
  -- `w ≤ c (s + u)`
  have hwle : w ≤ c * (s + u) := by
    have h1 : w ^ 2 ≤ (c * (s + u)) ^ 2 := by
      have : c ^ 2 * (s ^ 2 + u ^ 2) ≤ (c * (s + u)) ^ 2 := by
        have : 0 ≤ c ^ 2 * (2 * s * u) := by positivity
        nlinarith
      linarith
    exact (pow_le_pow_iff_left₀ hw (by positivity) two_ne_zero).1 h1
  -- `ε m² ≤ (δ² + λ)/4`
  have hm2 : 1 / (4 * (2 * c ^ 4 + 1)) * (w ^ 2) ^ 2 ≤ 1 / 4 * (s ^ 4 + u ^ 4) := by
    have h1 : (w ^ 2) ^ 2 ≤ (c ^ 2 * (s ^ 2 + u ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hw2 2
    have h2 : (c ^ 2 * (s ^ 2 + u ^ 2)) ^ 2 ≤ 2 * c ^ 4 * (s ^ 4 + u ^ 4) := by
      have : 0 ≤ c ^ 4 * (s ^ 2 - u ^ 2) ^ 2 := by positivity
      nlinarith
    have hpos : 0 < 4 * (2 * c ^ 4 + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
    have h3 : 0 ≤ s ^ 4 + u ^ 4 := by positivity
    nlinarith
  -- `C₄ ξ √m ≤ C₄ c δ² + C₄ c s³ u`
  have hmid : C₄ * s ^ 3 * w ≤ C₄ * c * s ^ 4 + C₄ * c * (s ^ 3 * u) := by
    have : C₄ * s ^ 3 * w ≤ C₄ * s ^ 3 * (c * (s + u)) :=
      mul_le_mul_of_nonneg_left hwle (by positivity)
    nlinarith
  -- Young: `C₄ c s³ u ≤ u⁴/4 + C₄ c k s⁴`, `k = max 1 (4 C₄ c)`
  set k : ℝ := max 1 (4 * C₄ * c) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkK : 4 * C₄ * c ≤ k := le_max_right _ _
  have hC : 0 ≤ C₄ * c := mul_nonneg hC₄ hc
  have hyoung : C₄ * c * (s ^ 3 * u) ≤ u ^ 4 / 4 + C₄ * c * k * s ^ 4 := by
    rcases le_or_gt u (k * s) with hus | hus
    · have : s ^ 3 * u ≤ s ^ 3 * (k * s) := mul_le_mul_of_nonneg_left hus (by positivity)
      have h' : C₄ * c * (s ^ 3 * u) ≤ C₄ * c * (s ^ 3 * (k * s)) := mul_le_mul_of_nonneg_left this hC
      have : 0 ≤ u ^ 4 / 4 := by positivity
      nlinarith
    · have hk0 : 0 < k := by linarith
      have hsk : k * s ≤ u := hus.le
      -- `k³ s³ ≤ u³`
      have h3 : (k * s) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hsk 3
      have hk3 : k ≤ k ^ 3 := by
        have : 0 ≤ k * (k - 1) * (k + 1) := mul_nonneg (mul_nonneg hk0.le (by linarith)) (by linarith)
        nlinarith
      -- `4 C₄ c s³ u ≤ k³ s³ u ≤ u⁴`
      have h4 : 4 * (C₄ * c) * (s ^ 3 * u) ≤ k ^ 3 * (s ^ 3 * u) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : k ^ 3 * (s ^ 3 * u) ≤ u ^ 4 := by
        have : k ^ 3 * (s ^ 3 * u) = (k * s) ^ 3 * u := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right h3 hu
        nlinarith
      have : 0 ≤ C₄ * c * k * s ^ 4 := by have := hk0.le; positivity
      linarith
  have : u ^ 4 ≤ 2 * (1 / 4 + C₄ * c + C₄ * c * k + C₄) * s ^ 4 := by nlinarith
  simpa [tbK, hk] using this

/-! ## (1.11) -/

/-- Existence of a measurable a.s. geodesic family under `normLGFLaw d`, and a.s. uniqueness on any probability space
carrying the pinned field (`ae_existsUnique_constSpeedGeod`, PG-L41; Borel selector
`HigherDimLQGMetric.exists_measurable_geodSelector`). -/
theorem exists_measurable_geodFamily (hd : 2 ≤ d) :
    ∃ sel : C(Rd d × Rd d, ℝ) → C(unitInterval, Rd d), Measurable sel ∧
      ∀ ξ ∈ subcritSet d, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
        ∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (sel (D (h ω)).1) ∧
          ∀ η : C(unitInterval, Rd d), IsConstSpeedGeod (D (h ω)) 0 (e₁ d) η → η = sel (D (h ω)).1 := by
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodSelector (d := d) 0 (e₁ d)
  refine ⟨sel, hselm, fun ξ hξ D hD Ω _ P _ h hh => ?_⟩
  filter_upwards [ae_existsUnique_constSpeedGeod hd hξ hD P hh] with ω hω
  have hs := (hsel (D (h ω)) hω.exists).1
  exact ⟨hs, fun η hη => hω.unique hη hs⟩

/-- `ξ ∈ (0, ξ₁]` with `ξ₁ < ξ_c(d)` is subcritical. -/
theorem mem_subcritSet_of_le (hd : 2 ≤ d) {ξ ξ₁ : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ ≤ ξ₁) (hc : ξ₁ < xiCrit d) :
    ξ ∈ subcritSet d := by
  rw [subcritSet_eq_Ioo hd]; exact ⟨hξ, hξ₁.trans_lt hc⟩

/-- **(1.11) with the window recorded**: from Prop 7.2 and Lemma 7.4 (and the landed Lemma 7.3), there are `C ≥ 0` and
`0 < ξ₁ ≤ 1`, `ξ₁ < ξ_c(d)`, with `−C ξ² ≤ λ ≤ C ξ^{4/3}` for `ξ ∈ (0, ξ₁]` and every strong `D` at `ξ`. -/
theorem theoremB_exponent_aux (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) :
    ∃ C ξ₁ : ℝ, 0 ≤ C ∧ 0 < ξ₁ ∧ ξ₁ ≤ 1 ∧ ξ₁ < xiCrit d ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        -C * ξ ^ 2 ≤ 1 - ξ * distExp d ξ ∧ 1 - ξ * distExp d ξ ≤ C * ξ ^ ((4 : ℝ) / 3) := by
  have hp₀ : 4 * ((d : ℝ) + 1) ≤ 4 * ((d : ℝ) + 1) := le_rfl
  obtain ⟨ξa, C₂, hξa, H72⟩ := h72 _ hp₀
  set C₂' : ℝ := max C₂ 0 with hC₂'
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  set c : ℝ := Real.sqrt C₂' with hcdef
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = C₂' := Real.sq_sqrt hC₂'
  obtain ⟨ξb, C₄, hξb, H74⟩ := h74 _ hp₀ (1 / (4 * (2 * c ^ 4 + 1))) (by positivity)
  set C₄' : ℝ := max C₄ 0 with hC₄'
  have hC₄' : 0 ≤ C₄' := le_max_right _ _
  obtain ⟨C₃, ξc, hC₃, hξc, H73⟩ := lemma73_exponentLower hd
  obtain ⟨sel, -, hsel⟩ := exists_measurable_geodFamily hd
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  have hcrit : 0 < xiCrit d := xiCrit_pos hd
  set K : ℝ := tbK c C₄' with hKdef
  have hK : 0 ≤ K := tbK_nonneg hc hC₄'
  set ξ₁ : ℝ := min (min ξa ξb) (min ξc (min 1 (xiCrit d / 2))) with hξ₁def
  have hξ₁ : 0 < ξ₁ := lt_min (lt_min hξa hξb) (lt_min hξc (lt_min one_pos (by linarith)))
  have hξ₁1 : ξ₁ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ₁c : ξ₁ < xiCrit d :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by linarith)
  refine ⟨max C₃ K, ξ₁, le_max_of_le_left hC₃, hξ₁, hξ₁1, hξ₁c, fun ξ hξ D hD => ?_⟩
  obtain ⟨hξ0, hξle⟩ := hξ
  have hξa' : ξ ≤ ξa := hξle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξb' : ξ ≤ ξb := hξle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξc' : ξ ≤ ξc := hξle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsub : ξ ∈ subcritSet d := mem_subcritSet_of_le hd hξ0 hξle hξ₁c
  -- the measurable a.s. geodesic family `η' g = sel (D g)`
  set η' : DistRd d → C(unitInterval, Rd d) := fun g => sel (D g).1 with hη'def
  have hη' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g) := by
    filter_upwards [hsel ξ hsub D hD (normLGFLaw d) id hid] with g hg
    exact hg.1
  set lam : ℝ := 1 - ξ * distExp d ξ with hlam
  have hlow : -C₃ * ξ ^ 2 ≤ lam := H73 ξ ⟨hξ0, hξc'⟩ D hD
  refine ⟨?_, ?_⟩
  · have : -max C₃ K * ξ ^ 2 ≤ -C₃ * ξ ^ 2 := by
      have := le_max_left C₃ K
      have : 0 ≤ ξ ^ 2 := sq_nonneg ξ
      nlinarith
    linarith
  · have hδ2 : 0 ≤ ξ ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hξ0.le _
    suffices hmain : lam ≤ K * ξ ^ ((4 : ℝ) / 3) by
      have := mul_le_mul_of_nonneg_right (le_max_right C₃ K) hδ2
      linarith
    rcases lt_or_ge lam 0 with hneg | hpos
    · have : 0 ≤ K * ξ ^ ((4 : ℝ) / 3) := mul_nonneg hK hδ2
      linarith
    -- `λ ≥ 0`: the absorption argument
    set m : ℝ := mpNormTB d (4 * ((d : ℝ) + 1)) η' with hmdef
    have hm0 : 0 ≤ m := mpNormTB_nonneg _ _
    set s : ℝ := ξ ^ ((1 : ℝ) / 3) with hsdef
    set u : ℝ := lam ^ ((1 : ℝ) / 4) with hudef
    set w : ℝ := Real.sqrt m with hwdef
    have hs0 : 0 ≤ s := Real.rpow_nonneg hξ0.le _
    have hu0 : 0 ≤ u := Real.rpow_nonneg hpos _
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = ξ ^ ((2 : ℝ) / 3) := by rw [rpow_third_pow hξ0.le]; norm_num
    have hs3 : s ^ 3 = ξ := by rw [rpow_third_pow hξ0.le]; norm_num
    have hs4 : s ^ 4 = ξ ^ ((4 : ℝ) / 3) := by rw [rpow_third_pow hξ0.le]; norm_num
    have hu2 : u ^ 2 = Real.sqrt lam := by
      rw [rpow_quarter_pow hpos, Real.sqrt_eq_rpow]; norm_num
    have hu4 : u ^ 4 = lam := by rw [rpow_quarter_pow hpos]; norm_num
    have hw2m : w ^ 2 = m := Real.sq_sqrt hm0
    -- Prop 7.2: `m ≤ c² (δ + √λ)`
    have hw2 : w ^ 2 ≤ c ^ 2 * (s ^ 2 + u ^ 2) := by
      have h := H72 ξ ⟨hξ0, hξa'⟩ D hD η' hη'
      rw [← hlam, abs_of_nonneg hpos] at h
      rw [hw2m, hc2, hs2, hu2]
      have hX : 0 ≤ ξ ^ ((2 : ℝ) / 3) + Real.sqrt lam := by positivity
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
    -- Lemma 7.4
    have h74' : u ^ 4 ≤ 1 / (4 * (2 * c ^ 4 + 1)) * (w ^ 2) ^ 2 + C₄' * s ^ 3 * w + C₄' * s ^ 4 := by
      have h := H74 ξ ⟨hξ0, hξb'⟩ D hD η' hη' hpos
      rw [← hlam] at h
      rw [hu4, hw2m, hs3, hs4]
      have e : (ξ ^ ((2 : ℝ) / 3)) ^ 2 = ξ ^ ((4 : ℝ) / 3) := by rw [← hs2, ← hs4]; ring
      rw [e] at h
      have h1 : C₄ * ξ * Real.sqrt m ≤ C₄' * ξ * w := by
        have : 0 ≤ ξ * Real.sqrt m := mul_nonneg hξ0.le (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_right (le_max_left C₄ 0) this
        simpa [mul_assoc] using this
      have h2 : C₄ * ξ ^ ((4 : ℝ) / 3) ≤ C₄' * ξ ^ ((4 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hδ2
      linarith
    have := tb_absorb hs0 hu0 hw0 hc hC₄' hw2 h74'
    rw [hu4, hs4] at this
    exact this

/-- `ℓ = |λ| ≤ C δ²` from (1.11), for `0 < ξ ≤ 1`. -/
theorem abs_lam_le_of_bounds {C ξ lam : ℝ} (hC : 0 ≤ C) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hlo : -C * ξ ^ 2 ≤ lam) (hhi : lam ≤ C * ξ ^ ((4 : ℝ) / 3)) : |lam| ≤ C * ξ ^ ((4 : ℝ) / 3) := by
  have h2 : ξ ^ 2 ≤ ξ ^ ((4 : ℝ) / 3) := by
    rw [show ξ ^ 2 = ξ ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
  rw [abs_le]
  refine ⟨?_, hhi⟩
  have := mul_le_mul_of_nonneg_left h2 hC
  linarith

/-! ## (1.6) -/

/-- **(1.6) under `normLGFLaw d`**: for every `p > 0` there are `C` and `ξ₁ > 0` with `E M^p ≤ C ξ^{2p/3}` for
`ξ ∈ (0, ξ₁]`, every strong `D` and every a.s. geodesic family `η`. (Prop 7.2 at order `q = max p (4(d+1))`,
`ℓ ≤ C δ²` from (1.11), Lyapunov's inequality `‖M‖_p ≤ ‖M‖_q`.) -/
theorem theoremB_moment_normal (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) :
    ∀ p : ℝ, 0 < p → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ξ₁ < xiCrit d ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
        ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d) ≤
          ENNReal.ofReal (C * ξ ^ (2 * p / 3)) := by
  intro p hp
  set q : ℝ := max p (4 * ((d : ℝ) + 1)) with hqdef
  have hpq : p ≤ q := le_max_left _ _
  have hq0 : 0 < q := hp.trans_le hpq
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    exact this.trans (le_max_right _ _)
  obtain ⟨ξq, Cq, hξq, H72⟩ := h72 q (le_max_right _ _)
  obtain ⟨ξu, Cu, hξu, Hu⟩ := maxDev_moment_uniform hd q hq1
  obtain ⟨CB, ξB, hCB, hξB, hξB1, hξBc, HB⟩ := theoremB_exponent_aux hd h72 h74
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodFamily hd
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  set Cq' : ℝ := max Cq 0 with hCq'
  have hCq' : 0 ≤ Cq' := le_max_right _ _
  set A : ℝ := Cq' * (1 + Real.sqrt CB) with hAdef
  have hA : 0 ≤ A := by positivity
  refine ⟨A ^ p, min (min ξq ξu) ξB, lt_min (lt_min hξq hξu) hξB, (min_le_right _ _).trans_lt hξBc,
    fun ξ hξ D hD η hη => ?_⟩
  obtain ⟨hξ0, hξle⟩ := hξ
  have hξq' : ξ ≤ ξq := hξle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξu' : ξ ≤ ξu := hξle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξB' : ξ ≤ ξB := hξle.trans (min_le_right _ _)
  have hξ1 : ξ ≤ 1 := hξB'.trans hξB1
  have hsub : ξ ∈ subcritSet d := mem_subcritSet_of_le hd hξ0 hξB' hξBc
  -- the measurable family and `η = η'` a.s.
  set η' : DistRd d → C(unitInterval, Rd d) := fun g => sel (D g).1 with hη'def
  have hη'm : Measurable η' := hselm.comp (measurable_subtype_coe.comp hD.measurable)
  have hae := hsel ξ hsub D hD (normLGFLaw d) id hid
  have hη' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g) := by
    filter_upwards [hae] with g hg; exact hg.1
  have hηη' : ∀ᵐ g ∂(normLGFLaw d), η g = η' g := by
    filter_upwards [hae, hη] with g hg hg'; exact hg.2 _ hg'
  have hI : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d) =
      ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hηη'] with g hg; rw [hg]
  rw [hI]
  -- the bound on `m_q`
  set X : ℝ := A * ξ ^ ((2 : ℝ) / 3) with hXdef
  have hδ : 0 ≤ ξ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hξ0.le _
  have hX : 0 ≤ X := mul_nonneg hA hδ
  have hmq : mpNormTB d q η' ≤ X := by
    have h := H72 ξ ⟨hξ0, hξq'⟩ D hD η' hη'
    obtain ⟨hlo, hhi⟩ := HB ξ ⟨hξ0, hξB'⟩ D hD
    have hℓ := abs_lam_le_of_bounds hCB hξ0 hξ1 hlo hhi
    have hsq : Real.sqrt |1 - ξ * distExp d ξ| ≤ Real.sqrt CB * ξ ^ ((2 : ℝ) / 3) := by
      have e : Real.sqrt (CB * ξ ^ ((4 : ℝ) / 3)) = Real.sqrt CB * ξ ^ ((2 : ℝ) / 3) := by
        rw [Real.sqrt_mul hCB, Real.sqrt_eq_rpow (ξ ^ _), ← Real.rpow_mul hξ0.le]; norm_num
      rw [← e]; exact Real.sqrt_le_sqrt hℓ
    have hY : 0 ≤ ξ ^ ((2 : ℝ) / 3) + Real.sqrt |1 - ξ * distExp d ξ| := by positivity
    calc mpNormTB d q η' ≤ Cq * (ξ ^ ((2 : ℝ) / 3) + Real.sqrt |1 - ξ * distExp d ξ|) := h
      _ ≤ Cq' * (ξ ^ ((2 : ℝ) / 3) + Real.sqrt |1 - ξ * distExp d ξ|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hY
      _ ≤ Cq' * (ξ ^ ((2 : ℝ) / 3) + Real.sqrt CB * ξ ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCq'
      _ = X := by rw [hXdef, hAdef]; ring
  -- finiteness of the `q`-th moment
  have hJ := Hu ξ ⟨hξ0, hξu'⟩ D hD (normLGFLaw d) id hid η' hη'
  set J : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ q ∂(normLGFLaw d) with hJdef
  have hJtop : J ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJ
  -- Lyapunov
  set f : DistRd d → ℝ := fun g => STG.maxDev d (η' g) with hfdef
  have hfm : AEStronglyMeasurable f (normLGFLaw d) :=
    (continuous_maxDevTB.measurable.comp hη'm).aestronglyMeasurable
  have hen : ∀ g, ‖f g‖ₑ = ENNReal.ofReal (STG.maxDev d (η' g)) := fun g => by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (GoodEvent.maxDev_nonneg _)]
  have hly := eLpNorm'_le_eLpNorm'_of_exponent_le hp hpq (normLGFLaw d) hfm
  simp only [eLpNorm', hen] at hly
  set I : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) with hIdef
  have hJq : J ^ (1 / q) = ENNReal.ofReal (mpNormTB d q η') := by
    rw [mpNormTB, ← hJdef, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hJtop]
  have h1 : I ^ (1 / p) ≤ ENNReal.ofReal X := by
    refine hly.trans ?_
    rw [hJq]
    exact ENNReal.ofReal_le_ofReal hmq
  have h2 : I = (I ^ (1 / p)) ^ p := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [h2]
  calc (I ^ (1 / p)) ^ p ≤ ENNReal.ofReal X ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = ENNReal.ofReal (X ^ p) := ENNReal.ofReal_rpow_of_nonneg hX hp.le
    _ = ENNReal.ofReal (A ^ p * ξ ^ (2 * p / 3)) := by
        congr 1
        rw [hXdef, Real.mul_rpow hA hδ, ← Real.rpow_mul hξ0.le]
        congr 2; ring

/-- **(1.6) on every probability space carrying the pinned field**: the law transfer of `theoremB_moment_normal`
(a.s. uniqueness of the geodesic, the Borel selector, `P.map h = normLGFLaw d`). -/
theorem theoremB_moment (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) :
    ∀ p : ℝ, 0 < p → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3)) := by
  intro p hp
  obtain ⟨C, ξ₁, hξ₁, hξ₁c, H⟩ := theoremB_moment_normal hd h72 h74 p hp
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodFamily hd
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  have hPn : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  refine ⟨C, ξ₁, hξ₁, fun ξ hξ D hD Ω _ P _ h hh η hη => ?_⟩
  have hsub : ξ ∈ subcritSet d := mem_subcritSet_of_le hd hξ.1 hξ.2 hξ₁c
  set η' : DistRd d → C(unitInterval, Rd d) := fun g => sel (D g).1 with hη'def
  have hη'm : Measurable η' := hselm.comp (measurable_subtype_coe.comp hD.measurable)
  have hη' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g) := by
    filter_upwards [hsel ξ hsub D hD (normLGFLaw d) id hid] with g hg; exact hg.1
  have hηη' : ∀ᵐ ω ∂P, η ω = η' (h ω) := by
    filter_upwards [hsel ξ hsub D hD P h hh, hη] with ω hω hω'; exact hω.2 _ hω'
  have hFm : Measurable fun g => ENNReal.ofReal (STG.maxDev d (η' g)) ^ p :=
    (ENNReal.measurable_ofReal.comp (continuous_maxDevTB.measurable.comp hη'm)).pow_const _
  calc ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P
      = ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η' (h ω))) ^ p ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hηη'] with ω hω; rw [hω]
    _ = ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(P.map h) :=
        (lintegral_map hFm hh.1.measurable).symm
    _ = ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) := by
        rw [l9b_map_eq_normLGFLaw hd hh]
    _ ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3)) := H ξ hξ D hD η' hη'

/-! ## Theorem B -/

/-- **G2-P7f. G Theorem B** ((1.11) and (1.6), G p. 4, proof p. 21), for every `d ≥ 2`, from Proposition 7.2
(`Prop72Stmt d`) and Lemma 7.4 (`Lemma74Stmt d`); Lemma 7.3 is the landed `lemma73_exponentLower`. -/
theorem theoremB (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) :
    (∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        -C * ξ ^ 2 ≤ 1 - ξ * distExp d ξ ∧ 1 - ξ * distExp d ξ ≤ C * ξ ^ ((4 : ℝ) / 3)) ∧
    (∀ p : ℝ, 0 < p → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3))) := by
  refine ⟨?_, theoremB_moment hd h72 h74⟩
  obtain ⟨C, ξ₁, -, hξ₁, -, -, H⟩ := theoremB_exponent_aux hd h72 h74
  exact ⟨C, ξ₁, hξ₁, H⟩

/-! ## The frozen anchors' statements -/

/-- **The statement of the frozen anchor `SmallParameterAllDim.STG.exponent_bound`** (Theorem B, (1.11)), from
Prop 7.2 and Lemma 7.4 in every `d ≥ 2`. The strong metric at each small `ξ` exists by
`SmallParameterAllDim.R2.Inputs.strongAt_window`. -/
theorem theoremB_exponent_bound (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d) (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      -C * ξ ^ 2 ≤ 1 - STG.aXi d ξ ∧ 1 - STG.aXi d ξ ≤ C * ξ ^ (4 / 3 : ℝ) := by
  intro d hd
  obtain ⟨C, ξ₁, -, hξ₁, -, hξ₁c, H⟩ := theoremB_exponent_aux hd (h72 d hd) (h74 d hd)
  refine ⟨C, ξ₁, hξ₁, fun ξ hξ => ?_⟩
  obtain ⟨D, hD⟩ := SmallParameterAllDim.R2.Inputs.strongAt_window hd hξ₁c ξ ⟨hξ.1, hξ.2.le⟩
  exact H ξ ⟨hξ.1, hξ.2.le⟩ D hD

/-- **The statement of the frozen anchor `SmallParameterAllDim.STG.moment_bound`** ((1.6)), from Prop 7.2 and
Lemma 7.4 in every `d ≥ 2`. -/
theorem theoremB_moment_bound (h72 : ∀ d : ℕ, 2 ≤ d → Prop72Stmt d) (h74 : ∀ d : ℕ, 2 ≤ d → Lemma74Stmt d) :
    ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ξ ω)) ^ p ∂P ≤ ENNReal.ofReal (C * ξ ^ (2 * p / 3)) := by
  intro d hd p hp
  obtain ⟨C, ξ₂, hξ₂, H⟩ := theoremB_moment hd (h72 d hd) (h74 d hd) p hp
  refine ⟨C, fun ξ₀ hξ₀ D hD => ⟨min ξ₀ ξ₂, lt_min hξ₀ hξ₂, fun P _ h hh η hη ξ hξ => ?_⟩⟩
  have hξa : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  exact H ξ ⟨hξ.1, (hξ.2.trans_le (min_le_right _ _)).le⟩ (D ξ) (hD ξ hξa) P h hh (η ξ) (hη ξ hξa)

end SmallParameterAllDim.G
