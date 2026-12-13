import SmallParameterAllDim.G.Height.TheoremB
import SmallParameterAllDim.G.Assembly.Scalar

/-!
# G (7.11): the cubic-exponential upper tail from the growth of the height moments (packet G2-P7h of PLAN-G)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Proposition 7.5 (p. 21): (7.10)
`limsup_{ξ↓0} ‖M_ξ‖_p / ξ^{2/3} ≤ C_d p^{1/3}` for every fixed `p ≥ p₀ = 4(d+1)`, "consequently" (7.11)
`limsup_{ξ↓0} P[M_ξ > A ξ^{2/3}] ≤ C_d exp(−c_d A³)` for every fixed `A ≥ 1` (Markov with `p = (A/(e C_d))³`; the
bounded range `(A/(eC_d))³ < p₀` is covered by the prefactor `exp p₀`, SV-G2's IMPRECISE note on (7.11)).

Input still being proved (G2-P7g, `G/Height/Prop75.lean`, running): its planned main statement `prop75_momentGrowth`
(G2.md §7.6(a) with PLAN-G's conventions: constants before `ξ`, "small `ξ`" = `∃ ξ₁ > 0, ∀ ξ ∈ Ioc 0 ξ₁`, the law
`normLGFLaw d`, every strong `D`, every a.s. constant-speed geodesic family; the uniform form announced in the
docstring of `G/Height/Prop75.lean`), taken as the named hypothesis `Prop75Stmt d` below. `m_p` is `mpNormTB d p η`
(landed, `G/Height/TheoremB.lean`), definitionally the body of PG-L43's `mpNorm` (`G/Remainder/Energy.lean`).

Main results (namespace `SmallParameterAllDim.G`, every `d ≥ 2`):
* `tail_of_momentGrowth`: Markov at every order `p ≥ p₀` on every probability space carrying the pinned field:
  `P{t < M} ≤ (C p^{1/3} ξ^{2/3} / t)^p` for `ξ` in a `p`-dependent window, `C ≥ 1` independent of `p`;
* `upperTail_of_momentGrowth`: (7.11) with an explicit window: `∃ c K > 0, ∀ A, ∃ ξ₁ > 0, ∀ ξ ∈ (0, ξ₁]`,
  `P{A ξ^{2/3} < M} ≤ K exp(−c A³)` (every `A`, not only `A ≥ 1`), `c = (eC)^{−3}`, `K = exp(4(d+1))`.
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

/-- **G2-P7g `prop75_momentGrowth`, (7.10)** (G Proposition 7.5, p. 21; planned statement, G2.md §7.6(a) with
PLAN-G's conventions): there is `C` (independent of `p`) such that for every `p ≥ 4(d+1)`, for small `ξ` (window
depending on `p`), `m_p ≤ C p^{1/3} ξ^{2/3}` for every strong assignment and every a.s. geodesic family under
`normLGFLaw d`. -/
def Prop75Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d),
      (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      mpNormTB d p η ≤ C * p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3)

/-- **Markov at order `p` from (7.10)**, transferred to every probability space carrying the pinned field (a.s.
uniqueness of the geodesic, the Borel selector `exists_measurable_geodFamily`, `P.map h = normLGFLaw d`). -/
theorem tail_of_momentGrowth (hd : 2 ≤ d) (h75 : Prop75Stmt d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∀ t : ℝ, 0 < t →
          P {ω | t < STG.maxDev d (η ω)} ≤
            ENNReal.ofReal ((C * p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3) / t) ^ p) := by
  obtain ⟨C₀, hC₀⟩ := h75
  refine ⟨max C₀ 1, le_max_right _ _, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨ξa, hξa, Ha⟩ := hC₀ p hp
  obtain ⟨ξu, Cu, hξu, Hu⟩ := maxDev_moment_uniform hd p hp1
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodFamily hd
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  have hPn : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hc := xiCrit_pos hd
  refine ⟨min (min ξa ξu) (xiCrit d / 2), lt_min (lt_min hξa hξu) (by linarith), ?_⟩
  intro ξ hξ D hD Ω _ P _ h hh η hη t ht
  obtain ⟨hξ0, hξle⟩ := hξ
  have hξa' : ξ ≤ ξa := hξle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξu' : ξ ≤ ξu := hξle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsub : ξ ∈ subcritSet d :=
    mem_subcritSet_of_le hd hξ0 hξle ((min_le_right _ _).trans_lt (by linarith))
  -- the measurable family `η'` and `η = η' ∘ h` a.s.
  set η' : DistRd d → C(unitInterval, Rd d) := fun g => sel (D g).1 with hη'def
  have hη'm : Measurable η' := hselm.comp (measurable_subtype_coe.comp hD.measurable)
  have hη' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g) := by
    filter_upwards [hsel ξ hsub D hD (normLGFLaw d) id hid] with g hg; exact hg.1
  have hηη' : ∀ᵐ ω ∂P, η ω = η' (h ω) := by
    filter_upwards [hsel ξ hsub D hD P h hh, hη] with ω hω hω'; exact hω.2 _ hω'
  set f : DistRd d → ℝ := fun g => STG.maxDev d (η' g) with hfdef
  have hfm : Measurable f := continuous_maxDevTB.measurable.comp hη'm
  -- the event on `Ω` is (a.s.) the pull-back of an event under `normLGFLaw d`
  have hS : MeasurableSet {g : DistRd d | t < f g} := measurableSet_lt measurable_const hfm
  have hev : P {ω | t < STG.maxDev d (η ω)} ≤ normLGFLaw d {g | t < f g} := by
    calc P {ω | t < STG.maxDev d (η ω)} ≤ P (h ⁻¹' {g | t < f g}) := by
          refine measure_mono_ae ?_
          filter_upwards [hηη'] with ω hω hmem
          show t < STG.maxDev d (η' (h ω))
          rw [← hω]; exact hmem
      _ = (P.map h) {g | t < f g} := (Measure.map_apply hh.1.measurable hS).symm
      _ = normLGFLaw d {g | t < f g} := by rw [l9b_map_eq_normLGFLaw hd hh]
  -- the moment bound under `normLGFLaw d`
  set X : ℝ := max C₀ 1 * p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3) with hXdef
  have hX : 0 ≤ X := by positivity
  set J : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (f g) ^ p ∂(normLGFLaw d) with hJdef
  have hJtop : J ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Hu ξ ⟨hξ0, hξu'⟩ D hD (normLGFLaw d) id hid η' hη')
  have hm : mpNormTB d p η' ≤ X := by
    refine (Ha ξ ⟨hξ0, hξa'⟩ D hD η' hη').trans ?_
    have h3 : 0 ≤ p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3) := by positivity
    rw [hXdef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h3
  have hJr : J.toReal ≤ X ^ p := by
    have he : J.toReal = (mpNormTB d p η') ^ p := by
      rw [mpNormTB, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [he]
    exact Real.rpow_le_rpow (mpNormTB_nonneg _ _) hm hp0.le
  have hJ : J ≤ ENNReal.ofReal (X ^ p) := by
    rw [← ENNReal.ofReal_toReal hJtop]; exact ENNReal.ofReal_le_ofReal hJr
  have hMk := Scalar.measure_le_le_of_lintegral_rpow (P := normLGFLaw d) hfm.aemeasurable hp0 ht hJ
  calc P {ω | t < STG.maxDev d (η ω)} ≤ normLGFLaw d {g | t < f g} := hev
    _ ≤ normLGFLaw d {g | t ≤ f g} := measure_mono fun g (hg : t < f g) => (le_of_lt hg : t ≤ f g)
    _ ≤ ENNReal.ofReal (X ^ p / t ^ p) := hMk
    _ = ENNReal.ofReal ((X / t) ^ p) := by rw [Real.div_rpow hX ht.le]

/-- `((x^3)^{1/3}) = x` for `x ≥ 0`. -/
theorem cube_rpow_third {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- **G2-P7h. (7.11)** (G Proposition 7.5, p. 21), from (7.10): there are `c, K > 0` such that for every `A` there is
a window `(0, ξ₁]` on which `P{A ξ^{2/3} < M} ≤ K exp(−c A³)`, for every strong `D`, every probability space carrying
the pinned field and every a.s. constant-speed geodesic `0 → e₁`. -/
theorem upperTail_of_momentGrowth (hd : 2 ≤ d) (h75 : Prop75Stmt d) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ A : ℝ, ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
          P {ω | A * ξ ^ ((2 : ℝ) / 3) < STG.maxDev d (η ω)} ≤
            ENNReal.ofReal (K * Real.exp (-c * A ^ 3)) := by
  obtain ⟨C, hC1, HC⟩ := tail_of_momentGrowth hd h75
  set p₀ : ℝ := 4 * ((d : ℝ) + 1) with hp₀
  have hp₀pos : 0 < p₀ := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  set E : ℝ := Real.exp 1 * C with hE
  have hEpos : 0 < E := mul_pos (Real.exp_pos 1) (by linarith)
  refine ⟨(E ^ 3)⁻¹, Real.exp p₀, by positivity, Real.exp_pos _, fun A => ?_⟩
  have hcA : -(E ^ 3)⁻¹ * A ^ 3 = -(A / E) ^ 3 := by rw [div_pow]; ring
  by_cases hA : p₀ ≤ (A / E) ^ 3
  · -- Markov at `p = (A/(eC))³`
    set p : ℝ := (A / E) ^ 3 with hpdef
    have hApos : 0 < A / E := by
      by_contra hneg
      rw [not_lt] at hneg
      have : (A / E) ^ 3 ≤ 0 := by
        have : (A / E) ^ 3 = -((-(A / E)) ^ 3) := by ring
        rw [this]; have : 0 ≤ (-(A / E)) ^ 3 := pow_nonneg (by linarith) 3
        linarith
      linarith
    have hA0 : 0 < A := by
      have := mul_pos hApos hEpos; rwa [div_mul_cancel₀ _ hEpos.ne'] at this
    obtain ⟨ξ₁, hξ₁, H⟩ := HC p hA
    refine ⟨ξ₁, hξ₁, fun ξ hξ D hD Ω _ P _ h hh η hη => ?_⟩
    have hδ : 0 < ξ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hξ.1 _
    refine (H ξ hξ D hD P h hh η hη _ (mul_pos hA0 hδ)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hp3 : p ^ ((1 : ℝ) / 3) = A / E := cube_rpow_third hApos.le
    have hratio : C * p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3) / (A * ξ ^ ((2 : ℝ) / 3)) =
        Real.exp (-1) := by
      rw [hp3, Real.exp_neg, hE]
      field_simp
    rw [hratio, ← Real.exp_mul, hcA]
    have : Real.exp (-1 * p) = 1 * Real.exp (-(A / E) ^ 3) := by
      rw [one_mul, hpdef]; congr 1; ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.one_le_exp hp₀pos.le
  · -- the bounded range: the prefactor `exp p₀` makes the bound `≥ 1`
    rw [not_le] at hA
    refine ⟨1, one_pos, fun ξ _ D _ Ω _ P _ h _ η _ => ?_⟩
    refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [← Real.exp_add, hcA]
    exact Real.one_le_exp (by linarith)

/-! ## Checks -/

#print axioms tail_of_momentGrowth
#print axioms upperTail_of_momentGrowth

end SmallParameterAllDim.G
