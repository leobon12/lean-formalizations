import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Kernel.Invariance
import BouRabeeGwynne.BrownianContinuousLaw
import ConformalDimension.Radial.FreshStartHitting

/-!
# R2b: Laplace uniqueness; invariance, reversibility, smoothing and occupation of the u-time kernel

Packet P-CD-R2b of `planning/PACKETS-CD.md` (source CD-R R2.2–R2.5, `blueprint/CD-R.md` §R2, l. 84–98; graph node
`ext.std.laplace-uniqueness`, CD l. 1107). Setting: `ξ > 0`, the forward fresh-start functional
`Y_ℓ(y, V) = ConformalDimension.Radial.fwdY ξ y V ℓ` of a start `y > 0` and a path `V ∼ W`
(`BouRabeeGwynne.realWienerLaw`), the u-time kernel `K_ℓ(y, ·) = W.map (fwdY ξ y · ℓ)` and the stationary law
`π₀ = Exp(2)` (`expMeasure 2`); `σ_ℓ = (1 − e^{−ξℓ})/2`.

**Unconditional (no hypotheses beyond Mathlib and the libraries).**
* `laplace_uniqueness` — **node `ext.std.laplace-uniqueness`** (contract `@crit-1`): σ-finite measures on `(0,∞)`
  with finite, equal Laplace transforms on `z > 0` are equal. Stronger forms: `measure_eq_of_lintegral_exp_neg_eq`
  (no σ-finiteness, carried by `[0,∞)`), `measure_eq_of_lintegral_exp_neg_nat_eq` (finite measures, `z ∈ ℕ`) and the
  two-dimensional `measure_eq_of_lintegral_exp_neg_eq₂` (finite measures on `[0,∞)²`, `(m, n) ∈ ℕ²`), all from Mathlib's
  `ext_of_forall_mem_subalgebra_integral_eq_of_polish` through `ext_of_monoidHom_integral_eq`.
* `lintegral_exp_neg_expMeasure_two` (`E_{π₀} e^{−sY} = 2/(2+s)`), `ae_pos_expMeasure_two`;
  the joint law `fwdJoint ξ ℓ = (π₀ ⊗ W).map (y, V) ↦ (y, Y_ℓ)` with `fwdJoint_apply_prod`, `ae_nonneg_fwdJoint`;
  the kernel `fwdKernel ξ ℓ` (a Markov kernel, `fwdKernel_apply_set`).
* `ofReal_rpow_neg_eq_lintegral` (Gamma representation of `Y^{−β}`), `lintegral_rpow_mul_inv_one_add_le`,
  `mul_le_sigma` (`σ_u ≥ c_ξ u` on `[0,1]`), `integral_div_add_mul_le`.

**Conditional on R2a (early start, plan rule D-6; closes no node).** Every `*_of` theorem takes exactly one extra
hypothesis `hR2a`: R2a's headline `CriticalCase.Prob.lintegral_exp_neg_fwdY` (PACKETS-CD R2a, `ProbeR.lean`) verbatim,
except that `sigmaU ξ ℓ` (defined in R2a's module, not landed) is written out as its definition `(1 − e^{−ξℓ})/2`; the
two forms are definitionally equal, so `fwdY_reversible_of lintegral_exp_neg_fwdY …` type-checks as is.
* **Headline** `fwdY_reversible_of` (R2.3): `∫_A K_ℓ(y, B) π₀(dy) = ∫_B K_ℓ(y, A) π₀(dy)`; kernel form
  `isReversible_fwdKernel_of`. Proof: the joint Laplace transform `lintegral_exp_neg_fwdJoint_of`
  (`2/(2 + α + θ + αθσ_ℓ)`, symmetric) and two-dimensional Laplace uniqueness give `fwdJoint_map_swap_of`.
* R2.2 invariance: `invariant_fwdKernel_of`, `lintegral_fwdY_mem_expMeasure_of`, `lintegral_exp_neg_fwdY_expMeasure_of`.
* R2.4 smoothing (S): `lintegral_fwdY_rpow_neg_le_of`: `E_y Y_g^{−β} ≤ Γ(β)^{−1}(1/β + 1/(1−β)) σ_g^{−β}`.
* R2.5 occupation (K2): `measure_fwdY_le_le_of` (`W(Y_u ≤ r) ≤ e r/(r + σ_u)`) and `lintegral_occupation_le_of`
  (`E_y ∫_0^1 1{Y_u ≤ r} du ≤ e(1 + 2/(1 − e^{−ξ})) r (1 + log(1/r))` for `0 < r ≤ 1`, uniformly in `y > 0`).

R2.6 (refined Lyapunov bound) is not in this file: its proof needs the `a = 0` Duhamel inequality (twins of
`ConformalDimension.Radial.FreshStartLyapunov`, packet R4) — see `planning/reports/P-CD-R2b.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set BoundedContinuousFunction
open scoped ENNReal NNReal

namespace CriticalCase.Prob

/-! ### Laplace uniqueness -/

/-- Finite measures on a Polish space are determined by the integrals of a multiplicative family of bounded continuous
real functions that separates points (the real span of the family is a point-separating star subalgebra; Mathlib
`ext_of_forall_mem_subalgebra_integral_eq_of_polish`). -/
theorem ext_of_monoidHom_integral_eq {E M : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Monoid M] (f : M →* (E →ᵇ ℝ))
    (hsep : ∀ x y : E, x ≠ y → ∃ k, f k x ≠ f k y)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k, ∫ x, f k x ∂μ = ∫ x, f k x ∂ν) : μ = ν := by
  let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { Algebra.adjoin ℝ (Set.range f) with
      star_mem' := by
        intro g hg
        have hstar : star g = g := by
          ext t
          simp only [BoundedContinuousFunction.star_apply, star_trivial]
        rw [hstar]
        exact hg }
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) (P := μ) (P' := ν)
  · intro x y hxy
    obtain ⟨k, hk⟩ := hsep x y hxy
    refine ⟨(BoundedContinuousFunction.toContinuousMapStarₐ ℝ) (f k), ?_, ?_⟩
    · refine ⟨(BoundedContinuousFunction.toContinuousMapStarₐ ℝ) (f k), ?_, rfl⟩
      refine ⟨f k, ?_, rfl⟩
      change f k ∈ Algebra.adjoin ℝ (Set.range f)
      exact Algebra.subset_adjoin ⟨k, rfl⟩
    · simpa using hk
  · intro g hg
    change g ∈ Algebra.adjoin ℝ (Set.range f) at hg
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure (Set.range f) : Set (E →ᵇ ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      have hle : Submonoid.closure (Set.range f) ≤ MonoidHom.mrange f :=
        Submonoid.closure_le.2 (by rw [MonoidHom.coe_mrange])
      obtain ⟨k, rfl⟩ := hle hx
      exact h k
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (x.integrable μ) (y.integrable μ),
        integral_add (x.integrable ν) (y.integrable ν), hx, hy]
    | smul c x _ hx =>
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hx]


/-- `t ↦ exp(-(k₁ t₁ + k₂ t₂))` on `ℝ≥0 × ℝ≥0`, as a bounded continuous function. -/
def expMono (k : ℕ × ℕ) : ℝ≥0 × ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (-((k.1 : ℝ) * (t.1 : ℝ) + (k.2 : ℝ) * (t.2 : ℝ))))
    (by fun_prop) 1 (fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      positivity)

theorem expMono_apply (k : ℕ × ℕ) (t : ℝ≥0 × ℝ≥0) :
    expMono k t = Real.exp (-((k.1 : ℝ) * (t.1 : ℝ) + (k.2 : ℝ) * (t.2 : ℝ))) := rfl

/-- `k ↦ expMono k` as a monoid hom from `Multiplicative (ℕ × ℕ)`. -/
def expMonoHom : Multiplicative (ℕ × ℕ) →* (ℝ≥0 × ℝ≥0 →ᵇ ℝ) where
  toFun k := expMono k.toAdd
  map_one' := by ext t; simp [expMono_apply]
  map_mul' k l := by
    ext t
    simp only [toAdd_mul, BoundedContinuousFunction.coe_mul, Pi.mul_apply, expMono_apply,
      Prod.fst_add, Prod.snd_add, Nat.cast_add, ← Real.exp_add]
    congr 1
    ring

/-- Finite measures on `ℝ≥0 × ℝ≥0` with equal integer Laplace transforms are equal. -/
theorem measure_eq_of_integral_expMono_eq {μ ν : Measure (ℝ≥0 × ℝ≥0)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ k : ℕ × ℕ, ∫ t, expMono k t ∂μ = ∫ t, expMono k t ∂ν) : μ = ν := by
  refine ext_of_monoidHom_integral_eq expMonoHom ?_ (fun k => h k.toAdd)
  intro x y hxy
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
    refine ⟨Multiplicative.ofAdd (0, 1), ?_⟩
    simp only [expMonoHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, expMono_apply]
    intro he
    apply h2
    have := Real.exp_injective he
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add, neg_inj] at this
    exact NNReal.eq this
  · refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
    simp only [expMonoHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, expMono_apply]
    intro he
    apply h1
    have := Real.exp_injective he
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, add_zero, neg_inj] at this
    exact NNReal.eq this

/-- **Two-dimensional Laplace uniqueness.** Finite measures on `ℝ × ℝ` carried by `[0,∞)²` whose Laplace
transforms agree at all `(m, n) ∈ ℕ²` are equal. -/
theorem measure_eq_of_lintegral_exp_neg_eq₂ {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2) (hν : ∀ᵐ x ∂ν, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (h : ∀ m n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (-(m * x.1 + n * x.2))) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(m * x.1 + n * x.2))) ∂ν) : μ = ν := by
  let T : ℝ × ℝ → ℝ≥0 × ℝ≥0 := fun x => (x.1.toNNReal, x.2.toNNReal)
  let S : ℝ≥0 × ℝ≥0 → ℝ × ℝ := fun t => ((t.1 : ℝ), (t.2 : ℝ))
  have hTm : Measurable T := (measurable_real_toNNReal.comp measurable_fst).prodMk
    (measurable_real_toNNReal.comp measurable_snd)
  have hSm : Measurable S := (measurable_coe_nnreal_real.comp measurable_fst).prodMk
    (measurable_coe_nnreal_real.comp measurable_snd)
  have key : ∀ (ρ : Measure (ℝ × ℝ)), (∀ᵐ x ∂ρ, 0 ≤ x.1 ∧ 0 ≤ x.2) → (ρ.map T).map S = ρ := by
    intro ρ hρ
    rw [Measure.map_map hSm hTm]
    conv_rhs => rw [← Measure.map_id (μ := ρ)]
    refine Measure.map_congr ?_
    filter_upwards [hρ] with x hx
    simp [T, S, Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hx.2]
  have hint : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ], (∀ᵐ x ∂ρ, 0 ≤ x.1 ∧ 0 ≤ x.2) →
      ∀ k : ℕ × ℕ, ∫ t, expMono k t ∂(ρ.map T) =
        (∫⁻ x, ENNReal.ofReal (Real.exp (-(k.1 * x.1 + k.2 * x.2))) ∂ρ).toReal := by
    intro ρ _ hρ k
    rw [integral_map hTm.aemeasurable (expMono k).continuous.aestronglyMeasurable]
    have hcongr : (fun x => expMono k (T x)) =ᵐ[ρ]
        fun x => Real.exp (-((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2)) := by
      filter_upwards [hρ] with x hx
      simp [expMono_apply, T, Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hx.2]
    rw [integral_congr_ae hcongr, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop : Continuous fun x : ℝ × ℝ =>
        Real.exp (-((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2))).aestronglyMeasurable]
  have hmap : μ.map T = ν.map T := by
    refine measure_eq_of_integral_expMono_eq (fun k => ?_)
    rw [hint μ hμ k, hint ν hν k, h k.1 k.2]
  rw [← key μ hμ, ← key ν hν, hmap]

/-- **One-dimensional Laplace uniqueness (finite measures).** Finite measures on `ℝ` carried by `[0,∞)`
whose Laplace transforms agree at all `m ∈ ℕ` are equal. -/
theorem measure_eq_of_lintegral_exp_neg_nat_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (-(m * x))) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(m * x))) ∂ν) : μ = ν := by
  let ι : ℝ → ℝ × ℝ := fun x => (x, 0)
  have hιm : Measurable ι := measurable_id.prodMk measurable_const
  have hset : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have hae : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 ≤ x) → ∀ᵐ x ∂(ρ.map ι), 0 ≤ x.1 ∧ 0 ≤ x.2 := by
    intro ρ hρ
    rw [ae_map_iff hιm.aemeasurable hset]
    filter_upwards [hρ] with x hx
    exact ⟨hx, le_rfl⟩
  have hfm : ∀ m n : ℕ, Measurable fun x : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-(m * x.1 + n * x.2))) := fun m n => by fun_prop
  have h2 : μ.map ι = ν.map ι := by
    refine measure_eq_of_lintegral_exp_neg_eq₂ (hae μ hμ) (hae ν hν) (fun m n => ?_)
    rw [lintegral_map (hfm m n) hιm, lintegral_map (hfm m n) hιm]
    simpa [ι] using h m
  have hback : ∀ ρ : Measure ℝ, (ρ.map ι).map Prod.fst = ρ := by
    intro ρ
    rw [Measure.map_map measurable_fst hιm]
    exact Measure.map_id
  rw [← hback μ, ← hback ν, h2]

/-- **Laplace uniqueness without finiteness.** Measures on `ℝ` carried by `[0,∞)`, with finite Laplace
transform at every `z > 0` (for the first one) and equal Laplace transforms at every `z > 0`, are equal.
No σ-finiteness hypothesis is needed (it follows from the finiteness of the Laplace transform). -/
theorem measure_eq_of_lintegral_exp_neg_eq {μ ν : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hfin : ∀ z : ℝ, 0 < z → ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂μ ≠ ∞)
    (h : ∀ z : ℝ, 0 < z → ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂ν) : μ = ν := by
  let e : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-x))
  let e' : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp x)
  have he : Measurable e := by fun_prop
  have he' : Measurable e' := by fun_prop
  have hrec : ∀ ρ : Measure ℝ, (ρ.withDensity e).withDensity e' = ρ := by
    intro ρ
    rw [← withDensity_mul ρ he he']
    convert withDensity_one (μ := ρ) using 2
    funext x
    simp only [Pi.mul_apply, e, e', Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have hlt : ∀ ρ : Measure ℝ, ∀ z : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂(ρ.withDensity e) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-((z + 1) * x))) ∂ρ := by
    intro ρ z
    rw [lintegral_withDensity_eq_lintegral_mul _ he (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, e, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hfinμ : IsFiniteMeasure (μ.withDensity e) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := hfin 1 one_pos
    simp only [one_mul] at this
    exact this.lt_top
  have hfinν : IsFiniteMeasure (ν.withDensity e) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := hfin 1 one_pos
    rw [h 1 one_pos] at this
    simp only [one_mul] at this
    exact this.lt_top
  have heq : μ.withDensity e = ν.withDensity e := by
    refine measure_eq_of_lintegral_exp_neg_nat_eq
      ((withDensity_absolutelyContinuous μ e).ae_le hμ)
      ((withDensity_absolutelyContinuous ν e).ae_le hν) (fun m => ?_)
    rw [hlt, hlt]
    exact h _ (by positivity)
  rw [← hrec μ, ← hrec ν, heq]

/-- **Node `ext.std.laplace-uniqueness`** (contract `ext.std.laplace-uniqueness@crit-1`; source CD l. 1107,
proof of Lemma 7.1: "Laplace-transform uniqueness proves the marginal in (7.2)"). Two σ-finite measures on
`(0, ∞)` (measures on `ℝ` with null complement of `(0,∞)`) whose Laplace transforms are finite for every `z > 0`
and agree for every `z > 0` are equal. (The σ-finiteness and the finiteness for `ν` are not used:
`measure_eq_of_lintegral_exp_neg_eq`.) -/
theorem laplace_uniqueness {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    (hμ : μ (Ioi 0)ᶜ = 0) (hν : ν (Ioi 0)ᶜ = 0)
    (hμfin : ∀ z : ℝ, 0 < z → ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂μ < ∞)
    (_hνfin : ∀ z : ℝ, 0 < z → ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂ν < ∞)
    (h : ∀ z : ℝ, 0 < z → ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(z * x))) ∂ν) : μ = ν := by
  have hμ' : ∀ᵐ x ∂μ, 0 ≤ x := by
    filter_upwards [(mem_ae_iff.2 hμ : Ioi (0 : ℝ) ∈ ae μ)] with x hx using le_of_lt hx
  have hν' : ∀ᵐ x ∂ν, 0 ≤ x := by
    filter_upwards [(mem_ae_iff.2 hν : Ioi (0 : ℝ) ∈ ae ν)] with x hx using le_of_lt hx
  exact measure_eq_of_lintegral_exp_neg_eq hμ' hν' (fun z hz => (hμfin z hz).ne) h


/-! ### The stationary law `π₀ = Exp(2)` -/

section ExpLaw

open ProbabilityTheory

/-- `π₀ = expMeasure 2` is a probability measure. -/
instance isProbabilityMeasure_expMeasure_two : IsProbabilityMeasure (expMeasure 2) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- Under `π₀ = expMeasure 2`, almost every point is positive. -/
theorem ae_pos_expMeasure_two : ∀ᵐ y ∂(expMeasure 2), 0 < y := by
  rw [ae_iff]
  have e : {y : ℝ | ¬ 0 < y} = Iic 0 := by ext y; simp
  rw [e, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- Laplace transform of `π₀ = Exp(2)`: `∫ e^{-s y} π₀(dy) = 2/(2+s)` for `s ≥ 0`. -/
theorem lintegral_exp_neg_expMeasure_two {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(s * y))) ∂(expMeasure 2) = ENNReal.ofReal (2 / (2 + s)) := by
  change ∫⁻ y, ENNReal.ofReal (Real.exp (-(s * y))) ∂(volume.withDensity (exponentialPDF 2)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (exponentialPDF 2) from (measurable_exponentialPDFReal 2).ennreal_ofReal)
    (by fun_prop)]
  have h1 : (exponentialPDF 2 * fun y => ENNReal.ofReal (Real.exp (-(s * y)))) =
      (Ici 0).indicator (fun y => ENNReal.ofReal (2 * Real.exp (-(2 + s) * y))) := by
    funext y
    by_cases hy : 0 ≤ y
    · rw [Pi.mul_apply, indicator_of_mem (mem_Ici.2 hy), exponentialPDF_of_nonneg hy,
        ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
      congr 3
      ring
    · rw [Pi.mul_apply, indicator_of_notMem (by simpa using hy),
        exponentialPDF_of_neg (not_le.1 hy), zero_mul]
  rw [h1, lintegral_indicator measurableSet_Ici]
  have hint : IntegrableOn (fun y : ℝ => 2 * Real.exp (-(2 + s) * y)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity),
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  congr 1
  rw [mul_zero, Real.exp_zero]
  field_simp

end ExpLaw

/-! ### The joint law of `(Y₀, Y_ℓ)` under `π₀ ⊗ W` -/

section Joint

open ProbabilityTheory ConformalDimension.Radial

/-- Joint measurability of `(y, V) ↦ Y_ℓ(y, V)` (from `measurable_fwdY_uncurry`). -/
theorem measurable_fwdY_pair (ξ ℓ : ℝ) :
    Measurable fun q : ℝ × C(ℝ≥0, ℝ) => fwdY ξ q.1 q.2 ℓ :=
  (measurable_fwdY_uncurry ξ).comp (f := fun q : ℝ × C(ℝ≥0, ℝ) => ((q.1, q.2, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ))
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- `(y, V) ↦ (y, Y_ℓ(y, V))`. -/
def fwdPair (ξ ℓ : ℝ) (q : ℝ × C(ℝ≥0, ℝ)) : ℝ × ℝ := (q.1, fwdY ξ q.1 q.2 ℓ)

/-- `fwdPair` is measurable. -/
theorem measurable_fwdPair (ξ ℓ : ℝ) : Measurable (fwdPair ξ ℓ) :=
  measurable_fst.prodMk (measurable_fwdY_pair ξ ℓ)

/-- The joint law `π₀(dy) K_ℓ(y, dy')` of `(Y₀, Y_ℓ)`, `Y₀ ∼ π₀ = Exp(2)` independent of the forward path. -/
def fwdJoint (ξ ℓ : ℝ) : Measure (ℝ × ℝ) :=
  ((expMeasure 2).prod BouRabeeGwynne.realWienerLaw).map (fwdPair ξ ℓ)

/-- `fwdJoint ξ ℓ` is a probability measure. -/
instance isProbabilityMeasure_fwdJoint (ξ ℓ : ℝ) : IsProbabilityMeasure (fwdJoint ξ ℓ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fwdPair ξ ℓ).aemeasurable).2 inferInstance

/-- `fwdJoint ξ ℓ (A ×ˢ B) = ∫_A W(Y_ℓ(y, ·) ∈ B) π₀(dy)`. -/
theorem fwdJoint_apply_prod (ξ ℓ : ℝ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    fwdJoint ξ ℓ (A ×ˢ B) =
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) := by
  rw [fwdJoint, Measure.map_apply (measurable_fwdPair ξ ℓ) (hA.prod hB),
    Measure.prod_apply ((measurable_fwdPair ξ ℓ) (hA.prod hB)), ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
    congr 1
    ext V
    simp [fwdPair, hy]
  · rw [indicator_of_notMem hy]
    have : Prod.mk y ⁻¹' (fwdPair ξ ℓ ⁻¹' A ×ˢ B) = ∅ := by
      ext V
      simp [fwdPair, hy]
    rw [this, measure_empty]

/-- `fwdJoint` is carried by `[0,∞)²`. -/
theorem ae_nonneg_fwdJoint (ξ ℓ : ℝ) : ∀ᵐ x ∂(fwdJoint ξ ℓ), 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  have hset : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  rw [fwdJoint, ae_map_iff (measurable_fwdPair ξ ℓ).aemeasurable hset]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos_expMeasure_two] with q hq
  refine ⟨hq.le, ?_⟩
  simp only [fwdPair, fwdY]
  positivity

end Joint


/-! ### Conditional on R2a: reversibility (R2.3), invariance (R2.2) -/

section Conditional

open ProbabilityTheory ConformalDimension.Radial

/-- Algebra for the joint Laplace transform (exponents). -/
private lemma laplace_algebra₁ {α θ e y : ℝ} :
    Real.exp (-(α * y)) * ((1 + θ * ((1 - e) / 2))⁻¹ *
        Real.exp (-(θ * e * y) / (1 + θ * ((1 - e) / 2)))) =
      (1 + θ * ((1 - e) / 2))⁻¹ * Real.exp (-((α + θ * e / (1 + θ * ((1 - e) / 2))) * y)) := by
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Algebra for the joint Laplace transform: `(1+θσ)^{−1}·2/(2 + α + θe/(1+θσ)) = 2/(2+α+θ+αθσ)`, `σ = (1−e)/2`. -/
private lemma laplace_algebra₂ {α θ e : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) (he1 : e ≤ 1) :
    (1 + θ * ((1 - e) / 2))⁻¹ * (2 / (2 + (α + θ * e / (1 + θ * ((1 - e) / 2))))) =
      2 / (2 + α + θ + α * θ * ((1 - e) / 2)) := by
  have hσ : 0 ≤ (1 - e) / 2 := by linarith
  have hD : 0 < 1 + θ * ((1 - e) / 2) := by positivity
  have hT : 0 < 2 + α + θ + α * θ * ((1 - e) / 2) := by positivity
  have hN : 2 * (1 + θ * ((1 - e) / 2)) + α * (1 + θ * ((1 - e) / 2)) + θ * e =
      2 + α + θ + α * θ * ((1 - e) / 2) := by ring
  have hS : 2 + (α + θ * e / (1 + θ * ((1 - e) / 2))) =
      (2 + α + θ + α * θ * ((1 - e) / 2)) / (1 + θ * ((1 - e) / 2)) := by
    rw [← hN, eq_div_iff hD.ne', add_mul, add_mul, div_mul_cancel₀ _ hD.ne']
    ring
  rw [hS, div_div_eq_mul_div, inv_mul_eq_div, div_div, mul_div_mul_right _ _ hD.ne']

/-- **R2.3, Laplace form** (CD-R R2.3; conditional on R2a's headline `lintegral_exp_neg_fwdY`, with
`sigmaU ξ ℓ` unfolded to `(1 − e^{−ξℓ})/2`). The joint Laplace transform of `(Y₀, Y_ℓ)` under `π₀ ⊗ W` is
`2/(2 + α + θ + αθσ_ℓ)`, symmetric in `(α, θ)`. -/
theorem lintegral_exp_neg_fwdJoint_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(α * x.1 + θ * x.2))) ∂(fwdJoint ξ ℓ) =
      ENNReal.ofReal (2 / (2 + α + θ + α * θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))) := by
  have he1 : Real.exp (-(ξ * ℓ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he0 : 0 ≤ Real.exp (-(ξ * ℓ)) := (Real.exp_pos _).le
  have hσ0 : 0 ≤ (1 - Real.exp (-(ξ * ℓ))) / 2 := by linarith
  have hD : 0 < 1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2) := by positivity
  have hfm : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(α * x.1 + θ * x.2))) := by
    fun_prop
  rw [fwdJoint, lintegral_map hfm (measurable_fwdPair ξ ℓ),
    lintegral_prod (fun z => ENNReal.ofReal (Real.exp (-(α * (fwdPair ξ ℓ z).1 +
      θ * (fwdPair ξ ℓ z).2)))) (hfm.comp (measurable_fwdPair ξ ℓ)).aemeasurable]
  have hinner : ∀ᵐ y ∂(expMeasure 2),
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(α * (fwdPair ξ ℓ (y, V)).1 + θ * (fwdPair ξ ℓ (y, V)).2)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          ENNReal.ofReal (Real.exp (-((α + θ * Real.exp (-(ξ * ℓ)) /
            (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))) * y))) := by
    filter_upwards [ae_pos_expMeasure_two] with y hy
    have h1 : ∀ V, ENNReal.ofReal (Real.exp (-(α * (fwdPair ξ ℓ (y, V)).1 +
        θ * (fwdPair ξ ℓ (y, V)).2))) =
        ENNReal.ofReal (Real.exp (-(α * y))) * ENNReal.ofReal (Real.exp (-(θ * fwdY ξ y V ℓ))) := by
      intro V
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp only [fwdPair]
      congr 2
      ring
    have hmV : Measurable fun V => ENNReal.ofReal (Real.exp (-(θ * fwdY ξ y V ℓ))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_fwdY ξ y ℓ).const_mul θ).neg)
    simp_rw [h1]
    rw [lintegral_const_mul _ hmV, hR2a hξ hy hθ hℓ,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, laplace_algebra₁,
      ENNReal.ofReal_mul (inv_nonneg.2 hD.le)]
  rw [lintegral_congr_ae hinner, lintegral_const_mul _ (by fun_prop),
    lintegral_exp_neg_expMeasure_two (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.2 hD.le),
    laplace_algebra₂ hα hθ he1]

/-- The joint law of `(Y₀, Y_ℓ)` is invariant under exchanging the coordinates (conditional on R2a). -/
theorem fwdJoint_map_swap_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) :
    (fwdJoint ξ ℓ).map Prod.swap = fwdJoint ξ ℓ := by
  have hset : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  refine measure_eq_of_lintegral_exp_neg_eq₂ ?_ (ae_nonneg_fwdJoint ξ ℓ) (fun m n => ?_)
  · rw [ae_map_iff measurable_swap.aemeasurable hset]
    filter_upwards [ae_nonneg_fwdJoint ξ ℓ] with x hx using ⟨hx.2, hx.1⟩
  · rw [lintegral_map (by fun_prop) measurable_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    have e : ∀ x : ℝ × ℝ, (m : ℝ) * x.2 + n * x.1 = n * x.1 + m * x.2 := fun x => by ring
    simp_rw [e]
    rw [lintegral_exp_neg_fwdJoint_of hR2a hξ hℓ n.cast_nonneg m.cast_nonneg,
      lintegral_exp_neg_fwdJoint_of hR2a hξ hℓ m.cast_nonneg n.cast_nonneg]
    congr 2
    ring

/-- **R2b headline, conditional form** (CD-R R2.3: reversibility of the u-time kernel
`K_ℓ(y, ·) = W.map (fwdY ξ y · ℓ)` with respect to `π₀ = Exp(2)`, unfolded `Kernel.IsReversible`).
The hypothesis `hR2a` is R2a's headline `lintegral_exp_neg_fwdY` (PACKETS-CD R2a) with `sigmaU ξ ℓ` unfolded to its
definition `(1 − e^{−ξℓ})/2` (definitionally equal). Closes no node (plan rule D-6). -/
theorem fwdY_reversible_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
      ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2) := by
  rw [← fwdJoint_apply_prod ξ ℓ hA hB, ← fwdJoint_apply_prod ξ ℓ hB hA]
  conv_lhs => rw [← fwdJoint_map_swap_of hR2a hξ hℓ]
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]

/-- The u-time kernel `K_ℓ(y, ·) := W.map (fwdY ξ y · ℓ)` (CD-R R2.2). -/
def fwdKernel (ξ ℓ : ℝ) : Kernel ℝ ℝ where
  toFun y := BouRabeeGwynne.realWienerLaw.map fun V => fwdY ξ y V ℓ
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun y => (BouRabeeGwynne.realWienerLaw.map fun V => fwdY ξ y V ℓ) B) =
        fun y => BouRabeeGwynne.realWienerLaw
          (Prod.mk y ⁻¹' ((fun q : ℝ × C(ℝ≥0, ℝ) => fwdY ξ q.1 q.2 ℓ) ⁻¹' B)) := by
      funext y
      rw [Measure.map_apply (measurable_fwdY ξ y ℓ) hB]
      rfl
    rw [e]
    exact measurable_measure_prodMk_left (measurable_fwdY_pair ξ ℓ hB)

/-- `K_ℓ(y, ·) = W.map (fwdY ξ y · ℓ)` (definitional). -/
theorem fwdKernel_apply (ξ ℓ y : ℝ) : fwdKernel ξ ℓ y = BouRabeeGwynne.realWienerLaw.map fun V => fwdY ξ y V ℓ :=
  rfl

/-- `K_ℓ(y, B) = W(Y_ℓ(y, ·) ∈ B)` for measurable `B`. -/
theorem fwdKernel_apply_set (ξ ℓ y : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    fwdKernel ξ ℓ y B = BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V ℓ ∈ B} := by
  rw [fwdKernel_apply, Measure.map_apply (measurable_fwdY ξ y ℓ) hB]
  rfl

/-- `K_ℓ` is a Markov kernel. -/
instance isMarkovKernel_fwdKernel (ξ ℓ : ℝ) : IsMarkovKernel (fwdKernel ξ ℓ) :=
  ⟨fun y => by
    rw [fwdKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fwdY ξ y ℓ).aemeasurable).2 inferInstance⟩

/-- **R2.3, kernel form** (CD-R R2.3; conditional on R2a): `K_ℓ` is reversible with respect to `π₀ = Exp(2)`. -/
theorem isReversible_fwdKernel_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) : Kernel.IsReversible (fwdKernel ξ ℓ) (expMeasure 2) := by
  intro A B hA hB
  simp only [fwdKernel_apply_set _ _ _ hA, fwdKernel_apply_set _ _ _ hB]
  exact fwdY_reversible_of hR2a hξ hℓ hA hB

/-- **R2.2 invariance, kernel form** (CD-R R2.2; conditional on R2a): `π₀ K_ℓ = π₀`. -/
theorem invariant_fwdKernel_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) : Kernel.Invariant (fwdKernel ξ ℓ) (expMeasure 2) :=
  (isReversible_fwdKernel_of hR2a hξ hℓ).invariant

/-- **R2.2 invariance, set form** (conditional on R2a): `∫ W(Y_ℓ(y,·) ∈ B) π₀(dy) = π₀(B)`. -/
theorem lintegral_fwdY_mem_expMeasure_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ ℓ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ y, BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) = expMeasure 2 B := by
  have h := fwdY_reversible_of hR2a hξ hℓ MeasurableSet.univ hB
  rw [Measure.restrict_univ] at h
  rw [h]
  simp

/-- **R2.2 invariance, Laplace form** (conditional on R2a): `E_{π₀} e^{−θ Y_ℓ} = 2/(2+θ)` for `θ ≥ 0`. -/
theorem lintegral_exp_neg_fwdY_expMeasure_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ ℓ θ : ℝ} (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) (hθ : 0 ≤ θ) :
    ∫⁻ y, ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * fwdY ξ y V ℓ))) ∂BouRabeeGwynne.realWienerLaw
        ∂(expMeasure 2) = ENNReal.ofReal (2 / (2 + θ)) := by
  have h := lintegral_exp_neg_fwdJoint_of hR2a hξ hℓ le_rfl hθ
  have hfm : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(0 * x.1 + θ * x.2))) := by
    fun_prop
  rw [fwdJoint, lintegral_map hfm (measurable_fwdPair ξ ℓ),
    lintegral_prod (fun z => ENNReal.ofReal (Real.exp (-(0 * (fwdPair ξ ℓ z).1 +
      θ * (fwdPair ξ ℓ z).2)))) (hfm.comp (measurable_fwdPair ξ ℓ)).aemeasurable] at h
  simpa [fwdPair] using h

end Conditional


/-! ### R2.4 smoothing (S) -/

section Smoothing

open ConformalDimension.Radial

/-- Gamma representation of negative powers: for `Y > 0`, `β > 0`,
`Y^{−β} = Γ(β)^{−1} ∫_0^∞ θ^{β−1} e^{−θY} dθ` (lintegral form; Mathlib `integral_rpow_mul_exp_neg_mul_Ioi`). -/
theorem ofReal_rpow_neg_eq_lintegral {Y β : ℝ} (hY : 0 < Y) (hβ : 0 < β) :
    ENNReal.ofReal (Y ^ (-β)) = ENNReal.ofReal (Real.Gamma β)⁻¹ *
      ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal (θ ^ (β - 1) * Real.exp (-(θ * Y))) := by
  have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hY
  have hΓ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hne : ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-(Y * t)) ≠ 0 := by
    rw [hI]; positivity
  have hint := Integrable.of_integral_ne_zero hne
  have hcomm : (fun θ : ℝ => ENNReal.ofReal (θ ^ (β - 1) * Real.exp (-(θ * Y)))) =
      fun θ => ENNReal.ofReal (θ ^ (β - 1) * Real.exp (-(Y * θ))) := by
    funext θ; rw [mul_comm θ Y]
  rw [hcomm, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hθ) _) (Real.exp_pos _).le), hI,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hΓ.le)]
  congr 1
  rw [one_div, Real.inv_rpow hY.le, Real.rpow_neg hY.le]
  field_simp

/-- `∫_0^∞ θ^{β−1} (1 + θσ)^{−1} dθ ≤ (1/β + 1/(1−β)) σ^{−β}` for `0 < β < 1`, `σ > 0` (split at `θ = 1/σ`). -/
theorem lintegral_rpow_mul_inv_one_add_le {β σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hσ : 0 < σ) :
    ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal (θ ^ (β - 1) * (1 + θ * σ)⁻¹) ≤
      ENNReal.ofReal ((1 / β + 1 / (1 - β)) * σ ^ (-β)) := by
  set c : ℝ := σ⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hσ
  rw [← Ioc_union_Ioi_eq_Ioi hc0.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hσβ : 0 < σ ^ β := Real.rpow_pos_of_pos hσ β
  -- the piece on `(0, c]`
  have h1 : ∫⁻ θ in Ioc 0 c, ENNReal.ofReal (θ ^ (β - 1) * (1 + θ * σ)⁻¹) ≤
      ENNReal.ofReal ((σ ^ β)⁻¹ / β) := by
    calc ∫⁻ θ in Ioc 0 c, ENNReal.ofReal (θ ^ (β - 1) * (1 + θ * σ)⁻¹)
        ≤ ∫⁻ θ in Ioc 0 c, ENNReal.ofReal (θ ^ (β - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun θ hθ => ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ θ ^ (β - 1) := Real.rpow_nonneg hθ.1.le _
          have h2 : (1 + θ * σ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hθ.1])
          nlinarith
      _ = ENNReal.ofReal ((σ ^ β)⁻¹ / β) := by
          have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c)
            (show -1 < β - 1 by linarith)
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).1 hii)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => Real.rpow_nonneg hθ.1.le _),
            ← intervalIntegral.integral_of_le hc0.le, integral_rpow (Or.inl (by linarith))]
          congr 1
          rw [sub_add_cancel, Real.zero_rpow hβ0.ne', sub_zero, hc, Real.inv_rpow hσ.le]
  -- the piece on `(c, ∞)`
  have h2 : ∫⁻ θ in Ioi c, ENNReal.ofReal (θ ^ (β - 1) * (1 + θ * σ)⁻¹) ≤
      ENNReal.ofReal ((σ ^ β)⁻¹ / (1 - β)) := by
    calc ∫⁻ θ in Ioi c, ENNReal.ofReal (θ ^ (β - 1) * (1 + θ * σ)⁻¹)
        ≤ ∫⁻ θ in Ioi c, ENNReal.ofReal (σ⁻¹ * θ ^ (β - 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun θ hθ => ENNReal.ofReal_le_ofReal ?_
          have hθ0 : 0 < θ := hc0.trans hθ
          have e2 : θ ^ (β - 2) = θ ^ (β - 1) / θ := by
            rw [← Real.rpow_sub_one hθ0.ne']; ring_nf
          rw [e2]
          have h0 : 0 < θ ^ (β - 1) := Real.rpow_pos_of_pos hθ0 _
          rw [div_eq_mul_inv, ← mul_assoc, mul_comm σ⁻¹, mul_assoc, ← mul_inv]
          gcongr
          nlinarith
      _ = ENNReal.ofReal ((σ ^ β)⁻¹ / (1 - β)) := by
          have hint : IntegrableOn (fun θ : ℝ => θ ^ (β - 2)) (Ioi c) :=
            integrableOn_Ioi_rpow_of_lt (by linarith) hc0
          rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul σ⁻¹)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ =>
              mul_nonneg (inv_nonneg.2 hσ.le) (Real.rpow_nonneg (hc0.trans hθ).le _)),
            integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc0]
          congr 1
          have e3 : β - 2 + 1 = β - 1 := by ring
          rw [e3, hc, Real.inv_rpow hσ.le, Real.rpow_sub_one hσ.ne']
          have h1β : (1 - β) ≠ 0 := by linarith
          have hβ1' : β - 1 ≠ 0 := by linarith
          field_simp
          ring
  calc _ ≤ ENNReal.ofReal ((σ ^ β)⁻¹ / β) + ENNReal.ofReal ((σ ^ β)⁻¹ / (1 - β)) := add_le_add h1 h2
    _ = ENNReal.ofReal ((1 / β + 1 / (1 - β)) * σ ^ (-β)) := by
      rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (by positivity) (by linarith)),
        Real.rpow_neg hσ.le]
      congr 1
      ring

/-- **R2.4 smoothing (S)** (CD-R R2.4; conditional on R2a): for `0 < β < 1`, `g > 0` and every `y > 0`,
`E_y Y_g^{−β} ≤ C_β σ_g^{−β}` with `C_β = Γ(β)^{−1}(1/β + 1/(1−β))`, `σ_g = (1 − e^{−ξg})/2`. -/
theorem lintegral_fwdY_rpow_neg_le_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ y g β : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hg : 0 < g) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ (-β)) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal ((Real.Gamma β)⁻¹ * (1 / β + 1 / (1 - β)) *
        ((1 - Real.exp (-(ξ * g))) / 2) ^ (-β)) := by
  have he1 : Real.exp (-(ξ * g)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hσ : 0 < (1 - Real.exp (-(ξ * g))) / 2 := by linarith
  have hYpos : ∀ V, 0 < fwdY ξ y V g := fun V => by unfold fwdY; positivity
  have hΓ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hF : Measurable fun p : C(ℝ≥0, ℝ) × ℝ =>
      ENNReal.ofReal (p.2 ^ (β - 1) * Real.exp (-(p.2 * fwdY ξ y p.1 g))) := by
    have h1 : Measurable fun p : C(ℝ≥0, ℝ) × ℝ => fwdY ξ y p.1 g :=
      (measurable_fwdY ξ y g).comp measurable_fst
    exact ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const _).mul
      (Real.measurable_exp.comp (measurable_snd.mul h1).neg))
  have hmV : ∀ θ : ℝ, Measurable fun V => ENNReal.ofReal (Real.exp (-(θ * fwdY ξ y V g))) :=
    fun θ => ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_fwdY ξ y g).const_mul θ).neg)
  calc ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ (-β)) ∂BouRabeeGwynne.realWienerLaw
      = ∫⁻ V, ENNReal.ofReal (Real.Gamma β)⁻¹ * (∫⁻ θ in Ioi (0 : ℝ),
          ENNReal.ofReal (θ ^ (β - 1) * Real.exp (-(θ * fwdY ξ y V g))))
          ∂BouRabeeGwynne.realWienerLaw :=
        lintegral_congr fun V => ofReal_rpow_neg_eq_lintegral (hYpos V) hβ0
    _ = ENNReal.ofReal (Real.Gamma β)⁻¹ * ∫⁻ θ in Ioi (0 : ℝ), ∫⁻ V,
          ENNReal.ofReal (θ ^ (β - 1) * Real.exp (-(θ * fwdY ξ y V g)))
          ∂BouRabeeGwynne.realWienerLaw := by
        rw [lintegral_const_mul _ (hF.lintegral_prod_right'), lintegral_lintegral_swap hF.aemeasurable]
    _ = ENNReal.ofReal (Real.Gamma β)⁻¹ * ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal (θ ^ (β - 1)) *
          ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * fwdY ξ y V g))) ∂BouRabeeGwynne.realWienerLaw := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun θ hθ => ?_
        simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hθ) _)]
        rw [lintegral_const_mul _ (hmV θ)]
    _ ≤ ENNReal.ofReal (Real.Gamma β)⁻¹ * ∫⁻ θ in Ioi (0 : ℝ),
          ENNReal.ofReal (θ ^ (β - 1) * (1 + θ * ((1 - Real.exp (-(ξ * g))) / 2))⁻¹) := by
        refine mul_le_mul_right ?_ _
        refine setLIntegral_mono' measurableSet_Ioi fun θ hθ => ?_
        rw [hR2a hξ hy (le_of_lt hθ) hg.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hθ) _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hθ) _))
        have hD : 0 < 1 + θ * ((1 - Real.exp (-(ξ * g))) / 2) := by
          have := mul_pos (show (0:ℝ) < θ from hθ) hσ; linarith
        refine mul_le_of_le_one_right (inv_nonneg.2 hD.le) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div, neg_nonpos]
        exact div_nonneg (by have := (show (0:ℝ) < θ from hθ); positivity) hD.le
    _ ≤ ENNReal.ofReal (Real.Gamma β)⁻¹ *
          ENNReal.ofReal ((1 / β + 1 / (1 - β)) * ((1 - Real.exp (-(ξ * g))) / 2) ^ (-β)) := by
        exact mul_le_mul_right (lintegral_rpow_mul_inv_one_add_le hβ0 hβ1 hσ) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hΓ.le), mul_assoc]

end Smoothing


/-! ### R2.5 occupation near zero (K2) -/

section Occupation

open ConformalDimension.Radial

/-- Chord bound for the concave map `u ↦ (1 − e^{−ξu})/2`: `σ_u ≥ c_ξ u` on `[0,1]`, `c_ξ = (1 − e^{−ξ})/2`. -/
theorem mul_le_sigma {ξ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - Real.exp (-ξ)) / 2 * u ≤ (1 - Real.exp (-(ξ * u))) / 2 := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-ξ)) (sub_nonneg.2 hu1) hu0
    (by ring : (1 - u) + u = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e : Real.exp (-(ξ * u)) = Real.exp (u * -ξ) := by ring_nf
  rw [e]
  nlinarith

/-- **R2.5, one time** (CD-R R2.5; conditional on R2a): `W(Y_u(y,·) ≤ r) ≤ e · r/(r + σ_u)` for `y > 0`, `u ≥ 0`,
`r > 0` (Chebyshev with `e^{1 − Y/r}` and the Laplace transform at `θ = 1/r`). -/
theorem measure_fwdY_le_le_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ y u r : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hu : 0 ≤ u) (hr : 0 < r) :
    BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V u ≤ r} ≤
      ENNReal.ofReal (Real.exp 1 * r / (r + (1 - Real.exp (-(ξ * u))) / 2)) := by
  have he1 : Real.exp (-(ξ * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hσ : 0 ≤ (1 - Real.exp (-(ξ * u))) / 2 := by linarith
  have hS : MeasurableSet {V | fwdY ξ y V u ≤ r} :=
    measurableSet_le (measurable_fwdY ξ y u) measurable_const
  have hmV : Measurable fun V => ENNReal.ofReal (Real.exp (-(r⁻¹ * fwdY ξ y V u))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_fwdY ξ y u).const_mul r⁻¹).neg)
  calc BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V u ≤ r}
      = ∫⁻ V, {V | fwdY ξ y V u ≤ r}.indicator 1 V ∂BouRabeeGwynne.realWienerLaw :=
        (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ V, ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(r⁻¹ * fwdY ξ y V u)))
          ∂BouRabeeGwynne.realWienerLaw := by
        refine lintegral_mono fun V => ?_
        by_cases hV : fwdY ξ y V u ≤ r
        · rw [indicator_of_mem (show V ∈ {V | fwdY ξ y V u ≤ r} from hV), Pi.one_apply,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal]
          apply Real.one_le_exp
          have : r⁻¹ * fwdY ξ y V u ≤ 1 := by
            rw [inv_mul_le_iff₀ hr]; linarith
          linarith
        · rw [indicator_of_notMem (show V ∉ {V | fwdY ξ y V u ≤ r} from hV)]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal ((1 + r⁻¹ * ((1 - Real.exp (-(ξ * u))) / 2))⁻¹ *
          Real.exp (-(r⁻¹ * Real.exp (-(ξ * u)) * y) / (1 + r⁻¹ * ((1 - Real.exp (-(ξ * u))) / 2)))) := by
        rw [lintegral_const_mul _ hmV, hR2a hξ hy (inv_nonneg.2 hr.le) hu]
    _ ≤ ENNReal.ofReal (Real.exp 1 * r / (r + (1 - Real.exp (-(ξ * u))) / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        have hD : 0 < 1 + r⁻¹ * ((1 - Real.exp (-(ξ * u))) / 2) := by positivity
        have hexp : Real.exp (-(r⁻¹ * Real.exp (-(ξ * u)) * y) /
            (1 + r⁻¹ * ((1 - Real.exp (-(ξ * u))) / 2))) ≤ 1 :=
          Real.exp_le_one_iff.2 (by rw [neg_div, neg_nonpos]; positivity)
        calc Real.exp 1 * ((1 + r⁻¹ * ((1 - Real.exp (-(ξ * u))) / 2))⁻¹ *
              Real.exp (-(r⁻¹ * Real.exp (-(ξ * u)) * y) / (1 + r⁻¹ * ((1 - Real.exp (-(ξ * u))) / 2))))
            ≤ Real.exp 1 * (1 + r⁻¹ * ((1 - Real.exp (-(ξ * u))) / 2))⁻¹ := by
              gcongr
              exact mul_le_of_le_one_right (inv_nonneg.2 hD.le) hexp
          _ = Real.exp 1 * r / (r + (1 - Real.exp (-(ξ * u))) / 2) := by
              field_simp

/-- `∫_0^1 r/(r + c u) du ≤ (1 + 1/c) r (1 + log(1/r))` for `0 < r ≤ 1`, `c > 0` (exact integral
`(r/c) log((c + r)/r)`, then `log(c + r) ≤ c`). -/
theorem integral_div_add_mul_le {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ u in (0 : ℝ)..1, r / (r + c * u) ≤ (1 + c⁻¹) * r * (1 + Real.log (1 / r)) := by
  have e1 : (fun u : ℝ => r / (r + c * u)) = fun u => r * (c * u + r)⁻¹ := by
    funext u; rw [div_eq_mul_inv, add_comm]
  rw [e1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hc.ne' r, mul_zero, zero_add, mul_one,
    integral_inv_of_pos hr0 (by linarith), smul_eq_mul,
    Real.log_div (by linarith) hr0.ne', one_div, Real.log_inv]
  have hlogr : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le hr1)
  have hlog : Real.log (c + r) ≤ c := by
    have := Real.log_le_sub_one_of_pos (show 0 < c + r by linarith)
    linarith
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have key : c⁻¹ * (Real.log (c + r) - Real.log r) ≤ (1 + c⁻¹) * (1 + -Real.log r) := by
    have h1 : c⁻¹ * (Real.log (c + r) - Real.log r) ≤ c⁻¹ * (c + -Real.log r) := by
      apply mul_le_mul_of_nonneg_left _ hci.le; linarith
    have h2 : c⁻¹ * (c + -Real.log r) = 1 + c⁻¹ * -Real.log r := by
      field_simp
    nlinarith
  calc r * (c⁻¹ * (Real.log (c + r) - Real.log r)) ≤ r * ((1 + c⁻¹) * (1 + -Real.log r)) :=
        mul_le_mul_of_nonneg_left key hr0.le
    _ = (1 + c⁻¹) * r * (1 + -Real.log r) := by ring

/-- **R2.5 occupation (K2)** (CD-R R2.5; conditional on R2a): for `0 < r ≤ 1` and every start `y > 0`,
`E_y ∫_0^1 1{Y_u ≤ r} du ≤ C_ξ r (1 + log(1/r))` with `C_ξ = e (1 + 2/(1 − e^{−ξ}))`; so
`α(r) := sup_y E_y ∫_0^1 1{Y_u ≤ r} du ≤ C_ξ r (1 + log(1/r))`. -/
theorem lintegral_occupation_le_of
    (hR2a : ∀ {ξ y θ ℓ : ℝ}, 0 < ξ → 0 < y → 0 ≤ θ → 0 ≤ ℓ →
      ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
          ∂BouRabeeGwynne.realWienerLaw =
        ENNReal.ofReal ((1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2))⁻¹ *
          Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * ((1 - Real.exp (-(ξ * ℓ))) / 2)))))
    {ξ y r : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ V, (∫⁻ u in Ioc (0 : ℝ) 1, (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ y V u))
        ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (Real.exp 1 * (1 + 2 / (1 - Real.exp (-ξ))) * r * (1 + Real.log (1 / r))) := by
  have he : Real.exp (-ξ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set c : ℝ := (1 - Real.exp (-ξ)) / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hci : c⁻¹ = 2 / (1 - Real.exp (-ξ)) := by rw [hcdef, inv_div]
  have hF : Measurable fun p : C(ℝ≥0, ℝ) × ℝ => (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ y p.1 p.2) :=
    (measurable_const.indicator measurableSet_Iic).comp ((measurable_fwdY_uncurry ξ).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  have hcont : ContinuousOn (fun u : ℝ => Real.exp 1 * r / (r + c * u)) (Icc 0 1) := by
    refine continuousOn_const.div (by fun_prop) fun u hu => ?_
    have := mul_nonneg hc.le hu.1
    linarith
  calc ∫⁻ V, (∫⁻ u in Ioc (0 : ℝ) 1, (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ y V u))
        ∂BouRabeeGwynne.realWienerLaw
      = ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ V, (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ y V u)
          ∂BouRabeeGwynne.realWienerLaw := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ u in Ioc (0 : ℝ) 1, BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V u ≤ r} := by
        refine lintegral_congr fun u => ?_
        rw [← lintegral_indicator_one (measurableSet_le (measurable_fwdY ξ y u) measurable_const)]
        refine lintegral_congr fun V => ?_
        by_cases hV : fwdY ξ y V u ≤ r
        · rw [indicator_of_mem (show fwdY ξ y V u ∈ Iic r from hV),
            indicator_of_mem (show V ∈ {V | fwdY ξ y V u ≤ r} from hV)]
          rfl
        · rw [indicator_of_notMem (show fwdY ξ y V u ∉ Iic r from hV),
            indicator_of_notMem (show V ∉ {V | fwdY ξ y V u ≤ r} from hV)]
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp 1 * r / (r + c * u)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
        refine (measure_fwdY_le_le_of hR2a hξ hy hu.1.le hr0).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := mul_le_sigma (ξ := ξ) hu.1.le hu.2
        rw [← hcdef] at h1
        have h2 : 0 < r + c * u := by have := mul_pos hc hu.1; linarith
        exact div_le_div_of_nonneg_left (by positivity) h2 (by linarith)
    _ = ENNReal.ofReal (∫ u in (0 : ℝ)..1, Real.exp 1 * r / (r + c * u)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
            have := mul_pos hc hu.1; positivity)]
    _ ≤ ENNReal.ofReal (Real.exp 1 * (1 + 2 / (1 - Real.exp (-ξ))) * r * (1 + Real.log (1 / r))) := by
        apply ENNReal.ofReal_le_ofReal
        have e2 : (fun u : ℝ => Real.exp 1 * r / (r + c * u)) = fun u => Real.exp 1 * (r / (r + c * u)) := by
          funext u; ring
        rw [e2, intervalIntegral.integral_const_mul, ← hci, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact integral_div_add_mul_le hc hr0 hr1)
          (Real.exp_pos _).le

end Occupation

end CriticalCase.Prob
