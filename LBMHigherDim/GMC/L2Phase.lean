import LBMHigherDim.GMC.Martingale
import LBMHigherDim.GMC.Doob
import GMCTilings.GMC.InsertBC

/-!
# The `L²` phase of the Gram–Schmidt martingale (blueprint L1, Theorem L1.7 `L²` phase, Proposition L1.10)

For `γ² < d` the Gram–Schmidt masses `M_{(n)}(f)` are bounded in `L²(P)` uniformly in `n` (`IsCovField.lintegral_wickMass_sq_le`).
Route (a comparison with GMCTilings' mollified field, which needs no conditional expectation):
* `Π_n φ = Σ_{i<n} B(φ,ψ_i) ψ_i` (`gsProj`) and `Π_n δ_x = Σ_{i<n} u_i(x) ψ_i` (`gsProjPt`); `B(φ, Π_n ψ) = B(Π_n φ, Π_n ψ)` and
  Bessel `B(Π_n φ, Π_n φ) ≤ B(φ, φ)`;
* the second-moment formula `E[W_a W_b] = ∬ f f e^{γ² B(a_x, b_y)}` for Wick masses of test-function families
  (`IsCovField.lintegral_famMass_mul`); with Cauchy–Schwarz it gives `E[W_{Π_n ρ_δ}²] ≤ E[W_{ρ_δ}²]`;
* `δ → 0` (Fatou; `B(ρ_{δ,x}, ψ_i) → u_i(x)`) and GMCTilings' `covBil_mollTest_le` with `∬ |x−y|^{−γ²} < ∞` (`integrable_triKer`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Projections onto the Gram–Schmidt span -/

/-- `Π_n φ = Σ_{i<n} B(φ,ψ_i) ψ_i`. -/
noncomputable def gsProj (d n : ℕ) (φ : TestRd d) : TestRd d :=
  ∑ i ∈ Finset.range n, Copy.covBil φ (gsTest d i) • gsTest d i

/-- `Π_n δ_x = Σ_{i<n} u_i(x) ψ_i`. -/
noncomputable def gsProjPt (d n : ℕ) (x : Rd d) : TestRd d :=
  ∑ i ∈ Finset.range n, kernelPot (gsTest d i) x • gsTest d i

theorem kernelPot_mul_self_gsTest (hd : 2 ≤ d) (i : ℕ) (x : Rd d) :
    kernelPot (gsTest d i) x * Copy.covBil (gsTest d i) (gsTest d i) = kernelPot (gsTest d i) x := by
  rcases gsTest_eq_zero_or hd i with h | h
  · rw [h, mul_one]
  · rw [h, kernelPot_zero, zero_mul]

/-- `B(Σ c_i ψ_i, Σ c'_i ψ_i) = Σ c_i c'_i B(ψ_i,ψ_i)`. -/
theorem covBil_sum_gsTest (hd : 2 ≤ d) (n : ℕ) (c c' : ℕ → ℝ) :
    Copy.covBil (∑ i ∈ Finset.range n, c i • gsTest d i) (∑ i ∈ Finset.range n, c' i • gsTest d i) =
      ∑ i ∈ Finset.range n, c i * c' i * Copy.covBil (gsTest d i) (gsTest d i) := by
  rw [covBil_sum_smul_left hd]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [covBil_comm hd, covBil_sum_smul_left hd, Finset.sum_eq_single_of_mem i hi fun j _ hji => by
    rw [covBil_gsTest_of_ne hd hji, mul_zero]]
  ring

theorem covBil_gsProj (hd : 2 ≤ d) (n : ℕ) (φ ψ : TestRd d) :
    Copy.covBil (gsProj d n φ) (gsProj d n ψ) =
      ∑ i ∈ Finset.range n, Copy.covBil φ (gsTest d i) * Copy.covBil ψ (gsTest d i) := by
  rw [gsProj, gsProj, covBil_sum_gsTest hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, covBil_mul_self_gsTest hd]

theorem covBil_gsProj_right (hd : 2 ≤ d) (n : ℕ) (φ ψ : TestRd d) :
    Copy.covBil φ (gsProj d n ψ) = Copy.covBil (gsProj d n φ) (gsProj d n ψ) := by
  rw [covBil_gsProj hd, gsProj, covBil_comm hd, covBil_sum_smul_left hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covBil_comm hd (gsTest d i)]
  ring

/-- Bessel: `B(Π_n φ, Π_n φ) ≤ B(φ, φ)`. -/
theorem covBil_gsProj_self_le (hd : 2 ≤ d) (n : ℕ) (φ : TestRd d) :
    Copy.covBil (gsProj d n φ) (gsProj d n φ) ≤ Copy.covBil φ φ := by
  have h := covBil_self_nonneg hd (φ - gsProj d n φ)
  have e := covBil_gsProj_right hd n φ φ
  rw [covBil_sub_left hd, covBil_comm hd φ, covBil_comm hd (gsProj d n φ), covBil_sub_left hd,
    covBil_sub_left hd, covBil_comm hd (gsProj d n φ) φ, e] at h
  linarith

theorem covBil_gsProj_le (hd : 2 ≤ d) (n : ℕ) (φ ψ : TestRd d) :
    Copy.covBil (gsProj d n φ) (gsProj d n ψ) ≤ (Copy.covBil φ φ + Copy.covBil ψ ψ) / 2 := by
  have h := covBil_self_nonneg hd (gsProj d n φ - gsProj d n ψ)
  rw [covBil_sub_left hd, covBil_comm hd (gsProj d n φ), covBil_comm hd (gsProj d n ψ), covBil_sub_left hd,
    covBil_sub_left hd, covBil_comm hd (gsProj d n φ) (gsProj d n ψ)] at h
  have h1 := covBil_gsProj_self_le hd n φ
  have h2 := covBil_gsProj_self_le hd n ψ
  have hs := covBil_comm hd (gsProj d n φ) (gsProj d n ψ)
  linarith

theorem covBil_gsProjPt (hd : 2 ≤ d) (n : ℕ) (x y : Rd d) :
    Copy.covBil (gsProjPt d n x) (gsProjPt d n y) =
      ∑ i ∈ Finset.range n, kernelPot (gsTest d i) x * kernelPot (gsTest d i) y := by
  rw [gsProjPt, gsProjPt, covBil_sum_gsTest hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (kernelPot _ x), mul_assoc, kernelPot_mul_self_gsTest hd]

theorem gsProjPt_apply (n : ℕ) (g : DistRd d) (x : Rd d) : g (gsProjPt d n x) = gsField n g x := by
  simp only [gsProjPt, gsField, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### Wick masses of a test-function family -/

/-- `W_a(f)[g] = ∫ f(x) e^{γ (g, a_x) − γ² B(a_x, a_x)/2} dx`. -/
noncomputable def famMass (γ : ℝ) (a : Rd d → TestRd d) (f : Rd d → ℝ) (g : DistRd d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp (γ * g (a x) - γ ^ 2 / 2 * Copy.covBil (a x) (a x)))

theorem wickMass_eq_famMass (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) (g : DistRd d) {f : Rd d → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    wickMass γ n g f = famMass γ (gsProjPt d n) f g := by
  unfold wickMass famMass
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (hf0 x), gsProjPt_apply, covBil_gsProjPt hd]
  simp only [wickDensity, gsVar, sq]

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **Second moments of Wick masses**: `E[W_a W_b] = ∬ f(x) f(y) e^{γ² B(a_x, b_y)}` (`f ≥ 0`). -/
theorem _root_.GMCTilings.IsCovField.lintegral_famMass_mul (hh : GMCTilings.IsCovField h P) (γ : ℝ)
    (a b : Rd d → TestRd d) {f : Rd d → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (ha : Measurable fun p : Ω × Rd d => h p.1 (a p.2)) (hb : Measurable fun p : Ω × Rd d => h p.1 (b p.2))
    (haa : Measurable fun x => Copy.covBil (a x) (a x)) (hbb : Measurable fun x => Copy.covBil (b x) (b x)) :
    ∫⁻ ω, famMass γ a f (h ω) * famMass γ b f (h ω) ∂P =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (f y) *
        ENNReal.ofReal (Real.exp (γ ^ 2 * Copy.covBil (a x) (b y))) := by
  have := hh.isProb
  set Fa : Ω → Rd d → ℝ≥0∞ := fun ω x => ENNReal.ofReal (f x) *
    ENNReal.ofReal (Real.exp (γ * h ω (a x) - γ ^ 2 / 2 * Copy.covBil (a x) (a x))) with hFa
  set Fb : Ω → Rd d → ℝ≥0∞ := fun ω x => ENNReal.ofReal (f x) *
    ENNReal.ofReal (Real.exp (γ * h ω (b x) - γ ^ 2 / 2 * Copy.covBil (b x) (b x))) with hFb
  have hFam : Measurable fun p : Ω × Rd d => Fa p.1 p.2 :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((ha.const_mul γ).sub ((haa.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  have hFbm : Measurable fun p : Ω × Rd d => Fb p.1 p.2 :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((hb.const_mul γ).sub ((hbb.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  have e1 : ∀ ω, famMass γ a f (h ω) * famMass γ b f (h ω) = ∫⁻ x, ∫⁻ y, Fa ω x * Fb ω y := by
    intro ω
    have hma : Measurable fun x => Fa ω x := hFam.comp (measurable_const.prodMk measurable_id)
    have hmb : Measurable fun y => Fb ω y := hFbm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_lintegral_mul hma.aemeasurable hmb.aemeasurable]
    rfl
  simp_rw [e1]
  have hG : Measurable fun q : (Ω × Rd d) × Rd d => Fa q.1.1 q.1.2 * Fb q.1.1 q.2 :=
    (hFam.comp measurable_fst).mul (hFbm.comp (measurable_fst.fst.prodMk measurable_snd))
  rw [lintegral_lintegral_swap hG.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hGx : Measurable fun q : Ω × Rd d => Fa q.1 x * Fb q.1 q.2 :=
    hG.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hGx.aemeasurable]
  refine lintegral_congr fun y => ?_
  set K : ℝ := f x * f y / (Real.exp (γ ^ 2 / 2 * Copy.covBil (a x) (a x)) *
    Real.exp (γ ^ 2 / 2 * Copy.covBil (b y) (b y))) with hK
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg (hf0 x) (hf0 y)) (by positivity)
  have e2 : ∀ ω, Fa ω x * Fb ω y =
      ENNReal.ofReal (K * (Real.exp (γ * h ω (a x)) * Real.exp (γ * h ω (b y)))) := by
    intro ω
    simp only [hFa, hFb]
    rw [← ENNReal.ofReal_mul (hf0 x), ← ENNReal.ofReal_mul (hf0 y),
      ← ENNReal.ofReal_mul (mul_nonneg (hf0 x) (Real.exp_pos _).le), Real.exp_sub, Real.exp_sub, hK]
    congr 1
    field_simp
  simp_rw [e2]
  have hint := (hh.integrable_exp_mul_exp (a x) (b y) γ).const_mul K
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => mul_nonneg hK0 (by positivity)),
    integral_const_mul, hh.integral_exp_mul_exp, ← ENNReal.ofReal_mul (hf0 x),
    ← ENNReal.ofReal_mul (mul_nonneg (hf0 x) (hf0 y))]
  congr 1
  have hexp : Real.exp (γ ^ 2 * (Copy.covBil (a x) (a x) + 2 * Copy.covBil (a x) (b y) +
      Copy.covBil (b y) (b y)) / 2) = Real.exp (γ ^ 2 / 2 * Copy.covBil (a x) (a x)) *
        Real.exp (γ ^ 2 / 2 * Copy.covBil (b y) (b y)) * Real.exp (γ ^ 2 * Copy.covBil (a x) (b y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  show K * Real.exp (γ ^ 2 * (Copy.covBil (a x) (a x) + 2 * Copy.covBil (a x) (b y) +
    Copy.covBil (b y) (b y)) / 2) = f x * f y * Real.exp (γ ^ 2 * Copy.covBil (a x) (b y))
  rw [hexp, hK]
  field_simp

end Field

/-! ### The mollified field and the comparison `E[W_{Π_n ρ}²] ≤ E[W_ρ²]` -/

open GMCTilings (mollTest) in
theorem covLim_eq_kernelPot (hd : 2 ≤ d) (φ : TestRd d) (z : Rd d) : GMCTilings.covLim φ z = kernelPot φ z := by
  rw [kernelPot_eq hd, GMCTilings.covLim, GMCTilings.sphA_eq_integral hd, sphLog_eq_neg_sphPot]
  have e : ∫ y, sphLog d y * φ y = -∫ v, φ v * sphPot d v := by
    rw [← integral_neg]
    congr 1
    funext v
    rw [sphLog_eq_neg_sphPot]
    ring
  rw [e]
  ring

/-- `B(ρ_{δ,x}, ψ) → u_ψ(x)` as `δ → 0⁺`. -/
theorem tendsto_covBil_mollTest_kernelPot (hd : 2 ≤ d) (ψ : TestRd d) (x : Rd d) :
    Tendsto (fun δ => Copy.covBil (GMCTilings.mollTest δ x) ψ) (𝓝[>] 0) (𝓝 (kernelPot ψ x)) := by
  rw [← covLim_eq_kernelPot hd]
  refine (GMCTilings.tendsto_covBil_mollTest hd ψ x).congr fun δ => ?_
  exact covBil_comm hd ψ _

theorem continuous_covBil_mollTest_left (hd : 2 ≤ d) (ψ : TestRd d) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun x => Copy.covBil (GMCTilings.mollTest δ x) ψ := by
  have := GMCTilings.continuous_covBil_mollTest_right hd ψ hδ
  refine this.congr fun x => ?_
  exact covBil_comm hd ψ _

theorem ennreal_two_mul_le (x y : ℝ≥0∞) : 2 * (x * y) ≤ x * x + y * y := by
  rcases eq_top_or_lt_top x with rfl | hx
  · simp [ENNReal.top_mul_top]
  rcases eq_top_or_lt_top y with rfl | hy
  · simp [ENNReal.top_mul_top]
  lift x to ℝ≥0 using hx.ne
  lift y to ℝ≥0 using hy.ne
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_ofNat,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((x : ℝ) - y)]

/-- `a = ∫ W_a W_b`, `a < ∞`, `2a ≤ ∫ W_a² + a` give `a ≤ ∫ W_a²`. -/
theorem le_of_two_mul_le_add {a b : ℝ≥0∞} (ha : a ≠ ⊤) (h : 2 * a ≤ b + a) : a ≤ b := by
  rw [two_mul] at h
  exact (ENNReal.add_le_add_iff_right ha).1 h

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem _root_.GMCTilings.IsCovField.measurable_eval_mollTest (hh : GMCTilings.IsCovField h P) {δ : ℝ}
    (hδ : 0 < δ) : Measurable fun p : Ω × Rd d => h p.1 (GMCTilings.mollTest δ p.2) := by
  have := measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : Rd d) (ω : Ω) => h ω (GMCTilings.mollTest δ x))
    (fun ω => GMCTilings.continuous_mollField_right (h ω) hδ) (fun x => hh.measurable_eval _)
  exact this.comp measurable_swap

theorem _root_.GMCTilings.IsCovField.measurable_eval_gsProj_mollTest (hd : 2 ≤ d) (hh : GMCTilings.IsCovField h P)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : Ω × Rd d => h p.1 (gsProj d n (GMCTilings.mollTest δ p.2)) := by
  have e : (fun p : Ω × Rd d => h p.1 (gsProj d n (GMCTilings.mollTest δ p.2))) = fun p =>
      ∑ i ∈ Finset.range n, Copy.covBil (GMCTilings.mollTest δ p.2) (gsTest d i) * h p.1 (gsTest d i) := by
    funext p
    simp only [gsProj, map_sum, map_smul, smul_eq_mul]
  rw [e]
  exact Finset.measurable_sum _ fun i _ =>
    ((continuous_covBil_mollTest_left hd _ hδ).measurable.comp measurable_snd).mul
      ((hh.measurable_eval _).comp measurable_fst)

theorem measurable_covBil_gsProj_mollTest (hd : 2 ≤ d) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : Rd d × Rd d =>
      Copy.covBil (gsProj d n (GMCTilings.mollTest δ p.1)) (gsProj d n (GMCTilings.mollTest δ p.2)) := by
  simp_rw [covBil_gsProj hd]
  exact Finset.measurable_sum _ fun i _ =>
    ((continuous_covBil_mollTest_left hd _ hδ).measurable.comp measurable_fst).mul
      ((continuous_covBil_mollTest_left hd _ hδ).measurable.comp measurable_snd)

theorem continuous_covBil_mollTest_diag (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun x : Rd d => Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ x) := by
  have h1 : Continuous fun x : Rd d => (x, x) := continuous_id.prodMk continuous_id
  have h2 := (GMCTilings.continuous_covBil_mollTest hd hδ).comp h1
  exact h2.congr fun x => rfl

omit mΩ in
theorem measurable_famMass_field [MeasurableSpace Ω] (γ : ℝ) (a : Rd d → TestRd d)
    {f : Rd d → ℝ} (hf : Measurable f) (ha : Measurable fun p : Ω × Rd d => h p.1 (a p.2))
    (haa : Measurable fun x => Copy.covBil (a x) (a x)) : Measurable fun ω => famMass γ a f (h ω) := by
  have hF : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (γ * h p.1 (a p.2) - γ ^ 2 / 2 * Copy.covBil (a p.2) (a p.2))) := by
    have h1 : Measurable fun p : Ω × Rd d => γ * h p.1 (a p.2) - γ ^ 2 / 2 * Copy.covBil (a p.2) (a p.2) :=
      (ha.const_mul γ).sub ((haa.comp measurable_snd).const_mul _)
    exact (hf.comp measurable_snd).ennreal_ofReal.mul h1.exp.ennreal_ofReal
  unfold famMass
  exact hF.lintegral_prod_right'

end Field

section Bound

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
variable (hd : 2 ≤ d)
include hd

/-- The double integral `∬ f(x) f(y) e^{γ² K(x,y)} dx dy` of a kernel. -/
noncomputable def kerInt (γ : ℝ) (f : Rd d → ℝ) (K : Rd d → Rd d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (f y) * ENNReal.ofReal (Real.exp (γ ^ 2 * K x y))

omit hd in
theorem kerInt_lt_top_of_le {γ : ℝ} {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {K : Rd d → Rd d → ℝ} {M : ℝ} (hK : ∀ x ∈ tsupport f, ∀ y ∈ tsupport f, γ ^ 2 * K x y ≤ M) :
    kerInt γ f K < ⊤ := by
  have hI : ∫⁻ x, ENNReal.ofReal (f x) < ⊤ := (hf.integrable_of_hasCompactSupport hfc).lintegral_lt_top
  have hle : ∀ x y, ENNReal.ofReal (f x) * ENNReal.ofReal (f y) * ENNReal.ofReal (Real.exp (γ ^ 2 * K x y)) ≤
      ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (f y) := by
    intro x y
    by_cases hx : x ∈ tsupport f
    · by_cases hy : y ∈ tsupport f
      · rw [mul_right_comm]
        gcongr
        exact hK x hx y hy
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  calc kerInt γ f K ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (f y) :=
        lintegral_mono fun x => lintegral_mono fun y => hle x y
    _ = ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp M) * ∫⁻ y, ENNReal.ofReal (f y) := by
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul _ hf.measurable.ennreal_ofReal
    _ = (∫⁻ x, ENNReal.ofReal (f x)) * ENNReal.ofReal (Real.exp M) * ∫⁻ y, ENNReal.ofReal (f y) := by
        rw [lintegral_mul_const _ (hf.measurable.ennreal_ofReal.mul_const _), lintegral_mul_const _
          hf.measurable.ennreal_ofReal]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hI ENNReal.ofReal_lt_top) hI

/-- **Comparison** `E[W_{Π_n ρ_δ}²] ≤ E[W_{ρ_δ}²]`, in deterministic form:
`∬ f f e^{γ² B(Π_n ρ_x, Π_n ρ_y)} ≤ ∬ f f e^{γ² B(ρ_x, ρ_y)}` (`f ≥ 0` in `C_c`). -/
theorem _root_.GMCTilings.IsCovField.kerInt_gsProj_le (hh : GMCTilings.IsCovField h P) (γ : ℝ) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    kerInt γ f (fun x y => Copy.covBil (gsProj d n (GMCTilings.mollTest δ x)) (gsProj d n (GMCTilings.mollTest δ y)))
      ≤ kerInt γ f (fun x y => Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y)) := by
  have ha : Measurable fun p : Ω × Rd d => h p.1 (GMCTilings.mollTest δ p.2) := hh.measurable_eval_mollTest hδ
  have hb : Measurable fun p : Ω × Rd d => h p.1 (gsProj d n (GMCTilings.mollTest δ p.2)) :=
    hh.measurable_eval_gsProj_mollTest hd n hδ
  have haa : Measurable fun x => Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ x) :=
    (continuous_covBil_mollTest_diag hd hδ).measurable
  have hbb : Measurable fun x =>
      Copy.covBil (gsProj d n (GMCTilings.mollTest δ x)) (gsProj d n (GMCTilings.mollTest δ x)) := by
    simp_rw [covBil_gsProj hd]
    exact Finset.measurable_sum _ fun i _ =>
      (continuous_covBil_mollTest_left hd _ hδ).measurable.mul (continuous_covBil_mollTest_left hd _ hδ).measurable
  have hWa := measurable_famMass_field (h := h) γ _ hf.measurable ha haa
  have hWb := measurable_famMass_field (h := h) γ _ hf.measurable hb hbb
  have eab : ∫⁻ ω, famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) *
      famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) ∂P =
      kerInt γ f (fun x y => Copy.covBil (gsProj d n (GMCTilings.mollTest δ x))
        (gsProj d n (GMCTilings.mollTest δ y))) := by
    rw [hh.lintegral_famMass_mul γ _ _ hf.measurable hf0 ha hb haa hbb]
    unfold kerInt
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    rw [covBil_gsProj_right hd]
  have ebb : ∫⁻ ω, famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) *
      famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) ∂P =
      kerInt γ f (fun x y => Copy.covBil (gsProj d n (GMCTilings.mollTest δ x))
        (gsProj d n (GMCTilings.mollTest δ y))) :=
    hh.lintegral_famMass_mul γ _ _ hf.measurable hf0 hb hb hbb hbb
  have eaa : ∫⁻ ω, famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) *
      famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) ∂P =
      kerInt γ f (fun x y => Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y)) :=
    hh.lintegral_famMass_mul γ _ _ hf.measurable hf0 ha ha haa haa
  obtain ⟨M, hM⟩ := hfc.isCompact.exists_bound_of_continuousOn (continuous_covBil_mollTest_diag hd hδ).continuousOn
  have hfin : ∫⁻ ω, famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) *
      famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) ∂P ≠ ⊤ := by
    rw [ebb]
    refine (kerInt_lt_top_of_le hf hfc (M := γ ^ 2 * M) fun x hx y hy => ?_).ne
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg γ)
    have h1 := covBil_gsProj_le hd n (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y)
    have h2' : Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ x) ≤ M :=
      (le_abs_self _).trans (hM x hx)
    have h3' : Copy.covBil (GMCTilings.mollTest δ y) (GMCTilings.mollTest δ y) ≤ M :=
      (le_abs_self _).trans (hM y hy)
    linarith
  have key : 2 * ∫⁻ ω, famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) *
      famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) ∂P ≤
      (∫⁻ ω, famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) *
        famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) ∂P) +
      ∫⁻ ω, famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) *
        famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) ∂P := by
    calc 2 * ∫⁻ ω, famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) *
          famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) ∂P
        = 2 * ∫⁻ ω, famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) *
          famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) ∂P := by rw [ebb, ← eab]
      _ = ∫⁻ ω, 2 * (famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) *
          famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω)) ∂P :=
          (lintegral_const_mul 2 (hWa.mul hWb)).symm
      _ ≤ ∫⁻ ω, (famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) *
          famMass γ (fun x => GMCTilings.mollTest δ x) f (h ω) +
          famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω) *
          famMass γ (fun x => gsProj d n (GMCTilings.mollTest δ x)) f (h ω)) ∂P :=
          lintegral_mono fun ω => ennreal_two_mul_le _ _
      _ = _ := lintegral_add_left (hWa.mul hWa) _
  have := le_of_two_mul_le_add hfin key
  rwa [ebb, eaa] at this

/-- **The uniform bound for the mollified field** (`L²` phase, `γ² < d`): for `f ≥ 0` continuous, `f ≤ A`, supported in
`B̄(0,R)`, and `δ ∈ (0,1]`: `∬ f f e^{γ² B(ρ_{δ,x}, ρ_{δ,y})} ≤ A² e^{γ² c} ∬_{B̄(0,R)²} |x−y|^{−γ²}` (GMCTilings'
`covBil_mollTest_le`). -/
theorem kerInt_mollTest_le {γ : ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : Rd d → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) {A R : ℝ} (hA : ∀ x, f x ≤ A) (hR : tsupport f ⊆ Metric.closedBall 0 R) :
    kerInt γ f (fun x y => Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y)) ≤
      ENNReal.ofReal (A ^ 2 * Real.exp (γ ^ 2 * GMCTilings.cCov d R)) *
        ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (GMCTilings.triKer 0 0 (γ ^ 2) R 0 p) := by
  have hd1 : 1 ≤ d := by omega
  set c := GMCTilings.cCov d R
  have hpt : ∀ x y, y ≠ x → ENNReal.ofReal (f x) * ENNReal.ofReal (f y) *
      ENNReal.ofReal (Real.exp (γ ^ 2 * Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y))) ≤
      ENNReal.ofReal (A ^ 2 * Real.exp (γ ^ 2 * c)) * ENNReal.ofReal (GMCTilings.triKer 0 0 (γ ^ 2) R 0 (x, y)) := by
    intro x y hyx
    rw [← ENNReal.ofReal_mul (hf0 x), ← ENNReal.ofReal_mul (mul_nonneg (hf0 x) (hf0 y)),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : f x = 0
    · rw [hx, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) (GMCTilings.triKer_nonneg _ _ _ _ _ _)
    by_cases hy : f y = 0
    · rw [hy, mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (GMCTilings.triKer_nonneg _ _ _ _ _ _)
    have hxR : x ∈ Metric.closedBall (0 : Rd d) R := hR (subset_tsupport _ hx)
    have hyR : y ∈ Metric.closedBall (0 : Rd d) R := hR (subset_tsupport _ hy)
    have hxR' : ‖x‖ ≤ R := by rwa [mem_closedBall_zero_iff] at hxR
    have hyR' : ‖y‖ ≤ R := by rwa [mem_closedBall_zero_iff] at hyR
    have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyx))
    have hB := GMCTilings.covBil_mollTest_le hd hδ hδ1 hxR' hyR' (Ne.symm hyx)
    have htri : GMCTilings.triKer 0 0 (γ ^ 2) R 0 (x, y) = ‖x - y‖ ^ (-(γ ^ 2)) := by
      simp only [GMCTilings.triKer, GMCTilings.rz, Set.indicator_of_mem (Set.mk_mem_prod hxR hyR), sub_zero,
        neg_zero, Real.rpow_zero, one_mul]
    rw [htri, Real.rpow_def_of_pos hr]
    have hexp : Real.exp (γ ^ 2 * Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y)) ≤
        Real.exp (γ ^ 2 * c) * Real.exp (Real.log ‖x - y‖ * -(γ ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : γ ^ 2 * Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y) ≤
          γ ^ 2 * (-Real.log ‖x - y‖ + c) := mul_le_mul_of_nonneg_left hB (sq_nonneg γ)
      linarith
    have hfx := hA x
    have hfy := hA y
    calc f x * f y * Real.exp (γ ^ 2 * Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y))
        ≤ A * A * (Real.exp (γ ^ 2 * c) * Real.exp (Real.log ‖x - y‖ * -(γ ^ 2))) := by
          have hA0 : 0 ≤ A := (hf0 x).trans hfx
          exact mul_le_mul (mul_le_mul hfx hfy (hf0 y) hA0) hexp (Real.exp_pos _).le (mul_nonneg hA0 hA0)
      _ = A ^ 2 * Real.exp (γ ^ 2 * c) * Real.exp (Real.log ‖x - y‖ * -(γ ^ 2)) := by ring
  have hmeasT : Measurable (GMCTilings.triKer (d := d) 0 0 (γ ^ 2) R 0) := GMCTilings.measurable_triKer _ _ _ _ _
  calc kerInt γ f (fun x y => Copy.covBil (GMCTilings.mollTest δ x) (GMCTilings.mollTest δ y))
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (A ^ 2 * Real.exp (γ ^ 2 * c)) *
          ENNReal.ofReal (GMCTilings.triKer 0 0 (γ ^ 2) R 0 (x, y)) := by
        refine lintegral_mono fun x => lintegral_mono_ae ?_
        filter_upwards [GMCTilings.ae_ne_point hd1 x] with y hy
        exact hpt x y hy
    _ = ENNReal.ofReal (A ^ 2 * Real.exp (γ ^ 2 * c)) *
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (GMCTilings.triKer 0 0 (γ ^ 2) R 0 (x, y)) := by
        rw [← lintegral_const_mul _ (hmeasT.ennreal_ofReal.lintegral_prod_right')]
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul _ (hmeasT.ennreal_ofReal.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
        congr 1
        rw [Measure.volume_eq_prod, lintegral_prod _ hmeasT.ennreal_ofReal.aemeasurable]

/-- **Uniform `L²` bound** (Theorem L1.7, `L²` phase, for the Gram–Schmidt martingale; Proposition L1.10): for `γ² < d`
and `f ≥ 0` in `C_c`, `sup_n E[M_{(n)}(f)²] < ∞`. -/
theorem _root_.GMCTilings.IsCovField.lintegral_wickMass_sq_le (hh : GMCTilings.IsCovField h P) {γ : ℝ}
    (hγ : γ ^ 2 < d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n, ∫⁻ ω, wickMass γ n (h ω) f * wickMass γ n (h ω) f ∂P ≤ C := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hfc
  have hA' : ∀ x, f x ≤ A := fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hA x)
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R' := max R 0 with hR'def
  have hR' : tsupport f ⊆ Metric.closedBall 0 R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set C : ℝ≥0∞ := ENNReal.ofReal (A ^ 2 * Real.exp (γ ^ 2 * GMCTilings.cCov d R')) *
    ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (GMCTilings.triKer 0 0 (γ ^ 2) R' 0 p) with hC
  have hCfin : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact (GMCTilings.integrable_triKer hd1 le_rfl (sq_nonneg γ) (by simpa using hγ) (by positivity)
      (z := (0 : Rd d)) (by simp [hR'def])).lintegral_lt_top.ne
  refine ⟨C, hCfin, fun n => ?_⟩
  -- the second moment as a kernel integral
  have hpt : Measurable fun p : Ω × Rd d => h p.1 (gsProjPt d n p.2) := by
    simp_rw [gsProjPt_apply]
    unfold gsField
    exact Finset.measurable_sum _ fun i _ => ((hh.measurable_eval _).comp measurable_fst).mul
      ((measurable_kernelPot _).comp measurable_snd)
  have hpp : Measurable fun x => Copy.covBil (gsProjPt d n x) (gsProjPt d n x) := by
    simp_rw [covBil_gsProjPt hd]
    exact Finset.measurable_sum _ fun i _ => (measurable_kernelPot _).mul (measurable_kernelPot _)
  have e1 : ∫⁻ ω, wickMass γ n (h ω) f * wickMass γ n (h ω) f ∂P =
      kerInt γ f (fun x y => Copy.covBil (gsProjPt d n x) (gsProjPt d n y)) := by
    simp_rw [wickMass_eq_famMass hd γ n _ hf0]
    exact hh.lintegral_famMass_mul γ _ _ hf.measurable hf0 hpt hpt hpp hpp
  rw [e1]
  -- `δ_k → 0`
  set δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with hδkdef
  have hδpos : ∀ k, 0 < δk k := fun k => by positivity
  have hδle : ∀ k, δk k ≤ 1 := fun k => by
    rw [hδkdef, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hδt : Tendsto δk atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδpos⟩
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun k => ?_
    simp only [Function.comp, hδkdef]
    push_cast
    ring
  set G : ℕ → Rd d → Rd d → ℝ≥0∞ := fun k x y => ENNReal.ofReal (f x) * ENNReal.ofReal (f y) *
    ENNReal.ofReal (Real.exp (γ ^ 2 * Copy.covBil (gsProj d n (GMCTilings.mollTest (δk k) x))
      (gsProj d n (GMCTilings.mollTest (δk k) y)))) with hGdef
  have hGm : ∀ k, Measurable fun p : Rd d × Rd d => G k p.1 p.2 := fun k =>
    ((hf.measurable.comp measurable_fst).ennreal_ofReal.mul (hf.measurable.comp measurable_snd).ennreal_ofReal).mul
      (((measurable_covBil_gsProj_mollTest hd n (hδpos k)).const_mul _).exp.ennreal_ofReal)
  have hlim : ∀ x y, Tendsto (fun k => G k x y) atTop (𝓝 (ENNReal.ofReal (f x) * ENNReal.ofReal (f y) *
      ENNReal.ofReal (Real.exp (γ ^ 2 * Copy.covBil (gsProjPt d n x) (gsProjPt d n y))))) := by
    intro x y
    have hB : Tendsto (fun k => Copy.covBil (gsProj d n (GMCTilings.mollTest (δk k) x))
        (gsProj d n (GMCTilings.mollTest (δk k) y))) atTop (𝓝 (Copy.covBil (gsProjPt d n x) (gsProjPt d n y))) := by
      simp_rw [covBil_gsProj hd, covBil_gsProjPt hd]
      exact tendsto_finsetSum _ fun i _ => ((tendsto_covBil_mollTest_kernelPot hd _ x).comp hδt).mul
        ((tendsto_covBil_mollTest_kernelPot hd _ y).comp hδt)
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (hB.const_mul (γ ^ 2)))
    exact ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  calc kerInt γ f (fun x y => Copy.covBil (gsProjPt d n x) (gsProjPt d n y))
      = ∫⁻ x, ∫⁻ y, liminf (fun k => G k x y) atTop := by
        unfold kerInt
        exact lintegral_congr fun x => lintegral_congr fun y => (hlim x y).liminf_eq.symm
    _ ≤ ∫⁻ x, liminf (fun k => ∫⁻ y, G k x y) atTop :=
        lintegral_mono fun x => lintegral_liminf_le' fun k => ((hGm k).comp measurable_prodMk_left).aemeasurable
    _ ≤ liminf (fun k => ∫⁻ x, ∫⁻ y, G k x y) atTop :=
        lintegral_liminf_le' fun k => (hGm k).lintegral_prod_right'.aemeasurable
    _ ≤ C := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
        exact (hh.kerInt_gsProj_le hd γ n (hδpos k) hf hfc hf0).trans
          (kerInt_mollTest_le hd (hδpos k) (hδle k) hf hf0 hA' hR')

end Bound

/-! ### Consequences: uniform integrability, first moment, Doob -/

theorem exists_div_le_ennreal {M ε : ℝ≥0∞} (hM : M ≠ ⊤) (hε : 0 < ε) : ∃ C : ℝ≥0, 0 < C ∧ M / C ≤ ε := by
  by_cases hεt : ε = ⊤
  · exact ⟨1, one_pos, by simp [hεt]⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have hpos : 0 < M.toReal / ε.toReal + 1 := by positivity
  refine ⟨(M.toReal / ε.toReal + 1).toNNReal, Real.toNNReal_pos.2 hpos, ?_⟩
  rw [ENNReal.div_le_iff (by simpa using hpos) ENNReal.coe_ne_top]
  have key : M.toReal ≤ ε.toReal * (M.toReal / ε.toReal + 1) := by
    rw [mul_add, mul_div_cancel₀ _ he.ne', mul_one]
    linarith
  calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
    _ ≤ ENNReal.ofReal (ε.toReal * (M.toReal / ε.toReal + 1)) := ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal ε.toReal * ENNReal.ofReal (M.toReal / ε.toReal + 1) :=
        ENNReal.ofReal_mul ENNReal.toReal_nonneg
    _ = ε * ((M.toReal / ε.toReal + 1).toNNReal : ℝ≥0∞) := by
        rw [ENNReal.ofReal_toReal hεt]
        rfl

/-- A family bounded in `L²` is uniformly integrable (`L¹`). -/
theorem uniformIntegrable_of_lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ ≤ M) : UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := exists_div_le_ennreal hM hε
  refine ⟨C, fun n => ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hpt : ∀ ω, ‖({x | C ≤ ‖f n x‖₊}.indicator (f n)) ω‖ₑ ≤ ENNReal.ofReal (f n ω ^ 2) / C := by
    intro ω
    by_cases hω : ω ∈ {x | C ≤ ‖f n x‖₊}
    · rw [indicator_of_mem hω, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hC0.ne'))
        (Or.inl ENNReal.coe_ne_top)]
      have hω' : (C : ℝ) ≤ |f n ω| := by simpa [← NNReal.coe_le_coe] using hω
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs]
      nlinarith [abs_nonneg (f n ω)]
    · rw [indicator_of_notMem hω, enorm_zero]
      exact bot_le
  calc ∫⁻ ω, ‖({x | C ≤ ‖f n x‖₊}.indicator (f n)) ω‖ₑ ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) / C ∂μ :=
        lintegral_mono hpt
    _ = (∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ) / C := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (by simpa using hC0.ne')]
    _ ≤ M / C := by gcongr; exact h n
    _ ≤ ε := hC

section Moments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
variable (hd : 2 ≤ d)
include hd

theorem ofReal_toReal_sq_wickMass {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (γ : ℝ) (n : ℕ)
    (g : DistRd d) : ENNReal.ofReal ((wickMass γ n g f).toReal ^ 2) = wickMass γ n g f * wickMass γ n g f := by
  rw [sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (wickMass_lt_top hf hfc γ n g).ne]

/-- **The `L²` phase for the Gram–Schmidt martingale** (Proposition L1.10, Theorem L1.7 `L²` phase): for `γ² < d` and
`f ≥ 0` in `C_c`, with `Y_n = M_{(n)}(f)`: the limit `Y_∞` of the martingale is in `L²`, `Y_n = E[Y_∞ | ℱ_n]`,
`E Y_∞ = ∫ f`, and `Y_∞ = ∫ f d𝔐_γ(h)` a.s. -/
theorem _root_.GMCTilings.IsCovField.wickGMC_L2 (hh : GMCTilings.IsCovField h P) {γ : ℝ} (hγ : γ ^ 2 < d)
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    MemLp (fun ω => ∫ x, f x ∂(wickGMC γ (h ω))) 2 P ∧
    (∀ n, (fun ω => (wickMass γ n (h ω) f).toReal) =ᵐ[P]
      P[fun ω => ∫ x, f x ∂(wickGMC γ (h ω)) | gsSigma d h n]) ∧
    ∫ ω, (∫ x, f x ∂(wickGMC γ (h ω))) ∂P = ∫ x, f x := by
  set Y : ℕ → Ω → ℝ := fun n ω => (wickMass γ n (h ω) f).toReal with hY
  have hmart := hh.martingale_wickMass hd γ hf hfc hf0
  obtain ⟨C, hCfin, hC⟩ := hh.lintegral_wickMass_sq_le hd hγ hf hfc hf0
  have hYm : ∀ n, AEStronglyMeasurable (Y n) P := fun n =>
    ((hmart.1 n).mono ((gsFiltration hh).le n)).aestronglyMeasurable
  have hY2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Y n ω ^ 2) ∂P ≤ C := fun n => by
    simp_rw [hY, ofReal_toReal_sq_wickMass hd hf hfc]
    exact hC n
  have hUI := uniformIntegrable_of_lintegral_sq_le hYm hCfin hY2
  set L := (gsFiltration hh).limitProcess Y P with hL
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ≠ ⊤ :=
    (hf.integrable_of_hasCompactSupport hfc).lintegral_lt_top.ne
  have hbdd1 : ∀ n, eLpNorm (Y n) 1 P ≤ (∫⁻ x, ENNReal.ofReal (f x)).toNNReal := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm]
    have e : ∀ ω, ‖Y n ω‖ₑ = wickMass γ n (h ω) f := fun ω => by
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (wickMass_lt_top hf hfc γ n _).ne]
    simp_rw [e]
    rw [hh.lintegral_wickMass hd γ n hf.measurable hf0, ENNReal.coe_toNNReal hfin]
  have hlimae := hmart.submartingale.ae_tendsto_limitProcess hbdd1
  -- identify the limit
  have hid : L =ᵐ[P] fun ω => ∫ x, f x ∂(wickGMC γ (h ω)) := by
    filter_upwards [hlimae, hh.ae_isVagueLimitSeq_gsWick hd γ] with ω h1 h2
    refine tendsto_nhds_unique h1 ((h2.2 f hf hfc).congr fun n => ?_)
    exact integral_gsWick_eq_toReal_wickMass γ n (h ω) hf.measurable hf0
  have hLm : AEStronglyMeasurable L P := (Filtration.stronglyMeasurable_limit_process').aestronglyMeasurable
  -- `L ∈ L²` by Fatou
  have hL2 : ∫⁻ ω, ENNReal.ofReal (L ω ^ 2) ∂P ≤ C := by
    calc ∫⁻ ω, ENNReal.ofReal (L ω ^ 2) ∂P = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Y n ω ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlimae] with ω hω
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Y n ω ^ 2) ∂P) atTop :=
          lintegral_liminf_le' fun n => ((hYm n).aemeasurable.pow_const 2).ennreal_ofReal
      _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hY2)
  have hLmem : MemLp L 2 P := by
    refine (memLp_two_iff_integrable_sq hLm).2 ⟨hLm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact hL2.trans_lt (lt_top_iff_ne_top.2 hCfin)
  have hcond := hmart.ae_eq_condExp_limitProcess hUI
  refine ⟨(memLp_congr_ae hid).1 hLmem, fun n => (hcond n).trans (condExp_congr_ae hid), ?_⟩
  -- the mean
  have h0 : ∫ ω, Y 0 ω ∂P = ∫ x, f x := by
    have e0 : ∀ ω, Y 0 ω = ∫ x, f x := fun ω => by
      simp only [hY, wickMass, wickDensity_zero, mul_one]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable]
    simp_rw [e0]
    simp
  rw [← integral_congr_ae hid, ← h0, integral_congr_ae (hcond 0), integral_condExp]

end Moments

/-- **First moment of the canonical map** (`L²` phase): `E ∫ f dΨ_α(h) = ∫ f w_α` for `α² < d`, `f ≥ 0` in `C_c`. -/
theorem integral_integral_canonGMC (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ ω, (∫ x, f x ∂(canonGMC α (h ω))) ∂P = ∫ x, f x * gmcWeight d α x := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  have hF : Continuous fun x => f x * gmcWeight d α x := hf.mul (continuous_gmcWeight hd α)
  have hFc : HasCompactSupport fun x => f x * gmcWeight d α x := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ f x * gmcWeight d α x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d α x).le
  have h3 := (hc.wickGMC_L2 hd hα hF hFc hF0).2.2
  rw [← h3]
  refine integral_congr_ae ?_
  filter_upwards [hh.2] with ω hω
  rw [canonGMC_of_sphereAvg_eq_zero α hω, integral_withDensity_eq_integral_toReal_smul
    (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]

theorem integral_gsGMC_eq (α : ℝ) (n : ℕ) (g : DistRd d) (f : Rd d → ℝ) :
    ∫ x, f x ∂(gsGMC α n g) = ∫ x, f x * gmcWeight d α x ∂(gsWick α n g) := by
  rw [gsGMC_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]

/-- **Doob's `L²` bound for the Gram–Schmidt measures** (Proposition L1.10, last claim, `q = 2`; Corollary L1.10d (c)):
`E[sup_n µ_{(n)}(f)²] ≤ 4 E[Ψ_α(h)(f)²]` for `α² < d`, `f ≥ 0` in `C_c`. -/
theorem lintegral_iSup_sq_integral_gsGMC_le (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal ((∫ x, f x ∂(gsGMC α n (h ω))) ^ 2) ∂P ≤
      4 * ∫⁻ ω, ENNReal.ofReal ((∫ x, f x ∂(canonGMC α (h ω))) ^ 2) ∂P := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  set F : Rd d → ℝ := fun x => f x * gmcWeight d α x with hFdef
  have hF : Continuous F := hf.mul (continuous_gmcWeight hd α)
  have hFc : HasCompactSupport F := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d α x).le
  obtain ⟨hX, hcond, -⟩ := hc.wickGMC_L2 hd hα hF hFc hF0
  have hmart := hc.martingale_wickMass hd α hF hFc hF0
  have hD := lintegral_iSup_sq_condExp_le (𝒢 := gsFiltration hc) hX hcond (fun n => hmart.1 n)
    (fun n ω => ENNReal.toReal_nonneg)
  have e1 : ∀ ω n, ∫ x, f x ∂(gsGMC α n (h ω)) = (wickMass α n (h ω) F).toReal := fun ω n => by
    rw [integral_gsGMC_eq, integral_gsWick_eq_toReal_wickMass α n (h ω) hF.measurable hF0]
  simp_rw [e1]
  refine hD.trans_eq ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hh.2] with ω hω
  rw [canonGMC_of_sphereAvg_eq_zero α hω, integral_withDensity_eq_integral_toReal_smul
    (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 3
  funext x
  rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]


end LBMHigherDim
