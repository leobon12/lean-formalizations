import LBMHigherDim.GMC.Mart.GaussCond
import LBMHigherDim.GMC.Ident.CondMoll
import LBMHigherDim.GMC.Canon

/-!
# Conditioning GST's mollified GMC on `ℱ_n` for a Gaussian martingale approximation (blueprint L1, proof of Prop L1.10)

For a Gaussian martingale approximation `(ℱ_n, h^{(n)})` of a field with covariance `B` (Definition L1.10a) and a test
function `φ`, `Y_φ := ∫ h^{(n)} φ` is a version of `E[(h,φ) | ℱ_n]` ((M2)), and `(h,φ)` is jointly Gaussian with the
generators of `ℱ_n` ((M1)). Hence (`GMC/Mart/GaussCond.lean`):
* `IsGaussMartApprox.setLIntegral_wick_eq`: `E[1_A e^{β(h,φ) − β² B(φ,φ)/2}] = E[1_A e^{βY_φ − β² E Y_φ²/2}]`, `A ∈ ℱ_n`;
* `IsGaussMartApprox.condExp_gmcInt`: `E[µ^δ(f) | ℱ_n] = ∫ f n_δ e^{βY_{ρ_{δ,x}} − β² E Y²_{ρ_{δ,x}}/2} dx` for GST's
  mollified mass `µ^δ(f) = gmcInt β h δ f` (`f ≥ 0` in `C_c`), by conditional Fubini.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `Y_φ = ∫ h^{(n)} φ`, the version of `E[(h, φ) | ℱ_n]` given by (M2). -/
noncomputable def martPair {Ω : Type*} (hn : ℕ → Ω → Rd d → ℝ) (n : ℕ) (φ : TestRd d) (ω : Ω) : ℝ :=
  ∫ x, hn n ω x * φ x

/-- The conditional mollified mass `∫ f(x) e^{βY_{ρ_{δ,x}} − β² E Y²_{ρ_{δ,x}}/2} dx`. -/
noncomputable def martFam {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (hn : ℕ → Ω → Rd d → ℝ) (β : ℝ) (n : ℕ)
    (δ : ℝ) (f : Rd d → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp (β * martPair hn n (mollTest δ x) ω -
    β ^ 2 / 2 * ∫ ω', martPair hn n (mollTest δ x) ω' ^ 2 ∂P))

/-- Joint measurability of `(ω, x) ↦ ∫ G(ω, y) k(x, y) dy` for `G` measurable in `ω` and continuous in `y`. -/
theorem measurable_integral_mul_kernel {Ω : Type*} {m : MeasurableSpace Ω} {G : Ω → Rd d → ℝ}
    (hGm : ∀ y, Measurable fun ω => G ω y) (hGc : ∀ ω, Continuous (G ω)) {k : Rd d → Rd d → ℝ}
    (hk : Measurable fun p : Rd d × Rd d => k p.1 p.2) :
    Measurable fun p : Ω × Rd d => ∫ y, G p.1 y * k p.2 y := by
  have hG : Measurable fun q : Rd d × Ω => G q.2 q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (y : Rd d) (ω : Ω) => G ω y) (fun ω => hGc ω) hGm
  have hF : Measurable fun q : (Ω × Rd d) × Rd d => G q.1.1 q.2 * k q.1.2 q.2 :=
    (hG.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hk.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

section Approx

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}

omit [IsProbabilityMeasure P] in
theorem IsGaussMartApprox.measurable_of_mem (happ : IsGaussMartApprox P h ℱ hn) {n : ℕ} {Ξ : Set (Ω → ℝ)}
    (hℱ : ℱ n = genSigma Ξ) {ξ : Ω → ℝ} (hξ : ξ ∈ Ξ) : Measurable ξ :=
  (measurable_genSigma hξ).mono ((hℱ ▸ happ.le n : genSigma Ξ ≤ mΩ)) le_rfl

omit [IsProbabilityMeasure P] in
theorem IsGaussMartApprox.measurable_hn (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ) (x : Rd d) :
    Measurable fun ω => hn n ω x :=
  (happ.adapted n x).mono (happ.le n) le_rfl

omit [IsProbabilityMeasure P] in
/-- `(ω, x) ↦ Y_{ρ_{δ,x}}(ω)` is `ℱ_n ⊗ 𝓑`-measurable. -/
theorem IsGaussMartApprox.measurable_martPair_mollTest (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : Measurable[(ℱ n).prod inferInstance] fun p : Ω × Rd d => martPair hn n (mollTest δ p.2) p.1 :=
  @measurable_integral_mul_kernel d Ω (ℱ n) (hn n) (happ.adapted n) (happ.continuous n) (fun x y => mollTest δ x y)
    (continuous_mollTest_uncurry hδ).measurable

omit [IsProbabilityMeasure P] in
theorem IsGaussMartApprox.measurable_martPair_mollTest' (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : Measurable fun p : Ω × Rd d => martPair hn n (mollTest δ p.2) p.1 :=
  measurable_integral_mul_kernel (happ.measurable_hn n) (happ.continuous n) (k := fun x y => mollTest δ x y)
    (continuous_mollTest_uncurry hδ).measurable

theorem IsGaussMartApprox.measurable_integral_sq_martPair (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : Measurable fun x : Rd d => ∫ ω, martPair hn n (mollTest δ x) ω ^ 2 ∂P :=
  (((happ.measurable_martPair_mollTest' n hδ).pow_const 2).stronglyMeasurable.integral_prod_left'
    (μ := P)).measurable

/-- `martFam` is `ℱ_n`-measurable. -/
theorem IsGaussMartApprox.measurable_martFam (happ : IsGaussMartApprox P h ℱ hn) (β : ℝ) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Measurable f) : Measurable[ℱ n] (martFam P hn β n δ f) := by
  have hY := happ.measurable_martPair_mollTest n hδ
  have hv := happ.measurable_integral_sq_martPair n hδ
  let _ : MeasurableSpace Ω := ℱ n
  have hF : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (β * martPair hn n (mollTest δ p.2) p.1 -
        β ^ 2 / 2 * ∫ ω', martPair hn n (mollTest δ p.2) ω' ^ 2 ∂P)) :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((hY.const_mul β).sub ((hv.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  exact hF.lintegral_prod_right'

/-- **The conditional Wick identity for a Gaussian martingale approximation** (blueprint L1, proof of Prop L1.10):
`E[1_A e^{β(h,φ) − β² B(φ,φ)/2}] = E[1_A e^{βY_φ − β² E Y_φ²/2}]` for `A ∈ ℱ_n`, `Y_φ = ∫ h^{(n)} φ`. -/
theorem IsGaussMartApprox.setLIntegral_wick_eq (hh : IsCovField h P) (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ)
    (β : ℝ) (φ : TestRd d) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, ENNReal.ofReal (Real.exp (β * h ω φ - β ^ 2 / 2 * Copy.covBil φ φ)) ∂P =
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (β * martPair hn n φ ω -
        β ^ 2 / 2 * ∫ ω', martPair hn n φ ω' ^ 2 ∂P)) ∂P := by
  obtain ⟨Ξ, hℱ, hG, hΞ0⟩ := happ.gen n
  have hℱ' : ℱ n = genSigma Ξ := hℱ
  have hΞm : ∀ ξ ∈ Ξ, Measurable ξ := fun ξ hξ => happ.measurable_of_mem hℱ' hξ
  have hG1 : IsGaussianProcess (Sum.elim (fun _ : Unit => fun ω => h ω φ) (fun ξ : Ξ => ξ.1)) P := by
    have e : (Sum.elim (fun _ : Unit => fun ω => h ω φ) (fun ξ : Ξ => ξ.1)) =
        (Sum.elim (fun (φ : TestRd d) (ω : Ω) => h ω φ) (fun ξ : Ξ => ξ.1)) ∘ Sum.map (fun _ : Unit => φ) id := by
      funext s
      cases s <;> rfl
    rw [e]
    exact hG.comp_right _
  have hY : martPair hn n φ =ᵐ[P] P[fun ω => h ω φ | genSigma Ξ] := by
    rw [← hℱ']
    exact (happ.condExp_eq n φ).symm
  have hs' : MeasurableSet[genSigma Ξ] s := hℱ' ▸ hs
  have hX2 : ∫ ω, h ω φ ^ 2 ∂P = Copy.covBil φ φ := by
    rw [← hh.integral_eval_mul φ φ]
    simp only [sq]
  have := setLIntegral_wick_eq_of_condExp hG1 (hh.measurable_eval φ) (hh.centered φ) hΞm hΞ0 β hY hs'
  rwa [hX2] at this

/-- `Y_φ` is centred Gaussian with variance `E Y_φ²`. -/
theorem IsGaussMartApprox.hasLaw_martPair (hh : IsCovField h P) (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ)
    (φ : TestRd d) : HasLaw (martPair hn n φ) (gaussianReal 0 (∫ ω, martPair hn n φ ω ^ 2 ∂P).toNNReal) P := by
  obtain ⟨Ξ, hℱ, hG, hΞ0⟩ := happ.gen n
  have hℱ' : ℱ n = genSigma Ξ := hℱ
  have hΞm : ∀ ξ ∈ Ξ, Measurable ξ := fun ξ hξ => happ.measurable_of_mem hℱ' hξ
  have hG1 : IsGaussianProcess (Sum.elim (fun _ : Unit => fun ω => h ω φ) (fun ξ : Ξ => ξ.1)) P := by
    have e : (Sum.elim (fun _ : Unit => fun ω => h ω φ) (fun ξ : Ξ => ξ.1)) =
        (Sum.elim (fun (φ : TestRd d) (ω : Ω) => h ω φ) (fun ξ : Ξ => ξ.1)) ∘ Sum.map (fun _ : Unit => φ) id := by
      funext s
      cases s <;> rfl
    rw [e]
    exact hG.comp_right _
  have hY : martPair hn n φ =ᵐ[P] P[fun ω => h ω φ | genSigma Ξ] := by
    rw [← hℱ']
    exact (happ.condExp_eq n φ).symm
  exact hasLaw_of_condExp_gaussCond hG1 (hh.measurable_eval φ) (hh.centered φ) hΞm hΞ0 hY

/-- **Conditional Fubini**: `E[1_A W_{ρ_δ}(f)] = E[1_A martFam(f)]` for `A ∈ ℱ_n`. -/
theorem IsGaussMartApprox.setLIntegral_famMass_eq (hd : 2 ≤ d) (hh : IsCovField h P)
    (happ : IsGaussMartApprox P h ℱ hn) (β : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Measurable f)
    {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, famMass β (fun x => mollTest δ x) f (h ω) ∂P = ∫⁻ ω in s, martFam P hn β n δ f ω ∂P := by
  unfold famMass martFam
  have ha := hh.measurable_eval_mollTest hδ
  have haa := (continuous_covBil_mollTest_diag hd hδ).measurable
  have hY := happ.measurable_martPair_mollTest' n hδ
  have hv := happ.measurable_integral_sq_martPair n hδ
  have hF1 : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (β * h p.1 (mollTest δ p.2) -
        β ^ 2 / 2 * Copy.covBil (mollTest δ p.2) (mollTest δ p.2))) :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((ha.const_mul β).sub ((haa.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  have hF2 : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (β * martPair hn n (mollTest δ p.2) p.1 -
        β ^ 2 / 2 * ∫ ω', martPair hn n (mollTest δ p.2) ω' ^ 2 ∂P)) :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((hY.const_mul β).sub ((hv.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  rw [lintegral_lintegral_swap hF1.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap hF2.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (β * h ω (mollTest δ x) -
      β ^ 2 / 2 * Copy.covBil (mollTest δ x) (mollTest δ x))) :=
    (((hh.measurable_eval _).const_mul β).sub_const _).exp.ennreal_ofReal
  have hm2 : Measurable fun ω => ENNReal.ofReal (Real.exp (β * martPair hn n (mollTest δ x) ω -
      β ^ 2 / 2 * ∫ ω', martPair hn n (mollTest δ x) ω' ^ 2 ∂P)) :=
    (((hY.comp (measurable_id.prodMk measurable_const)).const_mul β).sub_const _).exp.ennreal_ofReal
  rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm2, happ.setLIntegral_wick_eq hh n β _ hs]

/-- **`E[µ^δ(f) | ℱ_n] = martFam(f n_δ)`** (blueprint L1, proof of Prop L1.10), `f ≥ 0` in `C_c`, `δ ∈ (0,1]`. -/
theorem IsGaussMartApprox.condExp_gmcInt (hd : 2 ≤ d) (hh : IsCovField h P) (happ : IsGaussMartApprox P h ℱ hn)
    (β : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    P[fun ω => gmcInt β (h ω) δ f | ℱ n] =ᵐ[P]
      fun ω => (martFam P hn β n δ (fun x => f x * nnK β δ x) ω).toReal := by
  set f' : Rd d → ℝ := fun x => f x * nnK β δ x with hf'def
  have hf'c : Continuous f' := hf.mul (continuous_nnK hd β hδ)
  have hset : ∀ s, MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, famMass β (fun x => mollTest δ x) f' (h ω) ∂P = ∫⁻ ω in s, martFam P hn β n δ f' ω ∂P :=
    fun s hs => happ.setLIntegral_famMass_eq hd hh β n hδ hf'c.measurable hs
  have hFm := hh.measurable_famMass_mollTest hd β hδ hf'c.measurable
  have hGm' := happ.measurable_martFam β n hδ hf'c.measurable
  have hGm : Measurable (martFam P hn β n δ f') := hGm'.mono (happ.le n) le_rfl
  have hfin : ∫⁻ ω, famMass β (fun x => mollTest δ x) f' (h ω) ∂P ≠ ⊤ := by
    rw [hh.lintegral_famMass β (hh.measurable_eval_mollTest hδ) (continuous_covBil_mollTest_diag hd hδ).measurable
      hf'c.measurable]
    exact (hf'c.integrable_of_hasCompactSupport hfc.mul_right).lintegral_lt_top.ne
  have hfin2 : ∫⁻ ω, martFam P hn β n δ f' ω ∂P ≠ ⊤ := by
    have := hset univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rwa [← this]
  have hX : (fun ω => gmcInt β (h ω) δ f) = fun ω => (famMass β (fun x => mollTest δ x) f' (h ω)).toReal :=
    funext fun ω => gmcInt_eq_famMass hd β (h ω) hδ hf hf0
  have hXint : Integrable (fun ω => gmcInt β (h ω) δ f) P :=
    (hh.memLp_gmcInt hd β hδ hδ1 hf hfc).integrable one_le_two
  have hGint : Integrable (fun ω => (martFam P hn β n δ f' ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hfin2
  refine (ae_eq_condExp_of_forall_setIntegral_eq (happ.le n) hXint (fun s _ _ => hGint.integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · rw [hX, integral_toReal hGm.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hGm hfin2)),
      integral_toReal hFm.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hFm hfin)), hset s hs]
  · let _ : MeasurableSpace Ω := ℱ n
    exact hGm'.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable

end Approx

end LBMHigherDim
