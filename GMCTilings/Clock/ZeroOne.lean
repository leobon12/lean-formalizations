import QuantumZipper.Proofs.Probability.CameronMartin
import GMCTilings.GMC.Cov
import GMCTilings.GMC.Kernel

/-!
# A Cameron–Martin zero–one law (block E)

An event of a centred Gaussian process that is invariant under the Cameron–Martin shifts `X ↦ X + K(·, σ)` has probability `0` or `1`
(`measure_eq_zero_or_one_of_shift_invariant`). For the log-correlated field: a measurable set of distributions invariant under adding continuous functions has probability
`0` or `1` (`IsWholeSpaceLGF.measure_eq_zero_or_one`).

This replaces the Kolmogorov zero–one law through the annular basis in the proof of T4 Proposition 5.B(b) (T4 Lemma 5.A is not needed). Under the restricted law `Q = ρ⁻¹ 1_A P`, the
moment generating function of a Gaussian combination is unchanged, by the Cameron–Martin formula and the invariance; so `Q` and `P` have one law, and `A` has probability `1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal NNReal

namespace GMCTilings

section Abstract

open QuantumZipper.CameronMartin

variable {Ω I : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}

/-- **The zero–one law.** -/
theorem measure_eq_zero_or_one_of_shift_invariant (hX : IsGaussianProcess X P) (hmeas : ∀ i, Measurable (X i)) (hcent : ∀ i, P[X i] = 0)
    {A : Set (I → ℝ)} (hA : MeasurableSet A)
    (hinv : ∀ σ : I →₀ ℝ, ∀ᵐ ω ∂P, (fun j => X j ω + covShift X P σ j) ∈ A ↔ (fun j => X j ω) ∈ A) :
    P {ω | (fun j => X j ω) ∈ A} = 0 ∨ P {ω | (fun j => X j ω) ∈ A} = 1 := by
  classical
  haveI := hX.isProbabilityMeasure
  have hp : Measurable fun ω j => X j ω := measurable_pi_iff.mpr hmeas
  set S : Set Ω := {ω | (fun j => X j ω) ∈ A} with hS
  have hSm : MeasurableSet S := hp hA
  by_cases h0 : P S = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have hfin : P S ≠ ⊤ := measure_ne_top P S
  set ρ : ℝ := (P S).toReal with hρ
  have hρ0 : 0 < ρ := ENNReal.toReal_pos h0 hfin
  have hρc : ENNReal.ofReal ρ = P S := ENNReal.ofReal_toReal hfin
  -- the Cameron–Martin formula on `S`
  have key : ∀ σ : I →₀ ℝ, ∫ ω in S, tiltDensity X P σ ω ∂P = ρ := by
    intro σ
    have hΦ : Measurable (A.indicator (1 : (I → ℝ) → ℝ)) := measurable_one.indicator hA
    have h1 := integral_mul_tiltDensity hX hmeas hcent σ _ hΦ
    have h2 : ∫ ω, A.indicator (1 : (I → ℝ) → ℝ) (fun j => X j ω) * tiltDensity X P σ ω ∂P = ∫ ω in S, tiltDensity X P σ ω ∂P := by
      rw [← integral_indicator hSm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ S
      · have hω' : (fun j => X j ω) ∈ A := hω
        rw [indicator_of_mem hω]
        beta_reduce
        rw [indicator_of_mem hω']
        simp
      · have hω' : (fun j => X j ω) ∉ A := hω
        rw [indicator_of_notMem hω]
        beta_reduce
        rw [indicator_of_notMem hω']
        simp
    have h3 : ∫ ω, A.indicator (1 : (I → ℝ) → ℝ) (fun j => X j ω + covShift X P σ j) ∂P = ρ := by
      have e : (fun ω => A.indicator (1 : (I → ℝ) → ℝ) (fun j => X j ω + covShift X P σ j)) =ᵐ[P] S.indicator 1 := by
        filter_upwards [hinv σ] with ω hω
        by_cases hmem : ω ∈ S
        · have h' : (fun j => X j ω) ∈ A := hmem
          rw [indicator_of_mem (hω.2 h'), indicator_of_mem hmem]
          rfl
        · have h' : (fun j => X j ω) ∉ A := hmem
          rw [indicator_of_notMem (fun hh => h' (hω.1 hh)), indicator_of_notMem hmem]
      rw [integral_congr_ae e, integral_indicator hSm]
      simp [hρ, Measure.real]
    rw [← h2, h1, h3]
  -- the restricted law
  set Q : Measure Ω := ENNReal.ofReal ρ⁻¹ • P.restrict S with hQ
  have hQu : Q univ = 1 := by
    rw [hQ, Measure.smul_apply, Measure.restrict_apply_univ, ← hρc, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le),
      inv_mul_cancel₀ hρ0.ne', ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure Q := ⟨hQu⟩
  have hint : ∀ g : Ω → ℝ, ∫ ω, g ω ∂Q = ρ⁻¹ * ∫ ω in S, g ω ∂P := by
    intro g
    rw [hQ, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hρ0.le)]
  -- one-dimensional marginals
  have h1d : ∀ (J : Finset I) (c : I → ℝ), Q.map (fun ω => ∑ j ∈ J, c j * X j ω) = P.map (fun ω => ∑ j ∈ J, c j * X j ω) := by
    intro J c
    set Y : Ω → ℝ := fun ω => ∑ j ∈ J, c j * X j ω with hYdef
    set w : ℝ≥0 := Var[Y; P].toNNReal with hwdef
    have hYm : Measurable Y := by rw [hYdef]; fun_prop
    have hYG : HasGaussianLaw Y P := hasGaussianLaw_finsetComb hX J c
    have hY0 : P[Y] = 0 := integral_finsetComb hX hcent J c
    have hwv : (w : ℝ) = Var[Y; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
    have hR : P.map Y = gaussianReal 0 w := by
      rw [hYG.map_eq_gaussianReal, hY0]
    rw [hR]
    haveI : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr inferInstance
    have hmgf : mgf id (gaussianReal 0 w) = mgf id (Q.map Y) := by
      funext t
      rw [mgf_id_map hYm.aemeasurable]
      have h1 : mgf id (gaussianReal 0 w) t = Real.exp (0 * t + w * t ^ 2 / 2) :=
        congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := w)) t
      rw [h1, mgf, hint]
      -- the shift `σ = t c`
      let σ : I →₀ ℝ := Finsupp.onFinset J (fun j => if j ∈ J then t * c j else 0) (fun j hj => by
        by_contra hjJ
        exact hj (if_neg hjJ))
      have hσsub : σ.support ⊆ J := Finsupp.support_onFinset_subset
      have hσv : ∀ j ∈ J, σ j = t * c j := fun j hj => by
        simp only [σ, Finsupp.onFinset_apply, if_pos hj]
      have hcomb : ∀ ω, comb X σ ω = t * Y ω := fun ω => by
        rw [comb_eq_sum_subset hX σ hσsub, hYdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hσv j hj]
        ring
      have hcn : covNorm X P σ = t ^ 2 * Var[Y; P] := by
        rw [← variance_comb hX σ, show comb X σ = fun ω => t * Y ω from funext hcomb, variance_const_mul]
      have e : ∀ ω, Real.exp (t * Y ω) = tiltDensity X P σ ω * Real.exp (covNorm X P σ / 2) := fun ω => by
        rw [tiltDensity, hcomb, ← Real.exp_add]
        congr 1
        ring
      have e' : (fun ω => Real.exp (t * Y ω)) = fun ω => tiltDensity X P σ ω * Real.exp (covNorm X P σ / 2) := funext e
      simp only [e']
      rw [integral_mul_const, key σ, hcn, hwv, ← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul]
      congr 1
      ring
    have hc := eqOn_complexMGF_of_mgf hmgf
    refine (Measure.ext_of_complexMGF_id_eq (funext fun z => hc ?_)).symm
    simp [integrableExpSet_id_gaussianReal]
  -- finite-dimensional marginals
  have hfd : ∀ J : Finset I, Q.map (fun ω => J.restrict (fun j => X j ω)) = P.map (fun ω => J.restrict (fun j => X j ω)) := by
    intro J
    have hV : Measurable fun ω => J.restrict (fun j => X j ω) := measurable_pi_iff.mpr fun j => hmeas j
    haveI : IsProbabilityMeasure (Q.map fun ω => J.restrict (fun j => X j ω)) :=
      (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
    haveI : IsProbabilityMeasure (P.map fun ω => J.restrict (fun j => X j ω)) :=
      (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    set c : I → ℝ := fun j => if h : j ∈ J then L (fun k => if (⟨j, h⟩ : J) = k then 1 else 0) else 0 with hc
    have key1 := h1d J c
    have hcont : Continuous fun y : ℝ => cexp (y * Complex.I) := by fun_prop
    rw [charFunDual_apply, charFunDual_apply, integral_map hV.aemeasurable (by fun_prop), integral_map hV.aemeasurable (by fun_prop)]
    have h1 : ∀ ω, L (J.restrict (fun j => X j ω)) = ∑ j ∈ J, c j * X j ω := fun ω =>
      strongDual_restrict_eq_sum hX J J (Finset.Subset.refl _) L _
    simp_rw [h1]
    have hYm : Measurable fun ω => ∑ j ∈ J, c j * X j ω := by fun_prop
    rw [← integral_map (f := fun y : ℝ => cexp (y * Complex.I)) hYm.aemeasurable hcont.aestronglyMeasurable, key1,
      integral_map hYm.aemeasurable hcont.aestronglyMeasurable]
  -- the law on the path space
  haveI : IsProbabilityMeasure (Q.map fun ω j => X j ω) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (P.map fun ω j => X j ω) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hlaw : Q.map (fun ω j => X j ω) = P.map (fun ω j => X j ω) := by
    refine ext_of_generate_finite (measurableCylinders fun _ : I => ℝ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) (by simp [measure_univ])
    obtain ⟨J, T, hT, rfl⟩ := (mem_measurableCylinders _).mp hs
    rw [Measure.map_apply hp hT.cylinder, Measure.map_apply hp hT.cylinder]
    have := congrArg (fun μ : Measure (J → ℝ) => μ T) (hfd J)
    have hV : Measurable fun ω => J.restrict (fun j => X j ω) := measurable_pi_iff.mpr fun j => hmeas j
    beta_reduce at this
    rwa [Measure.map_apply hV hT, Measure.map_apply hV hT] at this
  have hfinal := congrArg (fun μ : Measure (I → ℝ) => μ A) hlaw
  beta_reduce at hfinal
  rw [Measure.map_apply hp hA, Measure.map_apply hp hA] at hfinal
  have hQS : Q ((fun ω j => X j ω) ⁻¹' A) = 1 := by
    have : (fun ω j => X j ω) ⁻¹' A = S := rfl
    rw [this, hQ, Measure.smul_apply, Measure.restrict_apply hSm, inter_self, ← hρc, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le), inv_mul_cancel₀ hρ0.ne', ENNReal.ofReal_one]
  rw [hQS] at hfinal
  exact hfinal.symm

end Abstract

section Field

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open QuantumZipper.CameronMartin

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {h : Ω → DistRd d}

/-- The potential of a finite combination of test functions. -/
noncomputable def potComb (hd : 1 ≤ d) (σ : TestRd0 d →₀ ℝ) : C(Rd d, ℝ) where
  toFun x := ∑ i ∈ σ.support, σ i * markovLogPot i.1 x
  continuous_toFun := continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_markovLogPot hd i.1)

/-- **The zero–one law for the field.** A measurable set of distributions invariant under adding continuous functions has probability `0` or `1`. -/
theorem IsWholeSpaceLGF.measure_eq_zero_or_one (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) {Z : Set (DistRd d)} (hZ : MeasurableSet Z)
    (hinv : ∀ (F : C(Rd d, ℝ)) (g : DistRd d), addFun g F ∈ Z ↔ g ∈ Z) : P (h ⁻¹' Z) = 0 ∨ P (h ⁻¹' Z) = 1 := by
  classical
  set X : TestRd0 d → Ω → ℝ := fun φ ω => h ω φ.1 with hX
  have hmeas : ∀ φ, Measurable (X φ) := fun φ => (measurable_distOn_apply φ.1).comp hh.measurable
  -- a test function of mass one, and the projection to mass zero
  have hτ : ∫ x, (mollTest 1 0 : TestRd d) x = 1 := integral_mollTest one_pos 0
  set τ : TestRd d := mollTest 1 0 with hτdef
  let φ₀ : TestRd d → TestRd0 d := fun φ => ⟨φ - (∫ x, φ x) • τ, by
    have hφ : Integrable φ := integrable_testOn φ
    have hτi : Integrable τ := integrable_testOn τ
    have e : ∀ x, (φ - (∫ x, φ x) • τ) x = φ x - (∫ x, φ x) * τ x := fun x => rfl
    simp_rw [e]
    rw [integral_sub hφ (hτi.const_mul _), integral_const_mul, hτ, mul_one, sub_self]⟩
  have hφ₀ : ∀ (g : DistRd d) (φ : TestRd d), addConst g (-g τ) φ = g (φ₀ φ).1 := fun g φ => by
    rw [addConst_apply]
    change _ = g (φ - (∫ x, φ x) • τ)
    rw [map_sub, map_smul, smul_eq_mul]
    ring
  -- `Z` as a set of the pairings with mean-zero tests
  obtain ⟨Z', hZ'm, hZ'⟩ : ∃ Z', MeasurableSet Z' ∧ (fun (g : DistRd d) (φ : TestRd d) => g φ) ⁻¹' Z' = Z := hZ
  let T : (TestRd0 d → ℝ) → (TestRd d → ℝ) := fun x φ => x (φ₀ φ)
  have hTm : Measurable T := measurable_pi_iff.2 fun φ => measurable_pi_apply _
  set A : Set (TestRd0 d → ℝ) := T ⁻¹' Z' with hA
  have hAm : MeasurableSet A := hTm hZ'm
  have hconst : ∀ (g : DistRd d) (c : ℝ), addConst g c ∈ Z ↔ g ∈ Z := fun g c => hinv _ g
  have hmem : ∀ g : DistRd d, g ∈ Z ↔ (fun φ : TestRd0 d => g φ.1) ∈ A := by
    intro g
    rw [← hconst g (-g τ), ← hZ']
    change (fun φ => addConst g (-g τ) φ) ∈ Z' ↔ T (fun φ : TestRd0 d => g φ.1) ∈ Z'
    have : (fun φ => addConst g (-g τ) φ) = T (fun φ : TestRd0 d => g φ.1) := funext fun φ => hφ₀ g φ
    rw [this]
  have hset : h ⁻¹' Z = {ω | (fun j => X j ω) ∈ A} := by
    ext ω
    exact hmem (h ω)
  rw [hset]
  refine measure_eq_zero_or_one_of_shift_invariant hh.gaussian hmeas hh.centered hAm fun σ => ae_of_all _ fun ω => ?_
  -- the shift is the addition of a continuous function
  have hshift : (fun j => X j ω + covShift X P σ j) = fun φ : TestRd0 d => addFun (h ω) (potComb hd σ) φ.1 := by
    funext j
    rw [addFun_apply]
    congr 1
    unfold covShift covK
    simp_rw [hX, hh.covariance_eq j]
    have e : ∀ x, j.1 x * potComb hd σ x = ∑ i ∈ σ.support, σ i * (j.1 x * markovLogPot i.1 x) := fun x => by
      change j.1 x * ∑ i ∈ σ.support, σ i * markovLogPot i.1 x = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, logCovRd_eq_integral_mul_pot]
    · intro i _
      refine Integrable.const_mul ?_ _
      exact (j.1.continuous.mul (continuous_markovLogPot hd i.1)).integrable_of_hasCompactSupport j.1.hasCompactSupport.mul_right
  rw [hshift, ← hmem, ← hmem, hinv]

end Field

end GMCTilings
