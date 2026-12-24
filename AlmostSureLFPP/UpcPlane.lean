import AlmostSureLFPP.UpcSpec

/-!
# The decomposition in the plane

`h ∗ ϱ_ε` and `h' ∗ κ_{2^k ε} + N(·/ε)`, `N` independent of `h'` with the density `dens`, have the same covariance after subtraction of the value at `0`: both second moments are integrals of `|ζ|^{-2}` against the squared Fourier transform (`logCovRd_eq_fourier`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLQGMetric (IsNormalizedLGF TestRd0 logCovRd)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal FourierTransform

namespace AlmostSureLFPP.Upc
variable {d : ℕ}

/-- `|a (e^{-iX} - 1) + b (e^{-iY} - 1)|²` -/
def Mq (a b X Y : ℝ) : ℝ := (a * (Real.cos X - 1) + b * (Real.cos Y - 1)) ^ 2 + (a * Real.sin X + b * Real.sin Y) ^ 2

/-- `a (ϱ_ε(x-·) - ϱ_ε(-·)) + b (ϱ_ε(y-·) - ϱ_ε(-·))` -/
def tst (ϱ : Mollifier d) (ε : Scale) (a b : ℝ) (x y : Space d) : Test d := a • (mollifierTest ϱ ε x - mollifierTest ϱ ε 0) + b • (mollifierTest ϱ ε y - mollifierTest ϱ ε 0)

theorem test_int (φ : Test d) : Integrable fun x => φ x := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem integral_tst (ϱ : Mollifier d) (ε : Scale) (a b : ℝ) (x y : Space d) : ∫ z, tst ϱ ε a b x y z = 0 := by
  have h := test_int (mollifierTest ϱ ε x)
  have h' := test_int (mollifierTest ϱ ε y)
  have h0 := test_int (mollifierTest ϱ ε 0)
  change ∫ z, (a * (mollifierTest ϱ ε x z - mollifierTest ϱ ε 0 z) + b * (mollifierTest ϱ ε y z - mollifierTest ϱ ε 0 z)) = 0
  have s1 : Integrable fun z => a * (mollifierTest ϱ ε x z - mollifierTest ϱ ε 0 z) := (h.sub h0).const_mul a
  have s2 : Integrable fun z => b * (mollifierTest ϱ ε y z - mollifierTest ϱ ε 0 z) := (h'.sub h0).const_mul b
  rw [integral_add s1 s2, integral_const_mul, integral_const_mul, integral_sub h h0, integral_sub h' h0]
  simp only [integral_mollifierTest]
  ring

theorem fourier_mol (ϱ : Mollifier d) (ε : Scale) (x ζ : Space d) : 𝓕 (fun z => (mollifierTest ϱ ε x z : ℂ)) ζ = Complex.exp (((-(2 * Real.pi * inner ℝ x ζ) : ℝ) : ℂ) * Complex.I) * (cosT ϱ.1 (ε.1 • ζ) : ℂ) := by
  have h0 : 𝓕 (fun z => ((Nea.scl ϱ ε).1 z : ℂ)) ζ = (cosT ϱ.1 (ε.1 • ζ) : ℂ) := by
    rw [Fat.fourier_eq (Fat.integrable _) (Fat.even _)]
    exact congrArg _ (Nea.ct_scl ϱ ε ζ)
  have h1 : ∀ z, mollifierTest ϱ ε x z = (Nea.scl ϱ ε).1 (z - x) := fun z => by
    rw [Nea.scl_apply, mollifierTest_apply]
    exact congrArg _ (ϱ.2.2.1 _ _ (by rw [norm_smul, norm_smul, norm_sub_rev]))
  rw [← h0, Real.fourier_eq', Real.fourier_eq']
  simp only [h1]
  have h2 := integral_sub_right_eq_self (fun z : Space d => Complex.exp (((-2 * Real.pi * inner ℝ (z + x) ζ : ℝ) : ℂ) * Complex.I) • ((Nea.scl ϱ ε).1 z : ℂ)) x (μ := volume)
  simp only [sub_add_cancel] at h2
  rw [h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left]
  push_cast
  ring

theorem fourier_tst (ϱ : Mollifier d) (ε : Scale) (a b : ℝ) (x y ζ : Space d) :
    ‖𝓕 (fun z => (tst ϱ ε a b x y z : ℂ)) ζ‖ ^ 2 = cosT ϱ.1 (ε.1 • ζ) ^ 2 * Mq a b (2 * Real.pi * inner ℝ x ζ) (2 * Real.pi * inner ℝ y ζ) := by
  have hi : ∀ (φ : Test d), Integrable fun z => Complex.exp (((-2 * Real.pi * inner ℝ z ζ : ℝ) : ℂ) * Complex.I) • ((φ z : ℝ) : ℂ) := fun φ => by
    have hc : Continuous fun z : Space d => Complex.exp (((-2 * Real.pi * inner ℝ z ζ : ℝ) : ℂ) * Complex.I) := by fun_prop
    refine (test_int φ).mono (hc.aestronglyMeasurable.smul (Complex.continuous_ofReal.comp φ.continuous).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have e : 𝓕 (fun z => (tst ϱ ε a b x y z : ℂ)) ζ = a * (𝓕 (fun z => (mollifierTest ϱ ε x z : ℂ)) ζ - 𝓕 (fun z => (mollifierTest ϱ ε 0 z : ℂ)) ζ) + b * (𝓕 (fun z => (mollifierTest ϱ ε y z : ℂ)) ζ - 𝓕 (fun z => (mollifierTest ϱ ε 0 z : ℂ)) ζ) := by
    have s1 : ∀ (c : ℝ) (φ ψ : Test d), Integrable fun z => (c : ℂ) * (Complex.exp (((-2 * Real.pi * inner ℝ z ζ : ℝ) : ℂ) * Complex.I) • ((φ z : ℝ) : ℂ) - Complex.exp (((-2 * Real.pi * inner ℝ z ζ : ℝ) : ℂ) * Complex.I) • ((ψ z : ℝ) : ℂ)) :=
      fun c φ ψ => ((hi φ).sub (hi ψ)).const_mul _
    simp only [Real.fourier_eq']
    rw [← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _), ← integral_const_mul, ← integral_const_mul, ← integral_add (s1 _ _ _) (s1 _ _ _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change Complex.exp _ • (((a * (mollifierTest ϱ ε x z - mollifierTest ϱ ε 0 z) + b * (mollifierTest ϱ ε y z - mollifierTest ϱ ε 0 z) : ℝ)) : ℂ) = _
    push_cast
    simp only [smul_eq_mul]
    ring
  rw [e, fourier_mol, fourier_mol, fourier_mol]
  set C := cosT ϱ.1 (ε.1 • ζ)
  set X := 2 * Real.pi * inner ℝ x ζ
  set Y := 2 * Real.pi * inner ℝ y ζ
  have h0 : Complex.exp (((-(2 * Real.pi * inner ℝ (0 : Space d) ζ) : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have h1 : ∀ t : ℝ, Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := fun t => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [h0, h1, h1]
  have h2 : (a : ℂ) * (((Real.cos X : ℂ) - (Real.sin X : ℂ) * Complex.I) * (C : ℂ) - 1 * (C : ℂ)) + (b : ℂ) * (((Real.cos Y : ℂ) - (Real.sin Y : ℂ) * Complex.I) * (C : ℂ) - 1 * (C : ℂ)) =
      ((C * (a * (Real.cos X - 1) + b * (Real.cos Y - 1)) : ℝ) : ℂ) + ((-(C * (a * Real.sin X + b * Real.sin Y)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2, Complex.sq_norm, Complex.normSq_add_mul_I, Mq]
  ring

/-- the second moments of the convolution -/
theorem lgf_sq (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (ϱ : Mollifier d) (ε : Scale) (a b : ℝ) (x y : Space d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
    Integrable (fun ζ : Space d => ‖ζ‖ ^ (-(d : ℝ)) * (cosT ϱ.1 (ε.1 • ζ) ^ 2 * Mq a b (2 * Real.pi * inner ℝ x ζ) (2 * Real.pi * inner ℝ y ζ))) ∧
    ∫ ω, (a * pin0 (mollifiedField ϱ ε (h ω)) x + b * pin0 (mollifiedField ϱ ε (h ω)) y) ^ 2 ∂P = c * ∫ ζ : Space d, ‖ζ‖ ^ (-(d : ℝ)) * (cosT ϱ.1 (ε.1 • ζ) ^ 2 * Mq a b (2 * Real.pi * inner ℝ x ζ) (2 * Real.pi * inner ℝ y ζ)) := by
  obtain ⟨c, hc, H⟩ := HigherDimLQGMetric.logCovRd_eq_fourier hd
  refine ⟨c, hc, fun ϱ ε a b x y Ω _ P _ h hh => ?_⟩
  let φ : TestRd0 d := ⟨tst ϱ ε a b x y, integral_tst ϱ ε a b x y⟩
  have h1 := HigherDimLQGMetric.integrable_test_fourier_weight hd φ
  have h2 := H φ
  simp only [φ, fourier_tst] at h1 h2
  refine ⟨h1, ?_⟩
  rw [← h2, ← hh.1.covariance_eq φ φ]
  have hL : MemLp (fun ω => h ω φ.1) 2 P := (hh.1.gaussian.hasGaussianLaw_eval φ).memLp_two
  rw [covariance_eq_sub hL hL, hh.1.centered φ, zero_mul, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have e : h ω φ.1 = a * pin0 (mollifiedField ϱ ε (h ω)) x + b * pin0 (mollifiedField ϱ ε (h ω)) y := by
    change h ω (a • (mollifierTest ϱ ε x - mollifierTest ϱ ε 0) + b • (mollifierTest ϱ ε y - mollifierTest ϱ ε 0)) = _
    rw [map_add, map_smul, map_smul, map_sub, map_sub]; rfl
  simp only [Pi.mul_apply, e, sq]

/-- the second moments of a field with a spectral density -/
theorem spec_sq {s : Space d → ℝ} (hi : Integrable s) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → C(Space d, ℝ)} (hN : IsCGauss P N) (hsp : HasSpec P N s) (a b r : ℝ) (x y : Space d) :
    ∫ ω, (a * pin0 (dil r (N ω)) x + b * pin0 (dil r (N ω)) y) ^ 2 ∂P = ∫ ζ, s ζ * Mq a b (2 * Real.pi * inner ℝ x (r • ζ)) (2 * Real.pi * inner ℝ y (r • ζ)) := by
  let q : Fin 3 → ℝ := ![a, b, -(a + b)]
  let p : Fin 3 → Space d := ![r • x, r • y, 0]
  have e1 : ∀ ω, (a * pin0 (dil r (N ω)) x + b * pin0 (dil r (N ω)) y) ^ 2 = ∑ i, ∑ j, q i * q j * (N ω (p i) * N ω (p j)) := fun ω => by
    simp only [Fin.sum_univ_three, q, p, pin0_apply, dil_apply, smul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have e2 : ∀ ζ, s ζ * Mq a b (2 * Real.pi * inner ℝ x (r • ζ)) (2 * Real.pi * inner ℝ y (r • ζ)) = ∑ i, ∑ j, q i * q j * (s ζ * Real.cos (2 * Real.pi * inner ℝ ζ (p i - p j))) := fun ζ => by
    simp only [inner_sub_right, mul_sub, Real.cos_sub]
    have h1 : inner ℝ ζ (r • x) = inner ℝ x (r • ζ) := by rw [inner_smul_right, inner_smul_right, real_inner_comm]
    have h2 : inner ℝ ζ (r • y) = inner ℝ y (r • ζ) := by rw [inner_smul_right, inner_smul_right, real_inner_comm]
    simp only [Fin.sum_univ_three, q, p, Mq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h1, h2, inner_zero_right, mul_zero, Real.cos_zero, Real.sin_zero]
    ring
  have hp : ∀ u v : Space d, Integrable (fun ω => N ω u * N ω v) P := fun u v => (Spc.memLp_eval hN u).integrable_mul (Spc.memLp_eval hN v)
  simp only [e1, e2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hp _ _).const_mul _, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (Fat.integrable_mul_cos hi _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hp _ _).const_mul _, integral_finsetSum _ fun j _ => (Fat.integrable_mul_cos hi _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, hsp]
  rfl

theorem int_three {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) : ∫ ω, (f ω + 2 * g ω + h ω) ∂P = ∫ ω, f ω ∂P + 2 * ∫ ω, g ω ∂P + ∫ ω, h ω ∂P := by
  have h2 : Integrable (fun ω => 2 * g ω) P := hg.const_mul 2
  have h3 : Integrable (fun ω => f ω + 2 * g ω) P := hf.add h2
  rw [integral_add h3 hh, integral_add hf h2, integral_const_mul]

theorem polar {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    ∫ ω, F ω * G ω ∂P = (∫ ω, (1 * F ω + 1 * G ω) ^ 2 ∂P - ∫ ω, (1 * F ω + 0 * G ω) ^ 2 ∂P - ∫ ω, (0 * F ω + 1 * G ω) ^ 2 ∂P) / 2 := by
  have h1 := hF.integrable_sq
  have h2 := hG.integrable_sq
  have h3 : Integrable (fun ω => F ω * G ω) P := hF.integrable_mul hG
  have e1 : ∫ ω, (1 * F ω + 1 * G ω) ^ 2 ∂P = ∫ ω, F ω ^ 2 ∂P + 2 * ∫ ω, F ω * G ω ∂P + ∫ ω, G ω ^ 2 ∂P := by
    rw [← int_three h1 h3 h2]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  have e2 : ∫ ω, (1 * F ω + 0 * G ω) ^ 2 ∂P = ∫ ω, F ω ^ 2 ∂P := integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  have e3 : ∫ ω, (0 * F ω + 1 * G ω) ^ 2 ∂P = ∫ ω, G ω ^ 2 ∂P := integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  rw [e1, e2, e3]; ring

/-- the sum of two independent fields -/
theorem cgauss_add {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {A : Ω₁ → C(Space d, ℝ)} {B : Ω₂ → C(Space d, ℝ)}
    (hA : IsCGauss P₁ A) (hB : IsCGauss P₂ B) : IsCGauss (P₁.prod P₂) (fun p => A p.1 + B p.2) ∧
    ∀ x y, ∀ a b : ℝ, ∫ p, (a * (A p.1 + B p.2) x + b * (A p.1 + B p.2) y) ^ 2 ∂(P₁.prod P₂) = ∫ ω, (a * A ω x + b * A ω y) ^ 2 ∂P₁ + ∫ ω, (a * B ω x + b * B ω y) ^ 2 ∂P₂ := by
  have mA := Spc.measurable_eval hA
  have mB := Spc.measurable_eval hB
  have m1 := measurePreserving_fst (μ := P₁) (ν := P₂)
  have m2 := measurePreserving_snd (μ := P₁) (ν := P₂)
  have iA : ∀ x, Integrable (fun p : Ω₁ × Ω₂ => A p.1 x) (P₁.prod P₂) := fun x => m1.integrable_comp_of_integrable ((Spc.memLp_eval hA x).integrable one_le_two)
  have iB : ∀ x, Integrable (fun p : Ω₁ × Ω₂ => B p.2 x) (P₁.prod P₂) := fun x => m2.integrable_comp_of_integrable ((Spc.memLp_eval hB x).integrable one_le_two)
  have cA : ∀ x, ∫ p, A p.1 x ∂(P₁.prod P₂) = 0 := fun x => by
    have := integral_prod_mul (μ := P₁) (ν := P₂) (fun ω => A ω x) fun _ => (1 : ℝ)
    simpa [hA.centered x] using this
  have cB : ∀ x, ∫ p, B p.2 x ∂(P₁.prod P₂) = 0 := fun x => by
    have := integral_prod_mul (μ := P₁) (ν := P₂) (fun _ => (1 : ℝ)) fun ω => B ω x
    simpa [hB.centered x] using this
  refine ⟨⟨ContinuousMap.measurable_iff_eval.2 fun x => ((mA x).comp measurable_fst).add ((mB x).comp measurable_snd), ⟨fun I => ?_⟩, fun x => ?_⟩, fun x y a b => ?_⟩
  · have rA : Measurable fun ω => I.restrict (fun x => A ω x) := measurable_pi_iff.2 fun i => mA i
    have rB : Measurable fun ω => I.restrict (fun x => B ω x) := measurable_pi_iff.2 fun i => mB i
    have gA : HasGaussianLaw (fun p : Ω₁ × Ω₂ => I.restrict (fun x => A p.1 x)) (P₁.prod P₂) := ⟨(rA.comp measurable_fst).aemeasurable, by
      have := (hA.gaussian.hasGaussianLaw I).isGaussian_map
      rw [← m1.map_eq, Measure.map_map rA measurable_fst] at this
      exact this⟩
    have gB : HasGaussianLaw (fun p : Ω₁ × Ω₂ => I.restrict (fun x => B p.2 x)) (P₁.prod P₂) := ⟨(rB.comp measurable_snd).aemeasurable, by
      have := (hB.gaussian.hasGaussianLaw I).isGaussian_map
      rw [← m2.map_eq, Measure.map_map rB measurable_snd] at this
      exact this⟩
    exact (IndepFun.hasGaussianLaw gA gB (indepFun_prod rA rB)).fun_add
  · simp only [ContinuousMap.add_apply]
    rw [integral_add (iA x) (iB x), cA, cB, add_zero]
  · set F : Ω₁ → ℝ := fun ω => a * A ω x + b * A ω y with hF
    set G : Ω₂ → ℝ := fun ω => a * B ω x + b * B ω y with hG
    have lF : MemLp F 2 P₁ := ((Spc.memLp_eval hA x).const_mul a).add ((Spc.memLp_eval hA y).const_mul b)
    have lG : MemLp G 2 P₂ := ((Spc.memLp_eval hB x).const_mul a).add ((Spc.memLp_eval hB y).const_mul b)
    have h1 : Integrable (fun p : Ω₁ × Ω₂ => F p.1 ^ 2) (P₁.prod P₂) := m1.integrable_comp_of_integrable lF.integrable_sq
    have h2 : Integrable (fun p : Ω₁ × Ω₂ => G p.2 ^ 2) (P₁.prod P₂) := m2.integrable_comp_of_integrable lG.integrable_sq
    have h3 : Integrable (fun p : Ω₁ × Ω₂ => F p.1 * G p.2) (P₁.prod P₂) := (lF.integrable one_le_two).mul_prod (lG.integrable one_le_two)
    have e0 : ∫ ω, F ω ∂P₁ = 0 := by
      rw [hF, integral_add (((Spc.memLp_eval hA x).integrable one_le_two).const_mul a) (((Spc.memLp_eval hA y).integrable one_le_two).const_mul b), integral_const_mul, integral_const_mul, hA.centered, hA.centered]; ring
    have e1 : ∫ p, F p.1 ^ 2 ∂(P₁.prod P₂) = ∫ ω, F ω ^ 2 ∂P₁ := by
      have := integral_prod_mul (μ := P₁) (ν := P₂) (fun ω => F ω ^ 2) fun _ => (1 : ℝ)
      simpa using this
    have e2 : ∫ p, G p.2 ^ 2 ∂(P₁.prod P₂) = ∫ ω, G ω ^ 2 ∂P₂ := by
      have := integral_prod_mul (μ := P₁) (ν := P₂) (fun _ => (1 : ℝ)) fun ω => G ω ^ 2
      simpa using this
    have e3 : ∫ p, F p.1 * G p.2 ∂(P₁.prod P₂) = 0 := by rw [integral_prod_mul, e0, zero_mul]
    calc _ = ∫ p, (F p.1 ^ 2 + 2 * (F p.1 * G p.2) + G p.2 ^ 2) ∂(P₁.prod P₂) := integral_congr_ae (Eventually.of_forall fun p => by simp only [hF, hG, ContinuousMap.add_apply]; ring)
      _ = _ := by rw [int_three h1 h3 h2, e1, e2, e3]; ring

theorem pin_gauss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → C(Space d, ℝ)} [IsProbabilityMeasure P] (h : IsCGauss P N) : IsCGauss P fun ω => pin0 (N ω) := by
  refine ⟨measurable_pin0.comp h.measurable, ?_, fun x => ?_⟩
  · refine h.gaussian.of_isGaussianProcess fun x => ⟨{x, 0}, (ContinuousLinearMap.proj (R := ℝ) (⟨x, by simp⟩ : ({x, 0} : Finset (Space d)))) - ContinuousLinearMap.proj (R := ℝ) (⟨0, by simp⟩ : ({x, 0} : Finset (Space d))), fun ω => by rw [sub_apply]; rfl⟩
  · simp only [pin0_apply]
    rw [integral_sub ((Spc.memLp_eval h x).integrable one_le_two) ((Spc.memLp_eval h 0).integrable one_le_two), h.centered, h.centered, sub_zero]

theorem pin_lgf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (ϱ : Mollifier d) (ε : Scale) : IsCGauss P fun ω => pin0 (mollifiedField ϱ ε (h ω)) := by
  let f : Space d → TestRd0 d := fun x => ⟨mollifierTest ϱ ε x - mollifierTest ϱ ε 0, by
    change ∫ z, (mollifierTest ϱ ε x z - mollifierTest ϱ ε 0 z) = 0
    rw [integral_sub (test_int _) (test_int _), integral_mollifierTest, integral_mollifierTest, sub_self]⟩
  have e : ∀ x ω, h ω (f x).1 = pin0 (mollifiedField ϱ ε (h ω)) x := fun x ω => map_sub (h ω) _ _
  refine ⟨measurable_pin0.comp ((measurable_mollifiedField ϱ ε).comp hh.1.measurable), (hh.1.gaussian.comp_right f).congr fun x => Eventually.of_forall fun ω => e x ω, fun x => ?_⟩
  rw [← hh.1.centered (f x)]
  exact integral_congr_ae (Eventually.of_forall fun ω => (e x ω).symm)

theorem measurable_dens (c : ℝ) (ϱ κ : Mollifier 2) (k : ℕ) : Measurable (dens c ϱ κ k) := by
  unfold dens
  exact measurable_const.mul ((measurable_norm.pow_const _).mul (((Fat.continuous_cosT ϱ).measurable.pow_const 2).sub (((Fat.continuous_cosT κ).measurable.comp (measurable_const_smul _)).pow_const 2)))

/-- the change of variables `ζ ↦ ε ζ` -/
theorem dens_change (c : ℝ) (ϱ κ : Mollifier 2) (k : ℕ) (w a b : ℝ) (x y : Space 2) :
    ∫ ζ, dens c ϱ κ k ζ * Mq a b (2 * Real.pi * inner ℝ x (((2 : ℝ) ^ (w + k)) • ζ)) (2 * Real.pi * inner ℝ y (((2 : ℝ) ^ (w + k)) • ζ)) =
      ∫ ζ : Space 2, c * (‖ζ‖ ^ (-((2 : ℕ) : ℝ)) * ((cosT ϱ.1 ((dep (w + k)).1 • ζ) ^ 2 - cosT κ.1 ((dep w).1 • ζ) ^ 2) * Mq a b (2 * Real.pi * inner ℝ x ζ) (2 * Real.pi * inner ℝ y ζ))) := by
  set ε := (dep (w + k)).1 with hε
  have hε0 : 0 < ε := (dep (w + k)).2
  have h1 : (2 : ℝ) ^ (w + k) * ε = 1 := by rw [hε]; simp only [dep]; rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have h2 : (2 : ℝ) ^ k * ε = (dep w).1 := by
    rw [hε]; simp only [dep]; rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
  have h := Measure.integral_comp_smul (volume : Measure (Space 2)) (fun ζ => dens c ϱ κ k ζ * Mq a b (2 * Real.pi * inner ℝ x (((2 : ℝ) ^ (w + k)) • ζ)) (2 * Real.pi * inner ℝ y (((2 : ℝ) ^ (w + k)) • ζ))) ε
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h
  have h3 : ∀ A B : ℝ, B = (ε ^ 2)⁻¹ * A → A = ε ^ 2 * B := fun A B hAB => by rw [hAB]; field_simp
  rw [h3 _ _ h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [smul_smul, h1, one_smul, dens, h2]
  rw [rpow_neg_two _ (norm_nonneg _), rpow_neg_two _ (norm_nonneg _), norm_smul, Real.norm_of_nonneg hε0.le, mul_pow, mul_inv]
  field_simp

/-- **the decomposition in the plane** -/
theorem dec_field (ϱ κ : Mollifier 2) (k : ℕ) (hle : ∀ t : Space 2, |cosT κ.1 ((2 : ℝ) ^ k • t)| ≤ |cosT ϱ.1 t|) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] (h' : Ω' → Distribution 2) (hh' : IsNormalizedLGF h' P') :
    Dec (World.field h' hh') (some κ) k ϱ := by
  obtain ⟨c, hc, H⟩ := lgf_sq (d := 2) one_le_two
  have hs := dens_spec hc ϱ κ k hle
  have hi := spec_integrable hs (measurable_dens c ϱ κ k).aestronglyMeasurable
  obtain ⟨Ω₂, _, P₂, _, N, hN, hsp⟩ := Spc.exists_field hs
  refine ⟨Ω₂, _, P₂, inferInstance, fun ω => dil ((2 : ℝ) ^ k) (N ω), _, micro_of_spec hs hi hN hsp (by positivity), fun w _ Ω _ P _ h hh => ?_, fun ε => (measurable_mollifiedField κ ε).comp hh'.1.measurable, fun φ w hw => ?_⟩
  · have hX := pin_lgf hh ϱ (dep (w + k))
    have hA := pin_lgf hh' κ (dep w)
    have hR : ∀ ω, dil ((2 : ℝ) ^ w) (dil ((2 : ℝ) ^ k) (N ω)) = dil ((2 : ℝ) ^ (w + k)) (N ω) := fun ω => by
      ext x
      simp only [dil_apply, smul_smul]
      rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
    have hD : IsCGauss P₂ fun ω => dil ((2 : ℝ) ^ (w + k)) (N ω) := ⟨(measurable_dil _).comp hN.measurable, hN.gaussian.comp_right fun x => ((2 : ℝ) ^ (w + k)) • x, fun x => hN.centered _⟩
    have hB := pin_gauss hD
    obtain ⟨hY, hYq⟩ := cgauss_add hA hB
    have e : (fun p : Ω' × Ω₂ => pin0 ((World.field h' hh').cut (some κ) (dep w) p.1 + dil ((2 : ℝ) ^ w) (dil ((2 : ℝ) ^ k) (N p.2)))) = fun p => pin0 (mollifiedField κ (dep w) (h' p.1)) + pin0 (dil ((2 : ℝ) ^ (w + k)) (N p.2)) := by
      funext p
      rw [hR]
      ext x
      simp only [pin0_apply, ContinuousMap.add_apply]
      simp only [World.cut]
      ring
    rw [e]
    have key : ∀ x y a b, ∫ ω, (a * pin0 (mollifiedField ϱ (dep (w + k)) (h ω)) x + b * pin0 (mollifiedField ϱ (dep (w + k)) (h ω)) y) ^ 2 ∂P =
        ∫ p : Ω' × Ω₂, (a * (pin0 (mollifiedField κ (dep w) (h' p.1)) + pin0 (dil ((2 : ℝ) ^ (w + k)) (N p.2))) x + b * (pin0 (mollifiedField κ (dep w) (h' p.1)) + pin0 (dil ((2 : ℝ) ^ (w + k)) (N p.2))) y) ^ 2 ∂(P'.prod P₂) := fun x y a b => by
      obtain ⟨i1, q1⟩ := H ϱ (dep (w + k)) a b x y P h hh
      obtain ⟨i2, q2⟩ := H κ (dep w) a b x y P' h' hh'
      rw [hYq x y a b, q1, q2, spec_sq hi hN hsp, dens_change, integral_const_mul, ← mul_add]
      congr 1
      have i3 : Integrable (fun ζ : Space 2 => ‖ζ‖ ^ (-((2 : ℕ) : ℝ)) * ((cosT ϱ.1 ((dep (w + k)).1 • ζ) ^ 2 - cosT κ.1 ((dep w).1 • ζ) ^ 2) * Mq a b (2 * Real.pi * inner ℝ x ζ) (2 * Real.pi * inner ℝ y ζ))) := by
        refine (i1.sub i2).congr (Eventually.of_forall fun ζ => ?_)
        simp only [Pi.sub_apply]; ring
      rw [← integral_add i2 i3]
      exact integral_congr_ae (Eventually.of_forall fun ζ => by simp only; ring)
    refine Spc.law_unique hX hY fun x y => ?_
    rw [polar (Spc.memLp_eval hX x) (Spc.memLp_eval hX y), polar (Spc.memLp_eval hY x) (Spc.memLp_eval hY y), key, key, key]
  · have h2 : ∀ᵐ ω ∂P', Tendsto (fun n => ∫ x, φ x * mollify κ (dep (w n)) (h' ω) x) atTop (𝓝 (h' ω φ)) := Eventually.of_forall fun ω => tendsto_pair κ _ φ (tendsto_dep hw)
    have hmφ : Measurable fun f : C(Space 2, ℝ) => ∫ x, φ x * f x := by
      have : Measurable fun q : C(Space 2, ℝ) × Space 2 => φ q.2 * q.1 q.2 := (φ.continuous.measurable.comp measurable_snd).mul (continuous_eval.measurable)
      exact this.stronglyMeasurable.integral_prod_right'.measurable
    exact tendstoInMeasure_of_tendsto_ae (fun n => (hmφ.comp ((measurable_mollifiedField κ (dep (w n))).comp hh'.1.measurable)).aestronglyMeasurable) h2

end AlmostSureLFPP.Upc
