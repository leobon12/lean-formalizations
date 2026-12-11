import LBMHigherDim.GMC.GaussMart
import LBMHigherDim.GMC.Canon
import GMCTilings.GMC.Moments

/-!
# The Gram–Schmidt Wick measures form a martingale; a.s. vague convergence (blueprint L1, Proposition L1.10, Cor. L1.10d (b))

For a field `h` with the covariance of the normalized LGF and `f ≥ 0` measurable with `∫ f < ∞`, the masses
`M_{(n)}(f) = ∫ f e^{γ h^{(n)} − γ² v_n/2} dx` form a nonnegative martingale for the Gram–Schmidt filtration `ℱ_n`
(`IsCovField.setLIntegral_wickMass_succ`): `ξ_n = (h,ψ_n)` is independent of `ℱ_n` and `E e^{γ ξ_n u_n − γ² u_n²/2} = 1`. Its
mean is `∫ f` (`IsCovField.lintegral_wickMass`). By the martingale convergence theorem, `M_{(n)}(f)` converges a.s. for every
`f`; with the countable family of `VagueSeq.lean` this gives, **for every real `γ`**, the a.s. vague convergence of the Wick
measures `gsWick γ n (h ω)` to `wickGMC γ (h ω)` (`IsCovField.ae_isVagueLimitSeq_gsWick`), hence the prototype lemma
`ae_isVagueLimitSeq_gsGMC` (`ae_isVagueLimitSeq_gsGMC'`). No moment bound is needed for the convergence; the identification
of the limit with the GMC (non-degeneracy, `L²` phase) is a separate statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Deterministic identities -/

theorem wickDensity_succ (γ : ℝ) (n : ℕ) (g : DistRd d) (x : Rd d) :
    wickDensity γ (n + 1) g x = wickDensity γ n g x *
      Real.exp (γ * g (gsTest d n) * kernelPot (gsTest d n) x - γ ^ 2 / 2 * kernelPot (gsTest d n) x ^ 2) := by
  unfold wickDensity gsField gsVar
  rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Real.exp_add]
  congr 1
  ring

theorem wickDensity_zero (γ : ℝ) (g : DistRd d) (x : Rd d) : wickDensity γ 0 g x = 1 := by
  simp [wickDensity, gsField, gsVar]

theorem gsSigma_mono {Ω : Type*} (h : Ω → DistRd d) : Monotone (gsSigma d h) := fun m n hmn =>
  iSup₂_le fun i hi => le_iSup₂_of_le (f := fun i (_ : i ∈ Finset.range n) =>
    MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance) i (Finset.range_subset_range.2 hmn hi) le_rfl

/-- The `ℝ≥0∞`-valued mass `M_{(n)}(f) = ∫ f e^{γ g^{(n)} − γ² v_n/2} dx`. -/
noncomputable def wickMass (γ : ℝ) (n : ℕ) (g : DistRd d) (f : Rd d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x * wickDensity γ n g x)

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- The Gram–Schmidt filtration `ℱ_n = σ((h,ψ_i) : i < n)`. -/
noncomputable def gsFiltration [IsProbabilityMeasure P] (hh : GMCTilings.IsCovField h P) : Filtration ℕ mΩ where
  seq := gsSigma d h
  mono' := gsSigma_mono h
  le' := fun n => hh.gsSigma_le n

theorem measurable_wickDensity_field (hh : GMCTilings.IsCovField h P) (γ : ℝ) (n : ℕ) :
    Measurable fun p : Ω × Rd d => wickDensity γ n (h p.1) p.2 := by
  unfold wickDensity gsField
  exact ((Finset.measurable_sum _ fun i _ => ((hh.measurable_eval _).comp measurable_fst).mul
    ((measurable_kernelPot _).comp measurable_snd)).const_mul γ |>.sub
      (((measurable_gsVar d n).comp measurable_snd).const_mul _)).exp

omit mΩ in
/-- `ω ↦ e^{γ h^{(n)}(x) − γ² v_n(x)/2}` is `ℱ_n`-measurable. -/
theorem measurable_wickDensity_gsSigma (γ : ℝ) (n : ℕ) (x : Rd d) :
    Measurable[gsSigma d h n] fun ω => wickDensity γ n (h ω) x := by
  unfold wickDensity gsField
  exact ((Finset.measurable_sum _ fun i hi =>
    (measurable_eval_gsSigma h n i (Finset.mem_range.1 hi)).mul_const _).const_mul γ |>.sub_const _).exp

variable (hd : 2 ≤ d)
include hd

/-- `ξ_n = (h,ψ_n)` is independent of `ℱ_n` (uncorrelated jointly Gaussian variables; Lemma L1.10c (i)). -/
theorem _root_.GMCTilings.IsCovField.indep_gsSigma_eval [IsProbabilityMeasure P] (hh : GMCTilings.IsCovField h P)
    (n : ℕ) : Indep (gsSigma d h n) (MeasurableSpace.comap (fun ω => h ω (gsTest d n)) inferInstance) P := by
  let X : Unit → Ω → ℝ := fun _ ω => h ω (gsTest d n)
  let Y : Fin n → Ω → ℝ := fun i ω => h ω (gsTest d i)
  have hG : IsGaussianProcess (Sum.elim X Y) P := by
    have e : Sum.elim X Y = (fun (φ : TestRd d) (ω : Ω) => h ω φ) ∘
        (Sum.elim (fun _ : Unit => gsTest d n) fun i : Fin n => gsTest d i) := by
      funext s
      cases s <;> rfl
    rw [e]
    exact hh.gaussian.comp_right _
  have hind := hG.indepFun_of_covariance_eq_zero (fun _ => (hh.measurable_eval _).aemeasurable)
    (fun i => (hh.measurable_eval _).aemeasurable) fun _ i =>
      (hh.cov (gsTest d n) (gsTest d i)).trans (covBil_gsTest_of_lt hd n i i.2)
  rw [IndepFun_iff_Indep] at hind
  set F : Ω → Unit → ℝ := fun ω _ => h ω (gsTest d n)
  set G : Ω → Fin n → ℝ := fun ω i => h ω (gsTest d i)
  have hle₂ : gsSigma d h n ≤ MeasurableSpace.comap G MeasurableSpace.pi := by
    refine iSup₂_le fun i hi => Measurable.comap_le ?_
    exact (measurable_pi_apply (⟨i, Finset.mem_range.1 hi⟩ : Fin n)).comp (comap_measurable G)
  have hle₁ : MeasurableSpace.comap (fun ω => h ω (gsTest d n)) inferInstance ≤
      MeasurableSpace.comap F MeasurableSpace.pi :=
    Measurable.comap_le ((measurable_pi_apply ()).comp (comap_measurable F))
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm hle₂) hle₁

/-- `E e^{b ξ_n − b² u... }`: for `b = γ u_n(x)`, `E e^{γ ξ_n u_n(x) − γ² u_n(x)²/2} = 1`. -/
theorem _root_.GMCTilings.IsCovField.lintegral_exp_gsTest [IsProbabilityMeasure P] (hh : GMCTilings.IsCovField h P)
    (γ : ℝ) (n : ℕ) (x : Rd d) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * h ω (gsTest d n) * kernelPot (gsTest d n) x -
      γ ^ 2 / 2 * kernelPot (gsTest d n) x ^ 2)) ∂P = 1 := by
  set u := kernelPot (gsTest d n) x
  have e : (fun ω => Real.exp (γ * h ω (gsTest d n) * u - γ ^ 2 / 2 * u ^ 2)) =
      fun ω => Real.exp (-(γ ^ 2 / 2 * u ^ 2)) * Real.exp ((γ * u) * h ω (gsTest d n)) := by
    funext ω
    rw [← Real.exp_add]
    ring_nf
  have hi : Integrable (fun ω => Real.exp (γ * h ω (gsTest d n) * u - γ ^ 2 / 2 * u ^ 2)) P := by
    rw [e]
    exact (hh.integrable_exp_apply _ _).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le), e, integral_const_mul,
    hh.integral_exp_apply, ← Real.exp_add]
  have hB : (γ * u) ^ 2 * GMCTilings.covBil (gsTest d n) (gsTest d n) = γ ^ 2 * u ^ 2 := by
    rcases gsTest_eq_zero_or hd n with h1 | h1
    · rw [← Copy.covBil_eq, h1]
      ring
    · have hu : u = 0 := by simp only [u, h1, kernelPot_zero]
      rw [hu]
      ring
  rw [hB, show -(γ ^ 2 / 2 * u ^ 2) + γ ^ 2 * u ^ 2 / 2 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]

/-- **The martingale step** (Proposition L1.10): `∫_s M_{(n+1)}(f) dP = ∫_s M_{(n)}(f) dP` for `s ∈ ℱ_n`. -/
theorem _root_.GMCTilings.IsCovField.setLIntegral_wickMass_succ [IsProbabilityMeasure P]
    (hh : GMCTilings.IsCovField h P) (γ : ℝ) (n : ℕ) {f : Rd d → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {s : Set Ω} (hs : MeasurableSet[gsSigma d h n] s) :
    ∫⁻ ω in s, wickMass γ (n + 1) (h ω) f ∂P = ∫⁻ ω in s, wickMass γ n (h ω) f ∂P := by
  have hsm : MeasurableSet s := hh.gsSigma_le n s hs
  set E : Ω → Rd d → ℝ≥0∞ := fun ω x => ENNReal.ofReal (Real.exp (γ * h ω (gsTest d n) * kernelPot (gsTest d n) x -
    γ ^ 2 / 2 * kernelPot (gsTest d n) x ^ 2)) with hE
  set A : Ω → Rd d → ℝ≥0∞ := fun ω x => s.indicator 1 ω * ENNReal.ofReal (f x * wickDensity γ n (h ω) x) with hA
  have hD := measurable_wickDensity_field hh γ n
  have hAm : Measurable fun p : Ω × Rd d => A p.1 p.2 :=
    ((measurable_one.indicator hsm).comp measurable_fst).mul
      (((hf.comp measurable_snd).mul hD).ennreal_ofReal)
  have hEm : Measurable fun p : Ω × Rd d => E p.1 p.2 := by
    have h1 : Measurable fun p : Ω × Rd d => h p.1 (gsTest d n) := (hh.measurable_eval _).comp measurable_fst
    have h2 : Measurable fun p : Ω × Rd d => kernelPot (gsTest d n) p.2 := (measurable_kernelPot _).comp measurable_snd
    exact (((h1.const_mul γ).mul h2).sub ((h2.pow_const 2).const_mul _)).exp.ennreal_ofReal
  have hL : ∀ ω, s.indicator (fun ω => wickMass γ (n + 1) (h ω) f) ω = ∫⁻ x, A ω x * E ω x := by
    intro ω
    unfold wickMass
    by_cases hω : ω ∈ s
    · simp only [indicator_of_mem hω, hA, Pi.one_apply, one_mul]
      refine lintegral_congr fun x => ?_
      rw [wickDensity_succ, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hf0 x) (wickDensity_pos γ n _ x).le)]
    · simp [indicator_of_notMem hω, hA]
  have hR : ∀ ω, s.indicator (fun ω => wickMass γ n (h ω) f) ω = ∫⁻ x, A ω x := by
    intro ω
    unfold wickMass
    by_cases hω : ω ∈ s
    · simp [indicator_of_mem hω, hA]
    · simp [indicator_of_notMem hω, hA]
  rw [← lintegral_indicator hsm, ← lintegral_indicator hsm]
  simp_rw [hL, hR]
  rw [lintegral_lintegral_swap (hAm.mul hEm).aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap hAm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hAx : Measurable[gsSigma d h n] fun ω => A ω x := by
    letI : MeasurableSpace Ω := gsSigma d h n
    exact (measurable_one.indicator hs).mul
      ((measurable_const.mul (measurable_wickDensity_gsSigma γ n x)).ennreal_ofReal)
  have hEx : Measurable[MeasurableSpace.comap (fun ω => h ω (gsTest d n)) inferInstance] fun ω => E ω x := by
    have h1 : Measurable[MeasurableSpace.comap (fun ω => h ω (gsTest d n)) inferInstance]
        fun ω => h ω (gsTest d n) := comap_measurable _
    exact (((h1.const_mul γ).mul_const _).sub_const _).exp.ennreal_ofReal
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (hh.gsSigma_le n)
    (hh.measurable_eval _).comap_le (hh.indep_gsSigma_eval hd n) hAx hEx, hh.lintegral_exp_gsTest hd γ n x, mul_one]

/-- `E M_{(n)}(f) = ∫ f` (Proposition L1.10: `E µ_{(n)}(A) = λ(A)`). -/
theorem _root_.GMCTilings.IsCovField.lintegral_wickMass [IsProbabilityMeasure P] (hh : GMCTilings.IsCovField h P)
    (γ : ℝ) (n : ℕ) {f : Rd d → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ ω, wickMass γ n (h ω) f ∂P = ∫⁻ x, ENNReal.ofReal (f x) := by
  induction n with
  | zero =>
    simp only [wickMass, wickDensity_zero, mul_one, lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    have := hh.setLIntegral_wickMass_succ hd γ n hf hf0 (s := univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [this, ih]

omit hd in
theorem wickMass_lt_top {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (γ : ℝ) (n : ℕ)
    (g : DistRd d) : wickMass γ n g f < ⊤ := by
  set C : ℝ := Real.exp (∑ i ∈ Finset.range n, g (gsTest d i) ^ 2 / 2)
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hle : ∀ x, ENNReal.ofReal (f x * wickDensity γ n g x) ≤ ENNReal.ofReal C * ‖f x‖ₑ := by
    intro x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := wickDensity_le γ n g x
    have h2 := (wickDensity_pos γ n g x).le
    calc f x * wickDensity γ n g x ≤ |f x| * wickDensity γ n g x := mul_le_mul_of_nonneg_right (le_abs_self _) h2
      _ ≤ |f x| * C := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = C * |f x| := mul_comm _ _
  calc wickMass γ n g f ≤ ∫⁻ x, ENNReal.ofReal C * ‖f x‖ₑ := lintegral_mono hle
    _ = ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi.2

end Field

theorem integral_gsWick_eq_toReal_wickMass (γ : ℝ) (n : ℕ) (g : DistRd d) {f : Rd d → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) : ∫ x, f x ∂(gsWick γ n g) = (wickMass γ n g f).toReal := by
  rw [integral_gsWick, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (wickDensity_pos γ n g x).le (hf0 x))
    ((measurable_wickDensity γ n g).mul hf).aestronglyMeasurable]
  unfold wickMass
  congr 2
  funext x
  rw [mul_comm]

section Conv

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

omit mΩ in
theorem measurable_wickMass_gsSigma (γ : ℝ) (n : ℕ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable[gsSigma d h n] fun ω => wickMass γ n (h ω) f := by
  letI : MeasurableSpace Ω := gsSigma d h n
  have hD : Measurable fun p : Ω × Rd d => wickDensity γ n (h p.1) p.2 := by
    unfold wickDensity gsField
    exact ((Finset.measurable_sum _ fun i hi => ((measurable_eval_gsSigma h n i
      (Finset.mem_range.1 hi)).comp measurable_fst).mul ((measurable_kernelPot _).comp measurable_snd)).const_mul γ |>.sub
        (((measurable_gsVar d n).comp measurable_snd).const_mul _)).exp
  exact (((hf.comp measurable_snd).mul hD).ennreal_ofReal).lintegral_prod_right'

variable [IsProbabilityMeasure P] (hd : 2 ≤ d)
include hd

/-- **Proposition L1.10 (martingale)**: `n ↦ M_{(n)}(f)` is a martingale for the Gram–Schmidt filtration (`f ≥ 0` in `C_c`). -/
theorem _root_.GMCTilings.IsCovField.martingale_wickMass (hh : GMCTilings.IsCovField h P) (γ : ℝ) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Martingale (fun n ω => (wickMass γ n (h ω) f).toReal) (gsFiltration hh) P := by
  have hmP : ∀ n, Measurable fun ω => wickMass γ n (h ω) f := fun n =>
    (measurable_wickMass_gsSigma γ n hf.measurable).mono (hh.gsSigma_le n) le_rfl
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ≠ ⊤ :=
    (hf.integrable_of_hasCompactSupport hfc).lintegral_lt_top.ne
  refine martingale_of_setIntegral_eq_succ (fun n => ?_) (fun n => ?_) (fun n s hs => ?_)
  · exact (measurable_wickMass_gsSigma γ n hf.measurable).ennreal_toReal.stronglyMeasurable
  · refine integrable_toReal_of_lintegral_ne_top (hmP n).aemeasurable ?_
    rw [hh.lintegral_wickMass hd γ n hf.measurable hf0]
    exact hfin
  · have hs' : MeasurableSet[gsSigma d h n] s := hs
    rw [integral_toReal (hmP n).aemeasurable (ae_of_all _ fun ω => wickMass_lt_top hf hfc γ n _),
      integral_toReal (hmP (n + 1)).aemeasurable (ae_of_all _ fun ω => wickMass_lt_top hf hfc γ (n + 1) _),
      hh.setLIntegral_wickMass_succ hd γ n hf.measurable hf0 hs']

/-- A.s. convergence of `M_{(n)}(f)` for `f ≥ 0` (martingale convergence; Proposition L1.10). -/
theorem _root_.GMCTilings.IsCovField.ae_tendsto_integral_gsWick_of_nonneg (hh : GMCTilings.IsCovField h P) (γ : ℝ)
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun n => ∫ x, f x ∂(gsWick γ n (h ω))) atTop (𝓝 L) := by
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ≠ ⊤ :=
    (hf.integrable_of_hasCompactSupport hfc).lintegral_lt_top.ne
  set R : ℝ≥0 := (∫⁻ x, ENNReal.ofReal (f x)).toNNReal
  have hbdd : ∀ n, eLpNorm (fun ω => (wickMass γ n (h ω) f).toReal) 1 P ≤ R := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm]
    have e : ∀ ω, ‖(wickMass γ n (h ω) f).toReal‖ₑ = wickMass γ n (h ω) f := fun ω => by
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (wickMass_lt_top hf hfc γ n _).ne]
    simp_rw [e]
    rw [hh.lintegral_wickMass hd γ n hf.measurable hf0, ENNReal.coe_toNNReal hfin]
  filter_upwards [(hh.martingale_wickMass hd γ hf hfc hf0).submartingale.ae_tendsto_limitProcess hbdd] with ω hω
  refine ⟨_, hω.congr fun n => ?_⟩
  exact (integral_gsWick_eq_toReal_wickMass γ n (h ω) hf.measurable hf0).symm

/-- A.s. convergence of `∫ f dM_{(n)}` for every `f ∈ C_c` (split `f = f⁺ − f⁻`). -/
theorem _root_.GMCTilings.IsCovField.ae_tendsto_integral_gsWick (hh : GMCTilings.IsCovField h P) (γ : ℝ)
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun n => ∫ x, f x ∂(gsWick γ n (h ω))) atTop (𝓝 L) := by
  have hp := hh.ae_tendsto_integral_gsWick_of_nonneg hd γ (hf.max continuous_const)
    (hfc.comp_left (g := fun t : ℝ => max t 0) (by simp)) fun x => le_max_right _ _
  have hn := hh.ae_tendsto_integral_gsWick_of_nonneg hd γ (hf.neg.max continuous_const)
    (hfc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp)) fun x => le_max_right _ _
  filter_upwards [hp, hn] with ω ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
  refine ⟨L₁ - L₂, (h₁.sub h₂).congr fun n => ?_⟩
  have i1 : Integrable (fun x => max (f x) 0) (gsWick γ n (h ω)) :=
    (hf.max continuous_const).integrable_of_hasCompactSupport (hfc.comp_left (g := fun t : ℝ => max t 0) (by simp))
  have i2 : Integrable (fun x => max ((-f) x) 0) (gsWick γ n (h ω)) :=
    (hf.neg.max continuous_const).integrable_of_hasCompactSupport
      (hfc.neg.comp_left (g := fun t : ℝ => max t 0) (by simp))
  rw [← integral_sub i1 i2]
  congr 1
  funext x
  simp only [Pi.neg_apply]
  rcases le_total (f x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left hx, max_eq_right (by linarith)]
    ring

/-- **A.s. vague convergence of the Gram–Schmidt Wick measures, for every real `γ`** (Proposition L1.10, Corollary L1.10d (b)). -/
theorem _root_.GMCTilings.IsCovField.ae_isVagueLimitSeq_gsWick (hh : GMCTilings.IsCovField h P) (γ : ℝ) :
    ∀ᵐ ω ∂P, IsVagueLimitSeq (fun n => gsWick γ n (h ω)) (wickGMC γ (h ω)) := by
  have h1 : ∀ᵐ ω ∂P, ∀ n, ∃ L, Tendsto (fun k => ∫ x, GMCTilings.cutoffBall d n x ∂(gsWick γ k (h ω))) atTop (𝓝 L) :=
    ae_all_iff.2 fun n => hh.ae_tendsto_integral_gsWick hd γ (GMCTilings.continuous_cutoffBall n)
      (GMCTilings.hasCompactSupport_cutoffBall n)
  have h2 : ∀ᵐ ω ∂P, ∀ n j, ∃ L, Tendsto (fun k => ∫ x, GMCTilings.vagueFam d n j x ∂(gsWick γ k (h ω))) atTop
      (𝓝 L) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => hh.ae_tendsto_integral_gsWick hd γ
      (GMCTilings.continuous_vagueFam n j) (GMCTilings.hasCompactSupport_vagueFam n j)
  filter_upwards [h1, h2] with ω h1 h2
  exact isVagueLimitSeq_vagueLim (exists_isVagueLimitSeq_of_family (fun k => inferInstance) h1 h2)

end Conv

/-! ### The weighted measures and the canonical map -/

theorem IsVagueLimitSeq.withDensity_ofReal {μs : ℕ → Measure (Rd d)} {μ : Measure (Rd d)} (h : IsVagueLimitSeq μs μ)
    {w : Rd d → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) :
    IsVagueLimitSeq (fun n => (μs n).withDensity fun x => ENNReal.ofReal (w x))
      (μ.withDensity fun x => ENNReal.ofReal (w x)) := by
  have := h.1
  refine ⟨IsLocallyFiniteMeasure.withDensity_ofReal hw, fun f hf hfc => ?_⟩
  have e : ∀ ν : Measure (Rd d), ∫ x, f x ∂(ν.withDensity fun x => ENNReal.ofReal (w x)) = ∫ x, w x * f x ∂ν := by
    intro ν
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext x
    rw [ENNReal.toReal_ofReal (hw0 x), smul_eq_mul]
  simp_rw [e]
  exact h.2 _ (hw.mul hf) hfc.mul_left

theorem gmcWeight_pos (d : ℕ) (α : ℝ) (x : Rd d) : 0 < gmcWeight d α x := Real.exp_pos _

theorem continuous_gmcWeight (hd : 2 ≤ d) (α : ℝ) : Continuous (gmcWeight d α) := by
  unfold gmcWeight
  have := continuous_sphLog hd
  fun_prop

/-- `µ_{(n)} = w_α M_{(n)}`. -/
theorem gsGMC_eq_withDensity (α : ℝ) (n : ℕ) (g : DistRd d) :
    gsGMC α n g = (gsWick α n g).withDensity fun x => ENNReal.ofReal (gmcWeight d α x) := by
  rw [gsWick_eq, ← withDensity_mul _ (measurable_wickDensity α n g).ennreal_ofReal
    (measurable_gmcWeight d α).ennreal_ofReal]
  unfold gsGMC
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (wickDensity_pos α n g x).le, gsDensity, mul_comm]
  rfl

/-- On a normalized field (`g_1(0) = 0`), `Ψ_α(g) = w_α 𝔐_α(g)`. -/
theorem canonGMC_of_sphereAvg_eq_zero (α : ℝ) {g : DistRd d} (hg : sphereAvg g 1 0 = 0) :
    canonGMC α g = (wickGMC α g).withDensity fun x => ENNReal.ofReal (gmcWeight d α x) := by
  unfold canonGMC
  rw [hg, neg_zero, addConst_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_smul]

/-- **A.s. vague convergence `µ_{(n)} → Ψ_α(h)`, for every real `α`** (Proposition L1.10, Corollary L1.10d (b)). -/
theorem ae_isVagueLimitSeq_gsGMC_of_real (hd : 2 ≤ d) (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsVagueLimitSeq (fun n => gsGMC α n (h ω)) (canonGMC α (h ω)) := by
  filter_upwards [(GMCTilings.IsNormalizedLGF.isCovField hd hh).ae_isVagueLimitSeq_gsWick hd α, hh.2] with ω h1 h2
  rw [canonGMC_of_sphereAvg_eq_zero α h2]
  simp_rw [gsGMC_eq_withDensity]
  exact h1.withDensity_ofReal (continuous_gmcWeight hd α) fun x => (gmcWeight_pos d α x).le

/-- **The prototype lemma `ae_isVagueLimitSeq_gsGMC`** (GMC-1, martingale form). The hypotheses `0 < α < √(2d)` are not
needed for the convergence (they matter for the identification of the limit with the GMC). -/
theorem ae_isVagueLimitSeq_gsGMC' (hd : 2 ≤ d) {α : ℝ} (_hα : 0 < α) (_hα' : α < Real.sqrt (2 * d)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsVagueLimitSeq (fun n => gsGMC α n (h ω)) (canonGMC α (h ω)) :=
  ae_isVagueLimitSeq_gsGMC_of_real hd α hh

end LBMHigherDim
