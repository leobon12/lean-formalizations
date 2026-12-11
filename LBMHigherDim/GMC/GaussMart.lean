import LBMHigherDim.GMC.GramSchmidt
import LBMHigherDim.GMC.Seed
import HigherDimLQGMetric.Field.Measurable

/-!
# The Gram–Schmidt scheme is a Gaussian martingale approximation (blueprint L1, Lemma L1.10c)

For every field `h` with the covariance of the normalized LGF on all test functions (GMCTilings' `IsCovField`, which every
normalized LGF satisfies by `IsNormalizedLGF.isCovField`), the Gram–Schmidt data of Definition L1.10b form a Gaussian martingale
approximation (Definition L1.10a): `IsCovField.isGaussMartApprox_gs`, and the prototype lemma `isGaussMartApprox_gs'`.

Main steps:
* `IsCovField.integral_eval_mul`: `E[(h,φ)(h,ψ)] = B(φ,ψ)`; `IsCovField.ae_eval_eq_zero`: `B(p,p) = 0 ⇒ (h,p) = 0` a.s.;
* (M2) `IsCovField.condExp_eval_gs`: `E[(h,φ) | ℱ_n] = Σ_{i<n} B(φ,ψ_i) (h,ψ_i)` (Gaussian conditioning: the remainder is
  uncorrelated with, hence independent of, `(h,ψ_i)_{i<n}`), and `integral_gsField_mul`: `∫ g^{(n)} φ = Σ_{i<n} (g,ψ_i) B(φ,ψ_i)`;
* (M3) `IsCovField.aestronglyMeasurable_eval_gs`: every `(h,φ)` is a.s. a limit of `(h,φ_{j_m})` (seed density and the
  sup-norm bound `exists_abs_covBil_le`), each in the span of the `(h,ψ_i)` up to a null set;
* `IsCovField.integral_gsField_mul_gsField`: `E[h^{(n)}(x) h^{(n)}(y)] = Σ_{i<n} u_i(x) u_i(y)`, so `Var h^{(n)} = v_n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The σ-algebra `ℱ_n = σ((h,ψ_i) : i < n)` of the Gram–Schmidt scheme (Definition L1.10b). -/
noncomputable def gsSigma {Ω : Type*} (d : ℕ) (h : Ω → DistRd d) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance

/-! ### Deterministic identities -/

theorem kernelPot_zero (x : Rd d) : kernelPot (0 : TestRd d) x = 0 := by
  simp [kernelPot]

theorem integrable_kernelPot_mul (hd : 2 ≤ d) (ψ φ : TestRd d) : Integrable fun x => kernelPot ψ x * φ x :=
  ((continuous_kernelPot hd ψ).mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- `∫ g^{(n)} φ = Σ_{i<n} (g,ψ_i) B(φ,ψ_i)`. -/
theorem integral_gsField_mul (hd : 2 ≤ d) (n : ℕ) (g : DistRd d) (φ : TestRd d) :
    ∫ x, gsField n g x * φ x = ∑ i ∈ Finset.range n, Copy.covBil φ (gsTest d i) * g (gsTest d i) := by
  simp only [gsField, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => ((integrable_kernelPot_mul hd (gsTest d i) φ).const_mul (g (gsTest d i))).congr
    (ae_of_all _ fun x => by ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun x => g (gsTest d i) * kernelPot (gsTest d i) x * φ x) =
      fun x => g (gsTest d i) * (φ x * kernelPot (gsTest d i) x) := by
    funext x
    ring
  rw [e, integral_const_mul, ← kernelBil, ← covBil_eq_kernelBil' hd]
  ring

theorem continuous_gsField (hd : 2 ≤ d) (n : ℕ) (g : DistRd d) : Continuous (gsField n g) := by
  unfold gsField
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_kernelPot hd _)

theorem continuous_gsVar (hd : 2 ≤ d) (n : ℕ) : Continuous (gsVar d n) := by
  unfold gsVar
  exact continuous_finsetSum _ fun i _ => (continuous_kernelPot hd _).pow 2

/-- `(g, x) ↦ g^{(n)}(x)` is jointly measurable (Lemma L1.10c (iii)). -/
theorem measurable_gsField_uncurry (hd : 2 ≤ d) (n : ℕ) :
    Measurable fun p : DistRd d × Rd d => gsField n p.1 p.2 := by
  unfold gsField
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_distOn_apply _).comp measurable_fst).mul ((continuous_kernelPot hd _).measurable.comp measurable_snd)

/-! ### The field -/

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem _root_.GMCTilings.IsCovField.measurable_eval (hh : GMCTilings.IsCovField h P) (φ : TestRd d) :
    Measurable fun ω => h ω φ :=
  (measurable_distOn_apply φ).comp hh.measurable

theorem _root_.GMCTilings.IsCovField.memLp_eval (hh : GMCTilings.IsCovField h P) (φ : TestRd d) :
    MemLp (fun ω => h ω φ) 2 P :=
  (hh.gaussian.hasGaussianLaw_eval φ).memLp_two

theorem _root_.GMCTilings.IsCovField.integral_eval_mul (hh : GMCTilings.IsCovField h P) (φ ψ : TestRd d) :
    ∫ ω, h ω φ * h ω ψ ∂P = Copy.covBil φ ψ := by
  rw [Copy.covBil_eq, ← hh.cov φ ψ, covariance, hh.centered φ, hh.centered ψ]
  simp only [sub_zero]

theorem _root_.GMCTilings.IsCovField.ae_eval_eq_zero (hh : GMCTilings.IsCovField h P) {p : TestRd d}
    (hp : Copy.covBil p p = 0) : ∀ᵐ ω ∂P, h ω p = 0 := by
  have h1 : ∫ ω, h ω p ^ 2 ∂P = 0 := by
    rw [← hh.integral_eval_mul p p] at hp
    simpa [sq] using hp
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (h ω p)) (hh.memLp_eval p).integrable_sq).1 h1
  filter_upwards [h2] with ω hω
  simpa using hω

omit mΩ in
theorem measurable_eval_gsSigma {Ω : Type*} (h : Ω → DistRd d) (n i : ℕ) (hi : i < n) :
    Measurable[gsSigma d h n] fun ω => h ω (gsTest d i) :=
  (comap_measurable _).mono (le_iSup₂_of_le (f := fun i (_ : i ∈ Finset.range n) =>
    MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance) i (Finset.mem_range.2 hi) le_rfl) le_rfl

variable (hd : 2 ≤ d)
include hd

/-- `h^{(n)}` has covariance `Σ_{i<n} u_i(x) u_i(y)` (Lemma L1.10c (ii)). -/
theorem _root_.GMCTilings.IsCovField.integral_gsField_mul_gsField (hh : GMCTilings.IsCovField h P) (n : ℕ)
    (x y : Rd d) :
    ∫ ω, gsField n (h ω) x * gsField n (h ω) y ∂P =
      ∑ i ∈ Finset.range n, kernelPot (gsTest d i) x * kernelPot (gsTest d i) y := by
  simp only [gsField, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (((hh.memLp_eval (gsTest d i)).integrable_mul (hh.memLp_eval (gsTest d j))).mul_const
      (kernelPot (gsTest d i) x * kernelPot (gsTest d j) y)).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ =>
    (((hh.memLp_eval (gsTest d i)).integrable_mul (hh.memLp_eval (gsTest d j))).mul_const
      (kernelPot (gsTest d i) x * kernelPot (gsTest d j) y)).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)]
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => by
    have e : (fun ω => h ω (gsTest d i) * kernelPot (gsTest d i) x * (h ω (gsTest d j) * kernelPot (gsTest d j) y)) =
        fun ω => (h ω (gsTest d i) * h ω (gsTest d j)) * (kernelPot (gsTest d i) x * kernelPot (gsTest d j) y) := by
      funext ω; ring
    rw [e, integral_mul_const, hh.integral_eval_mul, covBil_gsTest_of_ne hd (Ne.symm hji), zero_mul]]
  have e : (fun ω => h ω (gsTest d i) * kernelPot (gsTest d i) x * (h ω (gsTest d i) * kernelPot (gsTest d i) y)) =
      fun ω => (h ω (gsTest d i) * h ω (gsTest d i)) * (kernelPot (gsTest d i) x * kernelPot (gsTest d i) y) := by
    funext ω; ring
  rw [e, integral_mul_const, hh.integral_eval_mul]
  rcases gsTest_eq_zero_or hd i with h1 | h1
  · rw [h1, one_mul]
  · rw [h1]
    simp [kernelPot_zero]

/-- `Var h^{(n)}(x) = v_n(x)`. -/
theorem _root_.GMCTilings.IsCovField.integral_gsField_sq (hh : GMCTilings.IsCovField h P) (n : ℕ) (x : Rd d) :
    ∫ ω, gsField n (h ω) x ^ 2 ∂P = gsVar d n x := by
  have := hh.integral_gsField_mul_gsField hd n x x
  simp only [← sq] at this
  exact this

end Field

/-! ### `L²` convergence helper -/

theorem tendsto_eLpNorm_two_of_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ m, MemLp (X m) 2 P) (h0 : Tendsto (fun m => ∫ ω, X m ω ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (X m) 2 P) atTop (𝓝 0) := by
  have e : ∀ m, eLpNorm (X m) 2 P = ENNReal.ofReal ((∫ ω, X m ω ^ 2 ∂P) ^ (2 : ℝ)⁻¹) := by
    intro m
    rw [(hX m).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [e]
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  have := h0.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num))
  rwa [Real.zero_rpow (by norm_num)] at this

section Cond

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

theorem _root_.GMCTilings.IsCovField.gsSigma_le (hh : GMCTilings.IsCovField h P) (n : ℕ) : gsSigma d h n ≤ mΩ :=
  iSup₂_le fun _ _ => (hh.measurable_eval _).comap_le

variable (hd : 2 ≤ d)
include hd

/-- **(M2)**: `E[(h,φ) | ℱ_n] = Σ_{i<n} B(φ,ψ_i) (h,ψ_i)` (Lemma L1.10c, Gaussian conditioning). -/
theorem _root_.GMCTilings.IsCovField.condExp_eval_gs (hh : GMCTilings.IsCovField h P) (n : ℕ) (φ : TestRd d) :
    P[fun ω => h ω φ | gsSigma d h n] =ᵐ[P]
      fun ω => ∑ i ∈ Finset.range n, Copy.covBil φ (gsTest d i) * h ω (gsTest d i) := by
  set c : ℕ → ℝ := fun i => Copy.covBil φ (gsTest d i) with hc
  set p : TestRd d := φ - ∑ i ∈ Finset.range n, c i • gsTest d i with hp
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, c i * h ω (gsTest d i) with hS
  have hsplit : (fun ω => h ω φ) = (fun ω => h ω p) + S := by
    funext ω
    simp only [hp, hS, Pi.add_apply, map_sub, map_sum, map_smul, smul_eq_mul]
    ring
  have hcov : ∀ i < n, Copy.covBil p (gsTest d i) = 0 := by
    intro i hi
    rw [hp, covBil_sub_left hd, covBil_sum_smul_left hd,
      Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hji => by
        rw [covBil_gsTest_of_ne hd hji, mul_zero]]
    simp only [hc]
    rw [covBil_mul_self_gsTest hd, sub_self]
  -- independence of the remainder from `ℱ_n`
  let X : Unit → Ω → ℝ := fun _ ω => h ω p
  let Y : Fin n → Ω → ℝ := fun i ω => h ω (gsTest d i)
  have hG : IsGaussianProcess (Sum.elim X Y) P := by
    have e : Sum.elim X Y = (fun (φ : TestRd d) (ω : Ω) => h ω φ) ∘
        (Sum.elim (fun _ : Unit => p) fun i : Fin n => gsTest d i) := by
      funext s
      cases s <;> rfl
    rw [e]
    exact hh.gaussian.comp_right _
  have hind := hG.indepFun_of_covariance_eq_zero (fun _ => (hh.measurable_eval p).aemeasurable)
    (fun i => (hh.measurable_eval _).aemeasurable) fun _ i => (hh.cov p (gsTest d i)).trans (hcov i i.2)
  rw [IndepFun_iff_Indep] at hind
  set F : Ω → Unit → ℝ := fun ω _ => h ω p
  set G : Ω → Fin n → ℝ := fun ω i => h ω (gsTest d i)
  have hF : Measurable F := measurable_pi_iff.2 fun _ => hh.measurable_eval p
  have hle₂ : gsSigma d h n ≤ MeasurableSpace.comap G MeasurableSpace.pi := by
    refine iSup₂_le fun i hi => Measurable.comap_le ?_
    exact (measurable_pi_apply (⟨i, Finset.mem_range.1 hi⟩ : Fin n)).comp (comap_measurable G)
  have hind' : Indep (MeasurableSpace.comap F MeasurableSpace.pi) (gsSigma d h n) P :=
    indep_of_indep_of_le_right hind hle₂
  have hZm : StronglyMeasurable[MeasurableSpace.comap F MeasurableSpace.pi] fun ω => h ω p :=
    ((measurable_pi_apply ()).comp (comap_measurable F)).stronglyMeasurable
  have hZ := condExp_indep_eq hF.comap_le (hh.gsSigma_le n) hZm hind'
  have hSm : StronglyMeasurable[gsSigma d h n] S :=
    (Finset.measurable_sum _ fun i hi =>
      (measurable_eval_gsSigma h n i (Finset.mem_range.1 hi)).const_mul (c i)).stronglyMeasurable
  have hSi : Integrable S P :=
    integrable_finsetSum _ fun i _ => ((hh.memLp_eval _).integrable one_le_two).const_mul (c i)
  have hS' := condExp_of_stronglyMeasurable (hh.gsSigma_le n) hSm hSi
  rw [hsplit]
  refine (condExp_add ((hh.memLp_eval p).integrable one_le_two) hSi _).trans ?_
  filter_upwards [hZ] with ω hω
  rw [Pi.add_apply, hω, hS', hh.centered p, zero_add]

omit [IsProbabilityMeasure P] in
/-- The seed functions are a.s. in the span of the `(h,ψ_i)`. -/
theorem _root_.GMCTilings.IsCovField.ae_eval_seed_eq (hh : GMCTilings.IsCovField h P) (n : ℕ) :
    (fun ω => h ω (gsSeed d n)) =ᵐ[P]
      fun ω => ∑ i ∈ Finset.range (n + 1), Copy.covBil (gsSeed d n) (gsTest d i) * h ω (gsTest d i) := by
  filter_upwards [hh.ae_eval_eq_zero (covBil_seed_sub_proj_self hd n)] with ω hω
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hω
  exact hω

/-- **(M3)**: every `(h,φ)` is `ℱ_∞`-measurable up to a null set (Lemma L1.10c). -/
theorem _root_.GMCTilings.IsCovField.aestronglyMeasurable_eval_gs (hh : GMCTilings.IsCovField h P)
    (φ : TestRd d) : AEStronglyMeasurable[⨆ n, gsSigma d h n] (fun ω => h ω φ) P := by
  have hseed : ∀ j, AEStronglyMeasurable[⨆ n, gsSigma d h n] (fun ω => h ω (gsSeed d j)) P := by
    intro j
    refine ⟨_, ?_, hh.ae_eval_seed_eq hd j⟩
    exact (Finset.measurable_sum _ fun i hi => ((measurable_eval_gsSigma h (j + 1) i (Finset.mem_range.1 hi)).mono
      (le_iSup (gsSigma d h) (j + 1)) le_rfl).const_mul _).stronglyMeasurable
  obtain ⟨r, hr⟩ : ∃ r : ℝ, tsupport φ ⊆ ball (0 : Rd d) r :=
    φ.hasCompactSupport.isCompact.isBounded.subset_ball 0
  set k : ℕ := ⌈r⌉₊ + 1 with hkdef
  have hrk : r ≤ k := by
    have := Nat.le_ceil r
    rw [hkdef]
    push_cast
    linarith
  have hk : tsupport φ ⊆ ball (0 : Rd d) k := hr.trans (ball_subset_ball hrk)
  have hk0 : (0 : ℝ) < k := by positivity
  obtain ⟨C, hC⟩ := exists_abs_covBil_le hd hk0
  have happrox : ∀ m : ℕ, ∃ j, tsupport (gsSeed d j) ⊆ ball (0 : Rd d) k ∧
      ∀ x, |gsSeed d j x - φ x| < 1 / ((m : ℝ) + 1) := fun m =>
    isGSSeed_gsSeed d k φ hk _ (by positivity)
  choose J hJs hJ using happrox
  have hL2 : ∀ m : ℕ, ∫ ω, (h ω (gsSeed d (J m)) - h ω φ) ^ 2 ∂P ≤ C * (1 / ((m : ℝ) + 1)) ^ 2 := by
    intro m
    set f : TestRd d := gsSeed d (J m) - φ with hf
    have hf1 : ∀ v, |f v| ≤ 1 / ((m : ℝ) + 1) := fun v => (hJ m v).le
    have hf2 : ∀ v : Rd d, (k : ℝ) ≤ ‖v‖ → f v = 0 := by
      intro v hv
      have hb : v ∉ ball (0 : Rd d) k := by rw [mem_ball_zero_iff, not_lt]; exact hv
      have h1 : gsSeed d (J m) v = 0 := image_eq_zero_of_notMem_tsupport fun h' => hb (hJs m h')
      have h2 : φ v = 0 := image_eq_zero_of_notMem_tsupport fun h' => hb (hk h')
      simp [hf, h1, h2]
    have hb := hC f _ hf1 hf2
    rw [← hh.integral_eval_mul f f] at hb
    have e : ∫ ω, (h ω (gsSeed d (J m)) - h ω φ) ^ 2 ∂P = ∫ ω, h ω f * h ω f ∂P := by
      congr 1
      funext ω
      simp only [hf, map_sub]
      ring
    rw [e]
    exact (le_abs_self _).trans hb
  have hmeas : TendstoInMeasure P (fun m ω => h ω (gsSeed d (J m))) atTop (fun ω => h ω φ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (fun m => (hh.measurable_eval _).aestronglyMeasurable) (hh.measurable_eval φ).aestronglyMeasurable ?_
    refine tendsto_eLpNorm_two_of_integral_sq (fun m => (hh.memLp_eval _).sub (hh.memLp_eval φ)) ?_
    have hup : Tendsto (fun m : ℕ => C * (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul C
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun m => integral_nonneg fun ω => sq_nonneg _) fun m => ?_
    simpa only [Pi.sub_apply] using hL2 m
  obtain ⟨ns, -, hns⟩ := hmeas.exists_seq_tendsto_ae
  choose G hGm hGe using fun i => hseed (J (ns i))
  have hae : ∀ᵐ ω ∂P, Tendsto (fun i => G i ω) atTop (𝓝 (h ω φ)) := by
    filter_upwards [hns, ae_all_iff.2 hGe] with ω h1 h2
    exact h1.congr fun i => h2 i
  refine ⟨fun ω => limsup (fun i => G i ω) atTop, ?_, ?_⟩
  · letI m' : MeasurableSpace Ω := ⨆ n, gsSigma d h n
    exact (Measurable.limsup fun i => (hGm i).measurable).stronglyMeasurable
  · filter_upwards [hae] with ω hω
    exact hω.limsup_eq.symm

/-- **Lemma L1.10c**: the covariance Gram–Schmidt scheme is a Gaussian martingale approximation of every field with the
covariance of the normalized LGF. -/
theorem _root_.GMCTilings.IsCovField.isGaussMartApprox_gs (hh : GMCTilings.IsCovField h P) :
    IsGaussMartApprox P h
      (fun n => ⨆ i ∈ Finset.range n, MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance)
      (fun n ω => gsField n (h ω)) where
  mono := fun m n hmn => iSup₂_le fun i hi =>
    le_iSup₂_of_le (f := fun i (_ : i ∈ Finset.range n) =>
      MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance) i (Finset.range_subset_range.2 hmn hi) le_rfl
  le := fun n => hh.gsSigma_le n
  gen := fun n => by
    classical
    let X : TestRd d → Ω → ℝ := fun φ ω => h ω φ
    refine ⟨(fun i => X (gsTest d i)) '' (Finset.range n : Set ℕ), ?_, ?_, ?_⟩
    · rw [iSup_image]
      rfl
    · have hsel : ∀ ξ : ((fun i => X (gsTest d i)) '' (Finset.range n : Set ℕ)),
          ∃ i, X (gsTest d i) = ξ.1 := fun ξ => by
        obtain ⟨i, -, hi⟩ := ξ.2
        exact ⟨i, hi⟩
      choose sel hsel using hsel
      have e : Sum.elim X (fun ξ : ((fun i => X (gsTest d i)) '' (Finset.range n : Set ℕ)) => ξ.1) =
          X ∘ Sum.elim (fun φ : TestRd d => φ) fun ξ => gsTest d (sel ξ) := by
        funext s
        cases s with
        | inl φ => rfl
        | inr ξ => exact (hsel ξ).symm
      rw [e]
      exact hh.gaussian.comp_right _
    · rintro _ ⟨i, -, rfl⟩
      exact hh.centered _
  adapted := fun n x => by
    show Measurable[gsSigma d h n] fun ω => ∑ i ∈ Finset.range n, h ω (gsTest d i) * kernelPot (gsTest d i) x
    exact Finset.measurable_sum _ fun i hi =>
      (measurable_eval_gsSigma h n i (Finset.mem_range.1 hi)).mul_const _
  continuous := fun n ω => continuous_gsField hd n (h ω)
  continuous_cov := fun n => by
    simp_rw [hh.integral_gsField_mul_gsField hd n]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_kernelPot hd _).comp continuous_fst).mul ((continuous_kernelPot hd _).comp continuous_snd)
  condExp_eq := fun n φ => (hh.condExp_eval_gs hd n φ).trans (ae_of_all _ fun ω => by
    simp only [integral_gsField_mul hd])
  exhaust := fun φ => hh.aestronglyMeasurable_eval_gs hd φ

end Cond

/-- **The prototype lemma `isGaussMartApprox_gs`** (R2-L1#01 (c); Lemma L1.10c (iv)): the Gram–Schmidt scheme is a Gaussian
martingale approximation of every normalized LGF. -/
theorem isGaussMartApprox_gs' (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    IsGaussMartApprox P h
      (fun n => ⨆ i ∈ Finset.range n, MeasurableSpace.comap (fun ω => h ω (gsTest d i)) inferInstance)
      (fun n ω => gsField n (h ω)) :=
  (GMCTilings.IsNormalizedLGF.isCovField hd hh).isGaussMartApprox_gs hd

/-- For the Gram–Schmidt scheme, `martDensity` is `gsDensity` (Corollary L1.10d (b)). -/
theorem martDensity_gs_eq (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    (hh : GMCTilings.IsCovField h P) (α : ℝ) (n : ℕ) (ω : Ω) (x : Rd d) :
    martDensity P α (fun n ω => gsField n (h ω)) n ω x = gsDensity α n (h ω) x := by
  simp only [martDensity, gsDensity, hh.integral_gsField_sq hd n x]

end LBMHigherDim
