import LBMHigherDim.TimeChange.Spectral.GreenOp
import LBMHigherDim.TimeChange.Spectral.KilledCont
import LBMHigherDim.TimeChange.Spectral.KernelPow
import LBMHigherDim.PCAF.RevuzExt

/-!
# The heat kernel of the killed process (blueprint L2A, Proposition L2A.10)

Fix `x`, `s > 0`, `R > 0` and `k` with `G_R^{(k+1)}` bounded (Lemma L2A.6(d)); `g_x = G_R^{(k+1)}(x, ·)`. For every Borel
`f ≥ 0` bounded on `D = B(0,R)`, with `m = n + 1 ≥ k + 1` and `λ = m/s`:
`(λ R_λ)^m f(x) = Re ⟪[g_x], λ^m G^{m−k−1} W^m [f]⟫` (`toReal_tint_gamma_eq`), `W = (1 + λG)^{−1}`
(Steps 1–2 of the blueprint, done with positive kernels: `V^{k+1}(x, ·) ≤ U^{k+1}(x, ·) = g_x µ` has a bounded density
`v_x`, and `[g_x] = (1 + λG)^{k+1}[v_x]` by `U^{k+1} = V^{k+1}(I + λU)^{k+1}`). Letting `m → ∞` (Lemmas L2A.5(d), L2A.8,
L2A.9) gives `P^R_s f(x) = ∫ f Re(q) dµ` with `q = Ψ_s(G)[g_x]` for continuous `f` vanishing off `D`, and the measure
identification (Step 4) gives `P^R_s(x, ·) ≪ µ` (`ksg_null`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Real-valued `L²` classes of bounded `[0, ∞]`-valued functions -/

section L2help

variable {ν : Measure (Euc d)} [IsFiniteMeasure ν]

theorem memLp_toReal_of_le {h : Euc d → ℝ≥0∞} (hh : Measurable h) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hle : ∀ᵐ y ∂ν, h y ≤ C) : MemLp (fun y => ((h y).toReal : ℂ)) 2 ν := by
  refine MemLp.of_bound (Complex.measurable_ofReal.comp hh.ennreal_toReal).aestronglyMeasurable C.toReal ?_
  filter_upwards [hle] with y hy
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hC hy

theorem inner_toLp_toReal {a b : Euc d → ℝ≥0∞} (ha : MemLp (fun y => ((a y).toReal : ℂ)) 2 ν)
    (hb : MemLp (fun y => ((b y).toReal : ℂ)) 2 ν) :
    ⟪ha.toLp _, hb.toLp _⟫_ℂ = ((∫ y, (a y).toReal * (b y).toReal ∂ν : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  push_cast
  ring

end L2help

theorem kernel_pow_apply_univ_le {α : Type*} [MeasurableSpace α] {K : Kernel α α} {M : ℝ≥0∞}
    (hK : ∀ x, K x univ ≤ M) (j : ℕ) (x : α) : (K ^ j) x univ ≤ M ^ j := by
  induction j generalizing x with
  | zero =>
    show (Kernel.id x) univ ≤ M ^ 0
    rw [Kernel.id_apply, pow_zero]; simp
  | succ j ih =>
    rw [← lintegral_indicator_one MeasurableSet.univ, lintegral_pow_succ K j (measurable_one.indicator
      MeasurableSet.univ)]
    simp_rw [lintegral_indicator_one MeasurableSet.univ]
    calc ∫⁻ y, (K ^ j) y univ ∂K x ≤ ∫⁻ _y, M ^ j ∂K x := lintegral_mono fun y => ih y
      _ = M ^ j * K x univ := lintegral_const _
      _ ≤ M ^ j * M := by gcongr; exact hK x
      _ = M ^ (j + 1) := (pow_succ M j).symm

/-- `Re ⟪q, [f]⟫ = ∫ Re(q) f` for real bounded `f`. -/
theorem re_inner_toLp_real {ν : Measure (Euc d)} [IsFiniteMeasure ν] (q : Lp ℂ 2 ν) {f : Euc d → ℝ}
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) (hf2 : MemLp (fun y => (f y : ℂ)) 2 ν) :
    (⟪q, hf2.toLp _⟫_ℂ).re = ∫ y, (q y).re * f y ∂ν := by
  have hq1 : Integrable q ν := (Lp.memLp q).integrable (by norm_num)
  have hqc : Integrable (fun y => (starRingEnd ℂ) (q y)) ν :=
    Integrable.mono' hq1.norm (Complex.continuous_conj.comp_aestronglyMeasurable hq1.aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [Complex.norm_conj])
  have hint : Integrable (fun y => (f y : ℂ) * (starRingEnd ℂ) (q y)) ν := by
    refine hqc.bdd_mul (c := B) hf2.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hB y
  rw [MeasureTheory.L2.inner_def, integral_congr_ae (hf2.coeFn_toLp.mono fun y hy => by
    simp only [RCLike.inner_apply]; rw [hy])]
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [Complex.mul_re, mul_comm]

/-- The law of `X_t` on `{t < e_D(X)}`: `A ↦ P^R_t(x, A)`. -/
noncomputable def killedLaw (κ : Kernel (Euc d) (PathSpace d)) (R : ℝ) (t : ℝ≥0) (x : Euc d) : Measure (Euc d) :=
  ((κ x).restrict {p : PathSpace d | (t : ℝ≥0∞) < pexit R p}).map fun p => p.path t

theorem lintegral_killedLaw {κ : Kernel (Euc d) (PathSpace d)} (R : ℝ) (t : ℝ≥0) (x : Euc d)
    {h : Euc d → ℝ≥0∞} (hh : Measurable h) : ∫⁻ y, h y ∂killedLaw κ R t x = ksg κ R t h x := by
  rw [killedLaw, lintegral_map hh (PathSpace.measurable_eval t), ksg, ← lintegral_indicator (measurableSet_lt_pexit' R t)]
  rfl

theorem killedLaw_compl_ball {κ : Kernel (Euc d) (PathSpace d)} (R : ℝ) (t : ℝ≥0) (x : Euc d) :
    killedLaw κ R t x (ball (0 : Euc d) R)ᶜ = 0 := by
  rw [killedLaw, Measure.map_apply (PathSpace.measurable_eval t) measurableSet_ball.compl,
    Measure.restrict_apply' (measurableSet_lt_pexit' R t)]
  refine measure_mono_null (fun p hp => ?_) measure_empty
  exact hp.1 (lt_pexit_iff.1 hp.2 t le_rfl)

instance {κ : Kernel (Euc d) (PathSpace d)} [IsMarkovKernel κ] (R : ℝ) (t : ℝ≥0) (x : Euc d) :
    IsFiniteMeasure (killedLaw κ R t x) := by
  unfold killedLaw; infer_instance

theorem gApprox_le_one (U : Set (Euc d)) (j : ℕ) (y : Euc d) : PCAF.gApprox U j y ≤ 1 := by
  unfold PCAF.gApprox
  calc min 1 ((j + 1) * Metric.infDist y Uᶜ) * max 0 (min 1 ((j + 1) - ‖y‖)) ≤ 1 * 1 :=
        mul_le_mul (min_le_left _ _) (max_le zero_le_one (min_le_left _ _)) (le_max_left _ _) zero_le_one
    _ = 1 := one_mul 1

theorem gApprox_eq_zero_of_not_mem {U : Set (Euc d)} (j : ℕ) {y : Euc d} (hy : y ∉ U) : PCAF.gApprox U j y = 0 := by
  unfold PCAF.gApprox
  rw [Metric.infDist_zero_of_mem (show y ∈ Uᶜ from hy), mul_zero, min_eq_right zero_le_one, zero_mul]

/-- Monotone continuous cut-offs: `∫ F g_j dρ ↑ ∫ F dρ` for `ρ` carried by `B(0,R)`. -/
theorem iSup_lintegral_cutoff (hd : 1 ≤ d) {R : ℝ} (F : Euc d →ᵇ ℝ≥0) {ρ : Measure (Euc d)}
    (hρ : ρ (ball (0 : Euc d) R)ᶜ = 0) :
    ⨆ j : ℕ, ∫⁻ y, ENNReal.ofReal ((F y : ℝ) * PCAF.gApprox (ball 0 R) j y) ∂ρ = ∫⁻ y, (F y : ℝ≥0∞) ∂ρ := by
  have e : ∀ j y, ENNReal.ofReal ((F y : ℝ) * PCAF.gApprox (ball 0 R) j y) =
      (F y : ℝ≥0∞) * ENNReal.ofReal (PCAF.gApprox (ball 0 R) j y) := by
    intro j y
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  simp_rw [e]
  rw [← lintegral_iSup]
  · have hb := PCAF.ball_ne_univ hd R
    refine lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hρ).mono fun y hy => ?_)
    show ⨆ n, (F y : ℝ≥0∞) * ENNReal.ofReal (PCAF.gApprox (ball 0 R) n y) = (F y : ℝ≥0∞)
    rw [← ENNReal.mul_iSup, PCAF.tendsto_ofReal_gApprox isOpen_ball hb y]
    have : y ∈ ball (0 : Euc d) R := by simpa using hy
    simp [this]
  · intro j
    exact (BoundedContinuousFunction.continuous F).measurable.coe_nnreal_ennreal.mul
      (PCAF.continuous_gApprox _ j).measurable.ennreal_ofReal
  · intro i j hij y
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (PCAF.monotone_gApprox _ y hij))

section Setting

variable {κ : Kernel (Euc d) (PathSpace d)} [IsMarkovKernel κ] {μ : Measure (Euc d)} [SFinite μ]

theorem kfun_tintKernel {R : ℝ} {a : ℝ → ℝ≥0∞} (ha : Measurable a) {h : Euc d → ℝ≥0∞} (hh : Measurable h) :
    kfun (tintKernel κ R a) h = tint κ R a h := funext fun x => lintegral_tintKernel R ha hh x

theorem kfun_greenKernel (hG : HasGreenIdentity κ μ) {R : ℝ} (hR : 0 < R) {h : Euc d → ℝ≥0∞} (hh : Measurable h) :
    kfun (greenKernel μ R) h = tint κ R 1 h := funext fun x => (tint_one_eq_lintegral_greenKernel hG hR hh x).symm

/-- The resolvent identity `U h = V(h + λ U h)` in kernel form (Lemma L2A.5(b)). -/
theorem kfun_greenKernel_eq (hκ : IsMarkovPathFamily κ) (hG : HasGreenIdentity κ μ) {R : ℝ} (hR : 0 < R)
    {lam : ℝ} (hlam : 0 ≤ lam) {h : Euc d → ℝ≥0∞} (hh : Measurable h) :
    kfun (greenKernel μ R) h =
      kfun (tintKernel κ R (expW lam)) (fun y => h y + ENNReal.ofReal lam * kfun (greenKernel μ R) h y) := by
  have hU := measurable_kfun (greenKernel μ R) hh
  have hm : Measurable fun y => h y + ENNReal.ofReal lam * kfun (greenKernel μ R) h y := hh.add (hU.const_mul _)
  funext x
  show kfun (greenKernel μ R) h x = ∫⁻ y, h y + ENNReal.ofReal lam * kfun (greenKernel μ R) h y
    ∂tintKernel κ R (expW lam) x
  rw [lintegral_add_left hh, lintegral_const_mul _ hU, lintegral_tintKernel R (measurable_expW lam) hh,
    lintegral_tintKernel R (measurable_expW lam) hU, kfun_greenKernel hG hR hh]
  exact green_eq_res_add hκ R hlam hh x

variable (hd : 2 ≤ d) (hμ : IsKatoPB μ) {R : ℝ} (hR : 0 < R) (hG : HasGreenIdentity κ μ)

include hG in
theorem resKernel_apply_univ_le {lam : ℝ} (hlam : 0 ≤ lam) (x : Euc d) :
    tintKernel κ R (expW lam) x univ ≤ schurM hd hμ hR :=
  (isSchur_resKernel hG hR hlam (isSchur_greenKernel hd hμ hR)).row x

/-- **`G_λ^j [f] = [R_λ^j f]`** (Lemma L2A.7(b), iterated). -/
theorem resL2_pow_ae {lam : ℝ} (hlam : 0 ≤ lam) {f : Euc d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    {B : ℝ} (hB : ∀ y, f y ≤ B) (hf2 : MemLp (fun y => (f y : ℂ)) 2 (μ.restrict (ball 0 R))) (j : ℕ) :
    ((resL2 hd hμ hR hG hlam) ^ j) (hf2.toLp _) =ᵐ[μ.restrict (ball 0 R)]
      fun y => (((∫⁻ z, ENNReal.ofReal (f z) ∂((tintKernel κ R (expW lam)) ^ j) y)).toReal : ℂ) := by
  have hfE : Measurable fun z => ENNReal.ofReal (f z) := hf.ennreal_ofReal
  induction j with
  | zero =>
    filter_upwards [hf2.coeFn_toLp] with y hy
    rw [pow_zero, ContinuousLinearMap.one_apply, hy, lintegral_pow_zero _ hfE y, ENNReal.toReal_ofReal (hf0 y)]
  | succ j ih =>
    have hfin : ∀ y, ∫⁻ z, ENNReal.ofReal (f z) ∂((tintKernel κ R (expW lam)) ^ j) y ≠ ⊤ := by
      intro y
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal B * (schurM hd hμ hR : ℝ≥0∞) ^ j)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)) ?_
      calc ∫⁻ z, ENNReal.ofReal (f z) ∂((tintKernel κ R (expW lam)) ^ j) y
          ≤ ∫⁻ _z, ENNReal.ofReal B ∂((tintKernel κ R (expW lam)) ^ j) y :=
            lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hB z)
        _ = ENNReal.ofReal B * ((tintKernel κ R (expW lam)) ^ j) y univ := lintegral_const _
        _ ≤ ENNReal.ofReal B * (schurM hd hμ hR : ℝ≥0∞) ^ j := by
            gcongr
            exact kernel_pow_apply_univ_le (resKernel_apply_univ_le hd hμ hR hG hlam) j y
    have h1 := resL2_of_ae hd hμ hR hG hlam (hfE.lintegral_kernel) hfin ih
    filter_upwards [h1] with y hy
    rw [pow_succ', ContinuousLinearMap.mul_apply, hy, lintegral_pow_succ _ j hfE y]

/-- The positive operator `T g = g + λ U g`. -/
noncomputable def onePlusU (μ : Measure (Euc d)) [SFinite μ] (R lam : ℝ) (g : Euc d → ℝ≥0∞) (y : Euc d) : ℝ≥0∞ :=
  g y + ENNReal.ofReal lam * kfun (greenKernel μ R) g y

theorem measurable_onePlusU {lam : ℝ} {g : Euc d → ℝ≥0∞} (hg : Measurable g) :
    Measurable (onePlusU μ R lam g) :=
  hg.add ((measurable_kfun _ hg).const_mul _)

theorem measurable_iterate_onePlusU {lam : ℝ} (j : ℕ) {g : Euc d → ℝ≥0∞} (hg : Measurable g) :
    Measurable ((onePlusU μ R lam)^[j] g) := by
  induction j with
  | zero => exact hg
  | succ j ih => rw [Function.iterate_succ_apply']; exact measurable_onePlusU ih

include hd hμ hR in
theorem iterate_onePlusU_le {lam : ℝ} (j : ℕ) {g : Euc d → ℝ≥0∞} {C : ℝ≥0∞} (hgC : ∀ y, g y ≤ C) (y : Euc d) :
    (onePlusU μ R lam)^[j] g y ≤ C * (1 + ENNReal.ofReal lam * schurM hd hμ hR) ^ j := by
  induction j generalizing y with
  | zero => simpa using hgC y
  | succ j ih =>
    rw [Function.iterate_succ_apply', onePlusU]
    set C' := C * (1 + ENNReal.ofReal lam * schurM hd hμ hR) ^ j
    have h2 : kfun (greenKernel μ R) ((onePlusU μ R lam)^[j] g) y ≤ C' * schurM hd hμ hR := by
      calc kfun (greenKernel μ R) ((onePlusU μ R lam)^[j] g) y ≤ ∫⁻ _z, C' ∂greenKernel μ R y :=
            lintegral_mono fun z => ih z
        _ = C' * greenKernel μ R y univ := lintegral_const _
        _ ≤ C' * schurM hd hμ hR := by gcongr; exact (isSchur_greenKernel hd hμ hR).row y
    calc (onePlusU μ R lam)^[j] g y + ENNReal.ofReal lam * kfun (greenKernel μ R) ((onePlusU μ R lam)^[j] g) y
        ≤ C' + ENNReal.ofReal lam * (C' * schurM hd hμ hR) := add_le_add (ih y) (by gcongr)
      _ = C * (1 + ENNReal.ofReal lam * schurM hd hμ hR) ^ (j + 1) := by rw [pow_succ]; ring

/-- **`(1 + λG)^j [1_A] = [(I + λU)^j 1_A]`**. -/
theorem onePlus_pow_ae {lam : ℝ} (hlam : 0 ≤ lam) {A : Set (Euc d)} (hA : MeasurableSet A)
    (hνA : (μ.restrict (ball 0 R)) A ≠ ⊤) (j : ℕ) :
    ((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ j) (indicatorConstLp 2 hA hνA (1 : ℂ)) =ᵐ[μ.restrict (ball 0 R)]
      fun y => (((onePlusU μ R lam)^[j] (A.indicator 1) y).toReal : ℂ) := by
  have hmA : Measurable (A.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hA
  have hA1 : ∀ y, A.indicator (1 : Euc d → ℝ≥0∞) y ≤ 1 := fun y => by by_cases h : y ∈ A <;> simp [h]
  set c : ℝ≥0∞ := 1 + ENNReal.ofReal lam * schurM hd hμ hR
  have hc : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top⟩
  induction j with
  | zero =>
    simpa using indicatorConstLp_ae_eq_toReal (μ := μ) hA hνA
  | succ j ih =>
    have hm := measurable_iterate_onePlusU (μ := μ) (R := R) (lam := lam) j hmA
    have hfin : ∀ y, (onePlusU μ R lam)^[j] (A.indicator 1) y ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top (ENNReal.pow_lt_top hc.lt_top).ne
        ((iterate_onePlusU_le hd hμ hR j hA1 y).trans (le_of_eq (one_mul _)))
    have h2 := greenL2_of_ae hd hμ hR hm hfin ih
    filter_upwards [ih, h2, Lp.coeFn_add ((((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ j)) (indicatorConstLp 2 hA hνA 1))
      ((lam : ℂ) • greenL2 hd hμ hR (((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ j) (indicatorConstLp 2 hA hνA 1))),
      Lp.coeFn_smul (lam : ℂ) (greenL2 hd hμ hR (((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ j)
        (indicatorConstLp 2 hA hνA 1)))] with y e1 e2 e3 e4
    rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply, e3, Pi.add_apply, e4, Pi.smul_apply, e1, e2, Function.iterate_succ_apply',
      onePlusU]
    have hU : kfun (greenKernel μ R) ((onePlusU μ R lam)^[j] (A.indicator 1)) y ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := c ^ j * (schurM hd hμ hR : ℝ≥0∞))
        (ENNReal.mul_ne_top (ENNReal.pow_lt_top hc.lt_top).ne ENNReal.coe_ne_top) ?_
      calc kfun (greenKernel μ R) ((onePlusU μ R lam)^[j] (A.indicator 1)) y
          ≤ ∫⁻ _z, 1 * c ^ j ∂greenKernel μ R y := lintegral_mono fun z => iterate_onePlusU_le hd hμ hR j hA1 z
        _ = c ^ j * greenKernel μ R y univ := by rw [lintegral_const, one_mul]
        _ ≤ c ^ j * schurM hd hμ hR := by gcongr; exact (isSchur_greenKernel hd hμ hR).row y
    rw [ENNReal.toReal_add (hfin y) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hlam]
    simp only [kfun, smul_eq_mul]
    push_cast
    ring

include hd hμ hR hG in
/-- **The density of `V^{k+1}(x, ·)`**: `V^{k+1}(x, ·) ≤ U^{k+1}(x, ·) = G_R^{(k+1)}(x, ·) µ`, so it has a density
bounded by `sup G_R^{(k+1)}`. -/
theorem exists_density_resKernel_pow {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) {K : ℝ≥0∞}
    (hgK : ∀ x y, gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y ≤ K) (x : Euc d) :
    ∃ v : Euc d → ℝ≥0∞, Measurable v ∧ (∀ᵐ y ∂(μ.restrict (ball 0 R)), v y ≤ K) ∧
      ((tintKernel κ R (expW lam)) ^ (k + 1)) x = (μ.restrict (ball 0 R)).withDensity v := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  set ν := μ.restrict (ball (0 : Euc d) R)
  set Vk := ((tintKernel κ R (expW lam)) ^ (k + 1)) x
  have hUk : ∀ A, MeasurableSet A → ((greenKernel μ R) ^ (k + 1)) x A = ∫⁻ y in A, gIter ν (greenBall d R) k x y ∂ν := by
    intro A hA
    rw [← lintegral_indicator_one hA, lintegral_greenKernel_pow μ R k (measurable_one.indicator hA),
      ← lintegral_indicator hA]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A <;> simp [hy, ν]
  have hle : Vk ≤ ((greenKernel μ R) ^ (k + 1)) x :=
    pow_apply_le_of_le (fun y => Measure.le_intro fun A hA _ => resKernel_le hG hR hlam y hA) _ x
  have hfin : IsFiniteMeasure Vk := ⟨by
    refine lt_of_le_of_lt (kernel_pow_apply_univ_le (resKernel_apply_univ_le hd hμ hR hG hlam) _ x) ?_
    exact ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  have hac : Vk ≪ ν := Measure.AbsolutelyContinuous.mk fun A hA h0 => by
    refine le_antisymm ((hle A).trans ?_) bot_le
    rw [hUk A hA, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
  refine ⟨Vk.rnDeriv ν, Measure.measurable_rnDeriv _ _, ?_, (Measure.withDensity_rnDeriv_eq _ _ hac).symm⟩
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun A hA _ => ?_
  rw [Measure.setLIntegral_rnDeriv hac A]
  calc Vk A ≤ ((greenKernel μ R) ^ (k + 1)) x A := hle A
    _ = ∫⁻ y in A, gIter ν (greenBall d R) k x y ∂ν := hUk A hA
    _ ≤ ∫⁻ _y in A, K ∂ν := setLIntegral_mono measurable_const fun y _ => hgK x y

theorem setIntegral_toLp_toReal {ν : Measure (Euc d)} [IsFiniteMeasure ν] {a : Euc d → ℝ≥0∞}
    (ha : Measurable a) (ha2 : MemLp (fun y => ((a y).toReal : ℂ)) 2 ν) (hfin : ∀ᵐ y ∂ν, a y < ⊤)
    {B : Set (Euc d)} (_hB : MeasurableSet B) :
    ∫ y in B, (ha2.toLp _ : Euc d → ℂ) y ∂ν = (((∫⁻ y in B, a y ∂ν)).toReal : ℂ) := by
  rw [integral_congr_ae (ae_restrict_of_ae ha2.coeFn_toLp), integral_complex_ofReal,
    integral_toReal ha.aemeasurable (ae_restrict_of_ae hfin)]

theorem inner_greenL2_symm (a b : Lp ℂ 2 (μ.restrict (ball 0 R))) :
    ⟪greenL2 hd hμ hR a, b⟫_ℂ = ⟪a, greenL2 hd hμ hR b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    (ContinuousLinearMap.isSelfAdjoint_iff').1 (isSelfAdjoint_greenL2 hd hμ hR)]

/-- `1 + λG` is symmetric, hence so are its powers. -/
theorem inner_onePlus_pow_symm {lam : ℝ} (j : ℕ) (a b : Lp ℂ 2 (μ.restrict (ball 0 R))) :
    ⟪((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ j) a, b⟫_ℂ = ⟪a, ((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ j) b⟫_ℂ := by
  have h1 : ∀ a b : Lp ℂ 2 (μ.restrict (ball 0 R)),
      ⟪(1 + (lam : ℂ) • greenL2 hd hμ hR) a, b⟫_ℂ = ⟪a, (1 + (lam : ℂ) • greenL2 hd hμ hR) b⟫_ℂ := by
    intro a b
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_greenL2_symm hd hμ hR]
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, h1, ← ContinuousLinearMap.mul_apply, ← pow_succ', pow_succ]

include hG in
/-- **Step 2 of Proposition L2A.10**: `[g_x] = (1 + λG)^{k+1} [v_x]`. -/
theorem greenDensity_eq_onePlus_pow (hκ : IsMarkovPathFamily κ) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (hgK : ∀ x y, gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y ≤ K) (x : Euc d)
    {v : Euc d → ℝ≥0∞} (hv : Measurable v) (hvK : ∀ᵐ y ∂(μ.restrict (ball 0 R)), v y ≤ K)
    (hVv : ((tintKernel κ R (expW lam)) ^ (k + 1)) x = (μ.restrict (ball 0 R)).withDensity v)
    (hg2 : MemLp (fun y => ((gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y).toReal : ℂ)) 2
      (μ.restrict (ball 0 R)))
    (hv2 : MemLp (fun y => ((v y).toReal : ℂ)) 2 (μ.restrict (ball 0 R))) :
    hg2.toLp _ = ((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ (k + 1)) (hv2.toLp _) := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  have hgm : Measurable fun y => gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y :=
    (measurable_gIter _ (PCAF.measurable_greenBall R) k).comp (measurable_const.prodMk measurable_id)
  refine Lp.eq_of_forall_setIntegral_eq fun B hB => ?_
  have hνB : (μ.restrict (ball 0 R)) B ≠ ⊤ := measure_ne_top _ B
  have hmB : Measurable (B.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hB
  have hB1 : ∀ y, B.indicator (1 : Euc d → ℝ≥0∞) y ≤ 1 := fun y => by by_cases h : y ∈ B <;> simp [h]
  set c : ℝ≥0∞ := 1 + ENNReal.ofReal lam * schurM hd hμ hR
  have hc : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top⟩
  set T := (onePlusU μ R lam)^[k + 1] (B.indicator 1) with hTdef
  have hTm : Measurable T := measurable_iterate_onePlusU _ hmB
  have hTb : ∀ y, T y ≤ c ^ (k + 1) := fun y =>
    (iterate_onePlusU_le hd hμ hR (k + 1) hB1 y).trans (le_of_eq (one_mul _))
  have hT2 : MemLp (fun y => ((T y).toReal : ℂ)) 2 (μ.restrict (ball 0 R)) :=
    memLp_toReal_of_le hTm (ENNReal.pow_lt_top hc.lt_top).ne (Eventually.of_forall hTb)
  have hPe : ((1 + (lam : ℂ) • greenL2 hd hμ hR) ^ (k + 1)) (indicatorConstLp 2 hB hνB (1 : ℂ)) = hT2.toLp _ :=
    Lp.ext ((onePlus_pow_ae hd hμ hR hlam hB hνB (k + 1)).trans hT2.coeFn_toLp.symm)
  -- left side
  rw [setIntegral_toLp_toReal hgm hg2 (Eventually.of_forall fun y => (hgK x y).trans_lt hK.lt_top) hB]
  -- right side
  rw [← L2.inner_indicatorConstLp_one hB hνB, ← inner_onePlus_pow_symm hd hμ hR (k + 1), hPe,
    inner_toLp_toReal]
  congr 1
  -- the kernel computation
  have hiter := iterate_eq_iterate_of_resolvent (U := greenKernel μ R) (V := tintKernel κ R (expW lam))
    (c := ENNReal.ofReal lam) (fun h hh => kfun_greenKernel_eq hκ hG hR hlam hh) (k + 1) hmB
  have e1 := congrFun (iterate_const_mul_lintegral (greenKernel μ R) 1 hmB (k + 1)) x
  have e2 := congrFun (iterate_const_mul_lintegral (tintKernel κ R (expW lam)) 1 hTm (k + 1)) x
  have hU1 : (fun g x => 1 * kfun (greenKernel μ R) g x) = kfun (greenKernel μ R) := by
    funext g x; rw [one_mul]
  have hV1 : (fun g x => 1 * kfun (tintKernel κ R (expW lam)) g x) = kfun (tintKernel κ R (expW lam)) := by
    funext g x; rw [one_mul]
  rw [hU1] at e1
  rw [hV1] at e2
  simp only [one_pow, one_mul] at e1 e2
  have e1' : (kfun (greenKernel μ R))^[k + 1] (B.indicator 1) x = ∫⁻ y in B, gIter (μ.restrict (ball 0 R))
      (greenBall d R) k x y ∂(μ.restrict (ball 0 R)) := by
    rw [e1, lintegral_greenKernel_pow μ R k hmB x, ← lintegral_indicator hB]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B <;> simp [hy]
  have e2' : (kfun (tintKernel κ R (expW lam)))^[k + 1] T x = ∫⁻ y, T y * v y ∂(μ.restrict (ball 0 R)) := by
    rw [e2, hVv, lintegral_withDensity_eq_lintegral_mul _ hv hTm]
    exact lintegral_congr fun y => mul_comm _ _
  have key : ∫⁻ y in B, gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y ∂(μ.restrict (ball 0 R)) =
      ∫⁻ y, T y * v y ∂(μ.restrict (ball 0 R)) := by
    rw [← e1', ← e2', hiter]
    rfl
  rw [key]
  have hfinTv : ∀ᵐ y ∂(μ.restrict (ball 0 R)), T y * v y < ⊤ := hvK.mono fun y hy =>
    ENNReal.mul_lt_top ((hTb y).trans_lt (ENNReal.pow_lt_top hc.lt_top)) (hy.trans_lt hK.lt_top)
  have hTvm : AEMeasurable (fun y => T y * v y) (μ.restrict (ball 0 R)) := (hTm.mul hv).aemeasurable
  rw [← integral_toReal hTvm hfinTv]
  exact integral_congr_ae (Eventually.of_forall fun y => ENNReal.toReal_mul)

theorem inner_pow_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →L[ℂ] E)
    (hT : ∀ a b, ⟪T a, b⟫_ℂ = ⟪a, T b⟫_ℂ) (j : ℕ) (a b : E) : ⟪(T ^ j) a, b⟫_ℂ = ⟪a, (T ^ j) b⟫_ℂ := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, hT, ← ContinuousLinearMap.mul_apply, ← pow_succ', pow_succ]

/-- `W = (1 + λG)^{−1} = 1 − λG_λ`. -/
noncomputable def invOp {lam : ℝ} (hlam : 0 ≤ lam) :
    Lp ℂ 2 (μ.restrict (ball 0 R)) →L[ℂ] Lp ℂ 2 (μ.restrict (ball 0 R)) :=
  1 - (lam : ℂ) • resL2 hd hμ hR hG hlam

theorem invOp_spec (hκ : IsMarkovPathFamily κ) {lam : ℝ} (hlam : 0 ≤ lam) :
    invOp hd hμ hR hG hlam * (1 + (lam : ℂ) • greenL2 hd hμ hR) = 1 ∧
      (1 + (lam : ℂ) • greenL2 hd hμ hR) * invOp hd hμ hR hG hlam = 1 :=
  inv_one_add_greenL2 hd hμ hR hκ hG hlam

theorem inner_invOp_symm (hκ : IsMarkovPathFamily κ) {lam : ℝ} (hlam : 0 ≤ lam)
    (a b : Lp ℂ 2 (μ.restrict (ball 0 R))) :
    ⟪invOp hd hμ hR hG hlam a, b⟫_ℂ = ⟪a, invOp hd hμ hR hG hlam b⟫_ℂ := by
  obtain ⟨h1, h2⟩ := invOp_spec hd hμ hR hG hκ hlam
  set W := invOp hd hμ hR hG hlam
  set P := 1 + (lam : ℂ) • greenL2 hd hμ hR
  have hP := inner_onePlus_pow_symm hd hμ hR (lam := lam) 1
  simp only [pow_one] at hP
  calc ⟪W a, b⟫_ℂ = ⟪W a, (P * W) b⟫_ℂ := by rw [h2, ContinuousLinearMap.one_apply]
    _ = ⟪P (W a), W b⟫_ℂ := by rw [ContinuousLinearMap.mul_apply, hP]
    _ = ⟪a, W b⟫_ℂ := by rw [← ContinuousLinearMap.mul_apply, h2, ContinuousLinearMap.one_apply]

/-- `G_λ = W G = G W`. -/
theorem resL2_eq_invOp_mul (hκ : IsMarkovPathFamily κ) {lam : ℝ} (hlam : 0 ≤ lam) :
    resL2 hd hμ hR hG hlam = invOp hd hμ hR hG hlam * greenL2 hd hμ hR ∧
      resL2 hd hμ hR hG hlam = greenL2 hd hμ hR * invOp hd hμ hR hG hlam := by
  obtain ⟨h1, h2⟩ := invOp_spec hd hμ hR hG hκ hlam
  have e1 := greenL2_eq_add hd hμ hR hκ hG hlam
  have e2 := greenL2_eq_add' hd hμ hR hκ hG hlam
  set W := invOp hd hμ hR hG hlam
  set G := greenL2 hd hμ hR
  set V := resL2 hd hμ hR hG hlam
  constructor
  · have : G = (1 + (lam : ℂ) • G) * V := by
      rw [add_mul, one_mul, smul_mul_assoc]; exact e1
    calc V = (W * (1 + (lam : ℂ) • G)) * V := by rw [h1, one_mul]
      _ = W * G := by rw [mul_assoc, ← this]
  · have : G = V * (1 + (lam : ℂ) • G) := by
      rw [mul_add, mul_one, mul_smul_comm]; exact e2
    calc V = V * ((1 + (lam : ℂ) • G) * W) := by rw [h2, mul_one]
      _ = G * W := by rw [← mul_assoc, ← this]

omit [SFinite μ] in
theorem iterate_tint_eq (R : ℝ) {a : ℝ → ℝ≥0∞} (ha : Measurable a) (c : ℝ≥0∞) {f : Euc d → ℝ≥0∞}
    (hf : Measurable f) (j : ℕ) :
    (fun g x => c * tint κ R a g x)^[j] f = fun x => c ^ j * ∫⁻ y, f y ∂((tintKernel κ R a) ^ j) x := by
  induction j with
  | zero =>
    funext x
    simp only [Function.iterate_zero, id_eq]
    rw [lintegral_pow_zero _ hf, pow_zero, one_mul]
  | succ j ih =>
    funext x
    rw [Function.iterate_succ_apply', ih]
    have hm : Measurable fun x => c ^ j * ∫⁻ y, f y ∂((tintKernel κ R a) ^ j) x :=
      hf.lintegral_kernel.const_mul _
    rw [← lintegral_tintKernel R ha hm x, lintegral_const_mul _ hf.lintegral_kernel, lintegral_pow_succ _ j hf x]
    ring

include hG in
/-- **The point identity** (Steps 1–2 of Proposition L2A.10): with `m = i + k + 2`, `λ = m/s`,
`Re ∫ Γ_{m,λ}(t) P^R_t f(x) dt = Re ⟪[g_x], λ^m G^{i+1} W^m [f]⟫`. -/
theorem toReal_tint_gamma_eq (hκ : IsMarkovPathFamily κ) (x : Euc d) {s : ℝ} (hs : 0 < s) (k : ℕ) {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (hgK : ∀ x y, gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y ≤ K)
    (hg2 : MemLp (fun y => ((gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y).toReal : ℂ)) 2
      (μ.restrict (ball 0 R)))
    {f : Euc d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {B : ℝ} (hB : ∀ y, f y ≤ B)
    (hf2 : MemLp (fun y => (f y : ℂ)) 2 (μ.restrict (ball 0 R))) (i : ℕ) :
    (tint κ R (fun t => ENNReal.ofReal (gammaDens (i + k + 1) ((((i + k + 1 : ℕ) : ℝ) + 1) / s) t))
        (fun y => ENNReal.ofReal (f y)) x).toReal =
      (⟪hg2.toLp _, (((((i + (k + 1) + 1 : ℕ) : ℝ) / s) ^ (i + (k + 1) + 1) : ℝ) : ℂ) •
        ((greenL2 hd hμ hR) ^ (i + 1) *
          (invOp hd hμ hR hG (lam := ((i + (k + 1) + 1 : ℕ) : ℝ) / s) (div_nonneg (Nat.cast_nonneg _) hs.le)) ^
            (i + (k + 1) + 1)) (hf2.toLp _)⟫_ℂ).re := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  set m : ℕ := i + (k + 1) + 1 with hm
  set lam : ℝ := (m : ℝ) / s with hlamdef
  have hlam : 0 ≤ lam := div_nonneg (Nat.cast_nonneg _) hs.le
  have hlam' : (((i + k + 1 : ℕ) : ℝ) + 1) / s = lam := by rw [hlamdef, hm]; push_cast; ring
  have hfE : Measurable fun y => ENNReal.ofReal (f y) := hf.ennreal_ofReal
  set V := tintKernel κ R (expW lam) with hV
  set W := invOp hd hμ hR hG hlam with hW
  set G := greenL2 hd hμ hR with hGdef
  -- Step 1: the Gamma mixture is `λ^m ∫ f dV^m(x)`
  rw [hlam']
  have h1 := congrFun (iterate_res_eq hκ R hlam hfE (i + k + 1)) x
  rw [← h1, iterate_tint_eq R (measurable_expW lam) _ hfE, show i + k + 1 + 1 = m by omega]
  show (ENNReal.ofReal lam ^ m * ∫⁻ y, ENNReal.ofReal (f y) ∂(V ^ m) x).toReal = _
  -- Step 2: split `V^m = V^{i+1} ∘ V^{k+1}` and use the density of `V^{k+1}(x, ·)`
  set H : Euc d → ℝ≥0∞ := fun y => ∫⁻ z, ENNReal.ofReal (f z) ∂(V ^ (i + 1)) y with hHdef
  have hHm : Measurable H := hfE.lintegral_kernel
  have hsplit : ∫⁻ z, ENNReal.ofReal (f z) ∂(V ^ m) x = ∫⁻ y, H y ∂(V ^ (k + 1)) x := by
    rw [show m = (i + 1) + (k + 1) by omega]
    exact lintegral_pow_add V (i + 1) (k + 1) hfE x
  obtain ⟨v, hv, hvK, hVv⟩ := exists_density_resKernel_pow hd hμ hR hG hlam k hgK x
  rw [hsplit, hVv, lintegral_withDensity_eq_lintegral_mul _ hv hHm]
  simp only [Pi.mul_apply]
  -- bounds and `L²` classes
  set M := schurM hd hμ hR
  have hHb : ∀ y, H y ≤ ENNReal.ofReal B * (M : ℝ≥0∞) ^ (i + 1) := by
    intro y
    calc H y ≤ ∫⁻ _z, ENNReal.ofReal B ∂(V ^ (i + 1)) y := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hB z)
      _ = ENNReal.ofReal B * (V ^ (i + 1)) y univ := lintegral_const _
      _ ≤ ENNReal.ofReal B * (M : ℝ≥0∞) ^ (i + 1) := by
          gcongr; exact kernel_pow_apply_univ_le (resKernel_apply_univ_le hd hμ hR hG hlam) _ y
  have hHfin : ENNReal.ofReal B * (M : ℝ≥0∞) ^ (i + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne
  have hH2 : MemLp (fun y => ((H y).toReal : ℂ)) 2 (μ.restrict (ball 0 R)) :=
    memLp_toReal_of_le hHm hHfin (Eventually.of_forall hHb)
  have hv2 : MemLp (fun y => ((v y).toReal : ℂ)) 2 (μ.restrict (ball 0 R)) := memLp_toReal_of_le hv hK hvK
  have hHeq : ((resL2 hd hμ hR hG hlam) ^ (i + 1)) (hf2.toLp _) = hH2.toLp _ :=
    Lp.ext ((resL2_pow_ae hd hμ hR hG hlam hf hf0 hB hf2 (i + 1)).trans hH2.coeFn_toLp.symm)
  have hgeq := greenDensity_eq_onePlus_pow hd hμ hR hG hκ hlam k hK hgK x hv hvK hVv hg2 hv2
  obtain ⟨hWP, hPW⟩ := invOp_spec hd hμ hR hG hκ hlam
  have hcommWP : Commute W (1 + (lam : ℂ) • G) := by
    show W * (1 + (lam : ℂ) • G) = (1 + (lam : ℂ) • G) * W
    rw [hWP, hPW]
  have hveq : hv2.toLp _ = (W ^ (k + 1)) (hg2.toLp _) := by
    rw [hgeq, ← ContinuousLinearMap.mul_apply, ← hcommWP.mul_pow, hWP, one_pow, ContinuousLinearMap.one_apply]
  obtain ⟨hR1, hR2⟩ := resL2_eq_invOp_mul hd hμ hR hG hκ hlam
  have hcommWG : Commute W G := by
    show W * G = G * W
    rw [← hR1, ← hR2]
  have hop : W ^ (k + 1) * (resL2 hd hμ hR hG hlam) ^ (i + 1) = G ^ (i + 1) * W ^ m := by
    rw [hR1, hcommWG.mul_pow, ← mul_assoc, ← pow_add, show k + 1 + (i + 1) = m by omega]
    exact (hcommWG.pow_pow m (i + 1)).eq.symm ▸ rfl
  -- the left side as an inner product
  have hfinvH : ∀ᵐ y ∂(μ.restrict (ball 0 R)), v y * H y < ⊤ := hvK.mono fun y hy =>
    ENNReal.mul_lt_top (hy.trans_lt hK.lt_top) ((hHb y).trans_lt hHfin.lt_top)
  have hvHm : AEMeasurable (fun y => v y * H y) (μ.restrict (ball 0 R)) := (hv.mul hHm).aemeasurable
  have hX : (∫⁻ y, v y * H y ∂(μ.restrict (ball 0 R))).toReal =
      (⟪hv2.toLp _, hH2.toLp _⟫_ℂ).re := by
    rw [inner_toLp_toReal, Complex.ofReal_re, ← integral_toReal hvHm hfinvH]
    exact integral_congr_ae (Eventually.of_forall fun y => ENNReal.toReal_mul)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hlam, hX, hveq, ← hHeq,
    inner_pow_symm W (inner_invOp_symm hd hμ hR hG hκ hlam), ← ContinuousLinearMap.mul_apply, hop,
    inner_smul_right, Complex.re_ofReal_mul]

include hd hμ hR hG in
/-- **Step 3 of Proposition L2A.10**: there is `q ∈ L²(ν; ℂ)` (namely `Ψ_s(G)[g_x]`) with
`P^R_s f(x) = Re ⟪q, [f]⟫` for every continuous `f ≥ 0` vanishing off `B(0,R)`. -/
theorem exists_killed_density_L2 (hκ : IsMarkovPathFamily κ) (x : Euc d) {s : ℝ} (hs : 0 < s) :
    ∃ q : Lp ℂ 2 (μ.restrict (ball 0 R)), ∀ f : Euc d → ℝ, Continuous f → (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ ball (0 : Euc d) R → f y = 0) → ∀ B : ℝ, (∀ y, |f y| ≤ B) →
      ∀ hf2 : MemLp (fun y => (f y : ℂ)) 2 (μ.restrict (ball 0 R)),
        ∫ p, kv R f s p ∂κ x = (⟪q, hf2.toLp _⟫_ℂ).re := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  obtain ⟨k, K, hK, hgK⟩ := exists_gIter_le hd hμ hR
  have hgm : Measurable fun y => gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y :=
    (measurable_gIter _ (PCAF.measurable_greenBall R) k).comp (measurable_const.prodMk measurable_id)
  have hg2 : MemLp (fun y => ((gIter (μ.restrict (ball 0 R)) (greenBall d R) k x y).toReal : ℂ)) 2
      (μ.restrict (ball 0 R)) := memLp_toReal_of_le hgm hK (Eventually.of_forall fun y => hgK x y)
  have hWm : ∀ m : ℕ, 0 ≤ (m : ℝ) / s := fun m => div_nonneg (Nat.cast_nonneg m) hs.le
  obtain ⟨Q, hQ, hlim⟩ := exists_tendsto_resolvent_approx (isSelfAdjoint_greenL2 hd hμ hR)
    (fun lam hlam => ⟨invOp hd hμ hR hG hlam.le, invOp_spec hd hμ hR hG hκ hlam.le⟩) hs (k + 1)
    (fun m => invOp hd hμ hR hG (hWm m)) (fun m => invOp_spec hd hμ hR hG hκ (hWm m))
  refine ⟨Q (hg2.toLp _), fun f hf hf0 hfD B hB hf2 => ?_⟩
  have hB' : ∀ y, f y ≤ B := fun y => (le_abs_self _).trans (hB y)
  -- left side: Gamma mixtures
  have hL := (tendsto_tint_gammaDens (κ := κ) hf hf0 hfD hB x hs).comp
    (tendsto_add_atTop_nat (k + 1))
  -- right side: the operator approximation applied to `[f]`, paired with `[g_x]`
  have happ := ((ContinuousLinearMap.apply ℂ (Lp ℂ 2 (μ.restrict (ball 0 R))) (hf2.toLp _)).continuous.tendsto
    Q).comp hlim
  have hR' := (Complex.continuous_re.tendsto _).comp
    ((tendsto_const_nhds (x := hg2.toLp _)).inner happ)
  have heq : ∀ i : ℕ, ((fun n : ℕ => (tint κ R (fun t => ENNReal.ofReal (gammaDens n ((n + 1) / s) t))
      (fun y => ENNReal.ofReal (f y)) x).toReal) ∘ fun a => a + (k + 1)) i =
      (Complex.re ∘ fun i => ⟪hg2.toLp _, (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (μ.restrict (ball 0 R)))
        (hf2.toLp _) ∘ fun i : ℕ => (((((i + (k + 1) + 1 : ℕ) : ℝ) / s) ^ (i + (k + 1) + 1) : ℝ) : ℂ) •
          (greenL2 hd hμ hR ^ (i + 1) * invOp hd hμ hR hG (hWm (i + (k + 1) + 1)) ^ (i + (k + 1) + 1))) i⟫_ℂ) i := by
    intro i
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply]
    have := toReal_tint_gamma_eq hd hμ hR hG hκ x hs k hK hgK hg2 hf.measurable hf0 hB' hf2 i
    rw [show i + (k + 1) = i + k + 1 by omega] at this ⊢
    exact this
  have hlim2 := tendsto_nhds_unique (hL.congr heq) hR'
  simp only [ContinuousLinearMap.apply_apply] at hlim2
  rw [hlim2, ← ContinuousLinearMap.adjoint_inner_left, (ContinuousLinearMap.isSelfAdjoint_iff').1 hQ]

include hd hμ hR hG in
/-- **Proposition L2A.10** (absolute continuity of the killed law): `P^R_s(x, ·) ≪ µ|_{B(0,R)}` for every `x` and `s > 0`
(Step 4: the finite measures `P^R_s(x, ·) + (Re q)⁻ µ` and `(Re q)⁺ µ` agree on continuous functions). -/
theorem killedLaw_absolutelyContinuous (hκ : IsMarkovPathFamily κ) (x : Euc d) {s : ℝ} (hs : 0 < s) :
    killedLaw κ R s.toNNReal x ≪ μ.restrict (ball 0 R) := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  obtain ⟨q, hq⟩ := exists_killed_density_L2 hd hμ hR hG hκ x hs
  set r : Euc d → ℝ := fun y => (q y).re with hrdef
  have hr : Integrable r (μ.restrict (ball 0 R)) := ((Lp.memLp q).integrable (by norm_num)).re
  have hrm : Measurable r := Complex.measurable_re.comp (Lp.stronglyMeasurable q).measurable
  have hrp : Integrable (fun y => max (r y) 0) (μ.restrict (ball 0 R)) := hr.pos_part
  have hrn : Integrable (fun y => max (-r y) 0) (μ.restrict (ball 0 R)) := hr.neg_part
  have hfin1 : IsFiniteMeasure ((μ.restrict (ball 0 R)).withDensity fun y => ENNReal.ofReal (-r y)) :=
    isFiniteMeasure_withDensity_ofReal hr.neg.2
  set ν1 := killedLaw κ R s.toNNReal x + (μ.restrict (ball 0 R)).withDensity fun y => ENNReal.ofReal (-r y)
  set ν2 := (μ.restrict (ball 0 R)).withDensity fun y => ENNReal.ofReal (r y)
  have hball : (μ.restrict (ball 0 R)) (ball (0 : Euc d) R)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_ball.compl, compl_inter_self, measure_empty]
  have hν1 : ν1 (ball (0 : Euc d) R)ᶜ = 0 := by
    rw [Measure.add_apply, killedLaw_compl_ball, zero_add]
    exact withDensity_absolutelyContinuous _ _ hball
  have hν2 : ν2 (ball (0 : Euc d) R)ᶜ = 0 := withDensity_absolutelyContinuous _ _ hball
  have hd1 : 1 ≤ d := by omega
  have key : ∀ F : Euc d →ᵇ ℝ≥0, ∫⁻ y, (F y : ℝ≥0∞) ∂ν1 = ∫⁻ y, (F y : ℝ≥0∞) ∂ν2 := by
    intro F
    rw [← iSup_lintegral_cutoff hd1 F hν1, ← iSup_lintegral_cutoff hd1 F hν2]
    congr 1
    funext j
    set f : Euc d → ℝ := fun y => (F y : ℝ) * PCAF.gApprox (ball 0 R) j y with hfdef
    have hfc : Continuous f :=
      (NNReal.continuous_coe.comp (BoundedContinuousFunction.continuous F)).mul (PCAF.continuous_gApprox _ j)
    have hf0 : ∀ y, 0 ≤ f y := fun y => mul_nonneg (NNReal.coe_nonneg _) (PCAF.gApprox_nonneg _ j y)
    have hfD : ∀ y, y ∉ ball (0 : Euc d) R → f y = 0 := fun y hy => by
      simp only [hfdef, gApprox_eq_zero_of_not_mem j hy, mul_zero]
    set CF : ℝ := (nndist F 0 : ℝ) with hCF
    have hfB : ∀ y, |f y| ≤ CF := fun y => by
      rw [abs_of_nonneg (hf0 y)]
      calc f y ≤ (F y : ℝ) * 1 := mul_le_mul_of_nonneg_left (gApprox_le_one _ j y) (NNReal.coe_nonneg _)
        _ = (F y : ℝ) := mul_one _
        _ ≤ CF := NNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound F y)
    have hf2 : MemLp (fun y => (f y : ℂ)) 2 (μ.restrict (ball 0 R)) :=
      MemLp.of_bound (Complex.measurable_ofReal.comp hfc.measurable).aestronglyMeasurable CF
        (Eventually.of_forall fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hfB y)
    have h3 := hq f hfc hf0 hfD CF hfB hf2
    rw [re_inner_toLp_real q hfB hf2] at h3
    -- the three nonnegative real integrals
    have hb : ∀ {g : Euc d → ℝ}, Integrable g (μ.restrict (ball 0 R)) →
        Integrable (fun y => f y * g y) (μ.restrict (ball 0 R)) := fun hg =>
      hg.bdd_mul (c := CF) hfc.aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hfB y)
    have hpos : ∀ g : Euc d → ℝ, Integrable g (μ.restrict (ball 0 R)) →
        ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (g y) ∂(μ.restrict (ball 0 R)) =
          ENNReal.ofReal (∫ y, f y * max (g y) 0 ∂(μ.restrict (ball 0 R))) := by
      intro g hg
      rw [ofReal_integral_eq_lintegral_ofReal (hb hg.pos_part)
        (Eventually.of_forall fun y => mul_nonneg (hf0 y) (le_max_right _ _))]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (hf0 y)]
      rcases le_total (g y) 0 with h | h
      · rw [max_eq_right h, mul_zero, ENNReal.ofReal_zero]
        exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hf0 y) h)
      · rw [max_eq_left h]
    have hfm : Measurable fun y => ENNReal.ofReal (f y) := hfc.measurable.ennreal_ofReal
    show ∫⁻ y, ENNReal.ofReal (f y) ∂ν1 = ∫⁻ y, ENNReal.ofReal (f y) ∂ν2
    have hnm : Measurable fun y => ENNReal.ofReal (-r y) := hrm.neg.ennreal_ofReal
    have hpm : Measurable fun y => ENNReal.ofReal (r y) := hrm.ennreal_ofReal
    rw [lintegral_add_measure, lintegral_killedLaw R _ x hfm,
      lintegral_withDensity_eq_lintegral_mul _ hnm hfm,
      lintegral_withDensity_eq_lintegral_mul _ hpm hfm]
    simp only [Pi.mul_apply]
    have c1 : ∫⁻ y, ENNReal.ofReal (-r y) * ENNReal.ofReal (f y) ∂(μ.restrict (ball 0 R)) =
        ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (-r y) ∂(μ.restrict (ball 0 R)) :=
      lintegral_congr fun y => mul_comm _ _
    have c2 : ∫⁻ y, ENNReal.ofReal (r y) * ENNReal.ofReal (f y) ∂(μ.restrict (ball 0 R)) =
        ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (r y) ∂(μ.restrict (ball 0 R)) :=
      lintegral_congr fun y => mul_comm _ _
    rw [c1, c2, hpos (fun y => -r y) hr.neg, hpos _ hr, ksg_ofReal_eq hfc.measurable hf0 hfB s x]
    have hkv0 : 0 ≤ ∫ p, kv R f s p ∂κ x := integral_nonneg fun p => by unfold kv; split_ifs <;> simp [hf0]
    have hA0 : 0 ≤ ∫ y, f y * max (-r y) 0 ∂(μ.restrict (ball 0 R)) :=
      integral_nonneg fun y => mul_nonneg (hf0 y) (le_max_right _ _)
    rw [← ENNReal.ofReal_add hkv0 hA0, h3]
    congr 1
    have e : ∀ y, (q y).re * f y + f y * max (-r y) 0 = f y * max (r y) 0 := by
      intro y
      simp only [hrdef]
      rcases le_total (q y).re 0 with h | h
      · rw [max_eq_left (by linarith), max_eq_right h]; ring
      · rw [max_eq_right (by linarith), max_eq_left h]; ring
    have hi1 : Integrable (fun y => (q y).re * f y) (μ.restrict (ball 0 R)) :=
      (hb hr).congr (Eventually.of_forall fun y => mul_comm _ _)
    have hi2 : Integrable (fun y => f y * max (-r y) 0) (μ.restrict (ball 0 R)) := hb hr.neg.pos_part
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall e)
  have heq : ν1 = ν2 := ext_of_forall_lintegral_eq_of_IsFiniteMeasure key
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have h2 : ν2 N = 0 := withDensity_absolutelyContinuous _ _ h0
  rw [← heq] at h2
  have h1 : killedLaw κ R s.toNNReal x N ≤ ν1 N := by rw [Measure.add_apply]; exact le_self_add
  exact le_antisymm (h1.trans h2.le) bot_le

end Setting

end LBMHigherDim.Spectral
