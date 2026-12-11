import LBMHigherDim.ConeLBM.Palm.Reduce
import LBMHigherDim.GMC.Path.All
import LBMHigherDim.GMC.Kernel

/-!
# The volume Campbell formula and the translation invariance of `𝕃` (blueprint L6, Lemma L6.13 (a)–(c))

For a measurable, locally finite GMC functional `𝔐` that agrees a.s. with the canonical GMC on the normalized LGF
(`𝔐 H = Ψ_α(H)`, blueprint Lemma L6.5 (b) with `φ = 0`) and scales exactly under constants (`𝔐(f + c) = e^{αc} 𝔐 f`,
Lemma L6.4 (c)):

* `lintegral_cov_rooted` — **Proposition L1.13 (4)** for `𝔐` (LBM-PGMC's `PathGMCInput.rooted`, every subcritical `γ` by
  `pathGMCInput_all`): `E ∫ F(H, z) 𝔐_H(dz) = ∫ w_α(z) E F(H + αK(z,·), z) dz`;
* `lintegral_lMeasure_formula_cov` — **Lemma L6.13 (a)**: `∫𝕃_f(df) ∫𝔐_f(dz) Φ(f, z) = ∫dz ∫𝕃(df₁) Φ(f₁ − α log|· − z|, z)`
  (GMCTilings' `lintegral_lMeasure_formula`, there for `d ≥ 3`, `α² + 2 < d`);
* `map_lMeasure_affineComp_cov` — **Lemma L6.13 (c)**: `𝕃` is translation invariant (GMCTilings'
  `map_lMeasure_affineComp`), with GMCTilings' `map_lgfFlat_affineComp` (Lemma L6.13 (b), every `d ≥ 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne
open HigherDimLFPP (Rd)
open GMCTilings (kappaSphere)

variable {d : ℕ}

/-- `x ↦ ∫ f(x, z) 𝔐_x(dz)` is measurable for a measurable family of locally finite measures on `ℝ^d`. -/
theorem measurable_lintegral_locFin {X : Type*} [MeasurableSpace X] {𝔐 : X → Measure (Euc d)} (hm : Measurable 𝔐)
    (hlf : ∀ x, IsLocallyFiniteMeasure (𝔐 x)) {f : X × Euc d → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x => ∫⁻ z, f (x, z) ∂𝔐 x := by
  set K : Kernel X (Euc d) := ⟨𝔐, hm⟩ with hKdef
  have hK : ∀ n : ℕ, IsSFiniteKernel (K.restrict (measurableSet_closedBall (x := (0 : Euc d)) (ε := n))) := fun n =>
    isSFiniteKernel_of_ne_top _ fun x => by
      rw [Kernel.restrict_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      have := hlf x
      exact (isCompact_closedBall _ _).measure_lt_top.ne
  have e : ∀ x, ∫⁻ z, f (x, z) ∂𝔐 x =
      ⨆ n : ℕ, ∫⁻ z, f (x, z) ∂(K.restrict (measurableSet_closedBall (x := (0 : Euc d)) (ε := n)) x) := by
    intro x
    have hfx : Measurable fun z => f (x, z) := hf.comp measurable_prodMk_left
    have e1 : ∀ n : ℕ, ∫⁻ z, f (x, z) ∂(K.restrict (measurableSet_closedBall (x := (0 : Euc d)) (ε := n)) x) =
        ∫⁻ z, (closedBall (0 : Euc d) n).indicator (fun z => f (x, z)) z ∂𝔐 x := by
      intro n
      rw [Kernel.restrict_apply, lintegral_indicator measurableSet_closedBall]
      rfl
    simp_rw [e1]
    rw [← lintegral_iSup (fun n => hfx.indicator measurableSet_closedBall)]
    · refine lintegral_congr fun z => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      refine le_antisymm ?_ (iSup_le fun m => indicator_le_self _ _ _)
      refine le_iSup_of_le n ?_
      rw [indicator_of_mem (by simpa using hn)]
    · intro a b hab z
      exact indicator_le_indicator_of_subset (closedBall_subset_closedBall (by exact_mod_cast hab))
        (fun _ => zero_le) z
  simp_rw [e]
  exact Measurable.iSup fun n => hf.lintegral_kernel_prod_right'

/-- `w_α = q_α` (GMCTilings' `qDens`): `e^{α²(κ_d + g)} = e^{α²κ_d − α² F₁}`. -/
theorem gmcWeight_eq_qDens (α : ℝ) (z : Rd d) : gmcWeight d α z = GMCTilings.Normalizer.qDens α z := by
  simp only [gmcWeight, GMCTilings.Normalizer.qDens, sphLog_eq_neg_sphPot]
  congr 1
  ring

variable {α : ℝ} {𝔐 : DistRd d → Measure (Euc d)}

/-- **Proposition L1.13 (4) for `𝔐`**: the rooted formula, from `PathGMCInput.rooted` and `𝔐 H = Ψ_α(H)` a.s. -/
theorem lintegral_cov_rooted (hPG : PathGMCInput d α) (hID : ∀ᵐ H ∂normLGFLaw d, 𝔐 H = canonGMC α H)
    {F : DistRd d → Euc d → ℝ≥0∞} (hF : Measurable fun p : DistRd d × Euc d => F p.1 p.2) :
    ∫⁻ g, ∫⁻ z, F g z ∂𝔐 g ∂normLGFLaw d =
      ∫⁻ z, ENNReal.ofReal (GMCTilings.Normalizer.qDens α z) *
        ∫⁻ g, F (g + GMCTilings.Normalizer.insF α z) z ∂normLGFLaw d := by
  have e1 : ∫⁻ g, ∫⁻ z, F g z ∂𝔐 g ∂normLGFLaw d = ∫⁻ g, ∫⁻ z, F g z ∂canonGMC α g ∂normLGFLaw d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hID] with H hH
    rw [hH]
  rw [e1, hPG.rooted (F := fun p : DistRd d × Rd d => F p.1 p.2) hF]
  simp_rw [gmcWeight_eq_qDens]

/-- **Lemma L6.13 (a)** for `𝔐`: under `ℒ(dg) 𝔐_g(dz)`, the pair `(g + α log|· − z|, z)` has the law `𝕃 ⊗ dz`
(GMCTilings' `lintegral_lMeasure_formula`, with `lintegral_cov_rooted` for its `lintegral_insertion_univ`). -/
theorem lintegral_lMeasure_formula_cov (hd : 2 ≤ d) (h𝔐 : IsCovGMC 𝔐) (hPG : PathGMCInput d α)
    (hID : ∀ᵐ H ∂normLGFLaw d, 𝔐 H = canonGMC α H)
    (hconst : ∀ (f : DistRd d) (c : ℝ), 𝔐 (addConst f c) = ENNReal.ofReal (Real.exp (α * c)) • 𝔐 f)
    {Φ : DistRd d × Euc d → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ g, ∫⁻ z, Φ (g, z) ∂𝔐 g ∂lgfFlat d =
      ∫⁻ z, ∫⁻ g₁, Φ (g₁ + logD α z, z) ∂lMeasure d α ∂(volume : Measure (Euc d)) := by
  have hd1 : 1 ≤ d := by omega
  have hprob := (normLGFLaw_spec d hd).1
  have hmΦk : Measurable fun g : DistRd d => ∫⁻ z, Φ (g, z) ∂𝔐 g := measurable_lintegral_locFin h𝔐.measurable h𝔐.locFin hΦ
  -- the joint integrand
  have hJ0 : Measurable fun q : (ℝ × Euc d) × DistRd d => addConst (q.2 + ellD d α + logD α q.1.2) q.1.1 :=
    Measurable.addConst (measurable_add_logD_comp hd1 α (measurable_add_ellD.comp measurable_snd)
      (measurable_snd.comp measurable_fst)) (measurable_fst.comp measurable_fst)
  have hA : Measurable fun q : (ℝ × Euc d) × DistRd d => Φ (addConst (q.2 + ellD d α + logD α q.1.2) q.1.1, q.1.2) :=
    hΦ.comp (hJ0.prodMk (measurable_snd.comp measurable_fst))
  set A : ℝ → Euc d → ℝ≥0∞ := fun c z => ∫⁻ H, Φ (addConst (H + ellD d α + logD α z) c, z) ∂normLGFLaw d with hAdef
  have hAm : Measurable fun p : ℝ × Euc d => A p.1 p.2 := hA.lintegral_prod_right'
  set b : Euc d → ℝ := fun z => α * (kappaSphere d - sphPot d z) with hb
  have hbm : Measurable b := (continuous_const.mul (continuous_const.sub (continuous_sphPot hd))).measurable
  -- the left side at a fixed `c`
  have hL : ∀ c : ℝ, ∫⁻ H, ∫⁻ z, Φ (addConst H c, z) ∂𝔐 (addConst H c) ∂normLGFLaw d =
      ∫⁻ z, ENNReal.ofReal (Real.exp (α * (c + b z))) * A (c + b z) z := by
    intro c
    have hm1 : Measurable fun p : DistRd d × Euc d => Φ (addConst p.1 c, p.2) :=
      hΦ.comp ((Measurable.addConst measurable_fst measurable_const).prodMk measurable_snd)
    have hmk : Measurable fun H : DistRd d => ∫⁻ z, Φ (addConst H c, z) ∂𝔐 H :=
      measurable_lintegral_locFin h𝔐.measurable h𝔐.locFin hm1
    have h1 : ∫⁻ H, ∫⁻ z, Φ (addConst H c, z) ∂𝔐 (addConst H c) ∂normLGFLaw d =
        ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ H, ∫⁻ z, Φ (addConst H c, z) ∂𝔐 H ∂normLGFLaw d := by
      rw [← lintegral_const_mul _ hmk]
      refine lintegral_congr fun H => ?_
      rw [hconst, lintegral_smul_measure, smul_eq_mul]
    have hF' : Measurable fun p : DistRd d × Euc d => (fun g z => Φ (addConst g c, z)) p.1 p.2 := hm1
    rw [h1, lintegral_cov_rooted hPG hID hF', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    have e1 : ∀ H : DistRd d, addConst (H + GMCTilings.Normalizer.insF α z) c =
        addConst (H + ellD d α + logD α z) (c + b z) := fun H => by
      rw [add_insF_eq hd, addConst_addConst, add_comm (b z) c]
    simp_rw [e1]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, GMCTilings.Normalizer.qDens, ← Real.exp_add]
    congr 3
    simp only [hb]
    ring
  rw [lintegral_lgfFlat hd hmΦk]
  simp_rw [hL]
  have hG : Measurable fun p : ℝ × Euc d => ENNReal.ofReal (Real.exp (α * (p.1 + b p.2))) * A (p.1 + b p.2) p.2 := by
    have hmv : Measurable fun p : ℝ × Euc d => (p.1 + b p.2, p.2) :=
      (measurable_fst.add (hbm.comp measurable_snd)).prodMk measurable_snd
    exact (by fun_prop : Measurable fun p : ℝ × Euc d => ENNReal.ofReal (Real.exp (α * (p.1 + b p.2)))) |>.mul
      (hAm.comp hmv)
  rw [lintegral_lintegral_swap (f := fun (c : ℝ) (z : Euc d) => ENNReal.ofReal (Real.exp (α * (c + b z))) * A (c + b z) z)
    hG.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hF1 : Measurable fun g : DistRd d => Φ (g + logD α z, z) :=
    hΦ.comp ((measurable_add_logD_comp hd1 α measurable_id measurable_const).prodMk measurable_const)
  rw [lintegral_lMeasure hd hF1]
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun c' : ℝ => ENNReal.ofReal (Real.exp (α * c')) * A c' z) (b z)
  rw [hshift]
  refine lintegral_congr fun c => ?_
  simp only [hAdef]
  simp_rw [addConst_add_logD]

/-- **Lemma L6.13 (c)**: `𝕃` is translation invariant, every `d ≥ 2` and every `α` for which a functional `𝔐` as above
exists (GMCTilings' `map_lMeasure_affineComp`, there for `d ≥ 3`, `α² + 2 < d`). -/
theorem map_lMeasure_affineComp_cov (hd : 2 ≤ d) (h𝔐 : IsCovGMC 𝔐) (hPG : PathGMCInput d α)
    (hID : ∀ᵐ H ∂normLGFLaw d, 𝔐 H = canonGMC α H)
    (hconst : ∀ (f : DistRd d) (c : ℝ), 𝔐 (addConst f c) = ENNReal.ofReal (Real.exp (α * c)) • 𝔐 f) (y : Euc d) :
    (lMeasure d α).map (affineComp 1 y) = lMeasure d α := by
  have hd1 : 1 ≤ d := by omega
  have hτ : Measurable (affineComp (d := d) 1 y) := measurable_affineComp 1 y
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hτ hE]
  set B : Set (Euc d) := ball 0 1 with hB
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  have hindB : Measurable (B.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hBm
  have hindE : Measurable (E.indicator (1 : DistRd d → ℝ≥0∞)) := measurable_one.indicator hE
  have hS := measurable_subD (d := d) hd1 α
  set Φ₁ : DistRd d × Euc d → ℝ≥0∞ := fun p => B.indicator 1 p.2 * E.indicator 1 (affineComp 1 y (subD α p.1 p.2))
    with hΦ₁
  set Φ₂ : DistRd d × Euc d → ℝ≥0∞ := fun p => B.indicator 1 (p.2 + y) * E.indicator 1 (subD α p.1 p.2) with hΦ₂
  have hΦ₁m : Measurable Φ₁ := (hindB.comp measurable_snd).mul (hindE.comp (hτ.comp hS))
  have hΦ₂m : Measurable Φ₂ := (hindB.comp (measurable_snd.add_const y)).mul (hindE.comp hS)
  have hR1 : ∫⁻ z, ∫⁻ g₁, Φ₁ (g₁ + logD α z, z) ∂lMeasure d α ∂(volume : Measure (Euc d)) =
      volume B * lMeasure d α (affineComp 1 y ⁻¹' E) := by
    have e : ∀ z : Euc d, ∫⁻ g₁, Φ₁ (g₁ + logD α z, z) ∂lMeasure d α =
        B.indicator 1 z * lMeasure d α (affineComp 1 y ⁻¹' E) := by
      intro z
      simp only [hΦ₁, subD_add_logD]
      rw [lintegral_const_mul' _ _ (by by_cases hz : z ∈ B <;> simp [hz]), ← lintegral_indicator_one (hτ hE)]
      rfl
    simp_rw [e]
    rw [lintegral_mul_const _ hindB, lintegral_indicator_one hBm]
  have hR2 : ∫⁻ z, ∫⁻ g₁, Φ₂ (g₁ + logD α z, z) ∂lMeasure d α ∂(volume : Measure (Euc d)) = volume B * lMeasure d α E := by
    have e : ∀ z : Euc d, ∫⁻ g₁, Φ₂ (g₁ + logD α z, z) ∂lMeasure d α = B.indicator 1 (z + y) * lMeasure d α E := by
      intro z
      simp only [hΦ₂, subD_add_logD]
      rw [lintegral_const_mul' _ _ (by by_cases hz : z + y ∈ B <;> simp [hz]), lintegral_indicator_one hE]
    simp_rw [e]
    have hm3 : Measurable fun z : Euc d => B.indicator (1 : Euc d → ℝ≥0∞) (z + y) := hindB.comp (measurable_id.add_const y)
    rw [lintegral_mul_const _ hm3, lintegral_add_right_eq_self (μ := (volume : Measure (Euc d))) (B.indicator 1) y,
      lintegral_indicator_one hBm]
  have hk₂ : Measurable fun g : DistRd d => ∫⁻ z, Φ₂ (g, z) ∂𝔐 g :=
    measurable_lintegral_locFin h𝔐.measurable h𝔐.locFin hΦ₂m
  have hLeft : ∫⁻ g, ∫⁻ z, Φ₂ (g, z) ∂𝔐 g ∂lgfFlat d = ∫⁻ g, ∫⁻ z, Φ₁ (g, z) ∂𝔐 g ∂lgfFlat d := by
    conv_lhs => rw [← map_lgfFlat_affineComp hd y]
    rw [lintegral_map hk₂ hτ]
    refine lintegral_congr fun g => ?_
    have hsec : Measurable fun z : Euc d => Φ₂ (affineComp 1 y g, z) := meas_sec hΦ₂m _
    rw [h𝔐.transl g y, transR, lintegral_map hsec (by fun_prop : Measurable fun z : Euc d => z - y)]
    refine lintegral_congr fun z => ?_
    simp only [hΦ₁, hΦ₂, sub_add_cancel]
    rw [affineComp_subD hd1]
  have hmass := (lintegral_lMeasure_formula_cov hd h𝔐 hPG hID hconst hΦ₂m).symm.trans
    (hLeft.trans (lintegral_lMeasure_formula_cov hd h𝔐 hPG hID hconst hΦ₁m))
  rw [hR1, hR2] at hmass
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  exact ((ENNReal.mul_right_inj hB0 hBt).1 hmass).symm

end LBMHigherDim
