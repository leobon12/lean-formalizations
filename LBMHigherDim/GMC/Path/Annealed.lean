import LBMHigherDim.GMC.Path.Campbell
import LBMHigherDim.PCAF.Unconditional
import LBMHigherDim.PCAF.HeatTime
import LBMHigherDim.Brownian.PCAFFacts

/-!
# The per-path first moment of the LBM clock (blueprint L1, Prop L1.14 (b)), from the annealed first moment

For the localized weights `c^b_{n,R}(t) = 1_{(0,n+1]}(t) χ_R(b_t)` (`locWeight`; `χ_R` = GMCTilings' `cutoffBall d R`):
* `lintegral_liminfApprox_le`: for EVERY path, `E liminf_k ∫ c dA^{2^{-k}}_g ≤ ∫_{t>0} c(t) w_α(b_t) dt` (Fatou);
* `lintegral_lintegral_liminfApprox`: annealed over `b ∼ P_x`, equality holds — Revuz formula of the Kato PCAF (PCAF's
  `kato_isStrictPCAF`) for a.e. field, the first moment `E Ψ_α(g)(dy) = w_α(y) dy`, and the Brownian marginals
  (`bm_map_eval_eq`);
* hence **`ae_isGoodPath`**: for every start `x`, `P_x`-a.e. path is good (`IsGoodPath`): the clock exists for a.e. field and
  the per-path first moment `E F_g(n) = ∫_0^n w_α(b_t) dt` holds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ}

/-- The localized weight `c^b_{n,R}(t) = 1_{(0,n+1]}(t) χ_R(b_t)`. -/
noncomputable def locWeight (n R : ℕ) (b : BrownianPath d) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Ioc (0 : ℝ) (n + 1)).indicator (fun s => GMCTilings.cutoffBall d R (b s.toNNReal)) t)

theorem locWeight_le_one (n R : ℕ) (b : BrownianPath d) (t : ℝ) : locWeight n R b t ≤ 1 := by
  unfold locWeight
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases ht : t ∈ Ioc (0 : ℝ) (n + 1)
  · rw [indicator_of_mem ht]
    exact ((GMCTilings.exists_cutoffBall d R).choose_spec.2.2.2.2 _).2
  · rw [indicator_of_notMem ht]
    exact zero_le_one

theorem locWeight_eq_zero (n R : ℕ) (b : BrownianPath d) {t : ℝ} (ht : (n : ℝ) + 1 < t) : locWeight n R b t = 0 := by
  unfold locWeight
  rw [indicator_of_notMem (fun h => absurd h.2 (not_le.2 ht)), ENNReal.ofReal_zero]

theorem measurable_locWeight_joint (n R : ℕ) :
    Measurable fun p : BrownianPath d × ℝ => locWeight n R p.1 p.2 := by
  have h1 : Measurable fun p : BrownianPath d × ℝ => GMCTilings.cutoffBall d R (p.1 p.2.toNNReal) :=
    (GMCTilings.continuous_cutoffBall R).measurable.comp
      (GMCTilings.measurable_comp_toNNReal measurable_fst measurable_snd)
  have e : (fun p : BrownianPath d × ℝ => locWeight n R p.1 p.2) = fun p =>
      ENNReal.ofReal ({p : BrownianPath d × ℝ | p.2 ∈ Ioc (0 : ℝ) (n + 1)}.indicator
        (fun p => GMCTilings.cutoffBall d R (p.1 p.2.toNNReal)) p) := by
    funext p
    simp only [locWeight, indicator, mem_ofPred_eq]
  rw [e]
  exact (h1.indicator (measurableSet_Ioc.preimage measurable_snd)).ennreal_ofReal

theorem measurable_locWeight (n R : ℕ) (b : BrownianPath d) : Measurable (locWeight n R b) :=
  (measurable_locWeight_joint n R).comp (measurable_const.prodMk measurable_id)

/-- The mollifier along the path, jointly in the path, the point and the time. -/
theorem measurable_pathMoll_comp {ε : ℝ} (hε : 0 < ε) {Y : Type*} [MeasurableSpace Y] {B : Y → BrownianPath d}
    {T : Y → ℝ} {Z : Y → Rd d} (hB : Measurable B) (hT : Measurable T) (hZ : Measurable Z) :
    Measurable fun q => pathMoll ε (B q) (Z q) (T q) := by
  have e : (fun q => pathMoll ε (B q) (Z q) (T q)) = fun q =>
      ENNReal.ofReal ((ε ^ d)⁻¹ * GMCTilings.rhoM d (ε⁻¹ • (B q (T q).toNNReal - Z q))) := by
    funext q
    rw [pathMoll, GMCTilings.mollTest_apply_eq hε]
  rw [e]
  have h1 : Measurable fun q => B q (T q).toNNReal := GMCTilings.measurable_comp_toNNReal hB hT
  exact ((continuous_const.mul GMCTilings.continuous_rhoM).measurable.comp
    ((h1.sub hZ).const_smul ε⁻¹)).ennreal_ofReal

theorem measurable_locWeight_comp (n R : ℕ) {Y : Type*} [MeasurableSpace Y] {B : Y → BrownianPath d} {T : Y → ℝ}
    (hB : Measurable B) (hT : Measurable T) : Measurable fun q => locWeight n R (B q) (T q) := by
  have h1 : Measurable fun q => GMCTilings.cutoffBall d R (B q (T q).toNNReal) :=
    (GMCTilings.continuous_cutoffBall R).measurable.comp (GMCTilings.measurable_comp_toNNReal hB hT)
  have e : (fun q => locWeight n R (B q) (T q)) = fun q =>
      ENNReal.ofReal ({q | T q ∈ Ioc (0 : ℝ) (n + 1)}.indicator
        (fun q => GMCTilings.cutoffBall d R (B q (T q).toNNReal)) q) := by
    funext q
    simp only [locWeight, indicator, mem_ofPred_eq]
  rw [e]
  exact (h1.indicator (measurableSet_Ioc.preimage hT)).ennreal_ofReal

/-- `y ↦ ∫ H(y, z) Ψ_α(φ y)(dz)` is measurable for measurable `φ`, `H`. -/
theorem measurable_lintegral_canonGMC_comp (hd : 2 ≤ d) (α : ℝ) {Y : Type*} [MeasurableSpace Y] {φ : Y → DistRd d}
    (hφ : Measurable φ) {H : Y × Rd d → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun y => ∫⁻ z, H (y, z) ∂(canonGMC α (φ y)) := by
  have hk := hH.lintegral_kernel_prod_right' (κ := (canonKer (d := d) α).comap φ hφ)
  simpa only [Kernel.comap_apply, canonKer_apply hd] using hk

/-- `y ↦ X_k(G y, B y) = ∫ c^{B y}_{n,R} dA^{2^{-k}}_{G y}` is measurable. -/
theorem measurable_approxInt_comp (hd : 2 ≤ d) (n R k : ℕ) {Y : Type*} [MeasurableSpace Y] {G : Y → DistRd d}
    {B : Y → BrownianPath d} (hG : Measurable G) (hB : Measurable B) :
    Measurable fun y => approxInt α (B y) (locWeight n R (B y)) k (G y) := by
  have hε : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have e : (fun y => approxInt α (B y) (locWeight n R (B y)) k (G y)) = fun y =>
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, pathMoll ((1 / 2) ^ k) (B y) z t * locWeight n R (B y) t ∂(canonGMC α (G y)) := by
    funext y
    have := isLocallyFiniteMeasure_canonGMC hd α (G y)
    exact lintegral_clockMeasure_clockApprox_eq _ hε (B y) (measurable_locWeight n R (B y))
  rw [e]
  have hP : Measurable fun q : (Y × ℝ) × Rd d => pathMoll ((1 / 2) ^ k) (B q.1.1) q.2 q.1.2 :=
    measurable_pathMoll_comp hε (hB.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst)
      measurable_snd
  have hL : Measurable fun q : (Y × ℝ) × Rd d => locWeight n R (B q.1.1) q.1.2 :=
    measurable_locWeight_comp n R (hB.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst)
  have hK : Measurable fun q : Y × ℝ =>
      ∫⁻ z, pathMoll ((1 / 2) ^ k) (B q.1) z q.2 * locWeight n R (B q.1) q.2 ∂(canonGMC α (G q.1)) :=
    measurable_lintegral_canonGMC_comp hd α (hG.comp measurable_fst) (hP.mul hL)
  exact hK.lintegral_prod_right'

/-- `Ỹ(g, b) = liminf_k X_k(g, b)`. -/
noncomputable def liminfApprox (α : ℝ) (n R : ℕ) (g : DistRd d) (b : BrownianPath d) : ℝ≥0∞ :=
  liminf (fun k => approxInt α b (locWeight n R b) k g) atTop

theorem measurable_liminfApprox_comp (hd : 2 ≤ d) (n R : ℕ) {Y : Type*} [MeasurableSpace Y] {G : Y → DistRd d}
    {B : Y → BrownianPath d} (hG : Measurable G) (hB : Measurable B) :
    Measurable fun y => liminfApprox α n R (G y) (B y) :=
  Measurable.liminf fun k => measurable_approxInt_comp hd n R k hG hB

/-- **Fatou along every path.** -/
theorem lintegral_liminfApprox_le (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (n R : ℕ) (b : BrownianPath d) :
    ∫⁻ g, liminfApprox α n R g b ∂(normLGFLaw d) ≤
      ∫⁻ t in Ioi (0 : ℝ), locWeight n R b t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) := by
  have hlim := tendsto_lintegral_approxInt hd hin hfm b (measurable_locWeight n R b) ENNReal.one_ne_top
    (locWeight_le_one n R b) (fun t ht => locWeight_eq_zero n R b ht) (G := fun _ => 1) measurable_const
    (continuous_rootDens_one hd α) (fun y => by rw [rootDens_one hd]; exact ENNReal.ofReal_ne_top)
  simp only [one_mul, rootDens_one hd] at hlim
  calc ∫⁻ g, liminfApprox α n R g b ∂(normLGFLaw d)
      ≤ liminf (fun k => ∫⁻ g, approxInt α b (locWeight n R b) k g ∂(normLGFLaw d)) atTop :=
        lintegral_liminf_le fun k => measurable_approxInt hd b (measurable_locWeight n R b) k
    _ = _ := hlim.liminf_eq

/-! ### The Revuz side -/

theorem locWeight_eq (n R : ℕ) (b : BrownianPath d) (t : ℝ) :
    locWeight n R b t = (Ioc (0 : ℝ) (n + 1)).indicator 1 t *
      ENNReal.ofReal (GMCTilings.cutoffBall d R (b t.toNNReal)) := by
  unfold locWeight
  by_cases ht : t ∈ Ioc (0 : ℝ) (n + 1)
  · rw [indicator_of_mem ht, indicator_of_mem ht, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, ENNReal.ofReal_zero]

/-- On `Λ`, `Ỹ(g, b)` is the integral of `c^b_{n,R}` against the LBM clock. -/
theorem liminfApprox_eq_clockInt (hd : 2 ≤ d) (n R : ℕ) {g : DistRd d} {b : BrownianPath d}
    (hb : GMCTilings.ClockExists (canonGMC α g) b) :
    liminfApprox α n R g b = clockInt α b (locWeight n R b) g := by
  have := isLocallyFiniteMeasure_canonGMC hd α g
  have ht := PCAF.tendsto_lintegral_clockMeasure hb
    (c := fun s => GMCTilings.cutoffBall d R (b s.toNNReal))
    ((GMCTilings.continuous_cutoffBall R).comp (b.continuous.comp continuous_real_toNNReal))
    (fun s => ((GMCTilings.exists_cutoffBall d R).choose_spec.2.2.2.2 _).1) (lo := 0) (hi := n + 1) (by positivity)
  exact ht.liminf_eq

theorem measurable_cutoff_ofReal (R : ℕ) : Measurable fun y : Rd d => ENNReal.ofReal (GMCTilings.cutoffBall d R y) :=
  (GMCTilings.continuous_cutoffBall R).measurable.ennreal_ofReal

/-- **The Revuz side for one Kato field**: `E_x Ỹ(g, ·) = ∫_{t>0} 1_{(0,n+1]}(t) ∫ χ_R(y) p_t(x,y) Ψ_α(g)(dy) dt`. -/
theorem lintegral_bm_liminfApprox (hd : 2 ≤ d) (n R : ℕ) (x : Euc d) {g : DistRd d}
    (hKg : IsKatoPB (canonGMC α g)) :
    ∫⁻ b, liminfApprox α n R g b ∂(bm x) = ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) (n + 1)).indicator 1 t *
      ∫⁻ y, ENNReal.ofReal (GMCTilings.cutoffBall d R y) * ENNReal.ofReal (heat t x y) ∂(canonGMC α g) := by
  have hCE := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hKg x
  have hRev := (kato_isStrictPCAF hd hKg).2.1 x ((Ioc (0 : ℝ) (n + 1)).indicator 1)
    (fun y => ENNReal.ofReal (GMCTilings.cutoffBall d R y)) (measurable_one.indicator measurableSet_Ioc)
    (measurable_cutoff_ofReal R)
  rw [← hRev]
  refine lintegral_congr_ae (hCE.mono fun b hb => ?_)
  rw [liminfApprox_eq_clockInt hd n R hb, clockInt]
  exact lintegral_congr fun t => locWeight_eq n R b t

/-- The Brownian marginal at a positive time: `E_x F(B_t) = ∫ p_t(x,y) F(y) dy`. -/
theorem lintegral_bm_eval (x : Euc d) {t : ℝ} (ht : 0 < t) {F : Rd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ b, F (b t.toNNReal) ∂(bm x) = ∫⁻ y, ENNReal.ofReal (heat t x y) * F y := by
  have ht' : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have hev : Measurable fun b : BrownianPath d => b t.toNNReal :=
    GMCTilings.measurable_comp_toNNReal measurable_id measurable_const
  rw [← lintegral_map hF hev, bm_map_eval_eq x ht', lintegral_withDensity_eq_lintegral_mul _ _ hF,
    Real.coe_toNNReal _ ht.le]
  · rfl
  · exact ((PCAF.measurable_heat_uncurry x).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal

/-- **The annealed first moment**: `E_x E Ỹ = E_x ∫_{t>0} c^B_{n,R}(t) w_α(B_t) dt`. -/
theorem lintegral_lintegral_liminfApprox (hd : 2 ≤ d) (hfm : CanonFirstMoment d α)
    (hK : ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (canonGMC α g)) (n R : ℕ) (x : Euc d) :
    ∫⁻ b, ∫⁻ g, liminfApprox α n R g b ∂(normLGFLaw d) ∂(bm x) =
      ∫⁻ b, (∫⁻ t in Ioi (0 : ℝ), locWeight n R b t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal))) ∂(bm x) := by
  have := (normLGFLaw_spec d hd).1
  set η : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) (n + 1)).indicator 1 with hη
  set f : Rd d → ℝ≥0∞ := fun y => ENNReal.ofReal (GMCTilings.cutoffBall d R y) with hf
  have hfm' : Measurable f := measurable_cutoff_ofReal R
  have hwm : Measurable fun y : Rd d => ENNReal.ofReal (gmcWeight d α y) := (measurable_gmcWeight d α).ennreal_ofReal
  have hhm : Measurable fun q : ℝ × Rd d => ENNReal.ofReal (heat q.1 x q.2) :=
    (PCAF.measurable_heat_uncurry x).ennreal_ofReal
  -- the left side
  have hL : ∫⁻ b, ∫⁻ g, liminfApprox α n R g b ∂(normLGFLaw d) ∂(bm x) =
      ∫⁻ t in Ioi (0 : ℝ), η t * ∫⁻ y, f y * ENNReal.ofReal (heat t x y) * ENNReal.ofReal (gmcWeight d α y) := by
    have hm : Measurable (Function.uncurry fun (b : BrownianPath d) (g : DistRd d) => liminfApprox α n R g b) :=
      measurable_liminfApprox_comp hd n R measurable_snd measurable_fst
    rw [lintegral_lintegral_swap hm.aemeasurable, lintegral_congr_ae (hK.mono fun g hg => lintegral_bm_liminfApprox hd n R x hg)]
    have hK2 : Measurable fun p : DistRd d × ℝ => η p.2 *
        ∫⁻ y, f y * ENNReal.ofReal (heat p.2 x y) ∂(canonGMC α p.1) :=
      ((measurable_one.indicator measurableSet_Ioc).comp measurable_snd).mul
        (measurable_lintegral_canonGMC_param hd α ((hfm'.comp measurable_snd).mul
          (hhm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    rw [lintegral_lintegral_swap hK2.aemeasurable]
    refine lintegral_congr fun t => ?_
    have hFt : Measurable fun y : Rd d => f y * ENNReal.ofReal (heat t x y) :=
      hfm'.mul (hhm.comp (measurable_const.prodMk measurable_id))
    have hM : Measurable fun g : DistRd d => ∫⁻ y, f y * ENNReal.ofReal (heat t x y) ∂(canonGMC α g) :=
      measurable_lintegral_canonGMC_comp hd α measurable_id (hFt.comp measurable_snd)
    calc _ = η t * ∫⁻ g, ∫⁻ y, f y * ENNReal.ofReal (heat t x y) ∂(canonGMC α g) ∂(normLGFLaw d) :=
          lintegral_const_mul _ hM
      _ = _ := by rw [lintegral_lintegral_canonGMC hfm hFt]
  -- the right side
  have hR : ∫⁻ b, (∫⁻ t in Ioi (0 : ℝ), locWeight n R b t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal))) ∂(bm x) =
      ∫⁻ t in Ioi (0 : ℝ), η t * ∫⁻ y, f y * ENNReal.ofReal (heat t x y) * ENNReal.ofReal (gmcWeight d α y) := by
    have hJ : Measurable fun p : BrownianPath d × ℝ => locWeight n R p.1 p.2 *
        ENNReal.ofReal (gmcWeight d α (p.1 p.2.toNNReal)) :=
      (measurable_locWeight_comp n R measurable_fst measurable_snd).mul
        (hwm.comp (GMCTilings.measurable_comp_toNNReal measurable_fst measurable_snd))
    rw [lintegral_lintegral_swap hJ.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp_rw [locWeight_eq, mul_assoc]
    have hG' : Measurable fun b : BrownianPath d => ENNReal.ofReal (GMCTilings.cutoffBall d R (b t.toNNReal)) *
        ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) :=
      (hfm'.mul hwm).comp (GMCTilings.measurable_comp_toNNReal measurable_id measurable_const)
    have hE := lintegral_bm_eval x ht (F := fun y => ENNReal.ofReal (GMCTilings.cutoffBall d R y) *
      ENNReal.ofReal (gmcWeight d α y)) (hfm'.mul hwm)
    rw [lintegral_const_mul _ hG', hE]
    congr 1
    refine lintegral_congr fun y => ?_
    ring
  rw [hL, hR]

/-! ### Good paths -/

/-- The localized integral is bounded uniformly in the path. -/
theorem lintegral_locWeight_le (hd : 2 ≤ d) (α : ℝ) (n R : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ b : BrownianPath d,
      ∫⁻ t in Ioi (0 : ℝ), locWeight n R b t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) ≤ B := by
  obtain ⟨B, hB, hBw⟩ := exists_bound_closedBall (continuous_ofReal_gmcWeight hd α) (fun _ => ENNReal.ofReal_ne_top)
    ((R : ℝ) + 1)
  have hspec := (GMCTilings.exists_cutoffBall d R).choose_spec
  refine ⟨B * volume (Ioc (0 : ℝ) (n + 1)), ENNReal.mul_ne_top hB measure_Ioc_lt_top.ne, fun b => ?_⟩
  rw [← lintegral_indicator_const measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun t => ?_
  · by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, locWeight_eq]
      by_cases ht' : t ∈ Ioc (0 : ℝ) (n + 1)
      · rw [indicator_of_mem ht', indicator_of_mem ht', Pi.one_apply, one_mul]
        by_cases hχ : GMCTilings.cutoffBall d R (b t.toNNReal) = 0
        · rw [hχ, ENNReal.ofReal_zero, zero_mul]; exact zero_le
        · have hin : b t.toNNReal ∈ ball (0 : Rd d) ((R : ℝ) + 1) :=
            hspec.2.2.1 (subset_tsupport _ hχ)
          calc ENNReal.ofReal (GMCTilings.cutoffBall d R (b t.toNNReal)) * ENNReal.ofReal (gmcWeight d α (b t.toNNReal))
              ≤ 1 * B := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hspec.2.2.2.2 _).2)
                (hBw _ (ball_subset_closedBall hin))
            _ = B := one_mul B
      · rw [indicator_of_notMem ht', zero_mul, zero_mul]; exact zero_le
    · rw [indicator_of_notMem ht]; exact zero_le

/-- **A good path**: the LBM clock exists for a.e. field, and the per-path first moment `E F_g(n+1) = ∫_0^{n+1} w_α(b_t) dt`
holds for every `n` (Prop L1.14 (b)). -/
structure IsGoodPath (α : ℝ) (b : BrownianPath d) : Prop where
  clockExists : ∀ᵐ g ∂(normLGFLaw d), GMCTilings.ClockExists (canonGMC α g) b
  firstMoment : ∀ n : ℕ, ∫⁻ g, clockInt α b ((Ioc (0 : ℝ) (n + 1)).indicator 1) g ∂(normLGFLaw d) =
    ∫⁻ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) (n + 1)).indicator 1 t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal))

/-- For `R` above the path's sup on `[0, n+1]`, the localized weight is the indicator of `(0, n+1]`. -/
theorem locWeight_eq_indicator (n R : ℕ) (b : BrownianPath d)
    (hR : ∀ t : ℝ, t ≤ n + 1 → ‖b t.toNNReal‖ ≤ R) (t : ℝ) :
    locWeight n R b t = (Ioc (0 : ℝ) (n + 1)).indicator 1 t := by
  rw [locWeight_eq]
  by_cases ht : t ∈ Ioc (0 : ℝ) (n + 1)
  · have h1 : GMCTilings.cutoffBall d R (b t.toNNReal) = 1 :=
      (GMCTilings.exists_cutoffBall d R).choose_spec.2.2.2.1 _
        (by rw [mem_closedBall, dist_zero_right]; exact hR t ht.2)
    rw [indicator_of_mem ht, Pi.one_apply, one_mul, h1, ENNReal.ofReal_one]
  · rw [indicator_of_notMem ht, zero_mul]

/-- **`P_x`-almost every path is good** (Prop L1.14 (b), per path), for every start `x`. -/
theorem ae_isGoodPath (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (hK : ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (canonGMC α g)) (x : Euc d) : ∀ᵐ b ∂(bm x), IsGoodPath α b := by
  have := (normLGFLaw_spec d hd).1
  -- (1) the clock exists
  have hE : MeasurableSet {p : DistRd d × BrownianPath d | GMCTilings.ClockExists (canonGMC α p.1) p.2} :=
    measurableSet_clockExists_param (M := canonGMC α) (measurable_canonGMC' α)
      (fun g => isLocallyFiniteMeasure_canonGMC hd α g)
  have h1 : ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ b ∂(bm x), GMCTilings.ClockExists (canonGMC α g) b :=
    hK.mono fun g hg => PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hg x
  have h1' : ∀ᵐ b ∂(bm x), ∀ᵐ g ∂(normLGFLaw d), GMCTilings.ClockExists (canonGMC α g) b :=
    (Measure.ae_ae_comm hE).1 h1
  -- (2) the localized first moments
  have h2 : ∀ n R : ℕ, ∀ᵐ b ∂(bm x), ∫⁻ g, liminfApprox α n R g b ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), locWeight n R b t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) := by
    intro n R
    obtain ⟨B, hB, hBb⟩ := lintegral_locWeight_le hd α n R
    have hVm : Measurable fun b : BrownianPath d =>
        ∫⁻ t in Ioi (0 : ℝ), locWeight n R b t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) :=
      ((measurable_locWeight_comp n R measurable_fst measurable_snd).mul
        ((measurable_gmcWeight d α).ennreal_ofReal.comp
          (GMCTilings.measurable_comp_toNNReal measurable_fst measurable_snd))).lintegral_prod_right'
    have hann := lintegral_lintegral_liminfApprox hd hfm hK n R x
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun b => lintegral_liminfApprox_le hd hin hfm n R b) ?_
      hVm.aemeasurable hann.ge
    rw [hann]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (measure_ne_top (bm x) univ)) ?_
    calc _ ≤ ∫⁻ _, B ∂(bm x) := lintegral_mono fun b => hBb b
      _ = B * (bm x) univ := lintegral_const B
  have h2' : ∀ᵐ b ∂(bm x), ∀ n R : ℕ, ∫⁻ g, liminfApprox α n R g b ∂(normLGFLaw d) =
      ∫⁻ t in Ioi (0 : ℝ), locWeight n R b t * ENNReal.ofReal (gmcWeight d α (b t.toNNReal)) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro R
    exact h2 n R
  filter_upwards [h1', h2'] with b hb1 hb2
  refine ⟨hb1, fun n => ?_⟩
  obtain ⟨R₀, -, hR₀⟩ := exists_norm_path_le b ((n : ℝ) + 1)
  set R : ℕ := ⌈R₀⌉₊
  have hR : ∀ t : ℝ, t ≤ n + 1 → ‖b t.toNNReal‖ ≤ R := fun t ht => (hR₀ t ht).trans (Nat.le_ceil _)
  have hw : locWeight n R b = (Ioc (0 : ℝ) (n + 1)).indicator 1 := funext (locWeight_eq_indicator n R b hR)
  have e1 : ∀ᵐ g ∂(normLGFLaw d), clockInt α b ((Ioc (0 : ℝ) (n + 1)).indicator 1) g = liminfApprox α n R g b :=
    hb1.mono fun g hg => by rw [liminfApprox_eq_clockInt hd n R hg, hw]
  rw [lintegral_congr_ae e1, hb2 n R, hw]

end LBMHigherDim
