import LBMHigherDim.GMC.Moments.DoobLq
import LBMHigherDim.GMC.Moments.FieldFacts
import LBMHigherDim.GMC.L2Phase
import LBMHigherDim.GMC.Moments.Remaining

/-!
# Lemma A.2 uniformly over the Gram–Schmidt approximations (blueprint L1, Lemma A.2, Proposition L1.10; GMC-6)

* `ae_ballBound_of_majorant`: the grid Borel–Cantelli argument of Lemma A.2 for a monotone set function `F ω`
  (e.g. `sup_n µ_{(n)}`), from `q`-th moment bounds of measurable majorants of `F ω (B(l,ρ))`;
* `GSClosureInput d α`: the closed-martingale identity `µ_{(n)}(f) = E[µ(f) | ℱ_n]` (Proposition L1.10), proved in the
  `L²` phase (`gsClosureInput_of_sq_lt`, from GMC2's `IsCovField.wickGMC_L2`);
* **`ballBoundGS`**: MOM's statement `BallBoundGS d α` from `GSClosureInput d α` and MOM's named input, via Doob's
  `L^q` inequality (`lintegral_iSup_rpow_le_of_condExp`) and Prop L1.18.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **The grid Borel–Cantelli argument of Lemma A.2** for a monotone set function: if every `F ω (B(l,ρ))`
(`‖l‖ ≤ R + 1`, `ρ ≤ 1/2`) has a measurable majorant with `E G^q ≤ K ρ^ξ`, `ξ − qa − d > 0`, and `F ω (B(0,R+1)) < ∞`
a.s., then a.s. `F ω (B(x,r)) ≤ C r^a` for all `‖x‖ ≤ R`, `r ∈ (0,1]`. -/
theorem ae_ballBound_of_majorant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Set (Rd d) → ℝ≥0∞} (hFmono : ∀ ω, Monotone (F ω)) {q a K ξ : ℝ} (hq0 : 0 < q) (ha : 0 ≤ a)
    (hK0 : 0 ≤ K) (hη : 0 < ξ - q * a - d) (R : ℕ)
    (hmom : ∀ l : Rd d, ‖l‖ ≤ (R : ℝ) + 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∃ G : Ω → ℝ≥0∞, AEMeasurable G P ∧
      (∀ ω, F ω (ball l ρ) ≤ G ω) ∧ ∫⁻ ω, G ω ^ q ∂P ≤ ENNReal.ofReal (K * ρ ^ ξ))
    (hfin : ∀ᵐ ω ∂P, F ω (ball 0 ((R : ℝ) + 1)) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∃ Cω : ℝ, ∀ x : Rd d, ‖x‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → F ω (ball x r) ≤ ENNReal.ofReal (Cω * r ^ a) := by
  set τ : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ (m + 2)
  set ρ : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ (m + 1)
  have hτ0 : ∀ m, 0 < τ m := fun m => by positivity
  have hτ1 : ∀ m, τ m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hρ0 : ∀ m, 0 < ρ m := fun m => by positivity
  have hρ1 : ∀ m, ρ m ≤ 1 / 2 := fun m => by
    simp only [ρ, pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hρτ : ∀ m, ρ m = 2 * τ m := fun m => by simp only [ρ, τ, pow_succ]; ring
  have hgrid := fun m => GMCTilings.exists_grid d (hτ0 m) (hτ1 m) (Nat.cast_nonneg R)
  choose S hScard hSnorm hScover using hgrid
  have hSR : ∀ m, ∀ l ∈ S m, ‖l‖ ≤ (R : ℝ) + 1 := fun m l hl => (hSnorm m l hl).trans (by linarith [hτ1 m])
  set A : ℕ → Set Ω := fun m => ⋃ l ∈ S m, {ω | ENNReal.ofReal (ρ m ^ a) < F ω (ball l (ρ m))}
  set η := ξ - q * a - d
  set Cst := GMCTilings.cGrid d R * 2 ^ d * K
  have hcG : 0 ≤ GMCTilings.cGrid d R := by unfold GMCTilings.cGrid; positivity
  have hA : ∀ m, P (A m) ≤ ENNReal.ofReal (Cst * ((1 / 2 : ℝ) ^ η) ^ (m + 1)) := by
    intro m
    refine (measure_biUnion_finset_le (S m) _).trans ?_
    have hl : ∀ l ∈ S m, P {ω | ENNReal.ofReal (ρ m ^ a) < F ω (ball l (ρ m))} ≤
        ENNReal.ofReal (K * ρ m ^ (ξ - q * a)) := by
      intro l hl
      obtain ⟨G, hGm, hGF, hGmom⟩ := hmom l (hSR m l hl) (ρ m) (hρ0 m) (hρ1 m)
      have hε0 : ENNReal.ofReal (ρ m ^ a) ^ q ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]; simp; positivity
      have hεtop : ENNReal.ofReal (ρ m ^ a) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
      calc P {ω | ENNReal.ofReal (ρ m ^ a) < F ω (ball l (ρ m))}
          ≤ P {ω | ENNReal.ofReal (ρ m ^ a) ^ q ≤ G ω ^ q} :=
            measure_mono fun ω h => ENNReal.rpow_le_rpow ((le_of_lt h).trans (hGF ω)) hq0.le
        _ ≤ (∫⁻ ω, G ω ^ q ∂P) / ENNReal.ofReal (ρ m ^ a) ^ q :=
            meas_ge_le_lintegral_div (hGm.pow_const q) hε0 hεtop
        _ ≤ ENNReal.ofReal (K * ρ m ^ ξ) / ENNReal.ofReal (ρ m ^ a) ^ q := by gcongr
        _ = ENNReal.ofReal (K * ρ m ^ (ξ - q * a)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            rw [← Real.rpow_mul (hρ0 m).le, mul_div_assoc, ← Real.rpow_sub (hρ0 m), mul_comm a q]
    calc ∑ l ∈ S m, P {ω | ENNReal.ofReal (ρ m ^ a) < F ω (ball l (ρ m))}
        ≤ ∑ _l ∈ S m, ENNReal.ofReal (K * ρ m ^ (ξ - q * a)) := Finset.sum_le_sum hl
      _ = ENNReal.ofReal ((S m).card * (K * ρ m ^ (ξ - q * a))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (GMCTilings.cGrid d R * (τ m)⁻¹ ^ d * (K * ρ m ^ (ξ - q * a))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hScard m) (by positivity))
      _ = ENNReal.ofReal (Cst * ((1 / 2 : ℝ) ^ η) ^ (m + 1)) := by
          congr 1
          have hτρ : τ m = ρ m / 2 := by rw [hρτ m]; ring
          have e1 : (τ m)⁻¹ ^ d = 2 ^ d * (ρ m) ^ (-(d : ℝ)) := by
            calc (τ m)⁻¹ ^ d = (2 * (ρ m)⁻¹) ^ d := by rw [hτρ, inv_div, div_eq_mul_inv]
              _ = 2 ^ d * (ρ m ^ d)⁻¹ := by rw [mul_pow, inv_pow]
              _ = 2 ^ d * (ρ m) ^ (-(d : ℝ)) := by rw [Real.rpow_neg (hρ0 m).le, Real.rpow_natCast]
          have e2 : ((1 / 2 : ℝ) ^ η) ^ (m + 1) = (ρ m) ^ η := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
          rw [e1, e2]
          simp only [Cst, η]
          have := Real.rpow_add (hρ0 m) (-(d : ℝ)) (ξ - q * a)
          rw [show ξ - q * a - d = -(d : ℝ) + (ξ - q * a) by ring, this]
          ring
  have hη' : (1 / 2 : ℝ) ^ η < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη
  have hCst : 0 ≤ Cst := by positivity
  have hsum : ∑' m, P (A m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA)
    have hs : Summable fun m : ℕ => Cst * ((1 / 2 : ℝ) ^ η) ^ (m + 1) :=
      ((summable_geometric_of_lt_one (by positivity) hη').mul_left (Cst * (1 / 2 : ℝ) ^ η)).congr fun m => by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum, hfin] with ω hω hT
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hω
  have hsmall : ∀ m, m₀ ≤ m → ∀ l ∈ S m, F ω (ball l (ρ m)) ≤ ENNReal.ofReal (ρ m ^ a) := fun m hm l hl => by
    have := hm₀ m hm
    simp only [A, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at this
    exact this l hl
  set T := F ω (ball 0 ((R : ℝ) + 1))
  have hτa : 0 < τ m₀ ^ a := by positivity
  refine ⟨max (4 ^ a) (T.toReal / τ m₀ ^ a), fun x hx r hr hr1 => ?_⟩
  rcases le_or_gt r (τ m₀) with hrs | hrl
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hnm : m₀ + 2 < n + 1 := by
      have : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2) ^ (m₀ + 2) := lt_of_lt_of_le hn1 hrs
      exact (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : m₀ ≤ m := by omega
    obtain ⟨l, hl, hxl⟩ := hScover m x hx
    have hsub : ball x r ⊆ ball l (ρ m) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have h1 : dist x l ≤ τ m := by rw [dist_eq_norm]; exact hxl
      have h2 : r ≤ τ m := hn2
      calc dist y l ≤ dist y x + dist x l := dist_triangle _ _ _
        _ < r + τ m := by linarith
        _ ≤ ρ m := by rw [hρτ m]; linarith
    refine (hFmono ω hsub).trans ((hsmall m hm l hl).trans (ENNReal.ofReal_le_ofReal ?_))
    have hρr : ρ m ≤ 4 * r := by
      have : ρ m = 4 * (1 / 2 : ℝ) ^ (m + 2 + 1) := by simp only [ρ, pow_succ]; ring
      rw [this]; linarith
    calc ρ m ^ a ≤ (4 * r) ^ a := Real.rpow_le_rpow (hρ0 m).le hρr ha
      _ = 4 ^ a * r ^ a := Real.mul_rpow (by norm_num) hr.le
      _ ≤ max (4 ^ a) (T.toReal / τ m₀ ^ a) * r ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hsub : ball x r ⊆ ball 0 ((R : ℝ) + 1) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      rw [dist_zero_right]
      calc ‖y‖ ≤ ‖x‖ + dist y x := by rw [dist_eq_norm]; linarith [norm_sub_norm_le y x]
        _ < R + 1 := by linarith
    refine (hFmono ω hsub).trans ?_
    show T ≤ _
    conv_lhs => rw [← ENNReal.ofReal_toReal hT]
    refine ENNReal.ofReal_le_ofReal ?_
    have hra : τ m₀ ^ a ≤ r ^ a := Real.rpow_le_rpow (hτ0 m₀).le hrl.le ha
    calc T.toReal = T.toReal / τ m₀ ^ a * τ m₀ ^ a := by field_simp
      _ ≤ T.toReal / τ m₀ ^ a * r ^ a := mul_le_mul_of_nonneg_left hra (by positivity)
      _ ≤ max (4 ^ a) (T.toReal / τ m₀ ^ a) * r ^ a :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### The closed-martingale identity (Proposition L1.10) -/

/-- **Proposition L1.10 (closed martingale)**: for every normalized LGF and every `f ≥ 0` in `C_c`,
`µ_{(n)}(f) = E[µ(f) | ℱ_n]` a.s., `µ = Ψ_α(h)`, `µ_{(n)} = gsGMC α n h`, `ℱ_n = gsSigma d h n`. Proved here in the
`L²` phase (`gsClosureInput_of_sq_lt`); in the `L¹` phase it is the uniform integrability of the Gram–Schmidt martingale
(blueprint L1, Proposition L1.10, from Theorem L1.7 (i)). -/
def GSClosureInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P → ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) → ∀ n : ℕ,
      (fun ω => ∫ x, f x ∂(gsGMC α n (h ω))) =ᵐ[P] P[fun ω => ∫ x, f x ∂(canonGMC α (h ω)) | gsSigma d h n]

/-- `GSClosureInput d α` in the `L²` phase `α² < d` (GMC2's `IsCovField.wickGMC_L2`). -/
theorem gsClosureInput_of_sq_lt (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : GSClosureInput d α := by
  intro Ω _ P _ h hh f hf hfc hf0 n
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  set F : Rd d → ℝ := fun x => f x * gmcWeight d α x with hFdef
  have hF : Continuous F := hf.mul (continuous_gmcWeight hd α)
  have hFc : HasCompactSupport F := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d α x).le
  obtain ⟨-, hcond, -⟩ := hc.wickGMC_L2 hd hα hF hFc hF0
  have e1 : ∀ ω, ∫ x, f x ∂(gsGMC α n (h ω)) = (wickMass α n (h ω) F).toReal := fun ω => by
    rw [integral_gsGMC_eq, integral_gsWick_eq_toReal_wickMass α n (h ω) hF.measurable hF0]
  have e2 : (fun ω => ∫ x, f x ∂(canonGMC α (h ω))) =ᵐ[P] fun ω => ∫ x, F x ∂(wickGMC α (h ω)) := by
    filter_upwards [hh.2] with ω hω
    rw [canonGMC_of_sphereAvg_eq_zero α hω, integral_withDensity_eq_integral_toReal_smul
      (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hFdef]
    rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]
  simp_rw [e1]
  exact (hcond n).trans (condExp_congr_ae e2.symm)

/-! ### The tent `ψ_{l,ρ}` -/

/-- `ψ_{l,ρ}(x) = min(1, (2 − |x − l|/ρ)₊)`: `1` on `B(l,ρ)`, `0` off `B(l,2ρ)`. -/
noncomputable def tentFun (l : Rd d) (ρ : ℝ) (x : Rd d) : ℝ := min 1 (max 0 (2 - dist x l / ρ))

theorem continuous_tentFun (l : Rd d) (ρ : ℝ) : Continuous (tentFun l ρ) := by
  unfold tentFun; fun_prop

theorem tentFun_nonneg (l : Rd d) (ρ : ℝ) (x : Rd d) : 0 ≤ tentFun l ρ x :=
  le_min zero_le_one (le_max_left _ _)

theorem tentFun_le_one (l : Rd d) (ρ : ℝ) (x : Rd d) : tentFun l ρ x ≤ 1 := min_le_left _ _

theorem tentFun_eq_one {l : Rd d} {ρ : ℝ} (hρ : 0 < ρ) {x : Rd d} (hx : x ∈ ball l ρ) : tentFun l ρ x = 1 := by
  rw [mem_ball] at hx
  have : 1 ≤ 2 - dist x l / ρ := by linarith [(div_lt_one hρ).2 hx]
  exact min_eq_left (le_max_of_le_right this)

theorem tentFun_eq_zero {l : Rd d} {ρ : ℝ} (hρ : 0 < ρ) {x : Rd d} (hx : x ∉ ball l (2 * ρ)) : tentFun l ρ x = 0 := by
  rw [mem_ball, not_lt] at hx
  have : 2 - dist x l / ρ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hρ]; linarith
  rw [tentFun, max_eq_left this, min_eq_right zero_le_one]

theorem hasCompactSupport_tentFun (l : Rd d) {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (tentFun l ρ) :=
  HasCompactSupport.intro (isCompact_closedBall l (2 * ρ)) fun _x hx =>
    tentFun_eq_zero hρ fun h => hx (ball_subset_closedBall h)

theorem tentFun_le_indicator (l : Rd d) {ρ : ℝ} (hρ : 0 < ρ) (x : Rd d) :
    tentFun l ρ x ≤ (ball l (2 * ρ)).indicator 1 x := by
  by_cases hx : x ∈ ball l (2 * ρ)
  · rw [indicator_of_mem hx]; exact tentFun_le_one l ρ x
  · rw [indicator_of_notMem hx, tentFun_eq_zero hρ hx]

/-- `µ_{(n)}(B(l,ρ)) ≤ M_{(n)}(ψ_{l,ρ} w_α)` (the Gram–Schmidt Wick mass). -/
theorem gsGMC_ball_le_wickMass (α : ℝ) (n : ℕ) (g : DistRd d) (l : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    gsGMC α n g (ball l ρ) ≤ wickMass α n g (fun x => tentFun l ρ x * gmcWeight d α x) := by
  rw [gsGMC, withDensity_apply _ measurableSet_ball, ← lintegral_indicator measurableSet_ball, wickMass]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ ball l ρ
  · rw [indicator_of_mem hx, tentFun_eq_one hρ hx, one_mul]
    exact le_of_eq rfl
  · rw [indicator_of_notMem hx]; exact zero_le

/-! ### Doob's `L^q` bound for `sup_n µ_{(n)}(ψ)` -/

section Doob

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

theorem ofReal_integral_tentFun_le (μ : Measure (Rd d)) (l : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal (∫ x, tentFun l ρ x ∂μ) ≤ μ (ball l (2 * ρ)) := by
  refine (ofReal_integral_le_lintegral (Eventually.of_forall (tentFun_nonneg l ρ))).trans ?_
  calc ∫⁻ x, ENNReal.ofReal (tentFun l ρ x) ∂μ ≤ ∫⁻ x, (ball l (2 * ρ)).indicator 1 x ∂μ :=
        lintegral_mono fun x => by
          by_cases hx : x ∈ ball l (2 * ρ)
          · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one]; exact tentFun_le_one l ρ x
          · rw [indicator_of_notMem hx, tentFun_eq_zero hρ hx, ENNReal.ofReal_zero]
    _ = μ (ball l (2 * ρ)) := lintegral_indicator_one measurableSet_ball

/-- **Doob's `L^q` inequality for the Gram–Schmidt measures** (Proposition L1.10, last claim, every `q > 1`):
`E sup_n µ_{(n)}(ψ_{l,ρ})^q ≤ (q/(q−1))^q E µ(B(l,2ρ))^q`, given `GSClosureInput d α` and `E µ(B(l,2ρ)) < ∞`. -/
theorem lintegral_iSup_integral_gsGMC_tent_rpow_le (hd : 2 ≤ d) {α : ℝ} (hcl : GSClosureInput d α)
    (hh : IsNormalizedLGF h P) {q : ℝ} (hq : 1 < q) (l : Rd d) {ρ : ℝ} (hρ : 0 < ρ)
    (hfin : ∫⁻ ω, canonGMC α (h ω) (ball l (2 * ρ)) ∂P ≠ ⊤) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) ^ q) ∂P ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ ω, canonGMC α (h ω) (ball l (2 * ρ)) ^ q ∂P := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  have hq0 : 0 < q := by linarith
  have hψ := continuous_tentFun l ρ
  have hψc := hasCompactSupport_tentFun l hρ
  set Ψ : Rd d → ℝ := fun x => tentFun l ρ x * gmcWeight d α x with hΨ
  have hΨm : Measurable Ψ := (hψ.mul (continuous_gmcWeight hd α)).measurable
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x => mul_nonneg (tentFun_nonneg l ρ x) (gmcWeight_pos d α x).le
  have e1 : ∀ n ω, ∫ x, tentFun l ρ x ∂(gsGMC α n (h ω)) = (wickMass α n (h ω) Ψ).toReal := fun n ω => by
    rw [integral_gsGMC_eq, integral_gsWick_eq_toReal_wickMass α n (h ω) hΨm hΨ0]
  have hμm : Measurable fun ω => canonGMC α (h ω) := (measurable_canonGMC' α).comp hh.1.measurable
  have hlf := fun ω => isLocallyFiniteMeasure_canonGMC hd α (h ω)
  have hXm : Measurable fun ω => ∫ x, tentFun l ρ x ∂(canonGMC α (h ω)) :=
    measurable_integral_of_measurable hμm hlf hψ hψc
  have hX0 : ∀ ω, 0 ≤ ∫ x, tentFun l ρ x ∂(canonGMC α (h ω)) := fun ω =>
    integral_nonneg (tentFun_nonneg l ρ)
  have hXi : Integrable (fun ω => ∫ x, tentFun l ρ x ∂(canonGMC α (h ω))) P := by
    refine ⟨hXm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hX0)]
    exact lt_of_le_of_lt (lintegral_mono fun ω => ofReal_integral_tentFun_le _ l hρ) hfin.lt_top
  have hadapt : StronglyAdapted (gsFiltration hc) fun n ω => ∫ x, tentFun l ρ x ∂(gsGMC α n (h ω)) := by
    intro n
    simp_rw [e1 n]
    exact (measurable_wickMass_gsSigma (h := h) α n hΨm).ennreal_toReal.stronglyMeasurable
  have hD := lintegral_iSup_rpow_le_of_condExp hXm hXi hX0 hadapt (fun n ω => integral_nonneg (tentFun_nonneg l ρ))
    (fun n => hcl P h hh _ hψ hψc (tentFun_nonneg l ρ) n) hq
  refine hD.trans (mul_le_mul_of_nonneg_left (lintegral_mono fun ω => ?_) zero_le)
  rw [← ENNReal.ofReal_rpow_of_nonneg (hX0 ω) hq0.le]
  exact ENNReal.rpow_le_rpow (ofReal_integral_tentFun_le _ l hρ) hq0.le

end Doob

/-! ### Lemma A.2 uniformly over the Gram–Schmidt approximations -/

/-- **Lemma A.2 for `n ∈ ℕ ∪ {∞}` (Gram–Schmidt; GMC-6)**: MOM's statement `BallBoundGS d α`, from MOM's named input
and the closed-martingale identity `GSClosureInput d α` (proved for `α² < d`, `gsClosureInput_of_sq_lt`). -/
theorem ballBoundGS (hd : 2 ≤ d) {α : ℝ} (hin : MomGMCFacts d α) (hcl : GSClosureInput d α) (hα : 0 < α)
    (hα' : α < Real.sqrt (2 * d)) : BallBoundGS d α := by
  intro Ω _ P _ h hh
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  set β := α ^ 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβd : β < 2 * d := by
    calc β = α ^ 2 := rfl
      _ < Real.sqrt (2 * d) ^ 2 := by gcongr
      _ = 2 * d := Real.sq_sqrt (by positivity)
  set aβ := d + β / 2 - Real.sqrt (2 * d * β) with haβdef
  have haβ : 0 < aβ := by
    have : Real.sqrt (2 * d * β) < d + β / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [sq_pos_of_pos (show (0 : ℝ) < d - β / 2 by linarith)]
    simp only [aβ]; linarith
  set q := Real.sqrt (2 * d / β) with hqdef
  have hq1 : 1 < q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by rw [lt_div_iff₀ hβ]; linarith)
  have hq0 : 0 < q := by linarith
  have hqβ : β * q < 2 * d := by
    have h1 : β * q = Real.sqrt (2 * d * β) := by
      rw [show β = Real.sqrt (β ^ 2) by rw [Real.sqrt_sq hβ.le]]
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le]
      congr 1; field_simp
    rw [h1, Real.sqrt_lt' (by positivity)]
    nlinarith
  have hxi := xiExp_qstar hβ hd0
  set ak : ℕ → ℝ := fun k => aβ * ((k + 1) / (k + 2))
  have hak0 : ∀ k, 0 ≤ ak k := fun k => by positivity
  have hakη : ∀ k, 0 < xiExp d β q - q * ak k - d := fun k => by
    have : xiExp d β q - q * ak k - d = q * (aβ - ak k) := by rw [sub_right_comm, hxi]; ring
    rw [this]
    refine mul_pos hq0 ?_
    simp only [ak]
    have : ((k : ℝ) + 1) / (k + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  set F : Ω → Set (Rd d) → ℝ≥0∞ := fun ω s => ⨆ n, gsGMC α n (h ω) s with hFdef
  have hFmono : ∀ ω, Monotone (F ω) := fun ω s t hst => iSup_mono fun n => measure_mono hst
  set c := ENNReal.ofReal ((q / (q - 1)) ^ q) with hcdef
  -- `F ω (B(l,ρ)) ≤ ofReal (∫ ψ dµ_{(n)})` for every `n`
  have hFle : ∀ ω (l : Rd d) {ρ : ℝ}, 0 < ρ → ∀ n,
      gsGMC α n (h ω) (ball l ρ) ≤ ENNReal.ofReal (∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) := by
    intro ω l ρ hρ n
    have hΨ : Continuous fun x => tentFun l ρ x * gmcWeight d α x :=
      (continuous_tentFun l ρ).mul (continuous_gmcWeight hd α)
    rw [integral_gsGMC_eq, integral_gsWick_eq_toReal_wickMass α n (h ω) hΨ.measurable
      (fun x => mul_nonneg (tentFun_nonneg l ρ x) (gmcWeight_pos d α x).le),
      ENNReal.ofReal_toReal (wickMass_lt_top hΨ ((hasCompactSupport_tentFun l hρ).mul_right) α n (h ω)).ne]
    exact gsGMC_ball_le_wickMass α n (h ω) l hρ
  have hmeasn : ∀ (l : Rd d) (ρ : ℝ) (n : ℕ), Measurable fun ω => ∫ x, tentFun l ρ x ∂(gsGMC α n (h ω)) := by
    intro l ρ n
    have hΨ : Measurable fun x => tentFun l ρ x * gmcWeight d α x :=
      ((continuous_tentFun l ρ).mul (continuous_gmcWeight hd α)).measurable
    have e : (fun ω => ∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) =
        fun ω => (wickMass α n (h ω) fun x => tentFun l ρ x * gmcWeight d α x).toReal := by
      funext ω
      rw [integral_gsGMC_eq, integral_gsWick_eq_toReal_wickMass α n (h ω) hΨ
        (fun x => mul_nonneg (tentFun_nonneg l ρ x) (gmcWeight_pos d α x).le)]
    rw [e]
    exact ((measurable_wickMass_gsSigma (h := h) α n hΨ).mono (hc.gsSigma_le n) le_rfl).ennreal_toReal
  have hall : ∀ᵐ ω ∂P, ∀ k R : ℕ, ∃ Cω : ℝ, ∀ x : Rd d, ‖x‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      F ω (ball x r) ≤ ENNReal.ofReal (Cω * r ^ ak k) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro R
    obtain ⟨K, hK0, hK⟩ := exists_lintegral_canonGMC_ball_rpow_le hin hh hq1.le hqβ ((R : ℝ) + 1)
    obtain ⟨K₁, hK₁0, hK₁⟩ := exists_lintegral_canonGMC_ball_rpow_le hin hh le_rfl (by linarith) ((R : ℝ) + 1)
    refine ae_ballBound_of_majorant hFmono hq0 (hak0 k) (K := (q / (q - 1)) ^ q * (K * 2 ^ xiExp d β q))
      (by positivity) (hakη k) R (fun l hl ρ hρ hρ1 => ?_) ?_
    · have h2ρ : 2 * ρ ≤ 1 := by linarith
      obtain ⟨-, hmom⟩ := hK l hl (2 * ρ) (by positivity) h2ρ
      obtain ⟨-, hmom₁⟩ := hK₁ l hl (2 * ρ) (by positivity) h2ρ
      have hfin1 : ∫⁻ ω, canonGMC α (h ω) (ball l (2 * ρ)) ∂P ≠ ⊤ := by
        simp_rw [ENNReal.rpow_one] at hmom₁; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom₁
      refine ⟨fun ω => (⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) ^ q)) ^ (1 / q), ?_, ?_, ?_⟩
      · exact ((Measurable.iSup fun n => ((hmeasn l ρ n).pow_const q).ennreal_ofReal).pow_const _).aemeasurable
      · intro ω
        refine iSup_le fun n => (hFle ω l hρ n).trans ?_
        have hx0 : 0 ≤ ∫ x, tentFun l ρ x ∂(gsGMC α n (h ω)) := integral_nonneg (tentFun_nonneg l ρ)
        calc ENNReal.ofReal (∫ x, tentFun l ρ x ∂(gsGMC α n (h ω)))
            = (ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) ^ q)) ^ (1 / q) := by
              rw [← ENNReal.ofReal_rpow_of_nonneg hx0 hq0.le, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
                ENNReal.rpow_one]
          _ ≤ _ := ENNReal.rpow_le_rpow (le_iSup (fun n => ENNReal.ofReal
              ((∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) ^ q)) n) (by positivity)
      · have e : ∀ ω, ((⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) ^ q)) ^ (1 / q)) ^ q =
            ⨆ n, ENNReal.ofReal ((∫ x, tentFun l ρ x ∂(gsGMC α n (h ω))) ^ q) := fun ω => by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        simp_rw [e]
        refine (lintegral_iSup_integral_gsGMC_tent_rpow_le hd hcl hh hq1 l hρ hfin1).trans ?_
        refine (mul_le_mul_of_nonneg_left hmom zero_le).trans (le_of_eq ?_)
        rw [hcdef.symm, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by norm_num) hρ.le]
        ring
    · filter_upwards [ae_isVagueLimitSeq_gsGMC_of_real hd α hh] with ω hv
      have hρ0 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      obtain ⟨B, hB⟩ := ((hv.2 _ (continuous_tentFun 0 ((R : ℝ) + 1))
        (hasCompactSupport_tentFun 0 hρ0)).bddAbove_range)
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top (iSup_le fun n => ?_)
      exact (hFle ω 0 hρ0 n).trans (ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩))
  filter_upwards [hall] with ω hω a ha R hR
  have heq : Real.sqrt (2 * d * α ^ 2) = Real.sqrt (2 * d) * α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
  have ha' : a < aβ := by simp only [aβ, β]; rw [heq]; exact ha
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a ≤ ak k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (aβ / (aβ - a))
    refine ⟨k, ?_⟩
    simp only [ak]
    have hpos : 0 < aβ - a := by linarith
    have h1 : aβ / (k + 2) ≤ aβ - a := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hk; nlinarith
    have : aβ * ((k + 1) / (k + 2)) = aβ - aβ / (k + 2) := by field_simp; ring
    rw [this]; linarith
  obtain ⟨Cω, hC⟩ := hω k ⌈R⌉₊
  refine ⟨max Cω 0, fun n x hx r hr => ?_⟩
  have hxR : ‖x‖ ≤ ⌈R⌉₊ := by
    have := mem_closedBall.1 hx; rw [dist_zero_right] at this; exact this.trans (Nat.le_ceil R)
  refine (le_iSup (fun n => gsGMC α n (h ω) (ball x r)) n).trans ((hC x hxR r hr.1 hr.2).trans
    (ENNReal.ofReal_le_ofReal ?_))
  calc Cω * r ^ ak k ≤ max Cω 0 * r ^ ak k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity [hr.1])
    _ ≤ max Cω 0 * r ^ a := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hk) (le_max_right _ _)

/-- `BallBoundGS d α` for every subcritical `α > 0`, given the `L¹`-phase inputs when `α² ≥ d`. -/
theorem ballBoundGS_of_subcritical (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α)
    (hcl : (d : ℝ) ≤ α ^ 2 → GSClosureInput d α) (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) : BallBoundGS d α := by
  refine ballBoundGS hd (momGMCFacts hd hL1) ?_ hα hα'
  rcases lt_or_ge (α ^ 2) d with h | h
  · exact gsClosureInput_of_sq_lt hd h
  · exact hcl h

end LBMHigherDim
