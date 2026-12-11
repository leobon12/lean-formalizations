import LBMHigherDim.GMC.Mart.Limit
import LBMHigherDim.GMC.L1Phase.MollIdent
import LBMHigherDim.GMC.Ident.Bridge
import LBMHigherDim.GMC.FirstMoment

/-!
# The closed-martingale identity `µ_{(n)}(f) = E[µ(f) | ℱ_n]` for every Gaussian martingale approximation

Blueprint L1, Proposition L1.10 (first claim), for every approximation with (M1)–(M3) and every subcritical `α`
(`0 < α`, `α² < 2d`): with `µ = Ψ_α(h)` (`canonGMC`) and `µ_{(n)}(dy) = martDensity(n, ω, y) dy` (`martGMC`),
`µ_{(n)}(f) = E[µ(f) | ℱ_n]` a.s. for `f ≥ 0` in `C_c` (`IsGaussMartApprox.integral_martGMC_ae_eq_condExp`).

Proof: `E[µ^δ(f) | ℱ_n] = martFam(f n_δ)` (`IsGaussMartApprox.condExp_gmcInt`); as `δ → 0`, the left side converges in
`L¹` to `E[µ(f) | ℱ_n]` (GMC1's `L¹` identification `tendsto_lintegral_abs_gmcInt_sub_wickGMC` and the `L¹`-contraction of
conditional expectations), the right side converges for every `ω` to `µ_{(n)}(f)` (`IsGaussMartApprox.tendsto_martFam`);
Fatou's lemma identifies the two limits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `µ_{h,α,(n)}(dy) = martDensity(n, ω, y) dy` (Proposition L1.10). -/
noncomputable def martGMC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (hn : ℕ → Ω → Rd d → ℝ) (n : ℕ)
    (ω : Ω) : Measure (Rd d) :=
  volume.withDensity fun y => ENNReal.ofReal (martDensity P α hn n ω y)

section Approx

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
  {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}

theorem IsGaussMartApprox.continuous_integral_sq (happ : IsGaussMartApprox P h ℱ hn) (n : ℕ) :
    Continuous fun x : Rd d => ∫ ω', hn n ω' x ^ 2 ∂P := by
  have e : (fun x : Rd d => ∫ ω', hn n ω' x ^ 2 ∂P) =
      (fun p : Rd d × Rd d => ∫ ω', hn n ω' p.1 * hn n ω' p.2 ∂P) ∘ fun x => (x, x) := by
    funext x; simp only [Function.comp_apply, sq]
  rw [e]
  exact (happ.continuous_cov n).comp (continuous_id.prodMk continuous_id)

/-- The density of a Gaussian martingale approximation is continuous in `y`. -/
theorem IsGaussMartApprox.continuous_density (hd : 2 ≤ d) (happ : IsGaussMartApprox P h ℱ hn) (α : ℝ) (n : ℕ)
    (ω : Ω) : Continuous (martDensity P α hn n ω) := by
  have hv := happ.continuous_integral_sq n
  exact (continuous_gmcWeight hd α).mul (Real.continuous_exp.comp
    ((continuous_const.mul (happ.continuous n ω)).sub (continuous_const.mul hv)))

theorem IsGaussMartApprox.isLocallyFiniteMeasure_martGMC (hd : 2 ≤ d) (happ : IsGaussMartApprox P h ℱ hn) (α : ℝ)
    (n : ℕ) (ω : Ω) : IsLocallyFiniteMeasure (martGMC P α hn n ω) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (happ.continuous_density hd α n ω)

/-- `∫ f dµ_{(n)} = (∫ f w_α e^{αh^{(n)} − α² E h^{(n)2}/2})` for `f ≥ 0`. -/
theorem integral_martGMC_eq (α : ℝ) (n : ℕ) (ω : Ω) {f : Rd d → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hρ : Measurable (martDensity P α hn n ω)) :
    ∫ x, f x ∂(martGMC P α hn n ω) = (∫⁻ x, ENNReal.ofReal (f x * gmcWeight d α x) *
      ENNReal.ofReal (Real.exp (α * hn n ω x - α ^ 2 / 2 * ∫ ω', hn n ω' x ^ 2 ∂P))).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable, martGMC,
    lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal hf.ennreal_ofReal]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, martDensity]
  rw [← ENNReal.ofReal_mul (mul_nonneg (gmcWeight_pos d α x).le (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (hf0 x) (gmcWeight_pos d α x).le)]
  congr 1
  ring

end Approx

section Closure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}

omit [IsProbabilityMeasure P] in
/-- `ω ↦ µ(f) = ∫ f dΨ_α(h ω)` is measurable. -/
theorem measurable_integral_canonGMC (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) (α : ℝ) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Measurable fun ω => ∫ x, f x ∂(canonGMC α (h ω)) :=
  measurable_integral_of_measurable ((measurable_canonGMC' α).comp hh.1.measurable)
    (fun ω => isLocallyFiniteMeasure_canonGMC hd α (h ω)) hf hfc

omit [IsProbabilityMeasure P] in
/-- `µ(f) = ∫ f w_α d𝔐_α(h)` a.s. -/
theorem ae_integral_canonGMC_eq_wick (hh : IsNormalizedLGF h P) (α : ℝ) (f : Rd d → ℝ) :
    (fun ω => ∫ x, f x ∂(canonGMC α (h ω))) =ᵐ[P] fun ω => ∫ x, f x * gmcWeight d α x ∂(wickGMC α (h ω)) := by
  filter_upwards [hh.2] with ω hω
  rw [canonGMC_of_sphereAvg_eq_zero α hω, integral_withDensity_eq_integral_toReal_smul
    (measurable_gmcWeight d α).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (gmcWeight_pos d α x).le, smul_eq_mul, mul_comm]

/-- **`L¹` convergence `µ^δ(f) → µ(f)`** (GMC1) in the form used here, and integrability of `µ(f)`. -/
theorem tendsto_lintegral_abs_gmcInt_sub_canon (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {α : ℝ} (hα : 0 < α)
    (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun δ => ∫⁻ ω, ENNReal.ofReal |gmcInt α (h ω) δ f - ∫ x, f x ∂(canonGMC α (h ω))| ∂P) (𝓝[>] 0)
      (𝓝 0) := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  refine (hc.tendsto_lintegral_abs_gmcInt_sub_wickGMC hd hα hα2 hf hfc hf0).congr fun δ => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_integral_canonGMC_eq_wick hh α f] with ω hω
  rw [hω]

theorem integrable_integral_canonGMC (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {α : ℝ} (hα : 0 < α)
    (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Integrable (fun ω => ∫ x, f x ∂(canonGMC α (h ω))) P := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  have hT := tendsto_lintegral_abs_gmcInt_sub_canon hd hh hα hα2 hf hfc hf0
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc (0 : ℝ) 1 ∧
      ∫⁻ ω, ENNReal.ofReal |gmcInt α (h ω) δ f - ∫ x, f x ∂(canonGMC α (h ω))| ∂P < 1 :=
    Filter.Eventually.and (Ioc_mem_nhdsGT one_pos) (hT.eventually (gt_mem_nhds one_pos))
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ⟩ := hev.exists
  have hXi : Integrable (fun ω => gmcInt α (h ω) δ f) P := (hc.memLp_gmcInt hd α hδ0 hδ1 hf hfc).integrable one_le_two
  have hm : Measurable fun ω => ∫ x, f x ∂(canonGMC α (h ω)) := measurable_integral_canonGMC hd hh α hf hfc
  have hD : Integrable (fun ω => gmcInt α (h ω) δ f - ∫ x, f x ∂(canonGMC α (h ω))) P := by
    refine ⟨hXi.aestronglyMeasurable.sub hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact lt_trans hδ ENNReal.one_lt_top
  refine (hXi.sub hD).congr (ae_of_all _ fun ω => ?_)
  simp

/-- **Proposition L1.10 (closed martingale) for every Gaussian martingale approximation** (every subcritical `α`):
`µ_{(n)}(f) = E[µ(f) | ℱ_n]` a.s., `f ≥ 0` in `C_c`. -/
theorem IsGaussMartApprox.integral_martGMC_ae_eq_condExp (hd : 2 ≤ d) (hh : IsNormalizedLGF h P)
    (happ : IsGaussMartApprox P h ℱ hn) {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 < 2 * d) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (n : ℕ) :
    (fun ω => ∫ x, f x ∂(martGMC P α hn n ω)) =ᵐ[P] P[fun ω => ∫ x, f x ∂(canonGMC α (h ω)) | ℱ n] := by
  have hc := GMCTilings.IsNormalizedLGF.isCovField hd hh
  set μf : Ω → ℝ := fun ω => ∫ x, f x ∂(canonGMC α (h ω)) with hμf
  have hμi : Integrable μf P := integrable_integral_canonGMC hd hh hα hα2 hf hfc hf0
  set C : Ω → ℝ := P[μf | ℱ n] with hC
  set T : ℝ → Ω → ℝ := fun δ ω => (martFam P hn α n δ (fun x => f x * nnK α δ x) ω).toReal with hT
  set Λ : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, ENNReal.ofReal (f x * gmcWeight d α x) *
    ENNReal.ofReal (Real.exp (α * hn n ω x - α ^ 2 / 2 * ∫ ω', hn n ω' x ^ 2 ∂P)) with hΛ
  set L : Ω → ℝ := fun ω => (Λ ω).toReal with hL
  have hρm : ∀ ω, Measurable (martDensity P α hn n ω) := fun ω => (happ.continuous_density hd α n ω).measurable
  have hLeq : (fun ω => ∫ x, f x ∂(martGMC P α hn n ω)) = L :=
    funext fun ω => integral_martGMC_eq α n ω hf.measurable hf0 (hρm ω)
  rw [hLeq]
  have hΛfin : ∀ ω, Λ ω ≠ ⊤ := by
    intro ω
    have hF : Continuous fun x => f x * gmcWeight d α x *
        Real.exp (α * hn n ω x - α ^ 2 / 2 * ∫ ω', hn n ω' x ^ 2 ∂P) :=
      (hf.mul (continuous_gmcWeight hd α)).mul (Real.continuous_exp.comp
        ((continuous_const.mul (happ.continuous n ω)).sub (continuous_const.mul (happ.continuous_integral_sq n))))
    have hFi := hF.integrable_of_hasCompactSupport (μ := volume) (hfc.mul_right.mul_right)
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hFi.lintegral_lt_top)
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (hf0 x) (gmcWeight_pos d α x).le)]
  -- `δ_k = 1/(k+1)`
  set δs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδsdef
  have hδs01 : ∀ k, 0 < δs k ∧ δs k ≤ 1 := fun k => by
    refine ⟨by positivity, ?_⟩
    rw [hδsdef, div_le_one (by positivity)]
    simp only [le_add_iff_nonneg_left, Nat.cast_nonneg]
  have hδs : Tendsto δs atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => (hδs01 k).1⟩
  have hTL : ∀ ω, Tendsto (fun k => T (δs k) ω) atTop (𝓝 (L ω)) := fun ω =>
    (ENNReal.tendsto_toReal (hΛfin ω)).comp ((happ.tendsto_martFam hd hc α n hf hfc hf0 ω).comp hδs)
  -- the `L¹` bound through the conditional expectation
  have hTC : ∀ k, ∫⁻ ω, ENNReal.ofReal |T (δs k) ω - C ω| ∂P ≤
      ∫⁻ ω, ENNReal.ofReal |gmcInt α (h ω) (δs k) f - μf ω| ∂P := by
    intro k
    obtain ⟨h0, h1⟩ := hδs01 k
    have hXi : Integrable (fun ω => gmcInt α (h ω) (δs k) f) P :=
      (hc.memLp_gmcInt hd α h0 h1 hf hfc).integrable one_le_two
    have hce := happ.condExp_gmcInt hd hc α n h0 h1 hf hfc hf0
    have hsub : (fun ω => T (δs k) ω - C ω) =ᵐ[P] P[(fun ω => gmcInt α (h ω) (δs k) f) - μf | ℱ n] := by
      filter_upwards [hce, condExp_sub (m := ℱ n) hXi hμi] with ω h1 h2
      rw [h2, Pi.sub_apply, h1]
    have hsub' : ∀ᵐ ω ∂P, ENNReal.ofReal |T (δs k) ω - C ω| =
        ENNReal.ofReal |P[(fun ω => gmcInt α (h ω) (δs k) f) - μf | ℱ n] ω| :=
      hsub.mono fun ω hω => by rw [show T (δs k) ω - C ω = _ from hω]
    rw [lintegral_congr_ae hsub']
    have hgi : Integrable ((fun ω => gmcInt α (h ω) (δs k) f) - μf) P := hXi.sub hμi
    have hgi' : Integrable (fun ω => |gmcInt α (h ω) (δs k) f - μf ω|) P := hgi.abs
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.abs (ae_of_all _ fun _ => abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hgi' (ae_of_all _ fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_abs_condExp_le _)
  have hT0 : Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal |T (δs k) ω - C ω| ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_lintegral_abs_gmcInt_sub_canon hd hh hα hα2 hf hfc hf0).comp hδs) (fun _ => zero_le) hTC
  -- Fatou
  have hTm : ∀ k, Measurable (T (δs k)) := fun k =>
    ((happ.measurable_martFam α n (hδs01 k).1 (hf.mul (continuous_nnK hd α (hδs01 k).1)).measurable).mono
      (happ.le n) le_rfl).ennreal_toReal
  have hCm : Measurable C := (stronglyMeasurable_condExp.mono (happ.le n)).measurable
  have hfat : ∫⁻ ω, ENNReal.ofReal |L ω - C ω| ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ ω, ENNReal.ofReal |L ω - C ω| ∂P
        = ∫⁻ ω, liminf (fun k => ENNReal.ofReal |T (δs k) ω - C ω|) atTop ∂P := by
          refine lintegral_congr fun ω => ?_
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (((hTL ω).sub_const (C ω)).abs)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal |T (δs k) ω - C ω| ∂P) atTop :=
          lintegral_liminf_le fun k => (((hTm k).sub hCm).abs).ennreal_ofReal
      _ = 0 := hT0.liminf_eq
  have hLm : Measurable L := measurable_of_tendsto_metrizable hTm (tendsto_pi_nhds.2 hTL)
  have h0 := (lintegral_eq_zero_iff (((hLm.sub hCm).abs).ennreal_ofReal)).1 hfat
  filter_upwards [h0] with ω hω
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
  have := abs_nonpos_iff.1 hω
  show L ω = C ω
  exact sub_eq_zero.1 this

end Closure

end LBMHigherDim
