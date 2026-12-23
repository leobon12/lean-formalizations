import NonposCharge.Proofs.S13HmeD

/-!
# Proposition 13.4 (`prop:hmeas`): the metric is a function of `h`

`exists_seq`: the diagonal argument for the sequence `(t_n)`, for one setup. Everything is proved for a setup on the space of noises, and passes to all setups by `ae_transfer`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace Hme13
open S10Loc S10Lim Glo12

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- A sequence with prescribed gaps along which the `n`-th of countably many eventual properties holds at `t_n`. -/
theorem exists_gap_seq (C : ℝ≥0) {p : ℕ → ℝ≥0 → Prop} (hp : ∀ n, ∀ᶠ t in atTop, p n t) :
    ∃ t : ℕ → ℝ≥0, 1 ≤ t 0 ∧ (∀ n, t n + C ≤ t (n + 1)) ∧ ∀ n, p n (t n) := by
  have h : ∀ (n : ℕ) (s : ℝ≥0), ∃ t, s ≤ t ∧ p n t := fun n s => ((eventually_ge_atTop s).and (hp n)).exists
  choose T hT hT' using h
  let t : ℕ → ℝ≥0 := fun n => Nat.rec (T 0 1) (fun n s => T (n + 1) (s + C)) n
  refine ⟨t, hT 0 1, fun n => hT (n + 1) (t n + C), fun n => ?_⟩
  cases n with
  | zero => exact hT' 0 1
  | succ n => exact hT' (n + 1) (t n + C)

/-- Borel-Cantelli: convergence in probability is almost sure convergence along a sequence with fast decay. -/
theorem ae_tendsto_of_fast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} (h0 : ∀ n ω, 0 ≤ Z n ω) (i : ℕ)
    (h : ∀ n, i ≤ n → P {ω | (1 / 2 : ℝ) ^ n ≤ Z n ω} ≤ (2⁻¹ : ℝ≥0∞) ^ n) : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
  let s : ℕ → Set Ω := fun n => {ω | i ≤ n ∧ (1 / 2 : ℝ) ^ n ≤ Z n ω}
  have hs : ∀ n, P (s n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n => by
    by_cases hn : i ≤ n
    · exact (measure_mono fun ω hω => hω.2).trans (h n hn)
    · have e : s n = ∅ := eq_empty_of_forall_notMem fun ω hω => hn hω.1
      rw [e, measure_empty]; exact bot_le
  have hsum : ∑' n, P (s n) ≠ ∞ := by
    refine ((ENNReal.tsum_le_tsum hs).trans_lt ?_).ne
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  refine squeeze_zero' (Eventually.of_forall fun n => h0 n ω) ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [hω, eventually_ge_atTop i] with n h1 h2
  exact (not_le.1 fun h3 => h1 ⟨h2, h3⟩).le

omit [NeZero d] in
theorem rho_nonneg (M : FamLSC d) (C : Set (FamLSC d)) : 0 ≤ rho M C := by
  have := metrizableSpace_famLSC (d := d)
  exact @Metric.infDist_nonneg _ (metrizableSpaceMetric (FamLSC d)).toPseudoMetricSpace _ _

/-- The sequence `(t_n)` for one setup. -/
theorem exists_seq (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hD : IsLocalLimitMetric K ξ Dinf)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (C : ℝ≥0) : ∃ t : ℕ → ℝ≥0, 1 ≤ t 0 ∧ (∀ n, t n + C ≤ t (n + 1)) ∧
      ∀ᵐ ω ∂P, TendstoSandwich ξ (fun n => S.dTilde ξ (t n) ω) (S.metD ξ Dinf ω) := by
  have := metrizableSpace_famLSC (d := d)
  obtain ⟨u, hu⟩ := exists_surjective_nat (MvPolynomial (Fin d) ℚ)
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun i t ω => rho (tiltMet ξ (polyC (u i)) (S.dTilde ξ t ω)).fam (sandwichSet (tiltMet ξ (polyC (u i)) (S.metD ξ Dinf ω)))
  have h1 : ∀ (i : ℕ) (ε : ℝ), 0 < ε → Tendsto (fun t : ℝ≥0 => P {ω | ε ≤ Z i t ω}) atTop (𝓝 0) := fun i ε hε =>
    part_b hd hξ hq hD S (metrizableSpaceMetric (FamLSC d)) rfl (polyC (u i)) hε
  obtain ⟨t, h0, hgap, ht⟩ := exists_gap_seq C (p := fun n t => ∀ i ∈ Finset.range (n + 1), P {ω | (1 / 2 : ℝ) ^ n ≤ Z i t ω} ≤ (2⁻¹ : ℝ≥0∞) ^ n) fun n =>
    (Finset.eventually_all _).2 fun i _ => ENNReal.tendsto_nhds_zero.1 (h1 i _ (by positivity)) _ (ENNReal.pow_pos (by simp) n)
  refine ⟨t, h0, hgap, ?_⟩
  have h2 : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => Z i (t n) ω) atTop (𝓝 0) := ae_all_iff.2 fun i =>
    ae_tendsto_of_fast (fun n ω => rho_nonneg _ _) i fun n hn => ht n i (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  filter_upwards [h2] with ω h3
  refine (tendstoSandwich_iff (weyl_Dinf_regular hD S (S.G ω) ω) _).2 fun g => ?_
  obtain ⟨i, rfl⟩ := hu g
  exact h3 i

/-- `d̃_{t_n}`, `𝖣` and `h` of any setup are those of the setup on the space of noises. -/
theorem ae_transfer_all {γ : Measure (Noise d)} (S₀ : Setup K γ) (hW : S₀.W = fun v w => w v) (Dinf : Noise d → ExtMetric (Space d)) (t : ℕ → ℝ≥0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᵐ ω ∂P, (∀ n, S₀.dTilde ξ (t n) (fun v => S.W v ω) = S.dTilde ξ (t n) ω) ∧ S₀.metD ξ Dinf (fun v => S.W v ω) = S.metD ξ Dinf ω ∧
      S₀.h (fun v => S.W v ω) = S.h ω := by
  have hT := measurable_noise S
  have hP := map_noise_eq S₀ hW S
  have hWW : ∀ f ω, S₀.W f (fun v => S.W v ω) = S.W f ω := fun f ω => by rw [hW]
  filter_upwards [ae_transfer hT S S₀ hP hWW, ae_all_iff.2 fun n => S10Scl.ae_sharp S S₀ hT.aemeasurable hP hWW (t n)] with ω h1 h2
  refine ⟨fun n => ?_, ?_, h1.2⟩
  · rw [Setup.dTilde, Setup.dTilde, S₀.a_eq S, Setup.ht, Setup.ht, h1.1, h2 n]
  · rw [Setup.metD, Setup.metD, h1.1]
    simp only [hWW]

end Hme13

open Hme13

variable {d : ℕ} [NeZero d]

/-- **Proposition 13.4** (`prop:hmeas`). -/
theorem limit_function_of_field (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Dinf : Noise d → ExtMetric (Space d)} (hD : IsLocalLimitMetric K ξ Dinf) (C₃ : ℝ≥0) :
    (∃ t, IsGoodSeq K ξ Dinf C₃ t) ∧
    (IsTailGap K C₃ → ∀ t, IsGoodSeq K ξ Dinf C₃ t → ∃ Φ₀ e, IsLimitData K ξ Dinf t Φ₀ e) := by
  obtain ⟨Ω₁, _, P₁, ⟨S₁⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  let S₀ : Setup K (S10Lim.noiseLaw S₁) := S10Can.setup₀ S₁
  have hW : S₀.W = fun v w => w v := S10Can.setup₀_W S₁
  constructor
  · obtain ⟨t, h0, hgap, ht⟩ := exists_seq hd hξ hq hD S₀ (C₃ + 1)
    refine ⟨t, h0, fun n => by rw [add_assoc]; exact hgap n, fun {Ω _ P} S => ?_⟩
    have ht' : ∀ᵐ w ∂(P.map fun ω v => S.W v ω), TendstoSandwich ξ (fun n => S₀.dTilde ξ (t n) w) (S₀.metD ξ Dinf w) := by
      rw [map_noise_eq S₀ hW S]; exact ht
    filter_upwards [ae_of_ae_map (S10Lim.measurable_noise S).aemeasurable ht', ae_transfer_all (ξ := ξ) S₀ hW Dinf t S] with ω h1 h2
    rw [← h2.2.1]
    simpa only [h2.1] using h1
  · intro htail t ht
    obtain ⟨⟨Ψ₀⟩, hres, -⟩ := residual_projection hd K
    obtain ⟨Y₀, hY₀⟩ := (hres Ψ₀ S₀).1
    have hgap : ∀ n, t n + C₃ ≤ t (n + 1) := fun n => le_self_add.trans (ht.gap n)
    obtain ⟨Φ₀, e, h1, h2, h3, h4⟩ := limit_data hd hξ hq hD S₀ hW hY₀ (htail Ψ₀ S₀ Y₀ hY₀ t hgap) (ht.ae_tendsto S₀)
    refine ⟨Φ₀, e, h1, h2, fun {Ω _ P} S => ?_, fun Ψ {Ω _ P} S Y hY => ?_⟩
    · have h3' : ∀ᵐ w ∂(P.map fun ω v => S.W v ω), ∀ p, S₀.metD ξ Dinf w p = Φ₀ (S₀.h w) p := by
        rw [map_noise_eq S₀ hW S]; exact h3
      filter_upwards [ae_of_ae_map (S10Lim.measurable_noise S).aemeasurable h3', ae_transfer_all (ξ := ξ) S₀ hW Dinf t S] with ω h5 h6 p
      rw [← h6.2.1, ← h6.2.2]; exact h5 p
    · obtain rfl := residKernel_unique Ψ Ψ₀
      have h4' : ∀ᵐ w ∂(P.map fun ω v => S.W v ω),
          TendstoSandwich ξ (fun n => smulMet (toPos (S₀.a ξ (t n)))⁻¹ (pathMet ξ (Y₀ (t n) w + e n))) (S₀.metD ξ Dinf w) := by
        rw [map_noise_eq S₀ hW S]; exact h4
      have hY' := isResidField_comp (S10Lim.measurable_noise S) S S₀ (map_noise_eq S₀ hW S) (fun f ω => by rw [hW]) hY₀
      filter_upwards [ae_of_ae_map (S10Lim.measurable_noise S).aemeasurable h4', ae_transfer_all (ξ := ξ) S₀ hW Dinf t S,
        ae_all_iff.2 fun n => S13Res.residField_unique Ψ hY hY' (t n)] with ω h5 h6 h7
      rw [← h6.2.1]
      simpa only [h7, S₀.a_eq S] using h5

end NonposCharge.Proofs
