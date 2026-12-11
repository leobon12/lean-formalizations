import PositiveQMetric.S07.Envelopes
import PositiveQMetric.S07.EndpointRepair
import PositiveQMetric.S04.RandomCore
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Numerical tail assembly for SV-07.10–11

Paper Lemma 7.3, (7.5), text lines 1583–1610. The explicit Peierls
diameter series has an exponential tail, uniformly in the fine cutoff.
These deterministic estimates are also used when integrating random
endpoint boxes. They do not assume the coarse upper comparison.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace PositiveQMetric

/-- The exact real coefficient of the enclosing-cluster Peierls sum. -/
def repairPeierlsTerm (d k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) ^ d * (2⁻¹ : ℝ) ^ ((k - 1) / 2)

theorem repairPeierlsTerm_nonneg (d k : ℕ) : 0 ≤ repairPeierlsTerm d k := by
  unfold repairPeierlsTerm
  positivity

/-- The floor in the lattice diameter estimate costs only a fixed factor. -/
theorem peierls_half_pow_le (k : ℕ) :
    (2⁻¹ : ℝ) ^ ((k - 1) / 2) ≤
      2 * Real.exp (-(Real.log 2 / 2) * (k : ℝ)) := by
  have hnat : k ≤ 2 * ((k - 1) / 2) + 2 := by omega
  have hcast : (k : ℝ) ≤ 2 * (((k - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
    Real.log_inv]
  calc
    Real.exp (-Real.log 2 * (((k - 1) / 2 : ℕ) : ℝ))
        ≤ Real.exp (Real.log 2 - (Real.log 2 / 2) * (k : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    _ = 2 * Real.exp (-(Real.log 2 / 2) * (k : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring

/-- The Peierls coefficients remain summable after a fixed exponential
tilt. This is stronger than merely proving their unweighted sum finite. -/
theorem summable_repairPeierlsTerm_weighted (d : ℕ) :
    Summable (fun k : ℕ => repairPeierlsTerm d k *
      Real.exp ((Real.log 2 / 4) * (k : ℝ))) := by
  let c : ℝ := Real.log 2 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hs₀ := Real.summable_pow_mul_exp_neg_nat_mul d hc
  have hs₁ : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d *
      Real.exp (-c * ((k + 1 : ℕ) : ℝ))) := (summable_nat_add_iff 1).mpr hs₀
  have hs : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * Real.exp (-c * (k : ℝ))) := by
    apply (hs₁.mul_right (Real.exp c)).congr
    intro k
    simp only [Nat.cast_add, Nat.cast_one, mul_assoc, ← Real.exp_add]
    rw [show -c * ((k : ℝ) + 1) + c = -c * (k : ℝ) by ring]
  apply (hs.mul_left (2 * 3 ^ d)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (repairPeierlsTerm_nonneg d k) (Real.exp_pos _).le
  · intro k
    have hp : (2 * (k : ℝ) + 1) ^ d ≤ 3 ^ d * ((k : ℝ) + 1) ^ d := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    calc
      repairPeierlsTerm d k * Real.exp (c * (k : ℝ))
          ≤ (3 ^ d * ((k : ℝ) + 1) ^ d) *
            (2 * Real.exp (-(Real.log 2 / 2) * (k : ℝ))) *
            Real.exp (c * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hp (peierls_half_pow_le k) (by positivity) (by positivity))
          (Real.exp_pos _).le
      _ = (2 * 3 ^ d) * (((k : ℝ) + 1) ^ d * Real.exp (-c * (k : ℝ))) := by
        dsimp [c]
        rw [show (3 ^ d * ((k : ℝ) + 1) ^ d) *
            (2 * Real.exp (-(Real.log 2 / 2) * (k : ℝ))) *
            Real.exp (Real.log 2 / 4 * (k : ℝ)) =
          (2 * 3 ^ d) * ((k : ℝ) + 1) ^ d *
            (Real.exp (-(Real.log 2 / 2) * (k : ℝ)) *
              Real.exp (Real.log 2 / 4 * (k : ℝ))) by ring,
          ← Real.exp_add]
        rw [show -(Real.log 2 / 2) * (k : ℝ) + Real.log 2 / 4 * (k : ℝ) =
          -(Real.log 2 / 4) * (k : ℝ) by ring]
        ring

/-- Summability after exponential tilting gives a uniform exponential
tail bound for the original nonnegative series. -/
theorem tail_tsum_le_exp_of_weighted_summable {a : ℕ → ℝ} {c : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hc : 0 < c)
    (hs : Summable (fun k : ℕ => a k * Real.exp (c * (k : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑' k : ℕ, if N ≤ k then ENNReal.ofReal (a k) else 0) ≤
        ENNReal.ofReal (C * Real.exp (-c * (N : ℝ))) := by
  let C : ℝ := 1 + ∑' k : ℕ, a k * Real.exp (c * (k : ℝ))
  have hsum0 : 0 ≤ ∑' k : ℕ, a k * Real.exp (c * (k : ℝ)) :=
    tsum_nonneg fun k => mul_nonneg (ha k) (Real.exp_pos _).le
  have hsumC : (∑' k : ℕ, a k * Real.exp (c * (k : ℝ))) ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, by dsimp [C]; linarith, fun N => ?_⟩
  calc
    (∑' k : ℕ, if N ≤ k then ENNReal.ofReal (a k) else 0) ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-c * (N : ℝ))) *
          ENNReal.ofReal (a k * Real.exp (c * (k : ℝ))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : N ≤ k
      · rw [ite_eq_left hk, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
        calc
          a k = a k * Real.exp 0 := by simp
          _ ≤ a k * Real.exp (-c * (N : ℝ) + c * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (ha k)
          _ = Real.exp (-c * (N : ℝ)) * (a k * Real.exp (c * (k : ℝ))) := by
            rw [Real.exp_add]
            ring
      · simp only [ite_eq_right hk, zero_le]
    _ = ENNReal.ofReal (Real.exp (-c * (N : ℝ))) *
        ENNReal.ofReal (∑' k : ℕ, a k * Real.exp (c * (k : ℝ))) := by
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (ha k) (Real.exp_pos _).le) hs]
    _ ≤ ENNReal.ofReal (Real.exp (-c * (N : ℝ))) * ENNReal.ofReal C := by
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsumC) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ring

/-- The enclosing-cluster series has an exponential tail, with constants
depending only on dimension. -/
theorem repairPeierlsSeries_le_exp (d : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ,
      (∑' k : ℕ, if N ≤ k then
        (2 * (k : ℝ≥0∞) + 1) ^ d * (2⁻¹ : ℝ≥0∞) ^ ((k - 1) / 2) else 0) ≤
        ENNReal.ofReal (C * Real.exp (-c * (N : ℝ))) := by
  have hc : 0 < Real.log 2 / 4 := by positivity
  obtain ⟨C, hC, hb⟩ := tail_tsum_le_exp_of_weighted_summable
    (repairPeierlsTerm_nonneg d) hc (summable_repairPeierlsTerm_weighted d)
  have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine ⟨C, Real.log 2 / 4, hC, hc, fun N => ?_⟩
  convert hb N using 1
  apply tsum_congr
  intro k
  split_ifs
  · simp only [repairPeierlsTerm]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), hhalf]
    norm_num [ENNReal.ofReal_add, ENNReal.ofReal_mul]
  · rfl

/-- SV-07.10: the constructed fine-only radius has an exponential tail.
The constants are chosen before the probability space, fine labels,
cutoffs and deterministic endpoint; they depend only on dimension once
the Peierls threshold is met. -/
theorem fineRepairRadius_tail_exponential {d : ℕ} (hd : 2 ≤ d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        (closed : HigherDimLFPP.Perc.Zd d → Set Ω)
        (hf : ∀ ω, {z | ω ∈ closed z}.Finite)
        {range : ℕ} {ε θ : ℝ≥0∞},
        (∀ z, P (closed z) ≤ ε) → HigherDimLFPP.Perc.ProductBound P closed range →
        θ ≤ 1 → ε ≤ θ ^ ((range + 1) ^ d) → (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ →
        ∀ (v : HigherDimLFPP.Perc.Zd d) (t : ℝ), 1 ≤ t →
          P {ω | t < (fineRepairRadius hd {z | ω ∉ closed z}
            (by simpa only [compl_ofPred, not_not] using hf ω) v : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-c * t)) := by
  obtain ⟨C, c, hC, hc, hseries⟩ := repairPeierlsSeries_le_exp d
  refine ⟨C * Real.exp c, c, mul_pos hC (Real.exp_pos _), hc, ?_⟩
  intro Ω _ P closed hf range ε θ hε hind hθ1 hεθ hθ v t ht
  have hfloor : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
  have hsub : {ω | t < (fineRepairRadius hd {z | ω ∉ closed z}
      (by simpa only [compl_ofPred, not_not] using hf ω) v : ℝ)} ⊆
      {ω | ⌊t⌋₊ < fineRepairRadius hd {z | ω ∉ closed z}
        (by simpa only [compl_ofPred, not_not] using hf ω) v} := by
    intro ω hω
    have h := (Nat.floor_le (show 0 ≤ t by linarith)).trans_lt hω
    exact_mod_cast h
  have hprob := fineRepairRadius_tail_series hd P closed hf hε hind hθ1 hεθ hθ v hfloor
  refine (measure_mono hsub).trans (hprob.trans ((hseries ⌊t⌋₊).trans ?_))
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  have htfloor := Nat.lt_floor_add_one t
  nlinarith

/-- Polynomially many edges can be summed against an exponential
radius tail. This uses the pinned polynomial-geometric summability
theorem, with a one-step shift. -/
theorem summable_box_card_exp (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun t : ℕ => (2 * (t : ℝ) + 1) ^ d * Real.exp (-c * (t : ℝ))) := by
  have hs₀ := Real.summable_pow_mul_exp_neg_nat_mul d hc
  have hs₁ : Summable (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ d *
      Real.exp (-c * ((t + 1 : ℕ) : ℝ))) := (summable_nat_add_iff 1).mpr hs₀
  have hs : Summable (fun t : ℕ => ((t : ℝ) + 1) ^ d * Real.exp (-c * (t : ℝ))) := by
    apply (hs₁.mul_right (Real.exp c)).congr
    intro t
    simp only [Nat.cast_add, Nat.cast_one, mul_assoc, ← Real.exp_add]
    rw [show -c * ((t : ℝ) + 1) + c = -c * (t : ℝ) by ring]
  apply (hs.mul_left (3 ^ d)).of_nonneg_of_le
  · intro t
    positivity
  · intro t
    have hp : (2 * (t : ℝ) + 1) ^ d ≤ (3 * ((t : ℝ) + 1)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]) d
    rw [mul_pow] at hp
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

/-- After Cauchy–Schwarz, the random-box moment contributes only a
polynomial radius factor. The uniform fine-edge moment remains under
one square root. -/
theorem box_moment_sqrt_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp2 : 2 * p ≤ 1)
    (H : ℝ≥0∞) :
    (((N : ℝ≥0∞) ^ (2 * p) * (N : ℝ≥0∞) ^ 2 * H) ^ (1 / 2 : ℝ)) ≤
      (N : ℝ≥0∞) ^ 2 * H ^ (1 / 2 : ℝ) := by
  have hN' : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
  have hpN : (N : ℝ≥0∞) ^ (2 * p) ≤ (N : ℝ≥0∞) ^ 2 := by
    simpa only [ENNReal.rpow_two] using
      (ENNReal.rpow_le_rpow_of_exponent_le hN' (show 2 * p ≤ 2 by linarith))
  have hinner : (N : ℝ≥0∞) ^ (2 * p) * (N : ℝ≥0∞) ^ 2 * H ≤ (N : ℝ≥0∞) ^ 4 * H := by
    calc (N : ℝ≥0∞) ^ (2 * p) * (N : ℝ≥0∞) ^ 2 * H
        ≤ (N : ℝ≥0∞) ^ 2 * (N : ℝ≥0∞) ^ 2 * H := by gcongr
      _ = (N : ℝ≥0∞) ^ 4 * H := by rw [← pow_add]
  refine (ENNReal.rpow_le_rpow hinner (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- The endpoint repair exponent is strictly better than the target
coarse exponent throughout the stated positive-Q parameter range. -/
theorem endpoint_decay_exceeds_chi {ξ Q p : ℝ} (hξ : 0 < ξ) (hp : p * ξ < 2 * Q) :
    1 - ξ * Q < 1 - p * ξ ^ 2 / 2 := by
  have h := mul_lt_mul_of_pos_left hp hξ
  nlinarith

/-- The probability bookkeeping in SV-07.11: the good event uses
subadditivity of the `p`th power, and failure uses Cauchy–Schwarz with
the `2p` moment of a fixed fallback chain. Correlation with failure is
allowed. This is an integration helper, not a substitute assumption
for the geometric replacement or endpoint construction. -/
theorem upper_comparison_moment_assembly {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E : Set Ω} (hE : MeasurableSet E)
    {D M S₀ S₁ V : Ω → ℝ≥0∞}
    (hM : AEMeasurable M P) (hS₀ : AEMeasurable S₀ P)
    (hS₁ : AEMeasurable S₁ P) (hV : AEMeasurable V P)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hgood : ∀ ω ∈ E, D ω ≤ M ω + S₀ ω + S₁ ω)
    (hbad : ∀ ω ∉ E, D ω ≤ V ω) :
    (∫⁻ ω, D ω ^ p ∂P) ≤
      (∫⁻ ω, M ω ^ p ∂P) + (∫⁻ ω, S₀ ω ^ p ∂P) +
        (∫⁻ ω, S₁ ω ^ p ∂P) +
        (P Eᶜ) ^ (1 / 2 : ℝ) * (∫⁻ ω, V ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) := by
  have hpoint : ∀ ω, D ω ^ p ≤ M ω ^ p + S₀ ω ^ p + S₁ ω ^ p +
      Eᶜ.indicator (fun ω => V ω ^ p) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · have hadd : (M ω + S₀ ω + S₁ ω) ^ p ≤ M ω ^ p + S₀ ω ^ p + S₁ ω ^ p :=
        (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans
          (add_le_add (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1) le_rfl)
      exact (ENNReal.rpow_le_rpow (hgood ω hω) hp.le).trans
        (hadd.trans (le_add_of_nonneg_right zero_le))
    · rw [Set.indicator_of_mem (show ω ∈ Eᶜ from hω)]
      exact (ENNReal.rpow_le_rpow (hbad ω hω) hp.le).trans
        (le_add_of_nonneg_left zero_le)
  calc
    (∫⁻ ω, D ω ^ p ∂P) ≤ ∫⁻ ω,
        M ω ^ p + S₀ ω ^ p + S₁ ω ^ p + Eᶜ.indicator (fun ω => V ω ^ p) ω ∂P :=
      lintegral_mono hpoint
    _ = (∫⁻ ω, M ω ^ p ∂P) + (∫⁻ ω, S₀ ω ^ p ∂P) +
        (∫⁻ ω, S₁ ω ^ p ∂P) + (∫⁻ ω, Eᶜ.indicator (fun ω => V ω ^ p) ω ∂P) := by
      have h₁ := lintegral_add_left'
        (((hM.pow_const p).add (hS₀.pow_const p)).add (hS₁.pow_const p))
        (Eᶜ.indicator (fun ω => V ω ^ p))
      have h₂ := lintegral_add_left' ((hM.pow_const p).add (hS₀.pow_const p)) (fun ω => S₁ ω ^ p)
      have h₃ := lintegral_add_left' (hM.pow_const p) (fun ω => S₀ ω ^ p)
      simp only [Pi.add_apply] at h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    _ ≤ _ := add_le_add le_rfl
      (lintegral_indicator_rpow_le_cauchySchwarz P hE.compl hV p)

end PositiveQMetric
