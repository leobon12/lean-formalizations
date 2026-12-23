import NonposCharge.Proofs.S12LocC
import NonposCharge.Proofs.S12LocF

/-!
# Theorem 12.4 (`thm:localconv`), local convergence: `local_convergence`

The first assertion is `Loc12.exists_localLimit`. For (12.3): by `Loc12.ratio_unique` the limit `ϰ` of `a_{t+s}/a_t` exists for `s > 0`, then `a_{t+js}/a_t → ϰ^j`, and the bounds of Theorem 8.6(a)
give `ϰ = 2^{-χs}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace Loc12

theorem le_of_pow_le {x y C : ℝ} (hy : 0 < y) (h : ∀ j : ℕ, x ^ j ≤ C * y ^ j) : x ≤ y := by
  by_contra! hlt
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hy).2 hlt)).eventually (eventually_gt_atTop C)).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hy j)] at hj
  exact absurd (h j) (not_le.2 hj)

/-- Two-sided exponential bounds with an arbitrary loss `δ` determine a geometric sequence. -/
theorem eq_of_pow_bounds {l χ s : ℝ} (hl : 0 < l)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, C⁻¹ * (2 : ℝ) ^ (-(χ + δ) * (j * s)) ≤ l ^ j ∧ l ^ j ≤ C * (2 : ℝ) ^ (-(χ - δ) * (j * s))) :
    l = (2 : ℝ) ^ (-(χ * s)) := by
  have e : ∀ (b : ℝ) (j : ℕ), (2 : ℝ) ^ (b * (j * s)) = ((2 : ℝ) ^ (b * s)) ^ j := fun b j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have h1 : ∀ δ : ℝ, 0 < δ → (2 : ℝ) ^ (-(χ + δ) * s) ≤ l ∧ l ≤ (2 : ℝ) ^ (-(χ - δ) * s) := fun δ hδ => by
    obtain ⟨C, hC, hj⟩ := h δ hδ
    simp only [e] at hj
    exact ⟨le_of_pow_le hl fun j => (inv_mul_le_iff₀ hC).1 (hj j).1, le_of_pow_le (by positivity) fun j => (hj j).2⟩
  have hc : ∀ f : ℝ → ℝ, Continuous f → f 0 = -(χ * s) → Tendsto (fun δ => (2 : ℝ) ^ f δ) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (-(χ * s)))) := fun f hf h0 => by
    rw [← h0]
    exact ((Real.continuous_const_rpow (two_ne_zero)).comp hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto (hc (fun δ => -(χ - δ) * s) (by fun_prop) (by ring)) ?_) (le_of_tendsto (hc (fun δ => -(χ + δ) * s) (by fun_prop) (by ring)) ?_)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using (h1 δ hδ).2
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using (h1 δ hδ).1

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The limit of `a_t/a_{t+s}` exists. -/
theorem exists_ratio_limit (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {s : ℝ≥0} (hs : 0 < s) :
    ∃ k : PosReal, Tendsto (fun t : ℝ≥0 => toPos (S.a ξ t) * (toPos (S.a ξ (t + s)))⁻¹) atTop (𝓝 k) := by
  let q : ℝ≥0 → PosReal := fun t => toPos (S.a ξ t) * (toPos (S.a ξ (t + s)))⁻¹
  have hqv : ∀ t, (q t : ℝ) = (S.a ξ (t + s) / S.a ξ t)⁻¹ := fun t => by
    change ((toPos (S.a ξ t) : PosReal) : ℝ) * ((toPos (S.a ξ (t + s)) : PosReal) : ℝ)⁻¹ = _
    rw [coe_toPos (S.a_pos hξ _), coe_toPos (S.a_pos hξ _), inv_div, div_eq_mul_inv]
  obtain ⟨C, hC, hb⟩ := Clo.exists_ratio hd K hξ hq one_pos
  have hA : 0 < C⁻¹ * (2 : ℝ) ^ (-(chi K ξ + 1) * s) := by positivity
  have hB : 0 < C * (2 : ℝ) ^ (-(chi K ξ - 1) * s) := by positivity
  have hI : ∀ t, q t ∈ Icc (⟨_, inv_pos.2 hB⟩ : PosReal) ⟨_, inv_pos.2 hA⟩ := fun t => by
    obtain ⟨h1, h2⟩ := hb S t s
    refine ⟨?_, ?_⟩
    · rw [← Subtype.coe_le_coe, hqv]; exact inv_anti₀ (hA.trans_le h1) h2
    · rw [← Subtype.coe_le_coe, hqv]; exact inv_anti₀ hA h1
  have hc := S10Lim.isCompact_Icc_posReal (⟨_, inv_pos.2 hB⟩ : PosReal) ⟨_, inv_pos.2 hA⟩
  obtain ⟨k, -, φ, hφ, hk⟩ := hc.tendsto_subseq fun n : ℕ => hI n
  have ht₀ : Tendsto (fun n : ℕ => ((φ n : ℕ) : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  refine ⟨k, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨k', -, ms, hms, hk'⟩ := hc.tendsto_subseq fun n => hI (ns n)
  have e : k = k' := ratio_unique hd hξ hq S hs (T := ![fun n => ((φ n : ℕ) : ℝ≥0), fun n => ns (ms n)]) (k := ![k, k'])
    (Fin.forall_fin_two.2 ⟨ht₀, hns.comp hms.tendsto_atTop⟩) (Fin.forall_fin_two.2 ⟨hk, hk'⟩)
  exact ⟨ms, e ▸ hk'⟩

/-- (12.3) for `s > 0`. -/
theorem ratio_tendsto (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun t : ℝ≥0 => S.a ξ (t + s) / S.a ξ t) atTop (𝓝 ((2 : ℝ) ^ (-(chi K ξ * s)))) := by
  obtain ⟨k, hk⟩ := exists_ratio_limit hd hξ hq S hs
  have ha := fun t => S.a_pos hξ t
  have h1 : Tendsto (fun t : ℝ≥0 => S.a ξ (t + s) / S.a ξ t) atTop (𝓝 (k : ℝ)⁻¹) := by
    refine (((continuous_subtype_val.tendsto k).comp hk).inv₀ k.2.ne').congr fun t => ?_
    change (((toPos (S.a ξ t) : PosReal) : ℝ) * ((toPos (S.a ξ (t + s)) : PosReal) : ℝ)⁻¹)⁻¹ = _
    rw [coe_toPos (ha _), coe_toPos (ha _), ← div_eq_mul_inv, inv_div]
  have h2 : ∀ j : ℕ, Tendsto (fun t : ℝ≥0 => S.a ξ (t + j * s) / S.a ξ t) atTop (𝓝 ((k : ℝ)⁻¹ ^ j)) := fun j => by
    induction j with
    | zero =>
      refine tendsto_const_nhds.congr fun t => ?_
      rw [pow_zero, Nat.cast_zero, zero_mul, add_zero, div_self (ha t).ne']
    | succ j ih =>
      have h3 : Tendsto (fun t : ℝ≥0 => t + j * s) atTop atTop := tendsto_atTop_mono (fun _ => le_self_add) tendsto_id
      rw [pow_succ]
      refine (ih.mul (h1.comp h3)).congr fun t => ?_
      have e : t + ((j + 1 : ℕ) : ℝ≥0) * s = t + j * s + s := by push_cast; ring
      rw [Function.comp_apply, e, mul_comm, div_mul_div_cancel₀ (ha _).ne']
  have h4 : (k : ℝ)⁻¹ = (2 : ℝ) ^ (-(chi K ξ * s)) := eq_of_pow_bounds (inv_pos.2 k.2) fun δ hδ => by
    obtain ⟨C, hC, hb⟩ := Clo.exists_ratio hd K hξ hq hδ
    refine ⟨C, hC, fun j => ?_⟩
    have h5 := fun t => hb S t (j * s)
    simp only [NNReal.coe_mul, NNReal.coe_natCast] at h5
    exact ⟨ge_of_tendsto' (h2 j) fun t => (h5 t).1, le_of_tendsto' (h2 j) fun t => (h5 t).2⟩
  rwa [h4] at h1

end Loc12

open Loc12

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Theorem 12.4** (`thm:localconv`), local convergence. -/
theorem local_convergence (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    (∃ Dinf : Noise d → ExtMetric (Space d), IsLocalLimitMetric K ξ Dinf) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s : ℝ),
      Tendsto (fun t : ℝ => S.a ξ (t + s).toNNReal / S.a ξ t.toNNReal) atTop (𝓝 ((2 : ℝ) ^ (-(chi K ξ * s)))) := by
  refine ⟨exists_localLimit hd hξ hq, fun {Ω _ P} S s => ?_⟩
  have ha := fun t => S.a_pos hξ t
  have htop : Tendsto (fun t : ℝ => t.toNNReal) atTop atTop := tendsto_real_toNNReal_atTop
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hs' : 0 < (-s).toNNReal := Real.toNNReal_pos.2 (neg_pos.2 hs)
    have h1 := (ratio_tendsto hd hξ hq S hs').comp (htop.comp (tendsto_atTop_add_const_right atTop s tendsto_id))
    have h2 := h1.inv₀ (by positivity)
    have e : ((2 : ℝ) ^ (-(chi K ξ * ((-s).toNNReal : ℝ))))⁻¹ = (2 : ℝ) ^ (-(chi K ξ * s)) := by
      rw [← Real.rpow_neg two_pos.le, Real.coe_toNNReal _ (neg_pos.2 hs).le]; congr 1; ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (-s)] with t ht
    have e1 : (t + s).toNNReal + (-s).toNNReal = t.toNNReal := by
      rw [← Real.toNNReal_add (by linarith) (by linarith)]; congr 1; ring
    simp only [Function.comp_apply, id, e1, inv_div]
  · refine tendsto_const_nhds.congr fun t => ?_
    rw [add_zero, div_self (ha _).ne', mul_zero, neg_zero, Real.rpow_zero]
  · have h1 := (ratio_tendsto hd hξ hq S (Real.toNNReal_pos.2 hs)).comp htop
    rw [Real.coe_toNNReal _ hs.le] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp_apply, Real.toNNReal_add ht hs.le]

end NonposCharge.Proofs
