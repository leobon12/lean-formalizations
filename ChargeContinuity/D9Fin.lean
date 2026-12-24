import ChargeContinuity.D9Trial
import ChargeContinuity.D9Num

/-!
# `StD9`, part 6: all trials at once

* `ratio_of`: the units at `s`, `t` have a ratio in `[e^{-v/10}, e^{v/10}]`.
* `trial_concl`: all assertions about one trial, deterministic.
* `all_good`: the union bound over frames, trials and the two parameters.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D9
variable {d : ℕ}

theorem ratio_of {η : PinDensity (Space d)} {χ : ℝ → ℝ} {G : Distr d} {o : Space d} {k : ℕ} {s t M E B v F N : ℝ} (hv : 0 < v) (hB : 10 ≤ B) (hE : 0 ≤ E) (hM : 0 ≤ M) (hEM : E + M ≤ B) (hF : Big B (1 / v) F N k) (hst : |s - t| * F ≤ 1)
    (hχ : |χ s - χ t| ≤ E * |s - t|) (hm : |pinM η G o (msh k)| ≤ M * (k + 1)) : |Real.log (unitS η χ s G o (msh k) / unitS η χ t G o (msh k))| ≤ v / 10 := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [Real.log_div (unitS_pos η χ s _ _ (msh_pos k)).ne' (unitS_pos η χ t _ _ (msh_pos k)).ne', log_unitS, log_unitS]
  set m := pinM η G o (msh k)
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have e : -(χ s * (k * Real.log 2)) + s * m - (-(χ t * (k * Real.log 2)) + t * m) = -((χ s - χ t) * (k * Real.log 2)) + (s - t) * m := by ring
  rw [e]
  have h1 : |(χ s - χ t) * (k * Real.log 2)| ≤ E * |s - t| * (k + 1) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * Real.log 2)]
    exact mul_le_mul hχ (by nlinarith) (by positivity) (by positivity)
  have h2 : |(s - t) * m| ≤ |s - t| * (M * (k + 1)) := by rw [abs_mul]; gcongr
  have h4 : |s - t| * (B * (k + 1)) * (B * (1 / v)) ≤ 1 := by
    refine le_trans ?_ hst
    calc |s - t| * (B * (k + 1)) * (B * (1 / v)) = |s - t| * (B * (1 / v) * (B * (k + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF.mul (abs_nonneg _)
  have h5 : |s - t| * (B * (k + 1)) ≤ v / 10 := by
    have h6 : 0 ≤ |s - t| * (B * (k + 1)) := by positivity
    have h8 : |s - t| * (B * (k + 1)) * B ≤ v := by
      calc |s - t| * (B * (k + 1)) * B = |s - t| * (B * (k + 1)) * (B * (1 / v)) * v := by field_simp
        _ ≤ 1 * v := by gcongr
        _ = v := one_mul v
    nlinarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  calc _ ≤ E * |s - t| * (k + 1) + |s - t| * (M * (k + 1)) := add_le_add h1 h2
    _ = |s - t| * ((E + M) * (k + 1)) := by ring
    _ ≤ |s - t| * (B * (k + 1)) := by gcongr
    _ ≤ v / 10 := h5

variable [NeZero d]

/-- **All about one trial.** -/
theorem trial_concl {D : ℝ → Distr d → LSCMetric (Space d)} {χ : ℝ → ℝ} {w : Space d → ℝ} {Pw : ℝ} {η φ : PinDensity (Space d)} {g : Distr d} {O : Space d ≃ₗᵢ[ℝ] Space d} {o : Space d} {k : ℕ} {a b s t u δ x F N M Λ Lq B : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 ≤ N) (hM : 0 ≤ M) (hΛ : ∀ t ∈ Icc a b, |χ t| ≤ Λ) (hL : 0 ≤ Lq) (hlip : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |chg χ t - chg χ s| ≤ Lq * |t - s|)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hu : u ∈ ({s, t} : Set ℝ)) (hF : Big B x F N k) (hst : |s - t| * F ≤ 1) (hB1 : 2 * Lq / δ ≤ B) (hB2 : Λ + b * M ≤ B) (hB3 : Λ / a + 1 + M ≤ B)
    (hm : |pinM η (rotF O g) o (msh k)| ≤ M * (k + 1)) (hg : Good D χ w Pw (rotP O φ) δ u N (pinF η (rotF O g) o (msh k))) : TrialEv D χ w Pw η φ g O o (msh k) u s t (δ / 2) F := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have huI : u ∈ Icc a b := by
    rcases hu with h | h
    · rw [h]; exact hs
    · rw [mem_singleton_iff.1 h]; exact ht
  have hust : |u - s| ≤ |s - t| ∧ |u - t| ≤ |s - t| := by
    rcases hu with h | h
    · rw [h]; simp
    · rw [mem_singleton_iff.1 h]; simp [abs_sub_comm]
  have hu0 := ha.trans_le huI.1
  have hb : 0 < b := hu0.trans_le huI.2
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ u huI)
  have t4 : 0 ≤ Λ / a := by positivity
  have hLst : Lq * |s - t| ≤ δ / 2 := by
    have h1 : |s - t| * B ≤ 1 := (mul_le_mul_of_nonneg_left hF.le (abs_nonneg _)).trans hst
    rw [div_le_iff₀ hδ] at hB1
    nlinarith [abs_nonneg (s - t)]
  have hchg : |chg χ u - δ| ≤ Λ / a + 1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_of_pos hδ]; exact hδ1))
    rw [chg, abs_div, abs_of_pos hu0]
    exact div_le_div₀ hΛ0 (hΛ u huI) ha huI.1
  have hbM : 0 ≤ b * M := by positivity
  refine trialEv_of (M := M * (k + 1)) (Λ := Λ) (b := b) (Q := Λ / a + 1) hg hN hm (by rw [abs_of_pos hu0]; exact huI.2) (hΛ u huI) hchg
    ((hlip u huI s hs).trans ((mul_le_mul_of_nonneg_left hust.1 hL).trans hLst)) ((hlip u huI t ht).trans ((mul_le_mul_of_nonneg_left hust.2 hL).trans hLst)) ?_ hF.exp hF.add ?_
  · refine (Real.exp_le_exp.2 ?_).trans hF.expk
    calc Λ * k + b * (M * (k + 1)) ≤ (Λ + b * M) * (k + 1) := by nlinarith
      _ ≤ B * (k + 1) := by gcongr
  · refine le_trans ?_ hF.mulk
    calc (Λ / a + 1) * k + M * (k + 1) ≤ (Λ / a + 1 + M) * (k + 1) := by nlinarith
      _ ≤ B * (k + 1) := by gcongr

/-- **The data of all trials**, for all frames of `𝒪` and both parameters. `h`: the bound in the field pinned by `η`, for one standard Borel noise. -/
theorem all_good {K : NoiseKernel d} (hd : 2 ≤ d) {D : ℝ → Distr d → LSCMetric (Space d)} {χ : ℝ → ℝ} {w : Space d → ℝ} {Pw : ℝ} {η φ : PinDensity (Space d)} {δ a b C p' y N' s t : ℝ} (hC : 0 < C) (hp : 0 < p') (𝒪 : Finset (Space d ≃ₗᵢ[ℝ] Space d))
    {Ω₀ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀) (h : ∀ O ∈ 𝒪, ∀ u ∈ Icc a b, Off P₀ (C * Real.exp (-y)) fun ω => Good D χ w Pw (rotP O φ) δ u N' (nf S₀ (.pin η) ω))
    {J : ℕ} (hy : y = 8 * C * (𝒪.card * J + 1) / p' + 1) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : Nm d) (o : Fin J → Space d) (k : ℕ) :
    Off P (p' / 4) fun ω => ∀ O ∈ 𝒪, ∀ l, ∀ u ∈ ({s, t} : Set ℝ), Good D χ w Pw (rotP O φ) δ u N' (pinF η (rotF O (nf S ν ω)) (o l) (msh k)) := by
  classical
  have h1 := off_finset (P := P) (𝒪 ×ˢ ((Finset.univ : Finset (Fin J)) ×ˢ ({s, t} : Finset ℝ))) (A := fun e ω => Good D χ w Pw (rotP e.1 φ) δ e.2.2 N' (pinF η (rotF e.1 (nf S ν ω)) (o e.2.1) (msh k))) (p := C * Real.exp (-y)) fun e he => by
    obtain ⟨he1, he2⟩ := Finset.mem_product.1 he
    have he3 := (Finset.mem_product.1 he2).2
    have hu : e.2.2 ∈ Icc a b := by
      rcases Finset.mem_insert.1 he3 with h | h
      · rw [h]; exact hs
      · rw [Finset.mem_singleton.1 h]; exact ht
    exact transfer_trial hd S₀ S ν η e.1 (o e.2.1) (msh_pos k) (Q := Good D χ w Pw (rotP e.1 φ) δ e.2.2 N') (h e.1 he1 e.2.2 hu)
  refine (h1.le ?_).mono fun ω h2 O hO l u hu => h2 (O, l, u) (Finset.mem_product.2 ⟨hO, Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩⟩)
  · have h3 : (({s, t} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    refine le_trans ?_ (union_num hC (Nat.cast_nonneg _) J.cast_nonneg hp hy)
    gcongr
  · rcases hu with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · rw [mem_singleton_iff.1 h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end ChargeContinuity.D9
