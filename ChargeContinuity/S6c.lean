import ChargeContinuity.SkelS
import ChargeContinuity.B7
import ChargeContinuity.B6Main
import ChargeContinuity.B5Main
import ChargeContinuity.B3
import ChargeContinuity.B9Prob
import ChargeContinuity.D1Prob

/-!
# Regular points leave small balls cheaply, uniformly in `s ∈ S`

`main (hd : 2 ≤ d) (hS6a : StS6a d) : StS6c d`. Of `StS6a` only (up) is used; `StB3`, `StB5`, `StB6`, `StB7` are imported.

1. `bc`: Borel–Cantelli for failure probabilities `C exp(Ck - cε²k²/log(k+2))`.
2. `exists_links`: the data `D1.Det` for all `s ∈ S` at once, with one system of representatives and one random threshold. `StB5` with `T = S`, `R` from `StS6a`; the exits (`ex`) are not needed, so `θ = 0` there.
3. `main`: `D1.reach` at the level `k`: the cost is at most `R e^{b|H| - 2κδk}`, `κ = a log 2/4`, for every `s ∈ S` with `q ≤ q(s)`. So `ρ = 2^{-k}` for a large `k` which does not depend on `s`, `x`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S6c

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem hB7 (K : NoiseKernel d) : StB7 d K :=
  have h5 : StB5 d K := B5.main (B3.main K)
  B7.main h5 (B6.main h5)

/-- **Borel–Cantelli** for the failure probabilities of Section 2 -/
theorem bc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) {A : ℕ → Ω → Prop} (k₀ : ℕ)
    (h : ∀ k : ℕ, k₀ ≤ k → Off P (C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) (A k)) : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, A k ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ω ∉ {ω | k₀ ≤ k ∧ ¬ A k ω} := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun k : ℕ => ENNReal.ofReal (C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)))) fun k => ?_))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (B9.summable_fail hc hC hε)]
      exact ENNReal.ofReal_ne_top
    · by_cases hk : k₀ ≤ k
      · exact (measure_mono fun ω hω => hω.2).trans (h k hk)
      · simp [hk]
  filter_upwards [h1] with ω h2
  filter_upwards [h2, eventually_ge_atTop k₀] with k h3 hk
  by_contra h4
  exact h3 ⟨hk, h4⟩

/-- **The links at all large levels, for all `s ∈ T` at once** -/
theorem exists_links (hd : 2 ≤ d) (K : NoiseKernel d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (b Λ β R : ℝ) (T : Set ℝ), 0 < b → IsPar K χ D b Λ T → 0 ≤ β → β < √(2 * d) → 1 ≤ R → Up K χ D β T R pm →
    ∀ (φ : PinDensity (Space d)) (ρ : ℝ), 0 ≤ ρ → ∃ Λ' Ca : ℝ, 0 < Λ' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P,
      ∃ (Rep : ℕ → Set (Space d)) (N : ℝ) (Ψ : ℝ → ℝ), ∀ s ∈ T, D1.Det (D s (S.h ω)).toExtMetric Rep (fun k x => smoothAvg φ (S.h ω) k x) (8 * (d + 1)) Λ' R 0 (χ s) s Ca N ρ Ψ := by
  obtain ⟨pm, hpm, h5⟩ := B5.main (B3.main K) hd
  refine ⟨pm, hpm, fun χ D b Λ β R T hb hpar hβ hβ' hR hUp φ ρ hρ => ?_⟩
  set F : Set (Space d) := Metric.closedBall 0 (ρ + 2) with hFd
  have hF : Bornology.IsBounded F := Metric.isBounded_closedBall
  obtain ⟨Λ', c3, C3, Φ, hΛ', hc3, hC3, -, g3⟩ := h5 b Λ (ρ + 2) (8 * (d + 1)) (by linarith) le_rfl
  obtain ⟨c4, C4, hc4, hC4, g4⟩ := A2.H_osc_tail K hd φ hF (Polynomial.C 1)
  obtain ⟨c5, C5, hc5, hC5, g5⟩ := A2.depth_tail K hd φ hF (Polynomial.C 2) (show (0 : ℝ) ≤ 12 by norm_num)
  obtain ⟨Ca, C6, c6, -, hC6, hc6, g6⟩ := D1.avg_linear hd K φ hF
  refine ⟨Λ', Ca, hΛ', fun {Ω _ P} S => ?_⟩
  set B : ℕ := ⌈1 + b⌉₊ + 1
  have hBb : 1 + b ≤ B := (Nat.le_ceil _).trans (by simp [B])
  have hBm : ∀ m : ℕ, 1 ≤ m → 1 ≤ B * m := fun m hm => Nat.mul_pos (Nat.succ_pos _) hm
  obtain ⟨Rep, -, hRep⟩ := g3 χ D β T R hpar hβ hβ' hR hUp S
  have hinv : ∀ m : ℕ, 1 ≤ m → 0 < 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 1 := fun m hm => by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact this⟩
  have o3 : ∀ m : ℕ, 1 ≤ m → ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ x ∈ F, Linked (fun s => (D s (S.h ω)).toExtMetric) T (Rep ω) (8 * (d + 1)) Λ' (fun s => R * Real.exp (1 / (m : ℝ) * k) * uk S χ k s x ω) k x := fun m hm =>
    bc hc3 hC3 (hinv m hm).1 ⌈Φ (1 / (1 / (m : ℝ)))⌉₊ fun k hk => hRep S.h (Or.inr rfl) _ k (hinv m hm).1 (hinv m hm).2 ((Nat.le_ceil _).trans (by exact_mod_cast hk))
  have o4 : ∀ m : ℕ, 1 ≤ m → ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ x ∈ F, |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ 1 / (m : ℝ) * k := fun m hm =>
    bc hc4 hC4 (hinv m hm).1 0 fun k _ => by
      refine le_trans (measure_mono fun ω hω => ?_) ((g4 S k (1 / (m : ℝ) * k) (by positivity)).trans_eq (by rw [mul_pow, ← mul_assoc]))
      simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, hω⟩ := hω
      exact ⟨x, hx, x, by simp, by simpa using hω⟩
  have o5 : ∀ m : ℕ, 1 ≤ m → ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ x ∈ F, ∀ z : Space d, ‖x - z‖ ≤ 2 * msh k → |smoothAvg φ (S.h ω) (k + D1.sh k) z - smoothAvg φ (S.h ω) k x| ≤ 1 / (m : ℝ) * k := fun m hm =>
    bc hc5 hC5 (hinv m hm).1 0 fun k _ => by
      refine le_trans (measure_mono fun ω hω => ?_) ((g5 S k (1 / (m : ℝ) * k) (by positivity)).trans_eq (by rw [mul_pow, ← mul_assoc]))
      simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, z, hz, hω⟩ := hω
      exact ⟨D1.sh k, D1.sh_le_log k, x, hx, z, by rw [Polynomial.eval_C]; exact hz, hω⟩
  have o6 : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ k : ℕ, (N : ℝ) ≤ k → ∀ x ∈ F, |smoothAvg φ (S.h ω) k x| ≤ Ca * k := by
    refine off_zero.1 (le_of_tendsto_of_tendsto (b := atTop (α := ℕ)) tendsto_const_nhds (g := fun n : ℕ => ENNReal.ofReal (C6 * Real.exp (-(c6 * n)))) (ENNReal.tendsto_ofReal ?_) ?_)
    · have h1 : Tendsto (fun n : ℕ => Real.exp (-(c6 * n))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc6)
      simpa using h1.const_mul C6
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (g6 S n (by exact_mod_cast hn)).mono fun ω hω => ⟨n, hω⟩
  filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 (o3 m), ae_all_iff.2 fun m => ae_all_iff.2 (o4 m), ae_all_iff.2 fun m => ae_all_iff.2 (o5 m), o6] with ω w3 w4 w5 ⟨N, w6⟩
  have key : ∀ m : ℕ, ∃ n : ℕ, 1 ≤ m → ∀ k : ℕ, n ≤ k →
      (∀ x ∈ F, Linked (fun s => (D s (S.h ω)).toExtMetric) T (Rep ω) (8 * (d + 1)) Λ' (fun s => R * Real.exp (1 / ((B * m : ℕ) : ℝ) * k) * uk S χ k s x ω) k x) ∧
      (∀ x ∈ F, |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ 1 / ((B * m : ℕ) : ℝ) * k) ∧
      ∀ x ∈ F, ∀ z : Space d, ‖x - z‖ ≤ 2 * msh k → |smoothAvg φ (S.h ω) (k + D1.sh k) z - smoothAvg φ (S.h ω) k x| ≤ 1 / (m : ℝ) * k := fun m => by
    by_cases hm : 1 ≤ m
    · obtain ⟨n, hn⟩ := eventually_atTop.1 ((w3 (B * m) (hBm m hm)).and ((w4 (B * m) (hBm m hm)).and (w5 m hm)))
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose n hn using key
  have hlev : ∀ {m k : ℕ}, (N : ℝ) + (n ⌊(m : ℝ)⌋₊ : ℝ) ≤ k → n m ≤ k := fun {m k} h => by
    rw [Nat.floor_natCast] at h
    have h1 : (0 : ℝ) ≤ N := N.cast_nonneg
    exact_mod_cast (by linarith : (n m : ℝ) ≤ k)
  refine ⟨Rep ω, N, fun x => n ⌊x⌋₊, fun s hs => ⟨fun m k hm hk z hz => ?_, fun m k hm hk => (hn m hm k (hlev hk)).2.2, fun m k _ _ x _ γ u v _ _ _ => by simp, fun k hk x hx => w6 k hk x hx⟩⟩
  obtain ⟨h1, h2, -⟩ := hn m hm k (hlev hk)
  have h3 := h1 z hz
  have h4 := (D1.unit_cmp (χ := χ s) (hpar.pos s hs).le (hpar.le s hs) hBb hm (h2 z hz)).1
  have h5 : R * Real.exp (1 / ((B * m : ℕ) : ℝ) * k) * uk S χ k s z ω ≤ R * Real.exp (1 / (m : ℝ) * k) * (msh k ^ χ s * Real.exp (s * smoothAvg φ (S.h ω) k z)) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (by linarith)
  exact ⟨h3.rep, fun y hy v hv w hw e1 e2 => (h3.join y hy v hv w hw e1 e2 s hs).trans (ENNReal.ofReal_le_ofReal h5), fun v hv w hw e1 e2 => (h3.link v hv w hw e1 e2 s hs).trans (ENNReal.ofReal_le_ofReal h5)⟩

/-- **`StS6c`**: from `StS6a` -/
theorem main (hd : 2 ≤ d) (hS6a : StS6a d) : StS6c d := by
  intro K χ D hD a b ha hab hI S hS hSI φ hφ q δ H k₀ r hδ Ω _ P N
  have := N.isProbabilityMeasure
  have hb : 0 < b := ha.trans hab
  obtain ⟨pm, hpm, hL⟩ := exists_links hd K
  obtain ⟨⟨β, c, hβ, hβ', hc, hcβ, -⟩, -⟩ := (hB7 K hd χ D hD).2.2 a b ha hab.le
  obtain ⟨θ, R, hdat⟩ := hS6a K χ D hD a b ha hab hI β c hβ.le hβ' hc hcβ S hS hSI pm pm hpm hpm
  have hpar := hdat.isPar (hB7 K) hd hD ha
  have hR0 : 0 ≤ R := zero_le_one.trans hdat.one_le_R
  obtain ⟨Λ', Ca, hΛ', hL⟩ := hL χ D b _ β R S hb hpar hβ.le hβ' hdat.one_le_R hdat.up φ (max r 0) (le_max_right _ _)
  have hreg : ∀ᵐ ω ∂P, ∀ s ∈ S, Tkt.Reg (D s (N.h ω)).toExtMetric :=
    (ae_ball_iff hS).2 fun s hs => A7.ae_reg (hD s (hpar.pos s hs)) P N.h (ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd N).field)
  -- the numbers
  set κ : ℝ := a * Real.log 2 / 4 with hκd
  have hκ : 0 < κ := by have := Real.log_pos one_lt_two; positivity
  set δ' : ℝ := min δ 1 with hδ'd
  have hδ' : 0 < δ' := lt_min hδ one_pos
  obtain ⟨A₀, -, habs⟩ := D1.absorb hκ
  obtain ⟨m, hm⟩ := exists_nat_ge ((1 + 2 * b) / (κ * δ') + 1)
  have hm1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left (by positivity)) hm
  have hacc : (1 + 2 * b) * (1 / (m : ℝ)) ≤ κ * δ' := by
    have h1 : (1 + 2 * b) / (κ * δ') ≤ m := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have he : ‖(EuclideanSpace.single 0 1 : Space d)‖ = 1 := by simp
  filter_upwards [hL N, hreg] with ω ⟨Rep, M, Ψ, hdet⟩ hrg ε hε
  have hnat : ∀ z : ℝ, ∀ᶠ k : ℕ in atTop, z ≤ k := fun z => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  have hlim : Tendsto (fun k : ℕ => R * Real.exp (b * |H| - 2 * κ * δ' * k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => Real.exp (-(2 * κ * δ' * k))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have h2 := h1.const_mul (R * Real.exp (b * |H|))
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2
  obtain ⟨k, l1, l2, l3, l4, l5, l6, l7⟩ := ((hnat (M + Ψ m)).and ((hnat k₀).and ((hnat (16 * (8 * (d + 1)))).and ((hnat (16 * Λ')).and ((hnat (A₀ * (1 / δ') ^ 5)).and ((eventually_ge_atTop 2).and (hlim.eventually_lt_const hε))))))).exists
  refine ⟨msh k, msh_pos k, fun s hs x hx => ?_⟩
  obtain ⟨hsS, hqs⟩ := hs
  have hsI := hSI hsS
  have hs0 : 0 < s := ha.trans_le hsI.1
  obtain ⟨hxr, hxreg⟩ := hx
  have hr : ∀ j : ℕ, k₀ ≤ j → smoothAvg φ (N.h ω) j x ≤ (χ s / s - δ') * (j * Real.log 2) + H := fun j hj => by
    refine (hxreg j hj).trans ?_
    have h1 : (0 : ℝ) ≤ j * Real.log 2 := by positivity
    have h2 : q - δ ≤ χ s / s - δ' := sub_le_sub hqs (min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_right h2 h1]
  have acc : D1.Acc a b s κ δ' m := ⟨ha, hsI.1, hsI.2, hκd, hδ', by exact_mod_cast hm1, hacc⟩
  have lev : D1.Lev (8 * (d + 1)) Λ' M k₀ δ' κ Ψ m k := ⟨l1, l2, by linarith, by linarith, habs δ' k hδ' (min_le_right _ _) l5⟩
  obtain ⟨y, hy, hxy⟩ := D1.reach (hrg s hsS) (hdet s hsS) acc hR0 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hΛ'.le (Metric.closedBall_subset_closedBall (le_max_left _ _) hxr) hr lev l6 he
  refine ⟨y, hy, (NonposCharge.le_intDist _ _ _ _).trans (hxy.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ l7.le)))⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_right ?_ _)) hR0
  exact (mul_le_mul_of_nonneg_left (le_abs_self H) hs0.le).trans (mul_le_mul_of_nonneg_right hsI.2 (abs_nonneg H))

end ChargeContinuity.S6c
