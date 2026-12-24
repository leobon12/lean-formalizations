import ChargeContinuity.D1Loc
import ChargeContinuity.SkelPDef

/-!
# `StD1`, part 5: the event

`exists_det`: from the statements of `StB2` and `StB5`, and `StA2` (oscillation, two depths, slope): off probability `Ce^{-cN}` the metric `D_t^h` is locally regular, has the data `Det` for all accuracies and levels, and has the Hölder lower bound.
`b₁` comes from `StB2`(b): it depends on `K, b, Λ` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open AllChargeCovariance (IsAdmissible)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D1
open A1 (InT)

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the averages grow at most linearly: `|h_k| ≤ Ca k` on the region for all `k ≥ N` -/
theorem avg_linear (hd : 2 ≤ d) (K : NoiseKernel d) (φ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ Ca C c : ℝ, 0 ≤ Ca ∧ 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (N : ℝ), 1 ≤ N → Off P (C * Real.exp (-(c * N))) fun ω => ∀ k : ℕ, N ≤ k → ∀ x ∈ F, |smoothAvg φ (S.h ω) k x| ≤ Ca * k := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := A2.H_slope_tail K hF one_pos
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := A2.avg_sub_tail K hd φ hF
  set A₁ : ℝ := (C₂ + 1) / c₂ + 1 with hA₁
  have hA0 : 1 ≤ A₁ := le_add_of_nonneg_left (by positivity)
  have hA2 : C₂ + 1 ≤ c₂ * A₁ ^ 2 := by
    calc C₂ + 1 = c₂ * ((C₂ + 1) / c₂) := by field_simp
      _ ≤ c₂ * A₁ := by gcongr; rw [hA₁]; linarith
      _ ≤ c₂ * A₁ ^ 2 := by gcongr; exact le_self_pow₀ hA0 two_ne_zero
  set c := min c₁ 1
  have hc : 0 < c := lt_min hc₁ one_pos
  obtain ⟨C, hC, h⟩ := off_tail hc (show 0 < C₁ + C₂ by positivity)
  refine ⟨(√(2 * d) + 1) * Real.log 2 + A₁, C, c / 2, by have := Real.log_pos one_lt_two; positivity, hC, by positivity, fun {Ω _ P} S N hN => h _ (fun k hk => ?_) N hN⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have s1 : Off P (C₁ * Real.exp (-c₁ * k)) fun ω => ∀ x ∈ F, |S.H 0 k x ω| ≤ (√(2 * d) + 1) * (k * Real.log 2) := by
    refine le_trans (measure_mono fun ω hω => ?_) (h1 S k)
    simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, hx, hω⟩ := hω
    exact ⟨x, hx, hω⟩
  have s2 : Off P (C₂ * Real.exp (C₂ * k - c₂ * (A₁ * k) ^ 2)) fun ω => ∀ x ∈ F, |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ A₁ * k := by
    refine le_trans (measure_mono fun ω hω => ?_) (h2 S k (A₁ * k) (by positivity))
    simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, hx, hω⟩ := hω
    exact ⟨x, hx, hω⟩
  refine ((s1.and s2 (by positivity) (by positivity)).le ?_).mono fun ω hω x hx => ?_
  · rw [add_mul C₁ C₂]
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le)
    · have := mul_le_mul_of_nonneg_right (min_le_left c₁ 1) (zero_le_one.trans hk1)
      linarith
    · have e1 := mul_le_mul_of_nonneg_right (min_le_right c₁ 1) (zero_le_one.trans hk1)
      have e2 : (C₂ + 1) * k ≤ c₂ * (A₁ * k) ^ 2 := by
        calc (C₂ + 1) * k ≤ c₂ * A₁ ^ 2 * k ^ 2 := mul_le_mul hA2 (le_self_pow₀ hk1 two_ne_zero) (by positivity) (by positivity)
          _ = _ := by ring
      linarith
  · have e1 := hω.1 x hx
    have e2 := hω.2 x hx
    have e3 := abs_add_le (smoothAvg φ (S.h ω) k x - S.H 0 k x ω) (S.H 0 k x ω)
    rw [sub_add_cancel] at e3
    linarith

/-- the unit with `H_k` against the unit with `h_k`; `B ≥ 1 + b` -/
theorem unit_cmp {t b χ H h' : ℝ} {B m k : ℕ} (ht : 0 ≤ t) (htb : t ≤ b) (hB : 1 + b ≤ B) (hm : 1 ≤ m) (hh : |h' - H| ≤ 1 / ((B * m : ℕ) : ℝ) * k) :
    Real.exp (1 / ((B * m : ℕ) : ℝ) * k) * (msh k ^ χ * Real.exp (t * H)) ≤ Real.exp (1 / (m : ℝ) * k) * (msh k ^ χ * Real.exp (t * h')) ∧
      Real.exp (-(1 / (m : ℝ) * k)) * (msh k ^ χ * Real.exp (t * h')) ≤ Real.exp (-(1 / ((B * m : ℕ) : ℝ) * k)) * (msh k ^ χ * Real.exp (t * H)) := by
  have hb : 0 ≤ b := ht.trans htb
  have hB0 : (0 : ℝ) < B := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set e : ℝ := 1 / ((B * m : ℕ) : ℝ) * k with he
  have he0 : 0 ≤ e := by positivity
  have h1 : (1 + b) * e ≤ 1 / (m : ℝ) * k := by
    calc (1 + b) * e ≤ B * e := by gcongr
      _ = _ := by rw [he]; push_cast; field_simp
  obtain ⟨h2, h3⟩ := abs_le.1 hh
  have h4 : t * |h' - H| ≤ b * e := mul_le_mul htb hh (abs_nonneg _) hb
  have h5 : t * (h' - H) ≤ b * e := (mul_le_mul_of_nonneg_left (le_abs_self _) ht).trans h4
  have h6 : t * (H - h') ≤ b * e := (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) ht).trans h4
  have hM : 0 ≤ msh k ^ χ := (Real.rpow_pos_of_pos (msh_pos k) _).le
  constructor
  · calc _ = msh k ^ χ * Real.exp (e + t * H) := by rw [Real.exp_add]; ring
      _ ≤ msh k ^ χ * Real.exp (1 / (m : ℝ) * k + t * h') := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hM
      _ = _ := by rw [Real.exp_add]; ring
  · calc _ = msh k ^ χ * Real.exp (-(1 / (m : ℝ) * k) + t * h') := by rw [Real.exp_add]; ring
      _ ≤ msh k ^ χ * Real.exp (-e + t * H) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hM
      _ = _ := by rw [Real.exp_add]; ring

/-- **The event of `StD1`** for the field `h` -/
theorem exists_det (hd : 2 ≤ d) (hB2 : StB2 d K) (hB5 : StB5 d K) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) → ∀ (φ : PinDensity (Space d)) (ρ : ℝ), 0 < ρ →
    ∃ (Λ' Ca C c : ℝ) (Ψ : ℝ → ℝ), 0 < Λ' ∧ 0 ≤ Ca ∧ 0 < C ∧ 0 < c ∧ InT Ψ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
      Off P (C * Real.exp (-(c * N))) fun ω => Tkt.Reg (D t (S.h ω)).toExtMetric ∧
        (∃ Rep : ℕ → Set (Space d), Det (D t (S.h ω)).toExtMetric Rep (fun k x => smoothAvg φ (S.h ω) k x) (8 * (d + 1)) Λ' R θ (χ t) t Ca N ρ Ψ) ∧
        ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ENNReal.ofReal (Real.exp (-(C * N)) * min ‖x - y‖ 1 ^ b₁) ≤ D t (S.h ω) (x, y) := by
  obtain ⟨p₀, hp₀, h2⟩ := hB2 hd
  obtain ⟨p₁, hp₁, h5⟩ := hB5 hd
  refine ⟨p₀, p₁, hp₀, hp₁, fun b Λ => ?_⟩
  obtain ⟨h2a, b₁, hb₁, h2b⟩ := h2 b Λ
  refine ⟨b₁, hb₁, fun χ D a β θ R hW hχ φ ρ hρ => ?_⟩
  set F : Set (Space d) := Metric.closedBall 0 (ρ + 2) with hFd
  have hF : Bornology.IsBounded F := Metric.isBounded_closedBall
  obtain ⟨c1, C1, Φ1, hc1, hC1, hΦ1, g1⟩ := h2a F hF
  obtain ⟨c2, C2, hc2, hC2, g2⟩ := h2b F hF
  obtain ⟨Λ', c3, C3, Φ3, hΛ', hc3, hC3, hΦ3, g3⟩ := h5 b Λ (ρ + 2) (8 * (d + 1)) (by linarith) le_rfl
  obtain ⟨c4, C4, hc4, hC4, g4⟩ := A2.H_osc_tail K hd φ hF (Polynomial.C 1)
  obtain ⟨c5, C5, hc5, hC5, g5⟩ := A2.depth_tail K hd φ hF (Polynomial.C 2) (show (0 : ℝ) ≤ 12 by norm_num)
  obtain ⟨Ca, C6, c6, hCa, hC6, hc6, g6⟩ := avg_linear hd K φ hF
  obtain ⟨C1', Ψ1, hC1', hΨ1, e1⟩ := off_levels hc1 hC1 hΦ1
  obtain ⟨C3', Ψ3, hC3', hΨ3, e3⟩ := off_levels hc3 hC3 hΦ3
  obtain ⟨C4', Ψ4, hC4', hΨ4, e4⟩ := off_levels hc4 hC4 (InT.const le_rfl)
  obtain ⟨C5', Ψ5, hC5', hΨ5, e5⟩ := off_levels hc5 hC5 (InT.const le_rfl)
  set B : ℕ := ⌈1 + b⌉₊ + 1
  have hB1 : (1 : ℝ) ≤ B := by simp [B]
  have hBb : 1 + b ≤ B := (Nat.le_ceil _).trans (by simp [B])
  have hθb : a ≤ b := hW.le
  have hb0 : 0 < b := hW.pos.trans_le hθb
  -- the numbers `θ`, `R` do not depend on `t`; `[a,b]` is not empty
  have hdat := hW.data a ⟨le_rfl, hθb⟩
  have hθ := hdat.theta_pos
  have hθ1 := hdat.theta_le
  have hR1 := hdat.one_le_R
  have hlθ : 0 ≤ -Real.log θ := neg_nonneg.2 (Real.log_nonpos hθ.le hθ1)
  set cc : ℝ := min 1 (min c2 c6)
  have hcc : 0 < cc := lt_min one_pos (lt_min hc2 hc6)
  set CC : ℝ := C1' + (C3' + (C4' + (C5' + (C6 + C2)))) + (2 * C2 + -Real.log θ)
  have hcomp : ∀ {Φ : ℝ → ℝ}, InT Φ → InT fun x => Φ (B * x) := fun h => h.comp (InT.id.const_mul hB1)
  refine ⟨Λ', Ca, CC, cc, fun x => Ψ1 (B * x) + (Ψ3 (B * x) + (Ψ4 (B * x) + Ψ5 (B * x))), hΛ', hCa, by positivity, hcc, (hcomp hΨ1).add ((hcomp hΨ3).add ((hcomp hΨ4).add (hcomp hΨ5))), fun {Ω _ P} S t ht N hN => ?_⟩
  have := S.isProbabilityMeasure
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have ht0 : 0 < t := hW.pos_of_mem ht
  have hdt := hW.data t ht
  have hpar : IsPar K χ D b Λ {t} := ⟨hW.fam, countable_singleton t, fun s hs => by rw [mem_singleton_iff.1 hs]; exact ht0, fun s hs => by rw [mem_singleton_iff.1 hs]; exact ht.2, fun s hs => by rw [mem_singleton_iff.1 hs]; exact hχ t ht⟩
  have hhX : IsXh S S.h := Or.inr rfl
  have hadm : IsAdmissible (E := Space d) S.h P := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  obtain ⟨Rep, -, hRep⟩ := g3 χ D β {t} R hpar hW.beta_nonneg hW.beta_lt hR1 hdt.up S
  have hinv : ∀ m : ℕ, 1 ≤ m → 0 < 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 1 ∧ 1 / (1 / (m : ℝ)) = m := fun m hm => by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact this, one_div_one_div _⟩
  -- the six events
  have o1 := e1 (P := P) (fun m k ω => ∀ x ∈ F, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (S.h ω)).toExtMetric Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ →
      ENNReal.ofReal (θ * Real.exp (-(1 / (m : ℝ)) * k) * uk S χ k t x ω) ≤ (D t (S.h ω)).toExtMetric.len Q v v')
    (fun m k hm hk => (g1 χ D {t} θ hpar hθ hθ1 hdt.low S S.h hhX (1 / m) k (hinv m hm).1 (hinv m hm).2.1 (by rw [(hinv m hm).2.2]; exact hk)).mono fun ω h => h t rfl) N hN0
  have o3 := e3 (P := P) (fun m k ω => ∀ x ∈ F, Linked (fun s => (D s (S.h ω)).toExtMetric) {t} (Rep ω) (8 * (d + 1)) Λ' (fun s => R * Real.exp (1 / (m : ℝ) * k) * uk S χ k s x ω) k x)
    (fun m k hm hk => hRep S.h hhX (1 / m) k (hinv m hm).1 (hinv m hm).2.1 (by rw [(hinv m hm).2.2]; exact hk)) N hN0
  have o4 := e4 (P := P) (fun m k ω => ∀ x ∈ F, |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ 1 / (m : ℝ) * k)
    (fun m k hm hk => by
      refine le_trans (measure_mono fun ω hω => ?_) ((g4 S k (1 / (m : ℝ) * k) (by positivity)).trans_eq (by rw [mul_pow, ← mul_assoc]))
      simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, hω⟩ := hω
      exact ⟨x, hx, x, by simp, by simpa using hω⟩) N hN0
  have o5 := e5 (P := P) (fun m k ω => ∀ x ∈ F, ∀ z : Space d, ‖x - z‖ ≤ 2 * msh k → |smoothAvg φ (S.h ω) (k + sh k) z - smoothAvg φ (S.h ω) k x| ≤ 1 / (m : ℝ) * k)
    (fun m k hm hk => by
      refine le_trans (measure_mono fun ω hω => ?_) ((g5 S k (1 / (m : ℝ) * k) (by positivity)).trans_eq (by rw [mul_pow, ← mul_assoc]))
      simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, z, hz, hω⟩ := hω
      exact ⟨sh k, sh_le_log k, x, hx, z, by rw [Polynomial.eval_C]; exact hz, hω⟩) N hN0
  have o6 := g6 S N hN
  have o2 := g2 χ D {t} θ hpar hθ hθ1 hdt.low S S.h hhX ⌈N⌉₊
  have hcN : ∀ {c' : ℝ}, cc ≤ c' → Real.exp (-(c' * N)) ≤ Real.exp (-(cc * N)) := fun h => Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right h hN0; linarith)
  refine ((o1.and (o3.and (o4.and (o5.and (o6.and o2 (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).le ?_).of_ae ?_
  · have f0 : Real.exp (-N) ≤ Real.exp (-(cc * N)) := by simpa using hcN (min_le_left 1 (min c2 c6))
    have f6 := hcN ((min_le_right 1 (min c2 c6)).trans (min_le_right _ _))
    have f2 : Real.exp (-c2 * (⌈N⌉₊ : ℝ)) ≤ Real.exp (-(cc * N)) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (hcN ((min_le_right 1 (min c2 c6)).trans (min_le_left _ _)))
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil N) hc2.le
      linarith
    calc _ ≤ C1' * Real.exp (-(cc * N)) + (C3' * Real.exp (-(cc * N)) + (C4' * Real.exp (-(cc * N)) + (C5' * Real.exp (-(cc * N)) + (C6 * Real.exp (-(cc * N)) + C2 * Real.exp (-(cc * N)))))) := by gcongr
      _ = (C1' + (C3' + (C4' + (C5' + (C6 + C2))))) * Real.exp (-(cc * N)) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · filter_upwards [A7.ae_reg (hW.fam t ht0) P S.h hadm] with ω hreg hω
    obtain ⟨w1, w3, w4, w5, w6, w2⟩ := hω
    have hBm : ∀ m : ℕ, 1 ≤ m → 1 ≤ B * m := fun m hm => Nat.mul_pos (Nat.succ_pos _) hm
    have hx1 : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ B * m := fun m hm => by exact_mod_cast hBm m hm
    refine ⟨hreg, ⟨Rep ω, fun m k hm hk z hz => ?_, fun m k hm hk x hx z hz => ?_, fun m k hm hk x hx γ u v hγ h0 h1 => ?_, fun k hk x hx => w6 k hk x hx⟩, fun x hx y hy => ?_⟩
    · have q1 := hΨ1.one_le _ (hx1 m hm); have q3 := hΨ3.one_le _ (hx1 m hm); have q4 := hΨ4.one_le _ (hx1 m hm); have q5 := hΨ5.one_le _ (hx1 m hm)
      refine Lk.of_linked (w3 (B * m) k (hBm m hm) (by push_cast; linarith) z hz) ?_
      have := (unit_cmp (χ := χ t) ht0.le ht.2 hBb hm (w4 (B * m) k (hBm m hm) (by push_cast; linarith) z hz)).1
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left this (by linarith)
    · have hmB : (m : ℝ) ≤ B * m := le_mul_of_one_le_left (by positivity) hB1
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have q1 := hΨ1.one_le _ (hx1 m hm); have q3 := hΨ3.one_le _ (hx1 m hm); have q4 := hΨ4.one_le _ (hx1 m hm)
      have q5 := hΨ5.le_of_le hm1 hmB
      exact w5 m k hm (by linarith) x hx z hz
    · have q1 := hΨ1.one_le _ (hx1 m hm); have q3 := hΨ3.one_le _ (hx1 m hm); have q4 := hΨ4.one_le _ (hx1 m hm); have q5 := hΨ5.one_le _ (hx1 m hm)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (w1 (B * m) k (hBm m hm) (by push_cast; linarith) x hx γ u v hγ h0 h1)
      have := (unit_cmp (χ := χ t) ht0.le ht.2 hBb hm (w4 (B * m) k (hBm m hm) (by push_cast; linarith) x hx)).2
      rw [mul_assoc, mul_assoc, neg_mul]
      exact mul_le_mul_of_nonneg_left this hθ.le
    · have hs : ∀ z ∈ Metric.closedBall (0 : Space d) ρ, z ∈ F := fun z hz => Metric.closedBall_subset_closedBall (by linarith) hz
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (w2 t rfl x (hs x hx) y (hs y hy))
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _)
      rw [← Real.exp_log hθ, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have r1 : C2 * (⌈N⌉₊ : ℝ) ≤ C2 * (2 * N) := by gcongr; linarith [(Nat.ceil_lt_add_one hN0).le]
      have r2 : -Real.log θ ≤ -Real.log θ * N := le_mul_of_one_le_right hlθ hN
      have r3 : 0 ≤ (C1' + (C3' + (C4' + (C5' + (C6 + C2))))) * N := by positivity
      have r4 : CC * N = (C1' + (C3' + (C4' + (C5' + (C6 + C2))))) * N + (C2 * (2 * N) + -Real.log θ * N) := by ring
      rw [r4]; linarith

end ChargeContinuity.D1
