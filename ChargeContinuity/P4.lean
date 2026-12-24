import ChargeContinuity.P4Det
import ChargeContinuity.SkelP
import ChargeContinuity.SkelB2
import ChargeContinuity.A4Pin
import ChargeContinuity.StatementCheckAssignment

/-!
# `StP4`: penalized geodesics are regular

`main : Skel.StP4 K` from the statements of `StB7` (first clause only), `StD1` (clause `low` only) and `StD4` (part (b) only). `StA6` is used through its theorems (`A6Clear`, `A6Log`, `A6Min`, `A6Ex`), not as a hypothesis.

Constants: `b₁ = b₁(D1)`, `δ₀ = c₁(D4)/16`; for `|t-s| ≤ c` one has `|q(t) - q(s)| ≤ c₁/16`, so regularity at `t` with margin `c₁/8` gives regularity at `s` with margin `δ₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.P4
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the assertion of `StP4` for one realization: `M = D_t^g`, `q₁ = q(t)`, `q₂ = q(s)` -/
def Ev (φ : PinDensity (Space d)) (g : Distr d) (M : ExtMetric (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (Kc : Set (Space d)) (q₁ q₂ δ₀ C₁₀ : ℝ) (N : ℕ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ), IsMin M w U P u v → P u ∈ Kc → P v ∈ Kc → wdist M w U (P u) (P v) ≤ ENNReal.ofReal (Real.exp N) → 4 * Real.exp (-N) < ‖P u - P v‖ →
    (∀ q ∈ Icc u v, Real.exp (-(C₁₀ * N)) ≤ Metric.infDist (P q) Uᶜ) ∧
    ∀ u' v', IsTrim P u v (Real.exp (-N)) u' v' → ∀ q ∈ Icc u' v', RegPt φ g q₁ δ₀ 0 (C₁₀ * N) (P q) ∧ RegPt φ g q₂ δ₀ 0 (C₁₀ * N) (P q)

omit [NeZero d] in
theorem Ev.mono {φ : PinDensity (Space d)} {g : Distr d} {M : ExtMetric (Space d)} {U : Set (Space d)} {w : Space d → ℝ} {Kc : Set (Space d)} {q₁ q₂ δ₀ C₁₀ C₁₀' : ℝ} {N : ℕ} (h : Ev φ g M U w Kc q₁ q₂ δ₀ C₁₀ N) (hC : C₁₀ ≤ C₁₀') :
    Ev φ g M U w Kc q₁ q₂ δ₀ C₁₀' N := fun P u v hP hu hv hL hd => by
  have hN : C₁₀ * (N : ℝ) ≤ C₁₀' * N := mul_le_mul_of_nonneg_right hC N.cast_nonneg
  obtain ⟨h1, h2⟩ := h P u v hP hu hv hL hd
  exact ⟨fun q hq => (Real.exp_le_exp.2 (neg_le_neg hN)).trans (h1 q hq), fun u' v' ht q hq => ⟨(h2 u' v' ht q hq).1.mono le_rfl le_rfl hN, (h2 u' v' ht q hq).2.mono le_rfl le_rfl hN⟩⟩

omit [NeZero d] in
/-- regularity at `t` gives regularity at a nearby `s`, with half the margin -/
theorem regPt_move {φ : PinDensity (Space d)} {g : Distr d} {q₁ q₂ δ δ' H k₀ : ℝ} {x : Space d} (h : RegPt φ g q₁ δ H k₀ x) (hq : q₁ - δ ≤ q₂ - δ') : RegPt φ g q₂ δ' H k₀ x := fun k hk =>
  (h k hk).trans (add_le_add (mul_le_mul_of_nonneg_right hq (by positivity)) le_rfl)

/-- `|χ| ≤ Λ` on `[a,b]`, from `StB7`(a) -/
theorem chi_bound (hd : 2 ≤ d) (h7 : StB7 d K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) : ∀ t ∈ Icc a b, |χ t| ≤ |χ a| + √(2 * d) * (b - a) := fun t ht => by
  have h3 := (h7 hd χ D hD).1 a t ha (ha.trans_le ht.1)
  rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
  have h4 : √(2 * (d : ℝ)) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]

/-- **`q(t)` is Lipschitz on `[a,b]`** -/
theorem chg_lip (hd : 2 ≤ d) (h7 : StB7 d K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |chg χ t - chg χ s| ≤ L * |t - s| := by
  set Λ := |χ a| + √(2 * d) * (b - a)
  have hΛ : 0 ≤ Λ := add_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 hab))
  refine ⟨√(2 * d) / a + Λ / a ^ 2 + 1, by positivity, fun t ht s hs => ?_⟩
  have ht0 := ha.trans_le ht.1
  have hs0 := ha.trans_le hs.1
  have h1 := (h7 hd χ D hD).1 s t hs0 ht0
  have h2 := chi_bound hd h7 hD ha s hs
  have e : chg χ t - chg χ s = (χ t - χ s) / t + χ s * (s - t) / (t * s) := by unfold chg; field_simp; ring
  have h3 : |(χ t - χ s) / t| ≤ √(2 * d) / a * |t - s| := by
    rw [abs_div, abs_of_pos ht0, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) h1 ha ht.1
  have h4 : |χ s * (s - t) / (t * s)| ≤ Λ / a ^ 2 * |t - s| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos ht0 hs0), abs_sub_comm s t, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by positivity) (by nlinarith [ht.1, hs.1])
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
  nlinarith [abs_nonneg (t - s)]

/-- the working fields are admissible -/
theorem isAdmissible_nf (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (ν : Nm d) : AllChargeCovariance.IsAdmissible (E := Space d) (nf S ν) μ := by
  have h : AllChargeCovariance.IsAdmissible (E := Space d) S.h μ := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  cases ν with
  | sph => exact h
  | pin η => exact A4.isAdmissible_pinF η 0 one_pos h

omit [NeZero d] in
/-- **`StP4` for one realization**, from `StD1`(a) (`hlow`) and `StD4`(b) (`h4`), `N ≥ 1` -/
theorem ev_of {φ : PinDensity (Space d)} {g : Distr d} {M : ExtMetric (Space d)} {U Pl Kc : Set (Space d)} {w : Space d → ℝ} {p : ℝ} {q₁ q₂ c₁ C F A B ρ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hM : Tkt.Reg M) (hU : IsPen U w p Pl Kc)
    (hρ : U ⊆ Metric.closedBall 0 ρ) (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hF : 0 ≤ F) (hB : 1 ≤ B) (hq : |q₁ - q₂| ≤ c₁ / 16)
    (hrate : ∀ (P : ℝ → Space d) (u v : ℝ), IsPath M P u v → MapsTo P (Icc u v) U → P u ∈ Kc → wlen M w P u v ≤ ENNReal.ofReal (Real.exp N) → ∀ q ∈ Icc u v,
      Real.exp (-(A * N)) ≤ Metric.infDist (P q) Uᶜ ∧ Metric.ball (P q) (Real.exp (-(B * N))) ⊆ U ∧ ∀ y ∈ Metric.ball (P q) (Real.exp (-(B * N))), w (P q) / 2 ≤ w y ∧ w y ≤ 2 * w (P q))
    (h4 : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsRun M (Metric.ball x r) (Metric.ball x r) 8 γ ℓ s₀ s₁ → r ≤ ‖γ s₀ - x‖ → r ≤ ‖γ s₁ - x‖ →
      ∀ L : ℝ, 1 ≤ L → ℓ s₁ - ℓ s₀ ≤ L → x ∈ γ '' Icc s₀ s₁ → RegPt φ g q₁ (c₁ / 8) 0 (C * 8 * (N + Real.log L + Real.log (1 / r)) + F) x) :
    Ev φ g M U w Kc q₁ q₂ (c₁ / 16) (max A (C * 8 * (3 + B) + F)) N := fun P u v hP hu hv hL hd => by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL' : wlen M w P u v ≤ ENNReal.ofReal (Real.exp N) := hP.eq.trans_le hL
  have hr := hrate P u v hP.toIsPath hP.mapsTo hu hL'
  refine ⟨fun q hq => (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) N.cast_nonneg))).trans (hr q hq).1, fun u' v' ht q hq' => ?_⟩
  have hqI : q ∈ Icc u v := Icc_subset_Icc ht.left ht.right hq'
  obtain ⟨-, h1, h2⟩ := hr q hqI
  have hwx : 1 ≤ w (P q) := hU.weight.one_le _ (hP.mapsTo hqI)
  have hrN : Real.exp (-(B * N)) ≤ Real.exp (-N) := Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨h5, h6⟩ := far_of_trim (NonposCharge.Proofs.isCurve_continuousOn hM hP.curve) ht (by linarith [Real.exp_pos (-(N : ℝ))]) q hq'
  have h7 := h4 (P q) (hρ (hP.mapsTo hqI)) _ (Real.exp_pos (-(B * N))) (Real.exp_le_one_iff.2 (by nlinarith)) P _ u v
    (isRun_ball hM (A6.bdy_cont hU.weight) (A6.bdy_pos hU.weight) hP (by linarith) h1 h2) (hrN.trans h5) (hrN.trans h6) (2 * Real.exp N) (by linarith [Real.one_le_exp (N.cast_nonneg : (0 : ℝ) ≤ N)])
    (lng_le (Real.exp_pos _).le hwx hL') (mem_image_of_mem P hqI)
  have h8 : C * 8 * (N + Real.log (2 * Real.exp N) + Real.log (1 / Real.exp (-(B * N)))) + F ≤ max A (C * 8 * (3 + B) + F) * N := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have h9 : (N : ℝ) + (Real.log 2 + N) + B * N ≤ (3 + B) * N := by linarith [Real.log_two_lt_d9]
    calc _ ≤ C * 8 * ((3 + B) * N) + F * N := add_le_add (mul_le_mul_of_nonneg_left h9 (by positivity)) (le_mul_of_one_le_right hF hN1)
      _ = (C * 8 * (3 + B) + F) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) N.cast_nonneg
  have h10 := RegPt.mono h7 (le_refl _) (le_refl _) h8
  have h11 := abs_le.1 hq
  exact ⟨RegPt.mono h10 (by linarith) le_rfl le_rfl, regPt_move h10 (by linarith)⟩

/-- **`StP4` for one normalization `ν` of the field** -/
theorem one_nf (hd : 2 ≤ d) (h7 : StB7 d K) {p₀ p₁ : ℝ} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {a b β θ R b₁ c₁ c₁' : ℝ} (hW : IsWork K χ D a b β θ R p₀ p₁) (hb₁ : 0 < b₁) (hc₁ : 0 < c₁)
    (φ : PinDensity (Space d)) (ν : Nm d)
    (h1 : ∀ ρ : ℝ, 0 < ρ → ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ A1.InT Φ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
      Off P (C * Real.exp (-(c * N))) fun ω => LocEv (D t (nf S ν ω)).toExtMetric φ (nf S ν ω) χ t b₁ c₁' ρ 0 1 C N Φ)
    (h4 : ∀ ρ : ℝ, 0 < ρ → ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ A1.InT Φ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
      Off P (C * Real.exp (-(c * N))) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ),
        IsRun (D t (nf S ν ω)).toExtMetric (Metric.ball x r) (Metric.ball x r) 8 γ ℓ s₀ s₁ → r ≤ ‖γ s₀ - x‖ → r ≤ ‖γ s₁ - x‖ →
          ∀ L : ℝ, 1 ≤ L → ℓ s₁ - ℓ s₀ ≤ L → x ∈ γ '' Icc s₀ s₁ → RegPt φ (nf S ν ω) (chg χ t) (c₁ / 8) 0 (C * 8 * (N + Real.log L + Real.log (1 / r)) + Φ 8) x)
    {U Pl Kc : Set (Space d)} {w : Space d → ℝ} {p : ℝ} (hU : IsPen U w p Pl Kc) (hbp : b₁ < p) :
    ∃ C₁₀ C c : ℝ, 0 < C₁₀ ∧ 0 < C ∧ 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ), ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ c → ∀ N : ℕ,
      Off μ (C * Real.exp (-(c * N))) fun ω => Ev φ (nf S ν ω) (D t (nf S ν ω)).toExtMetric U w Kc (chg χ t) (chg χ s) (c₁ / 16) C₁₀ N := by
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ U ⊆ Metric.closedBall 0 ρ := by
    obtain ⟨ρ, hρ⟩ := (A6.isDom_isOpen hU.dom).2.subset_closedBall 0
    exact ⟨max ρ 1, by positivity, hρ.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨C, c, Φ, hC, hc, -, h1⟩ := h1 ρ hρ0
  obtain ⟨C', c', Φ', hC', hc', hΦ', h4⟩ := h4 ρ hρ0
  obtain ⟨L, hL, hlip⟩ := chg_lip hd h7 hW.fam hW.pos hW.le
  obtain ⟨A, B, hA, hB, hrate⟩ := exists_rates hU hb₁ hbp hC.le
  have hF : 0 ≤ Φ' 8 := zero_le_one.trans (hΦ'.one_le 8 (by norm_num))
  refine ⟨max A (C' * 8 * (3 + B) + Φ' 8), C + C' + 1, min (min c c') (c₁ / (16 * L)), lt_max_of_lt_left hA, by positivity, by positivity, fun {Ω _ μ} S t ht s hs hts N => ?_⟩
  have := S.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine off_of_one_le ?_ _
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : |chg χ t - chg χ s| ≤ c₁ / 16 := by
    refine (hlip t ht s hs).trans ((mul_le_mul_of_nonneg_left (hts.trans (min_le_right _ _)) hL.le).trans_eq ?_)
    field_simp
  have h5 := ((h1 S t ht N hN1).and (h4 S t ht N hN1) (by positivity) (by positivity)).of_ae (B := fun ω => Ev φ (nf S ν ω) (D t (nf S ν ω)).toExtMetric U w Kc (chg χ t) (chg χ s) (c₁ / 16) (max A (C' * 8 * (3 + B) + Φ' 8)) N) (by
    filter_upwards [A7.ae_reg (hW.fam t (hW.pos_of_mem ht)) μ _ (isAdmissible_nf hd S ν)] with ω hreg hω
    exact ev_of hN hreg hU hρ hc₁ hC'.le hF hB hq (hrate N hN _ hreg fun x hx y hy => hω.1.low x (hρ hx) y (hρ hy)) hω.2)
  refine h5.le ?_
  have h6 : Real.exp (-(c * N)) ≤ Real.exp (-(min (min c c') (c₁ / (16 * L)) * N)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) N.cast_nonneg))
  have h7 : Real.exp (-(c' * N)) ≤ Real.exp (-(min (min c c') (c₁ / (16 * L)) * N)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) N.cast_nonneg))
  nlinarith [mul_le_mul_of_nonneg_left h6 hC.le, mul_le_mul_of_nonneg_left h7 hC'.le, Real.exp_pos (-(min (min c c') (c₁ / (16 * L)) * N))]

/-- **`StP4`.** Used: `StB7 d K` (only `|χ(t) - χ(s)| ≤ √(2d)|t-s|`), `StD1 d` (only the lower bound of the distance), `StD4 d` (only the regularity of occupied points). -/
theorem main (hd : 2 ≤ d) (h7 : StB7 d K) (h1 : StD1 d) (h4 : StD4 d) : StP4 K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := h1 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h4⟩ := h4 K
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min hp₀ hp₀', lt_min hp₁ hp₁', fun χ D a b β θ R hW => ?_⟩
  obtain ⟨b₁, c₀, hb₁, -, -, h1⟩ := h1 a b (|χ a| + √(2 * d) * (b - a))
  have h1 := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) (chi_bound hd h7 hW.fam hW.pos)
  obtain ⟨c₁, hc₁, hc₁1, h4⟩ := h4 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  refine ⟨b₁, hb₁, fun φ U w p Pl Kc hU hbp => ?_⟩
  have key : ∀ ν : Nm d, _ := fun ν => one_nf (Pl := Pl) (Kc := Kc) (U := U) (w := w) (p := p) hd h7 hW hb₁ hc₁ φ ν (fun ρ hρ => h1 ν φ ρ 0 1 hρ le_rfl one_pos) (fun ρ hρ => by
    obtain ⟨C, c, Φ, hC, hc, hΦ, h⟩ := h4 ν φ ρ hρ
    exact ⟨C, c, Φ, hC, hc, hΦ, fun S t ht N hN => (h S t ht N hN).mono fun ω hω x hx r hr hr1 γ ℓ s₀ s₁ hrun h0 h1 => (hω 8 (by norm_num) x hx r hr hr1 γ ℓ s₀ s₁ hrun h0 h1).2⟩) hU hbp
  obtain ⟨A, C, c, hA, hC, hc, h⟩ := key .sph
  obtain ⟨A', C', c', hA', hC', hc', h'⟩ := key (.pin (pinA d))
  have hexp : ∀ {C₁ C₂ e₁ e₂ : ℝ} (N : ℕ), 0 ≤ C₁ → C₁ ≤ C₂ → e₂ ≤ e₁ → C₁ * Real.exp (-(e₁ * N)) ≤ C₂ * Real.exp (-(e₂ * N)) := fun N h0 h1 h2 =>
    mul_le_mul h1 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h2 N.cast_nonneg))) (Real.exp_pos _).le (h0.trans h1)
  refine ⟨c₁ / 16, max A A', max C C', min c c', by positivity, by linarith, lt_max_of_lt_left hA, lt_max_of_lt_left hC, lt_min hc hc', fun {Ω _ μ} S g hg t ht s hs hts N => ?_⟩
  obtain ⟨ν, hν, rfl⟩ := hg.exists_nf
  rcases hν with rfl | rfl
  · exact ((h S t ht s hs (hts.trans (min_le_left _ _)) N).mono fun ω hω => hω.mono (le_max_left _ _)).le (hexp N hC.le (le_max_left _ _) (min_le_left _ _))
  · exact ((h' S t ht s hs (hts.trans (min_le_right _ _)) N).mono fun ω hω => hω.mono (le_max_right _ _)).le (hexp N hC'.le (le_max_right _ _) (min_le_right _ _))

omit [NeZero d] in
/-- the statement is not empty. Two points of `U` at finite cost have a minimizing path, and it has a trimmed path. -/
theorem exists_min_trim {D : ExtMetric (Space d)} {U Pl Kc : Set (Space d)} {w : Space d → ℝ} {p b₁ m : ℝ} (hU : IsPen U w p Pl Kc) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hD : Tkt.Reg D) (hm : 0 < m) (hlow : A6.LowB D U m b₁) {x y : Space d}
    (h : wdist D w U x y < ∞) (N : ℕ) : ∃ P : ℝ → Space d, IsMin D w U P 0 1 ∧ P 0 = x ∧ P 1 = y ∧ ∃ u' v', IsTrim P 0 1 (Real.exp (-N)) u' v' := by
  obtain ⟨P, h1, h2, h3⟩ := A6.exists_isMin (A6.isDom_isOpen hU.dom).1 (A6.isDom_isOpen hU.dom).2 hU.weight hb hbp hD hm hlow h
  exact ⟨P, h1, h2, h3, exists_trim zero_le_one (NonposCharge.Proofs.isCurve_continuousOn hD h1.curve) (Real.exp_pos _).le⟩

end ChargeContinuity.P4
