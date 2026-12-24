import ChargeContinuity.D7Det
import ChargeContinuity.D7Meas

/-!
# `StD7`: the local scalar `Z_t` (Lemma 4.5, (4.8), (4.11), (6.3))

* `main : Skel.StD7 d` ((a), (b)) from the statements of `StD1` (clauses `low`, `avg`, `route` of `LocEv`) and `StD2` (first clause, `ε = 1`).
* `main_w : Skel.StD7w d` (`D7Meas`): no hypothesis. `main_c : Skel.StD7c d` ((c)), `main_d` ((d)), `main_e` ((e)).

Upper bound of `Z`: `StD2` at the level `k ≍ N` gives regular points within `1/8` of `∓e₁/4`; `StD1` joins them in the half ball, where `w = 1`, at cost `e^{CN}`. The rest is `calEv_of` (`D7Det`), with `E = CN`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D7
variable {d : ℕ} [NeZero d]

/-- **a regular point near `y`** at the level `k`, from `StD2` with `ε = 1` and the bound of the averages -/
theorem exists_reg {φ : PinDensity (Space d)} {g : Distr d} {q δ C H : ℝ} {k : ℕ} {y : Space d} (hδ : 0 < δ) (hδ1 : δ < 1) (hq : |q| ≤ H) (hav : |smoothAvg φ g k y| ≤ C * k)
    (h : volume (badLev (fun z => z 0) y k fun v => ∀ l : ℕ, smoothAvg φ g (k + l) v ≤ smoothAvg φ g k y + 1 * k + (q - δ) * (l * Real.log 2)) ≤ ENNReal.ofReal (msh k / 4)) :
    ∃ v ∈ Metric.ball y (msh k), RegPt φ g q δ ((C + 2 + H) * k) k v := by
  have hm := msh_pos k
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ ∈ Icc (y 0 - msh k / 2) (y 0 + msh k / 2), σ ∉ badLev (fun z => z 0) y k fun v => ∀ l : ℕ, smoothAvg φ g (k + l) v ≤ smoothAvg φ g k y + 1 * k + (q - δ) * (l * Real.log 2) := by
    by_contra hcon
    push Not at hcon
    have h1 := (measure_mono hcon).trans h
    rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith
  obtain ⟨v, hv, -, h2⟩ : ∃ v ∈ Metric.ball y (msh k), v 0 = σ ∧ ∀ l : ℕ, smoothAvg φ g (k + l) v ≤ smoothAvg φ g k y + 1 * k + (q - δ) * (l * Real.log 2) := by
    by_contra hcon; exact hσ' ⟨hσ, hcon⟩
  refine ⟨v, hv, fun j hj => ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 hj)
  refine (h2 l).trans ?_
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl2 : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
  have hl2' : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right hk (by linarith [Real.log_two_lt_d9])
  have h3 : -((q - δ) * (k * Real.log 2)) ≤ (H + 1) * k := by
    have h4 : -(q - δ) ≤ H + 1 := by linarith [neg_abs_le q]
    have h5 : 0 ≤ H + 1 := by linarith [abs_nonneg q]
    calc -((q - δ) * (k * Real.log 2)) = -(q - δ) * (k * Real.log 2) := by ring
      _ ≤ (H + 1) * (k * Real.log 2) := by gcongr
      _ ≤ _ := by gcongr
  have h6 := le_of_abs_le hav
  push_cast
  linarith

omit [NeZero d] in
/-- in the half ball the weight is `1` -/
theorem wdist_le_intDist {M : ExtMetric (Space d)} {w : Space d → ℝ} {p : ℝ} (hw : IsBdyWeight (Metric.ball 0 1) w p (Metric.closedBall 0 (1 / 2))) {T : Set (Space d)} (hT : T ⊆ Metric.closedBall 0 (1 / 2)) (x y : Space d) :
    wdist M w (Metric.ball 0 1) x y ≤ intDist M T x y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨P, L, hP, h0, h1, hL⟩ := Tkt.exists_arc_lt hc
  have hp : IsPath M P 0 L := ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
  have h2 := A6.wdist_le (w := w) (U := Metric.ball 0 1) hp fun s hs => Metric.closedBall_subset_ball (by norm_num) (hT (hP.mapsTo hs))
  have h3 := A6.wlen_le (w := w) (c := 1) hp fun s hs => (hw.plateau _ (hT (hP.mapsTo hs))).le
  rw [h0, h1] at h2
  rw [ENNReal.ofReal_one, one_mul, hP.len] at h3
  exact (h2.trans h3).trans_lt hL

theorem single_norm (a : ℝ) : ‖(EuclideanSpace.single 0 a : Space d)‖ = |a| := by simp

/-- **the upper bound of `Z`**: two regular points near `∓e₁/4` are joined in the half ball -/
theorem Zt_le {M : ExtMetric (Space d)} {w : Space d → ℝ} {p Pw X : ℝ} (hw : IsBdyWeight (Metric.ball 0 1) w p (Metric.closedBall 0 (1 / 2))) (hP : 0 < Pw) {v₁ v₂ : Space d} (h1 : ‖v₁ - EuclideanSpace.single 0 (-(1 / 4))‖ ≤ 1 / 8) (h2 : ‖v₂ - EuclideanSpace.single 0 (1 / 4)‖ ≤ 1 / 8)
    (hr : ∀ σ : ℝ → Space d, (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ 1 * |s - s'|) → MapsTo σ (Icc 0 1) (Metric.closedBall 0 1) → σ 0 = v₁ → σ 1 = v₂ → intDist M (Metric.cthickening (1 / 8) (σ '' Icc 0 1)) (σ 0) (σ 1) ≤ ENNReal.ofReal (Real.exp X)) :
    Zt M w Pw ≤ ENNReal.ofReal (Real.exp (X + 2 * (Pw * Real.log 2))) := by
  have n1 : ‖v₁‖ ≤ 3 / 8 := by
    have h := norm_sub_norm_le v₁ (EuclideanSpace.single 0 (-(1 / 4)))
    rw [single_norm] at h; norm_num at h; linarith
  have n2 : ‖v₂‖ ≤ 3 / 8 := by
    have h := norm_sub_norm_le v₂ (EuclideanSpace.single 0 (1 / 4))
    rw [single_norm] at h; norm_num at h; linarith
  have c1 : v₁ 0 ≤ -(1 / 8) := by
    have h := (D8.coord_sub_le (x := EuclideanSpace.single 0 (-(1 / 4))) (y := v₁)).trans h1
    simp at h; linarith
  have c2 : 1 / 8 ≤ v₂ 0 := by
    have h := (D8.coord_sub_le (x := v₂) (y := EuclideanSpace.single 0 (1 / 4))).trans ((norm_sub_rev _ _).trans_le h2)
    simp at h; linarith
  set σ : ℝ → Space d := fun s => v₁ + s • (v₂ - v₁) with hσ
  have e0 : σ 0 = v₁ := by simp [hσ]
  have e1 : σ 1 = v₂ := by simp [hσ]
  have him : MapsTo σ (Icc 0 1) (Metric.closedBall 0 (3 / 8)) := fun s hs =>
    (convex_closedBall (0 : Space d) (3 / 8)).add_smul_sub_mem (mem_closedBall_zero_iff.2 n1) (mem_closedBall_zero_iff.2 n2) hs
  have h3 := hr σ (fun s _ s' _ => by
    have e : σ s - σ s' = (s - s') • (v₂ - v₁) := by simp only [hσ]; module
    rw [e, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (abs_nonneg _)) (him.mono_right (Metric.closedBall_subset_closedBall (by norm_num))) e0 e1
  have hT : Metric.cthickening (1 / 8) (σ '' Icc 0 1) ⊆ Metric.closedBall 0 (1 / 2) := by
    refine (Metric.cthickening_subset_of_subset _ him.image_subset).trans ?_
    rw [cthickening_closedBall (by norm_num) (by norm_num)]
    exact Metric.closedBall_subset_closedBall (by norm_num)
  have h4 := (wdist_le_intDist hw hT (σ 0) (σ 1)).trans h3
  rw [e0, e1] at h4
  have hlt : v₁ 0 < v₂ 0 := by linarith
  have hb : ∀ {v : Space d}, ‖v‖ ≤ 3 / 8 → v ∈ Metric.ball (0 : Space d) 1 := fun h => mem_ball_zero_iff.2 (by linarith)
  have hq : (1 / 4 : ℝ) ^ Pw = Real.exp (-(2 * (Pw * Real.log 2))) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; congr 1; push_cast; ring
  have h5 : (1 / 4 : ℝ) ^ Pw ≤ (v₂ 0 - v₁ 0) ^ Pw := Real.rpow_le_rpow (by norm_num) (by linarith) hP.le
  have h6 : 0 < (v₂ 0 - v₁ 0) ^ Pw := (Real.rpow_pos_of_pos (by norm_num) _).trans_le h5
  calc Zt M w Pw ≤ wdist M w (Metric.ball 0 1) v₁ v₂ / ENNReal.ofReal ((v₂ 0 - v₁ 0) ^ Pw) := iInf₂_le_of_le v₁ v₂ (iInf_le_of_le ⟨hb n1, hb n2, hlt⟩ le_rfl)
    _ ≤ ENNReal.ofReal (Real.exp X) / ENNReal.ofReal ((v₂ 0 - v₁ 0) ^ Pw) := ENNReal.div_le_div_right h4 _
    _ = ENNReal.ofReal (Real.exp X / (v₂ 0 - v₁ 0) ^ Pw) := (ENNReal.ofReal_div_of_pos h6).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [div_le_iff₀ h6]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
      rw [hq, ← Real.exp_add]; congr 1; ring)

/-- **`StD7`(a), (b).** Used: `StD1 d` (only the lower bound of the distance, the bound of the averages, and routes), `StD2 d` (only the first clause, with `ε = 1`). -/
theorem main (hd : 2 ≤ d) (h1 : StD1 d) (h2 : StD2 d) : StD7 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h1⟩ := h1 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h2⟩ := h2 K
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min hp₀ hp₀', lt_min hp₁ hp₁', fun a b Λ => ?_⟩
  obtain ⟨b₁, c₀, hb₁, -, -, h1⟩ := h1 a b Λ
  refine ⟨b₁, hb₁, fun w Pw p η hcal χ D β θ R hW hΛ => ?_⟩
  obtain ⟨δ, c₂, hδ, hδ1, hc₂, h2⟩ := h2 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  obtain ⟨C₁, c₁, Φ₁, hC₁, hc₁, hΦ₁, h1⟩ := h1 χ D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) hΛ (.pin η) η 1 1 (1 / 8) one_pos zero_le_one (by norm_num)
  obtain ⟨C₂, c₂', Φ₂, hC₂, hc₂', hΦ₂, h2⟩ := h2 (.pin η) η 1 one_pos
  obtain ⟨A, hA, hcalEv⟩ := calEv_of hcal.weight hb₁ hcal.lower hcal.upper
  have ha : 0 < a := hW.pos
  have hPw : 0 < Pw := by linarith [hcal.lower]
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ a (left_mem_Icc.2 hW.le))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set F₁ := Φ₁ (1 / δ)
  set F₂ := Φ₂ (1 / 1)
  have hF₁ : 0 ≤ F₁ := zero_le_one.trans (hΦ₁.one_le _ (by rw [le_div_iff₀ hδ]; linarith))
  have hF₂ : 0 ≤ F₂ := zero_le_one.trans (hΦ₂.one_le _ (by norm_num))
  set G := C₁ + 2 + Λ / a with hG
  have hG0 : 0 ≤ G := by positivity
  set κ := C₂ + F₂ + 5
  have hκ : 0 ≤ κ := by positivity
  set B := C₁ * (1 + κ + G * κ) + F₁ + C₁ + 2 * (Pw * Real.log 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set C := A * (B + 1) + C₁ + C₂ with hC
  have hC0 : 0 < C := by positivity
  set c := min c₁ c₂' with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂'
  obtain ⟨B₂, hB₂, hmom⟩ := lintegral_sq_le hC0 hc0
  have main : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N → Off P (C * Real.exp (-(c * N))) fun ω => CalEv (D t (nf S (.pin η) ω)).toExtMetric w Pw (C * N) := fun {Ω _ P} S t ht N hN => by
    have := S.isProbabilityMeasure
    have hN0 : 0 ≤ N := by linarith
    have ht0 : 0 < t := hW.pos_of_mem ht
    have h3 := ((h1 S t ht N hN).and (h2 S t ht N hN) (by positivity) (by positivity)).of_ae (B := fun ω => CalEv (D t (nf S (.pin η) ω)).toExtMetric w Pw (C * N)) (by
      filter_upwards [A7.ae_reg (hW.fam t ht0) P _ (P4.isAdmissible_nf hd S (.pin η))] with ω hreg hω
      obtain ⟨hL, hω2, -⟩ := hω
      -- the level
      set k := ⌈N + C₂ * N + F₂ + 3⌉₊ with hk
      have k1 : N + C₂ * N + F₂ + 3 ≤ k := Nat.le_ceil _
      have k2 : (k : ℝ) ≤ κ * N := by
        have h4 := (Nat.ceil_lt_add_one (show 0 ≤ N + C₂ * N + F₂ + 3 by positivity)).le
        have h5 : F₂ ≤ F₂ * N := le_mul_of_one_le_right hF₂ hN
        have e : κ * N = C₂ * N + F₂ * N + 5 * N := by simp only [κ]; ring
        rw [e]; linarith
      have g1 : 0 ≤ C₂ * N := by positivity
      have k3 : 3 ≤ k := by
        have h4 : (3 : ℝ) ≤ k := by linarith
        exact_mod_cast h4
      have k4 : msh k ≤ 1 / 8 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) k3).trans (by norm_num)
      have hq : |chg χ t| ≤ Λ / a := by
        rw [chg, abs_div, abs_of_pos ht0]
        exact div_le_div₀ hΛ0 (hΛ t ht) ha ht.1
      have hreg' : ∀ r : ℝ, |r| = 1 / 4 → ∃ v : Space d, ‖v - EuclideanSpace.single 0 r‖ ≤ 1 / 8 ∧ RegPt η (nf S (.pin η) ω) (chg χ t) δ (G * k) k v := fun r hr => by
        have hy : (EuclideanSpace.single 0 r : Space d) ∈ Metric.closedBall (0 : Space d) 1 := by rw [mem_closedBall_zero_iff, single_norm, hr]; norm_num
        have h4 := hω2 1 one_pos le_rfl k (show C₂ * N + F₂ ≤ k by linarith) _ hy (fun z => z 0) (Or.inl ⟨0, rfl⟩)
        obtain ⟨v, hv, hv'⟩ := exists_reg (q := chg χ t) hδ hδ1 hq (hL.avg k (by linarith) _ hy) (by
          refine (measure_mono ?_).trans h4
          rintro σ ⟨a1, a2⟩
          refine ⟨a1, ?_⟩
          rintro ⟨v, a3, a4, a5⟩
          exact a2 ⟨v, a3, a4, fun l => a5 l t ht (by simpa using hc₂.le)⟩)
        exact ⟨v, (mem_ball_iff_norm.1 hv).le.trans k4, hv'⟩
      obtain ⟨v₁, a1, a2⟩ := hreg' (-(1 / 4)) (by norm_num)
      obtain ⟨v₂, a3, a4⟩ := hreg' (1 / 4) (by norm_num)
      have hZ := Zt_le hcal.weight hPw a1 a3 fun σ b1 b2 b3 b4 => hL.route δ (G * k) k hδ hδ1.le k.cast_nonneg σ b1 b2 (b3 ▸ a2) (b4 ▸ a4)
      have g2 : 0 ≤ G * k := by positivity
      have hE : C₁ * (N + k + |G * k|) + F₁ + 2 * (Pw * Real.log 2) ≤ B * N := by
        rw [abs_of_nonneg g2]
        have g3 : C₁ * (N + k + G * k) ≤ C₁ * (N + κ * N + G * (κ * N)) := by gcongr
        have g4 : F₁ ≤ F₁ * N := le_mul_of_one_le_right hF₁ hN
        have g5 : 2 * (Pw * Real.log 2) ≤ 2 * (Pw * Real.log 2) * N := le_mul_of_one_le_right (by positivity) hN
        have g6 : 0 ≤ C₁ * N := by positivity
        have e : B * N = C₁ * (N + κ * N + G * (κ * N)) + F₁ * N + C₁ * N + 2 * (Pw * Real.log 2) * N := by rw [hB]; ring
        rw [e]; linarith
      have hC₁B : C₁ ≤ B := by
        have : 0 ≤ C₁ * (1 + κ + G * κ) := by positivity
        have : 0 ≤ 2 * (Pw * Real.log 2) := by positivity
        linarith
      have hlow : A6.LowB (D t (nf S (.pin η) ω)).toExtMetric (Metric.ball 0 1) (Real.exp (-(B * N))) b₁ := fun x hx y hy =>
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hC₁B hN0))) (Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _))).trans
          (hL.low x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy))
      refine calEv_mono (hcalEv _ (B * N) hreg (by positivity) hlow (hZ.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hE)))) ?_
      have g7 : A * 1 ≤ A * N := by gcongr
      have g8 : 0 ≤ (C₁ + C₂) * N := by positivity
      have e : C * N = A * (B * N) + A * N + (C₁ + C₂) * N := by rw [hC]; ring
      rw [e]; linarith)
    refine h3.le ?_
    have e : ∀ c' : ℝ, c ≤ c' → Real.exp (-(c' * N)) ≤ Real.exp (-(c * N)) := fun c' h => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h hN0))
    have e2 : C₁ + C₂ ≤ C := by
      have : 0 ≤ A * (B + 1) := by positivity
      rw [hC]; linarith
    calc C₁ * Real.exp (-(c₁ * N)) + C₂ * Real.exp (-(c₂' * N)) ≤ C₁ * Real.exp (-(c * N)) + C₂ * Real.exp (-(c * N)) := by
          gcongr
          exacts [min_le_left _ _, min_le_right _ _]
      _ = (C₁ + C₂) * Real.exp (-(c * N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
  refine ⟨C + B₂, c, by positivity, hc0, fun {Ω _ P} S t ht => ⟨fun N hN => ?_, ?_, ?_⟩⟩
  · exact ((main S t ht N hN).mono fun ω h => calEv_mono h (by nlinarith)).le (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · exact aemeasurable_Zt_nf hd (hW.fam t (hW.pos_of_mem ht)) hcal.weight.smooth.continuousOn Pw (.pin η) S
  · have := S.isProbabilityMeasure
    exact (hmom _ fun N hN => (main S t ht N hN).mono fun ω h => abs_log_le h.lower h.upper).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- **`StD7`(c)**, the units `E log Z_t = 0`: `κ_t = exp(-m_t)`, `m_t` the expectation of `log Z_t` for the law `Nrm.law η`, which serves every noise (`integral_nf`). So the hypothesis `hL` of `DSeam.stD7c_of` is not needed. -/
theorem main_c (hd : 2 ≤ d) (h1 : StD1 d) (h2 : StD2 d) : StD7c d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := main hd h1 h2 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun a b Λ => ?_⟩
  obtain ⟨b₁, hb₁, h⟩ := h a b Λ
  refine ⟨b₁, hb₁, fun w Pw p η hw χ D β θ R p₀' p₁' h0 h1 hW hΛ => ?_⟩
  obtain ⟨C, c, hC, hc, h⟩ := h w Pw p η hw χ D β θ R (hW.mono h0 h1) hΛ
  have hF : ∀ (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), IsMetricAssignment K t χ D → ∀ c : ℝ, 0 < c → IsMetricAssignment K t χ fun g => scal c (D g) := fun t χ D hD c hc => by
    simpa only [SkelS.scal_eq hc] using A4u.isMetricAssignment_smul hD c hc
  set m : ℝ → ℝ := fun t => ∫ g, Real.log (Zt (D t g).toExtMetric w Pw).toReal ∂(Nrm.law η) with hm
  have hmS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∫ ω, Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal ∂P = m t := fun S t ht =>
    integral_nf hd (hW.fam t (hW.pos_of_mem ht)) hw.weight.smooth.continuousOn Pw η S
  have fin : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, MemLp (fun ω => Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal) 2 P ∧ ∫ ω, Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal ^ 2 ∂P ≤ C :=
    fun {Ω _ P} S t ht => by
      have := S.isProbabilityMeasure
      obtain ⟨-, h2, h3⟩ := h S t ht
      have m1 : AEStronglyMeasurable (fun ω => Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal) P := (Real.measurable_log.comp_aemeasurable h2.ennreal_toReal).aestronglyMeasurable
      have m2 : Integrable (fun ω => Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal ^ 2) P := ⟨m1.pow 2, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]; exact h3.trans_lt ENNReal.ofReal_lt_top⟩
      refine ⟨(memLp_two_iff_integrable_sq m1).2 m2, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _) (m1.pow 2)]
      exact ENNReal.toReal_le_of_le_ofReal hC.le h3
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  have hmb : ∀ t ∈ Icc a b, |m t| ≤ 1 + C := fun t ht => by
    obtain ⟨m1, m2⟩ := fin S₀ t ht
    rw [← hmS S₀ t ht]
    refine (abs_integral_le_integral_abs).trans ((integral_mono (m1.integrable one_le_two).abs ((integrable_const 1).add m1.integrable_sq) fun ω => ?_).trans ?_)
    · simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|Real.log (Zt (D t (nf S₀ (.pin η) ω)).toExtMetric w Pw).toReal| - 1), sq_abs (Real.log (Zt (D t (nf S₀ (.pin η) ω)).toExtMetric w Pw).toReal), abs_nonneg (Real.log (Zt (D t (nf S₀ (.pin η) ω)).toExtMetric w Pw).toReal)]
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const 1) m1.integrable_sq]; simpa using m2
  have hκ : ∀ t ∈ Icc a b, 1 / Real.exp (1 + C) ≤ Real.exp (-m t) ∧ Real.exp (-m t) ≤ Real.exp (1 + C) := fun t ht => by
    have := abs_le.1 (hmb t ht)
    rw [one_div, ← Real.exp_neg]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hC1 : 1 ≤ Real.exp (1 + C) := Real.one_le_exp (by linarith)
  refine ⟨fun t => Real.exp (-m t), Real.exp (1 + C), hC1, fun t => Real.exp_pos _, hκ, DSeam.isWork_scal hF hW hC1 (fun t => Real.exp_pos _) hκ, fun t ht {Ω _ P} S => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨m1, -⟩ := fin S t ht
  have ha := DSeam.ae_scalar hc fun N hN => ((h S t ht).1 N hN).mono fun ω hω => ⟨hω.lower, hω.upper⟩
  have e1 : ∀ᵐ ω ∂P, Real.log (Zt (scalF (fun t => Real.exp (-m t)) D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal = -m t + Real.log (Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw).toReal := by
    filter_upwards [ha] with ω hω
    rw [scalF, DSeam.Zt_scal (Real.exp_pos _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos hω.1.ne' hω.2.ne).ne', Real.log_exp]
  rw [integral_congr_ae e1, integral_add (integrable_const _) (m1.integrable one_le_two), hmS S t ht]
  simp

/-- **`StD7`(d)**: `P(Z_s ≤ (1+v) Z_t) ≥ c v²` in the units of (c), for all `s, t ∈ I` -/
theorem main_d (hd : 2 ≤ d) (h1 : StD1 d) (h2 : StD2 d) (K : NoiseKernel d) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ : ℝ, 0 < b₁ ∧
    ∀ (w : Space d → ℝ) (Pw p : ℝ) (η : PinDensity (Space d)), IsCal b₁ w Pw p η →
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) → IsCalib K D w Pw η a b →
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ v : ℝ, 0 < v → v < 1 / 10 →
      ENNReal.ofReal (c * v ^ 2) ≤ P {ω | Zt (D s (nf S (.pin η) ω)).toExtMetric w Pw ≤ ENNReal.ofReal (1 + v) * Zt (D t (nf S (.pin η) ω)).toExtMetric w Pw} :=
  DSeam.stD7d (main hd h1 h2) K

/-- **`StD7`(e)**, (6.3), second part; no hypothesis. `lm`, `lp` are the first coordinates of any two points. -/
theorem main_e {M : ExtMetric (Space d)} {w : Space d → ℝ} {Pw v h₀ lm lp : ℝ} (hP : 1 ≤ Pw) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hl : lm < lp) (hh : h₀ ≤ v * (lp - lm) / (4 * Pw)) {π : ℝ → Space d} {α β : ℝ}
    (hπ : IsPath M π α β) (hm : MapsTo π (Icc α β) (Metric.ball 0 1)) (h1 : π α 0 = lm + h₀) (h2 : π β 0 = lp - h₀) :
    ENNReal.ofReal (1 - v) * (Zt M w Pw * ENNReal.ofReal ((lp - lm) ^ Pw)) ≤ wlen M w π α β := DSeam.stD7e hP hv0 hv1 hl hh hπ hm h1 h2

end ChargeContinuity.D7
