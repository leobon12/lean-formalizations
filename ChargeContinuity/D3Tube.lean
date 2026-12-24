import ChargeContinuity.D3Det
import ChargeContinuity.SkelD

/-!
# `StD3`, part 3: tubes, one realization (deterministic)

`part_b`: clause (b), from the clauses `join`, `avg` of `LocEv` and the first clause of `StD2` in the region `B̄(0,ρ+2)`. The width and the length of the route come after the event, so the clause `route` of `StD1` cannot be used.
One depth `u ≥ Ψ(X)`, `X = N + k₀ + |H| + 1/δ + 1/w₀ + L`, is used. The points near the route are those of the FIRST clause of `StD2`: regular with the margin `δ_*`, the height `G(u+2)` and the depth `N` (`rough_reg`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D3
open A1 (InT)

variable {d : ℕ}

/-- if the bad levels do not fill the middle half, there is a point with the property -/
theorem exists_of_bad {ϑ : Space d → ℝ} {y : Space d} {k : ℕ} {Q : Space d → Prop} (h : volume (badLev ϑ y k Q) ≤ ENNReal.ofReal (msh k / 4)) : ∃ v, ‖v - y‖ ≤ msh k ∧ Q v := by
  by_contra hc
  push Not at hc
  have hk := msh_pos k
  have e : badLev ϑ y k Q = Icc (ϑ y - msh k / 2) (ϑ y + msh k / 2) := by
    ext σ
    refine ⟨fun hσ => hσ.1, fun hσ => ⟨hσ, ?_⟩⟩
    rintro ⟨v, hv, -, hQ⟩
    exact hc v (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hv).le) hQ
  rw [e, Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith

/-- the first clause of `StD2`, for `ε = 1` -/
def Pts1 (φ : PinDensity (Space d)) (g : Distr d) (q ρ δs N C : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, C * N + Φ 1 ≤ k → ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ∃ v, ‖v - y‖ ≤ msh k ∧ ∀ l : ℕ, smoothAvg φ g (k + l) v ≤ smoothAvg φ g k y + k + (q - δs) * (l * Real.log 2)

/-- the depth in (b) -/
def Psi (C₁ C₂ δs : ℝ) (Φ₁ Φ₂ : ℝ → ℝ) (X : ℝ) : ℝ := (3 * C₁ + C₂ + 7) * X + Φ₁ (1 / δs * X) + Φ₂ X

/-- the cost in (b) -/
def PhiB (b C₁ C₂ δs G : ℝ) (Φ₁ Φ₂ : ℝ → ℝ) (X : ℝ) : ℝ :=
  (C₁ + 1) * ((2 * X + 4) * Real.exp (2 * Psi C₁ C₂ δs Φ₁ Φ₂ X + (b + 1) * X + (b + 1) * G * (2 * Psi C₁ C₂ δs Φ₁ Φ₂ X + 2)))

theorem psi_inT {C₁ C₂ δs : ℝ} {Φ₁ Φ₂ : ℝ → ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδs : 0 < δs) (hδs1 : δs ≤ 1) (h1 : InT Φ₁) (h2 : InT Φ₂) : InT (Psi C₁ C₂ δs Φ₁ Φ₂) :=
  ((InT.id.const_mul (by linarith)).add (h1.comp (InT.id.const_mul (by rw [le_div_iff₀ hδs]; linarith)))).add h2

theorem phiB_inT {b C₁ C₂ δs G : ℝ} {Φ₁ Φ₂ : ℝ → ℝ} (hb : 0 ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδs : 0 < δs) (hδs1 : δs ≤ 1) (hG : 1 ≤ G) (h1 : InT Φ₁) (h2 : InT Φ₂) : InT (PhiB b C₁ C₂ δs G Φ₁ Φ₂) := by
  have hΨ := (psi_inT hC₁ hC₂ hδs hδs1 h1 h2).const_mul (c := 2) (by norm_num)
  exact (((InT.id.const_mul (by norm_num)).add (InT.const (by norm_num))).mul ((hΨ.add (InT.id.const_mul (by linarith))).add ((hΨ.add (InT.const (by norm_num))).const_mul (one_le_mul_of_one_le_of_one_le (by linarith) hG))).exp).const_mul (by linarith)

variable {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b b₁ c₁ ρ L₀ w₁ C₁ C₂ N δs qb : ℝ} {Φ₁ Φ₂ : ℝ → ℝ}

/-- **A point of the first clause of `StD2` is regular**, with the depth `N` and a large height -/
theorem rough_reg (hδs1 : δs ≤ 1) (hC₁ : 0 ≤ C₁) (hq : |chg χ t| ≤ qb) {k : ℕ} {y v : Space d}
    (hy : |smoothAvg φ g k y| ≤ C₁ * k) (hv : ∀ i : ℕ, N ≤ i → |smoothAvg φ g i v| ≤ C₁ * i) (h : ∀ l : ℕ, smoothAvg φ g (k + l) v ≤ smoothAvg φ g k y + k + (chg χ t - δs) * (l * Real.log 2)) :
    RegPt φ g (chg χ t) δs ((C₁ + qb + 2) * k) N v := by
  intro i hi
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hqb : 0 ≤ qb := (abs_nonneg _).trans hq
  have hq' := abs_le.1 hq
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  -- `(q - δ_*) n log 2 ≥ -(qb + 1) n`
  have low : ∀ n : ℝ, 0 ≤ n → -((qb + 1) * n) ≤ (chg χ t - δs) * (n * Real.log 2) := fun n hn => by
    have h1 : -(qb + 1) * (n * Real.log 2) ≤ (chg χ t - δs) * (n * Real.log 2) := by gcongr; linarith
    have h2 : (qb + 1) * (n * Real.log 2) ≤ (qb + 1) * (n * 1) := by gcongr
    linarith
  rcases le_total k i with hki | hki
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hki
    have h1 := h l
    have h2 := low k hk0
    have h3 := (abs_le.1 hy).2
    push_cast
    nlinarith
  · have hki' : (i : ℝ) ≤ k := by exact_mod_cast hki
    have h1 := (abs_le.1 (hv i hi)).2
    have h2 := low i hi0
    have h3 : C₁ * (i : ℝ) ≤ C₁ * k := by gcongr
    have h4 : (qb + 1) * (i : ℝ) ≤ (qb + 1) * k := by gcongr
    linarith

/-- **`StD3`(b)** for one realization -/
theorem part_b (ht : 0 < t) (htb : t ≤ b) (hc₁ : 0 < c₁) (hδs : 0 < δs) (hδs1 : δs ≤ 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (h1 : InT Φ₁) (h2 : InT Φ₂) (hN : 1 ≤ N) (hq : |chg χ t| ≤ qb)
    (hL : LocEv M φ g χ t b₁ c₁ (ρ + 2) L₀ w₁ C₁ N Φ₁) (hP : Pts1 φ g (chg χ t) (ρ + 2) δs N C₂ Φ₂)
    {δ H k₀ L w₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk₀ : 0 ≤ k₀) (hL0 : 0 ≤ L) (hw₀ : 0 < w₀) {σ : ℝ → Space d} (hσ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ L * |s - s'|) (hσρ : MapsTo σ (Icc 0 1) (Metric.closedBall 0 ρ))
    (hr0 : RegPt φ g (chg χ t) δ H k₀ (σ 0)) (hr1 : RegPt φ g (chg χ t) δ H k₀ (σ 1)) :
    intDist M (Metric.cthickening w₀ (σ '' Icc 0 1)) (σ 0) (σ 1) ≤ ENNReal.ofReal (PhiB b C₁ C₂ δs (C₁ + qb + 2) Φ₁ Φ₂ (N + k₀ + |H| + 1 / δ + 1 / w₀ + L)) := by
  have hb : 0 < b := ht.trans_le htb
  have hqb : 0 ≤ qb := (abs_nonneg _).trans hq
  have hδi : 0 < 1 / δ := by positivity
  have hwi : 0 < 1 / w₀ := by positivity
  have hH := abs_nonneg H
  set X : ℝ := N + k₀ + |H| + 1 / δ + 1 / w₀ + L with hX
  have hX1 : 1 ≤ X := by linarith
  have hsi : 1 ≤ 1 / δs := by rw [le_div_iff₀ hδs]; linarith
  have g1 := h1.one_le (1 / δs * X) (one_le_mul_of_one_le_of_one_le hsi hX1)
  have g2 := h2.one_le X hX1
  set Y : ℝ := Psi C₁ C₂ δs Φ₁ Φ₂ X with hY
  have hYe : Y = 3 * (C₁ * X) + C₂ * X + 7 * X + Φ₁ (1 / δs * X) + Φ₂ X := by rw [hY, Psi]; ring
  have p1 : 0 < C₁ * X := by positivity
  have p2 : 0 < C₂ * X := by positivity
  set G : ℝ := C₁ + qb + 2 with hG
  have hG0 : 0 < G := by positivity
  set u : ℕ := ⌈Y⌉₊ with hu
  have hu1 : Y ≤ u := Nat.le_ceil _
  have hu2 : (u : ℝ) ≤ 2 * Y := by have := Nat.ceil_lt_add_one (show 0 ≤ Y by linarith); linarith
  have hmu := msh_pos u
  have hmu4 : 0 ≤ msh u / 4 := by positivity
  have hmu2 : msh (u + 2) = msh u / 4 := by rw [show u + 2 = u + 1 + 1 by ring, D1.msh_succ, D1.msh_succ]; ring
  have hmuw : 6 * msh u ≤ w₀ := by
    have e1 : (u : ℝ) ≤ 2 ^ u := by exact_mod_cast Nat.lt_two_pow_self.le
    have e2 : 6 * (1 / w₀) ≤ 2 ^ u := by linarith
    have e3 := mul_le_mul_of_nonneg_left e2 hmu.le
    rw [D1.msh_mul_pow] at e3
    calc 6 * msh u = msh u * (6 * (1 / w₀)) * w₀ := by field_simp
      _ ≤ 1 * w₀ := by gcongr
      _ = w₀ := one_mul _
  -- the data of the points
  set δ' : ℝ := min δ δs with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hδs
  have hδ'1 : δ' ≤ 1 := (min_le_left _ _).trans hδ1
  set k : ℕ := u + 2 with hk
  have hkr : (k : ℝ) = u + 2 := by rw [hk]; push_cast; ring
  set H' : ℝ := |H| + G * k with hH'
  have hGk : 0 ≤ G * k := by positivity
  set Good : Space d → Prop := RegPt φ g (chg χ t) δ' H' (N + k₀) with hGood
  have hNX : N ≤ X := by linarith
  have thr : C₁ * (N + (N + k₀)) + Φ₁ (1 / δ') ≤ u := by
    have e1 : 1 / δ' ≤ 1 / δs * X := by
      rcases min_choice δ δs with h | h <;> rw [hδ', h]
      · calc 1 / δ ≤ X := by linarith
          _ ≤ _ := le_mul_of_one_le_left (by linarith) hsi
      · exact le_mul_of_one_le_right (by positivity) hX1
    have e2 := h1.le_of_le (by rw [le_div_iff₀ hδ'0]; linarith) e1
    have e3 : C₁ * (N + (N + k₀)) ≤ C₁ * (2 * X) := by gcongr; linarith
    linarith
  have hNu : N ≤ u := by linarith
  have hNk : N ≤ (k : ℝ) := by rw [hkr]; linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v - σ s‖ ≤ msh u / 4 → v ∈ Metric.closedBall (0 : Space d) (ρ + 2) := fun s hs v hv => by
    have e1 : ‖σ s‖ ≤ ρ := by simpa using hσρ hs
    have := norm_sub_norm_le v (σ s)
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith [msh_le_one u]
  have hin0 : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Metric.closedBall (0 : Space d) (ρ + 2) := fun s hs => hin s hs _ (by simpa using hmu4)
  have hpts : ∀ s ∈ Icc (0 : ℝ) 1, ∃ v, ‖v - σ s‖ ≤ msh u / 4 ∧ Good v := fun s hs => by
    obtain ⟨v, hv, hv'⟩ := hP k (by
      have e1 : Φ₂ 1 ≤ Φ₂ X := h2.le_of_le le_rfl hX1
      have e2 : C₂ * N ≤ C₂ * X := by gcongr
      rw [hkr]; linarith) (σ s) (hin0 s hs)
    rw [hmu2] at hv
    exact ⟨v, hv, (rough_reg hδs1 hC₁.le hq (hL.avg k hNk _ (hin0 s hs)) (fun i hi => hL.avg i hi v (hin s hs v hv)) hv').mono (min_le_right _ _) (by linarith) (by linarith)⟩
  set c : ℝ := C₁ * Real.exp (b * H') with hc
  have hlink : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L * |s - s'| ≤ msh u / 2 → ∀ p, ‖p - σ s‖ ≤ msh u / 4 ∧ Good p → ∀ q, ‖q - σ s'‖ ≤ msh u / 4 ∧ Good q →
      intDist M (Metric.cthickening w₀ (σ '' Icc 0 1)) p q ≤ ENNReal.ofReal c := fun s hs s' hs' hss p hp q hq => by
    have hsub : Metric.ball p (5 * msh u) ⊆ Metric.cthickening w₀ (σ '' Icc 0 1) := by
      refine fun z hz => Metric.closedBall_subset_cthickening (mem_image_of_mem σ hs) w₀ ?_
      rw [Metric.mem_ball] at hz
      have := dist_triangle z p (σ s)
      rw [dist_eq_norm p] at this
      rw [Metric.mem_closedBall]; linarith [hp.1]
    refine (Tkt.intDist_anti hsub p q).trans ((hL.join δ' H' (N + k₀) hδ'0 hδ'1 (by linarith) u thr p (hin s hs p hp.1) q (hin s' hs' q hq.1) hp.2 hq.2 ?_).trans (ENNReal.ofReal_le_ofReal ?_))
    · have e1 : p - q = (p - σ s) + ((σ s - σ s') - (q - σ s')) := by abel
      rw [e1]
      linarith [norm_add_le (p - σ s) ((σ s - σ s') - (q - σ s')), norm_sub_le (σ s - σ s') (q - σ s'), hσ s hs s' hs', hp.1, hq.1]
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
      have e1 : t * H' ≤ b * H' := by gcongr
      have e2 : 0 ≤ c₁ * δ' * u := by positivity
      linarith
  -- the chain
  set n : ℕ := 2 ^ u * (⌈2 * L⌉₊ + 1) with hn
  have hn1 : (n : ℝ) = 2 ^ u * (⌈2 * L⌉₊ + 1) := by rw [hn]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by rw [hn1]; positivity
  have hpm : ∀ i ≤ n, (i : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast hi⟩
  have key := chain (M := M) (U := Metric.cthickening w₀ (σ '' Icc 0 1)) (R := fun i => {v | ‖v - σ ((i : ℝ) / n)‖ ≤ msh u / 4 ∧ Good v}) (c := ENNReal.ofReal c) (n := n)
    (fun i hi => hpts _ (hpm i hi))
    (fun p hp q hq => hlink _ (hpm 0 (Nat.zero_le _)) _ (hpm 0 (Nat.zero_le _)) (by rw [sub_self, abs_zero, mul_zero]; positivity) p hp q hq)
    (fun i hi p hp q hq => hlink _ (hpm i hi.le) _ (hpm (i + 1) hi) (by
      have e1 : (i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n = -(1 / n) := by push_cast; ring
      rw [e1, abs_neg, abs_of_pos (by positivity), mul_one_div, div_le_iff₀ hn0, hn1]
      calc L ≤ 1 * (⌈2 * L⌉₊ + 1) / 2 := by linarith [Nat.le_ceil (2 * L)]
        _ = msh u * 2 ^ u * (⌈2 * L⌉₊ + 1) / 2 := by rw [D1.msh_mul_pow]
        _ = _ := by ring) p hp q hq)
    (σ 0) ⟨by simpa using hmu4, hr0.mono (min_le_left _ _) (by linarith [le_abs_self H]) (by linarith)⟩
    (σ 1) ⟨by simpa [div_self hn0.ne'] using hmu4, hr1.mono (min_le_left _ _) (by linarith [le_abs_self H]) (by linarith)⟩
  refine key.trans ?_
  have e0 : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal (n + 1) := by rw [ENNReal.ofReal_add hn0.le zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  rw [e0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have f1 : (2 : ℝ) ^ u ≤ Real.exp u := by
    rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) u
  have f2 : (⌈2 * L⌉₊ : ℝ) ≤ 2 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have f3 : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
  have f4 : (n : ℝ) + 1 ≤ (2 * X + 4) * Real.exp (2 * Y) := by
    calc (n : ℝ) + 1 ≤ 2 ^ u * (2 * L + 1 + 1) + 2 ^ u := by rw [hn1]; gcongr
      _ = (2 * L + 3) * 2 ^ u := by ring
      _ ≤ (2 * X + 4) * Real.exp (2 * Y) := by
        gcongr
        · linarith
        · linarith
        · exact f1.trans (Real.exp_le_exp.2 hu2)
  have f5 : b * H' ≤ (b + 1) * X + (b + 1) * G * (2 * Y + 2) := by
    have e1 : b * |H| ≤ (b + 1) * X := mul_le_mul (by linarith) (by linarith) hH (by linarith)
    have e2 : b * (G * k) ≤ (b + 1) * (G * (2 * Y + 2)) := by
      refine mul_le_mul (by linarith) ?_ hGk (by linarith)
      gcongr; linarith
    calc b * H' = b * |H| + b * (G * k) := by rw [hH']; ring
      _ ≤ _ := by linarith
  calc ((n : ℝ) + 1) * c ≤ (2 * X + 4) * Real.exp (2 * Y) * ((C₁ + 1) * Real.exp ((b + 1) * X + (b + 1) * G * (2 * Y + 2))) := by rw [hc]; gcongr; linarith
    _ = PhiB b C₁ C₂ δs G Φ₁ Φ₂ X := by rw [PhiB, ← hY, show 2 * Y + (b + 1) * X + (b + 1) * G * (2 * Y + 2) = 2 * Y + ((b + 1) * X + (b + 1) * G * (2 * Y + 2)) by ring, Real.exp_add (2 * Y)]; ring

end ChargeContinuity.D3
