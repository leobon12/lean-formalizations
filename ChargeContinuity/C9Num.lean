import ChargeContinuity.SkelCDef
import ChargeContinuity.C10Tilt

/-!
# `StC9`, part 3: the weight near a centre, and the sums of the prices

* `cov_lower`: `C_X(p,z) ≥ log(1/|p-z|) - C` for `0 < |p-z| ≤ 1`; `wb_bound`: `W_β ≤ Q e^{σk} 2^{-tβk}` on `B̄(z_i, M(k+1)²2^{-k})`, off the centre;
* `sums`: the three sums of `C9.side` are `≤ C Q R e^{-gm/2}`, `g = aκ log 2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric StrongConfluence
open NonposCharge (IsKernelRadius)
open NonposCharge.Proofs (covInt exists_isKernelRadius)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal

namespace ChargeContinuity.C9
variable {d : ℕ} (K : NoiseKernel d)

theorem cov_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ p z : Space d, p ≠ z → ‖p - z‖ ≤ 1 → -Real.log ‖p - z‖ - C ≤ covX K 0 p z := by
  obtain ⟨Rk, hR⟩ := exists_isKernelRadius K
  obtain ⟨C, hC, h⟩ := CanHi.covInt_log K one_pos le_rfl 1
  refine ⟨C, hC, fun p z hne h1 => ?_⟩
  have h0 : 0 < ‖p - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hR1 := hR.1
  have h2 : 0 < 2 * Rk := by linarith
  have h3 : ‖p - z‖ / (2 * Rk) ≤ ‖p - z‖ := div_le_self h0.le (by linarith)
  have h4 := h (‖p - z‖ / (2 * Rk)) (by positivity) (h3.trans h1) p z h1
  rw [one_mul, max_eq_right h3, one_div, Real.log_inv] at h4
  rw [covX, msh_zero, C10.covInt_zero_eq hR (a := ‖p - z‖ / (2 * Rk)) (by positivity) (h3.trans h1) (by rw [mul_div_cancel₀ _ h2.ne'])]
  linarith [(abs_le.1 h4).1]

theorem cov_nonneg (p z : Space d) : 0 ≤ covX K 0 p z :=
  intervalIntegral.integral_nonneg (msh_pos 0).le fun _ hu => div_nonneg (HigherDimLFPP.autoCorr_nonneg K.2 _) hu.1

theorem wb_le_one {t β : ℝ} (h : 0 ≤ t * β) (z z' p : Space d) : Wb K t β 0 z z' p ≤ 1 := by
  rw [Wb, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg h (add_nonneg (cov_nonneg K _ _) (cov_nonneg K _ _))

/-- the logarithm of the radius -/
theorem log_poly {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 * Real.log ((k : ℝ) + 1) ≤ 2 * s * k + C := by
  refine ⟨2 * (s - 1 - Real.log s), by linarith [Real.log_le_sub_one_of_pos hs], fun k => ?_⟩
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (mul_pos hk hs)
  rw [Real.log_mul hk.ne' hs.ne'] at h
  linarith

/-- **The weight near the centres.** -/
theorem wb_bound {b β M σ : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hM : 0 < M) (hσ : 0 < σ) : ∃ Q : ℝ, 0 < Q ∧ ∀ t : ℝ, 0 < t → t ≤ b → ∀ k : ℕ, M * (((k : ℝ) + 1) ^ 2 * msh k) ≤ 1 → ∀ z z' p : Space d,
    (p ≠ z ∧ ‖p - z‖ ≤ M * (((k : ℝ) + 1) ^ 2 * msh k)) ∨ (p ≠ z' ∧ ‖p - z'‖ ≤ M * (((k : ℝ) + 1) ^ 2 * msh k)) → Wb K t β 0 z z' p ≤ Q * Real.exp (σ * k - t * β * Real.log 2 * k) := by
  obtain ⟨C, hC, hcov⟩ := cov_lower K
  have hB : 0 ≤ b * β := mul_nonneg hb hβ
  obtain ⟨C₁, hC₁, hlog⟩ := log_poly (s := σ / (2 * (b * β + 1))) (by positivity)
  refine ⟨Real.exp (b * β * (C + |Real.log M| + C₁)), Real.exp_pos _, fun t ht htb k hk z z' p hp => ?_⟩
  have key : ∀ y : Space d, p ≠ y → ‖p - y‖ ≤ M * (((k : ℝ) + 1) ^ 2 * msh k) → k * Real.log 2 - σ / (b * β + 1) * k - (C + |Real.log M| + C₁) ≤ covX K 0 p y := fun y hne hy => by
    have h0 : 0 < ‖p - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hk1 : (0 : ℝ) < (k + 1) ^ 2 := by positivity
    have h1 := Real.log_le_log h0 hy
    rw [Real.log_mul hM.ne' (mul_pos hk1 (msh_pos k)).ne', Real.log_mul hk1.ne' (msh_pos k).ne', Real.log_pow, msh, Real.log_pow, Real.log_inv] at h1
    have h2 := hcov p y hne (hy.trans hk)
    have h3 := hlog k
    have h4 : 2 * (σ / (2 * (b * β + 1))) = σ / (b * β + 1) := by field_simp
    rw [h4] at h3
    push_cast at h1
    linarith [le_abs_self (Real.log M)]
  have h5 : k * Real.log 2 - σ / (b * β + 1) * k - (C + |Real.log M| + C₁) ≤ covX K 0 p z + covX K 0 p z' := by
    rcases hp with h | h
    · linarith [key z h.1 h.2, cov_nonneg K p z']
    · linarith [key z' h.1 h.2, cov_nonneg K p z]
  have htβ : t * β ≤ b * β := mul_le_mul_of_nonneg_right htb hβ
  have htβ0 : 0 ≤ t * β := mul_nonneg ht.le hβ
  rw [Wb, ← Real.exp_add, Real.exp_le_exp]
  have h6 := mul_le_mul_of_nonneg_left h5 htβ0
  have h7 : t * β * (C + |Real.log M| + C₁) ≤ b * β * (C + |Real.log M| + C₁) := mul_le_mul_of_nonneg_right htβ (by positivity)
  have h8 : t * β * (σ / (b * β + 1) * k) ≤ σ * k := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ k.cast_nonneg
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- a geometric sum -/
theorem tsum_geo {f : ℕ → ℝ≥0∞} {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hf : ∀ l, f l ≤ ENNReal.ofReal (c * Real.exp (-(h * l)))) : ∑' l, f l ≤ ENNReal.ofReal (c * (1 - Real.exp (-h))⁻¹) := by
  have h1 : Real.exp (-h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : ∀ l : ℕ, Real.exp (-(h * l)) = Real.exp (-h) ^ l := fun l => by rw [← Real.exp_nat_mul]; ring_nf
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos (-h)).le h1
  refine (ENNReal.tsum_le_tsum hf).trans (le_of_eq ?_)
  simp only [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg hc (pow_nonneg (Real.exp_pos _).le l)) (hs.summable.mul_left c), tsum_mul_left, hs.tsum_eq]

/-- **The three sums.** `H k`, `H' k` are the values of the field `H_k` at the centre and at the point of the graph, `L = log 2`. -/
theorem sums {a b κ δ₀ β σ τ₀ Q R t X α g : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) (hκ : 0 < κ) (hδ : 0 < δ₀) (hσ : 0 < σ) (hτ : 0 ≤ τ₀) (hQ : 0 < Q) (hR : 0 ≤ R)
    (hg : g = a * κ * Real.log 2) (hα : t * α = X - t * δ₀) (hκα : κ ≤ α + β) (h1 : (2 + b) * σ ≤ g / 4) (h2 : 3 * b * τ₀ ≤ g / 4) (h3 : σ ≤ a * δ₀ * Real.log 2 / 2)
    {H H' : ℕ → ℝ} {m : ℕ} (hH : ∀ k, m ≤ k → H k ≤ σ * k) (hH' : ∀ l : ℕ, H' (m + l) ≤ H m + α * (l * Real.log 2) + 3 * τ₀ * m)
    {Bf cz cx : ℕ → ℝ} (hBf : ∀ k : ℕ, Bf k = Q * Real.exp (σ * k - t * β * Real.log 2 * k)) (hcz : ∀ k : ℕ, cz k = R * Real.exp (σ * k) * (msh k ^ X * Real.exp (t * H k)))
    (hcx : ∀ k : ℕ, cx k = R * Real.exp (σ * k) * (msh k ^ X * Real.exp (t * H' k))) :
    ∑' l, ENNReal.ofReal (Bf (m + l)) * ENNReal.ofReal (cz (m + l)) + ENNReal.ofReal (Bf m) * ENNReal.ofReal (cz m) + ENNReal.ofReal (Bf m) * ∑' l, ENNReal.ofReal (cx (m + l)) ≤
      ENNReal.ofReal (Q * ((1 - Real.exp (-(g / 2)))⁻¹ + 1 + (1 - Real.exp (-(a * δ₀ * Real.log 2 / 2)))⁻¹) * R * Real.exp (-(g / 2 * m))) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht : 0 < t := ha.trans_le hat
  have hg0 : 0 < g := by rw [hg]; positivity
  have hpow : ∀ k : ℕ, msh k ^ X = Real.exp (-(k * Real.log 2 * X)) := fun k => by
    rw [Real.rpow_def_of_pos (msh_pos k), msh, Real.log_pow, Real.log_inv]; ring_nf
  have hB0 : ∀ k, 0 ≤ Bf k := fun k => by rw [hBf]; positivity
  -- the charge
  have hch : g ≤ (X + t * β) * Real.log 2 := by
    rw [hg]
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    have e : X + t * β = t * (α + β) + t * δ₀ := by linarith
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left hκα ht.le, mul_le_mul_of_nonneg_right hat hκ.le, mul_pos ht hδ]
  have hc0 : 0 ≤ Q * R * Real.exp (-(g / 2 * m)) := by positivity
  have e1 : ∀ k, m ≤ k → ENNReal.ofReal (Bf k) * ENNReal.ofReal (cz k) ≤ ENNReal.ofReal (Q * R * Real.exp (-(g / 2 * k))) := fun k hk => by
    rw [← ENNReal.ofReal_mul (hB0 k)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hBf, hcz, hpow]
    calc _ = Q * R * Real.exp (σ * k - t * β * Real.log 2 * k + σ * k + (-(k * Real.log 2 * X)) + t * H k) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have i1 : t * H k ≤ b * σ * k := by
          have := mul_le_mul_of_nonneg_left (hH k hk) ht.le
          nlinarith [mul_le_mul_of_nonneg_right htb (mul_nonneg hσ.le hk0)]
        nlinarith [mul_le_mul_of_nonneg_right hch hk0, mul_le_mul_of_nonneg_right h1 hk0]
  have e2 : ∑' l, ENNReal.ofReal (Bf (m + l)) * ENNReal.ofReal (cz (m + l)) ≤ ENNReal.ofReal (Q * R * Real.exp (-(g / 2 * m)) * (1 - Real.exp (-(g / 2)))⁻¹) :=
    tsum_geo hc0 (by positivity) fun l => (e1 _ (Nat.le_add_right _ _)).trans (le_of_eq (by rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]; push_cast; ring_nf))
  have e3 : ENNReal.ofReal (Bf m) * ∑' l, ENNReal.ofReal (cx (m + l)) ≤ ENNReal.ofReal (Q * R * Real.exp (-(g / 2 * m)) * (1 - Real.exp (-(a * δ₀ * Real.log 2 / 2)))⁻¹) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_geo hc0 (by positivity) fun l => ?_
    rw [← ENNReal.ofReal_mul (hB0 m)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hl0 : (0 : ℝ) ≤ l := l.cast_nonneg
    rw [hBf, hcx, hpow]
    calc _ = Q * R * Real.exp (σ * m - t * β * Real.log 2 * m + σ * (m + l : ℕ) + (-((m + l : ℕ) * Real.log 2 * X)) + t * H' (m + l)) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ Q * R * Real.exp (-(g / 2 * m) + -(a * δ₀ * Real.log 2 / 2 * l)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have i1 : t * H' (m + l) ≤ t * (σ * m) + (X - t * δ₀) * (l * Real.log 2) + t * (3 * τ₀ * m) := by
          rw [← hα]; nlinarith [mul_le_mul_of_nonneg_left (hH' l) ht.le, mul_le_mul_of_nonneg_left (hH m le_rfl) ht.le]
        have i2 : t * (σ * m) ≤ b * (σ * m) := mul_le_mul_of_nonneg_right htb (by positivity)
        have i3 : t * (3 * τ₀ * m) ≤ b * (3 * τ₀ * m) := mul_le_mul_of_nonneg_right htb (by positivity)
        have i4 : a * (δ₀ * (l * Real.log 2)) ≤ t * (δ₀ * (l * Real.log 2)) := mul_le_mul_of_nonneg_right hat (by positivity)
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hch hm0, mul_le_mul_of_nonneg_right h1 hm0, mul_le_mul_of_nonneg_right h2 hm0, mul_le_mul_of_nonneg_right h3 hl0]
      _ = _ := by rw [Real.exp_add]; ring
  have p1 : 0 ≤ (1 - Real.exp (-(g / 2)))⁻¹ := inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  have p2 : 0 ≤ (1 - Real.exp (-(a * δ₀ * Real.log 2 / 2)))⁻¹ := inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  refine (add_le_add (add_le_add e2 (e1 m le_rfl)) e3).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) hc0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end ChargeContinuity.C9
