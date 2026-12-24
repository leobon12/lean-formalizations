import ChargeContinuity.SkelD
import ChargeContinuity.A4uScale

/-!
# `StD1`, part 7: another additive constant of the field

`LocEv.shift`: the event for `h` gives the event for `h - r`, `|r| ≤ N`, with the constant `2C + b + 1` and the same `Φ`. Here the exact factor `e^{tH}` is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D1

variable {d : ℕ}

/-- `A4u.intDist_smul`, for the internal distance used here -/
theorem intDist_smul (c : ℝ) (hc : 0 < c) (M : LSCMetric (Space d)) (U : Set (Space d)) (x y : Space d) : intDist (ST.smul c hc M).toExtMetric U x y = ENNReal.ofReal c * intDist M.toExtMetric U x y :=
  A4u.intDist_smul c hc M U x y

/-- a larger constant is allowed -/
theorem _root_.ChargeContinuity.Skel.LocEv.mono_C {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ ρ L w₀ C C' N : ℝ} {Φ : ℝ → ℝ} (h : LocEv M φ g χ t b₁ c₁ ρ L w₀ C N Φ)
    (hC : 0 ≤ C) (hCC : C ≤ C') (hN : 1 ≤ N) : LocEv M φ g χ t b₁ c₁ ρ L w₀ C' N Φ := by
  have hthr : ∀ {s : ℝ}, 0 ≤ s → C * s ≤ C' * s := fun hs => mul_le_mul_of_nonneg_right hCC hs
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hc : ∀ u : ℝ, ENNReal.ofReal (C * Real.exp u) ≤ ENNReal.ofReal (C' * Real.exp u) := fun u => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)
  refine ⟨fun x hx y hy => (ENNReal.ofReal_le_ofReal ?_).trans (h.low x hx y hy), fun k hk x hx => (h.avg k hk x hx).trans (hthr k.cast_nonneg), fun ε hε hε1 k hk => h.exit ε hε hε1 k (by linarith [hthr hN0]),
    fun δ H k₀ hδ hδ1 hk₀ k hk x hx y hy hrx hry hxy => (h.join δ H k₀ hδ hδ1 hk₀ k (by linarith [hthr (show 0 ≤ N + k₀ by linarith)]) x hx y hy hrx hry hxy).trans (hc _), fun δ H k₀ hδ hδ1 hk₀ k hk x hx hrx => ?_,
    fun δ H k₀ hδ hδ1 hk₀ σ hσ hσρ hr0 hr1 => (h.route δ H k₀ hδ hδ1 hk₀ σ hσ hσρ hr0 hr1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add_left (hthr (by positivity)) _)))⟩
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (hthr hN0))) (Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _)
  · obtain ⟨y, h1, h2⟩ := h.reach δ H k₀ hδ hδ1 hk₀ k (by linarith [hthr (show 0 ≤ N + k₀ by linarith)]) x hx hrx
    exact ⟨y, h1, h2.trans (hc _)⟩

/-- **Another additive constant of the field.** -/
theorem _root_.ChargeContinuity.Skel.LocEv.shift {M M' : LSCMetric (Space d)} {φ : PinDensity (Space d)} {g g' : Distr d} {χ : ℝ → ℝ} {t b b₁ c₁ ρ L w₀ C N r : ℝ} {Φ : ℝ → ℝ} (h : LocEv M.toExtMetric φ g χ t b₁ c₁ ρ L w₀ C N Φ)
    (ht : 0 < t) (htb : t ≤ b) (hC : 0 < C) (hN : 1 ≤ N) (hr : |r| ≤ N) (hM : ∀ x y, M' (x, y) = ENNReal.ofReal (Real.exp (-(t * r))) * M (x, y)) (hg : ∀ k x, smoothAvg φ g' k x = smoothAvg φ g k x - r) :
    LocEv M'.toExtMetric φ g' χ t b₁ c₁ ρ L w₀ (2 * C + b + 1) N Φ := by
  have hc : 0 < Real.exp (-(t * r)) := Real.exp_pos _
  have e : M'.toExtMetric = (ST.smul _ hc M).toExtMetric := ExtMetric.ext fun p => (hM p.1 p.2).trans (ST.smul_apply _ hc M p).symm
  have hb : 0 ≤ b := ht.le.trans htb
  obtain ⟨hr1, hr2⟩ := abs_le.1 hr
  have htr : |t * r| ≤ b * N := by rw [abs_mul, abs_of_pos ht]; exact mul_le_mul htb hr (abs_nonneg _) hb
  obtain ⟨ht1, ht2⟩ := abs_le.1 htr
  have hreg : ∀ {δ H k₀ : ℝ} {x : Space d}, RegPt φ g' (chg χ t) δ H k₀ x → RegPt φ g (chg χ t) δ (H + r) k₀ x := fun h k hk => by
    have := h k hk; rw [hg] at this; linarith
  have hthr : ∀ {s : ℝ}, 0 ≤ s → C * s ≤ (2 * C + b + 1) * s := fun hs => mul_le_mul_of_nonneg_right (by linarith) hs
  have hcost : ∀ {δ H : ℝ} {k : ℕ}, ENNReal.ofReal (Real.exp (-(t * r))) * ENNReal.ofReal (C * Real.exp (t * (H + r) - c₁ * δ * k)) ≤ ENNReal.ofReal ((2 * C + b + 1) * Real.exp (t * H - c₁ * δ * k)) := fun {δ H k} => by
    rw [← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-(t * r)) * (C * Real.exp (t * (H + r) - c₁ * δ * k)) = C * Real.exp (t * H - c₁ * δ * k) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [e1]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [e]
  refine ⟨fun x hx y hy => ?_, fun k hk x hx => ?_, fun ε hε hε1 k hk x hx γ u v hγ h0 h1 => ?_, fun δ H k₀ hδ hδ1 hk₀ k hk x hx y hy hrx hry hxy => ?_, fun δ H k₀ hδ hδ1 hk₀ k hk x hx hrx => ?_, fun δ H k₀ hδ hδ1 hk₀ σ hσ hσρ hr0 hr1' => ?_⟩
  · refine le_trans ?_ ((mul_le_mul_right (h.low x hx y hy) (ENNReal.ofReal (Real.exp (-(t * r))))).trans_eq (ST.smul_apply _ hc M (x, y)).symm)
    rw [← ENNReal.ofReal_mul hc.le, ← mul_assoc, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _))
    have : 0 ≤ C * N := by positivity
    linarith
  · have h1 := h.avg k hk x hx
    rw [hg]
    have h2 := abs_sub (smoothAvg φ g k x) r
    have h3 : 0 ≤ (C + b) * k := by positivity
    linarith
  · have hγ' : IsPath M.toExtMetric γ u v := ⟨(A4u.isCurve_smul _ hc M γ u v).1 hγ.curve, fun h3 => hγ.finite (by rw [A4u.len_smul, h3, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'])⟩
    have h2 := h.exit ε hε hε1 k (by have := hthr (zero_le_one.trans hN); linarith) x hx γ u v hγ' h0 h1
    rw [A4u.len_smul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 _)
    rw [← ENNReal.ofReal_mul hc.le, hg]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  · have h2 := h.join δ (H + r) k₀ hδ hδ1 hk₀ k (by have := hthr (show 0 ≤ N + k₀ by linarith); linarith) x hx y hy (hreg hrx) (hreg hry) hxy
    rw [intDist_smul]
    exact (mul_le_mul_right h2 _).trans hcost
  · obtain ⟨y, h1, h2⟩ := h.reach δ (H + r) k₀ hδ hδ1 hk₀ k (by have := hthr (show 0 ≤ N + k₀ by linarith); linarith) x hx (hreg hrx)
    exact ⟨y, h1, by rw [intDist_smul]; exact (mul_le_mul_right h2 _).trans hcost⟩
  · have h2 := h.route δ (H + r) k₀ hδ hδ1 hk₀ σ hσ hσρ (hreg hr0) (hreg hr1')
    rw [intDist_smul]
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.ofReal_mul hc.le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have e1 : C * |H + r| ≤ C * (|H| + N) := by gcongr; exact (abs_add_le H r).trans (by linarith)
    have e2 : 0 ≤ (C + b + 1) * (k₀ + |H|) := by positivity
    have e3 : (2 * C + b + 1) * (N + k₀ + |H|) = C * (N + k₀) + C * (|H| + N) + b * N + N + (C + b + 1) * (k₀ + |H|) := by ring
    rw [e3]; linarith

end ChargeContinuity.D1
