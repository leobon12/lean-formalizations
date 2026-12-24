import AlmostSureLFPP.LczReg
import AlmostSureLFPP.SkelJ1
import NonposCharge.Proofs.S11CntU
import NonposCharge.Proofs.S11BindContact

/-!
# Step J19c, third part: joining two long curves

`join`: in a metric `E` with contact (one constant `C`) in the shells `A_{4^{j_0}}(0), A_{4^{j_1}}(0), …`, let `Q₁` run from `x` to the boundary of a big cube and `Q₂` from there to `y`. Then `E(x,y) ≤ (1+2C/N)(len Q₁ + len Q₂) + η`, if the big cube contains `N` of the shells and `x`, `y` are inside all of them. `contact_W`: a bounded weight changes only the constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Lcz
open Skel
variable {d : ℕ} {ψ : ℝ}

/-- a bounded weight keeps contact, with another constant -/
theorem contact_W (hψ : 0 < ψ) {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {g : C(Space d, ℝ)} {B : ℝ} (hg : ∀ x, |g x| ≤ B) {z : Space d} {r C : ℝ} (hC : 0 ≤ C) (h : Contact E z r C) :
    Contact (W ψ E g) z r (Real.exp (ψ * B) * (C * Real.exp (ψ * B))) := by
  have key : ∀ (P : ℝ → Space d) (a b : ℝ), IsArm (W ψ E g) z r P a b → IsArm E z r P a b ∧ E.len P a b ≤ ENNReal.ofReal (Real.exp (ψ * B)) * (W ψ E g).len P a b := fun P a b hP => by
    have h1 := len_change hψ hE g 0 hP.toFinCurve (η := B) fun x _ => by
      have := (abs_le.1 (hg x)).1
      rw [ContinuousMap.zero_apply]; linarith
    rw [W_zero hE] at h1
    exact ⟨⟨h1.1, hP.left, hP.right⟩, h1.2⟩
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  obtain ⟨k1, k2⟩ := key _ _ _ h₁
  obtain ⟨k3, k4⟩ := key _ _ _ h₂
  have h3 := intSetDist_weylMet_le_mul hE (continuous_expW ψ g) (expW_pos ψ g) (U := buf z r) (A := tr P₁ a₁ b₁) (A' := tr P₂ a₂ b₂) (Real.exp_pos (ψ * B))
    fun x _ => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hg x)).2 hψ.le)
  refine h3.trans ((mul_le_mul' le_rfl ((h _ _ _ _ _ _ k1 k3).trans (mul_le_mul' le_rfl (add_le_add k2 k4)))).trans_eq ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hC]
  ring

variable {E : ExtMetric (Space d)}

/-- a curve from the inside of a shell to its outside contains an arm -/
theorem hasArm_out (hE : IsLocallyRegular E) {S : Set (Space d)} {P : ℝ → Space d} {a b r : ℝ} (hP : FinCurve E S P a b) (hr : 0 < r) (ha : P a ∈ cbox 0 r) (hb : P b ∉ obox 0 (2 * r)) : HasArm E 0 r P a b := by
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := Cnt.exists_out_arm (isCurve_continuousOn hE hP.1) hP.1.1 hr (by linarith : r < 2 * r) ha hb
  exact ⟨s, t, h1, h2.le, h3, .inl ⟨⟨Bind.isCurve_sub hP.1 h1 h2.le h3, ne_top_of_le_ne_top hP.2 (Bind.len_mono E P h1 h3), h4⟩, h5, h6⟩⟩

/-- the same for a curve from the outside to the inside -/
theorem hasArm_in (hE : IsLocallyRegular E) {S : Set (Space d)} {P : ℝ → Space d} {a b r : ℝ} (hP : FinCurve E S P a b) (hr : 0 < r) (hb : P b ∈ cbox 0 r) (ha : P a ∉ obox 0 (2 * r)) : HasArm E 0 r P a b := by
  have hR := Bind.isCurve_reverse hP.1
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := Cnt.exists_out_arm (isCurve_continuousOn hE hR) hP.1.1 hr (by linarith : r < 2 * r) (by simpa using hb) (by simpa using ha)
  have e : ∀ u, P (a + b - t + (a + b - s) - u) = P (a + b - (u + (s + t) - (a + b))) := fun u => by congr 1; ring
  have h7 : a + b - t ≤ a + b - s := by linarith
  have hc := Bind.isCurve_sub hP.1 (by linarith : a ≤ a + b - t) h7 (by linarith : a + b - s ≤ b)
  refine ⟨a + b - t, a + b - s, by linarith, h7, by linarith, .inr ⟨⟨Bind.isCurve_reverse hc, ?_, fun u hu => ?_⟩, ?_, ?_⟩⟩
  · rw [ExtMetric.len_reverse E P h7]
    exact ne_top_of_le_ne_top hP.2 (Bind.len_mono E P (by linarith) (by linarith))
  · rw [e]; exact h4 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [show a + b - t + (a + b - s) - (a + b - t) = a + b - s by ring]; exact h5
  · rw [show a + b - t + (a + b - s) - (a + b - s) = a + b - t by ring]; exact h6

/-- **joining through `N` shells around `0`** -/
theorem join (hJ : StJ1c d) (hE : IsLocallyRegular E) {C : ℝ} (hC : 0 ≤ C) {j : ℕ → ℕ} (hj : StrictMono j) (hc : ∀ k, Contact E 0 (4 ^ j k) C) {N : ℕ} (hN : 0 < N) {S : Set (Space d)} {Q₁ Q₂ : ℝ → Space d} {a₁ b₁ a₂ b₂ R η : ℝ} (hη : 0 < η)
    (hR : ∀ k < N, 2 * 4 ^ j k ≤ R) (h₁ : FinCurve E S Q₁ a₁ b₁) (h₂ : FinCurve E S Q₂ a₂ b₂) (hx : Q₁ a₁ ∈ cbox 0 (4 ^ j 0)) (hy : Q₂ b₂ ∈ cbox 0 (4 ^ j 0)) (hb : Q₁ b₁ ∉ obox 0 R) (ha : Q₂ a₂ ∉ obox 0 R) :
    E (Q₁ a₁, Q₂ b₂) ≤ ENNReal.ofReal (1 + 2 * C / N) * (E.len Q₁ a₁ b₁ + E.len Q₂ a₂ b₂) + ENNReal.ofReal η := by
  have hp : ∀ k, (0 : ℝ) < 4 ^ j k := fun k => by positivity
  have hin : ∀ k {z : Space d}, z ∈ cbox 0 (4 ^ j 0) → z ∈ cbox (0 : Space d) (4 ^ j k) := fun k z hz i => (hz i).trans (pow_le_pow_right₀ (by norm_num) (hj.monotone (Nat.zero_le k)))
  have hout : ∀ k < N, ∀ {z : Space d}, z ∉ obox 0 R → z ∉ obox (0 : Space d) (2 * 4 ^ j k) := fun k hk z hz h => hz fun i => (h i).trans_le (hR k hk)
  have hdis : ∀ k m : ℕ, k < m → Disjoint (buf (0 : Space d) (4 ^ j k)) (buf 0 (4 ^ j m)) := fun k m hkm => disjoint_buf 0 (by
    have h1 : (4 : ℝ) ^ (j k + 1) ≤ 4 ^ j m := pow_le_pow_right₀ (by norm_num) (hj hkm)
    rw [pow_succ] at h1
    linarith [hp k])
  obtain ⟨Q, s, t, hQ, hs, ht, -, hlen⟩ := hJ E C η N 1 univ (fun i => if i = 0 then Q₁ else Q₂) (fun i => if i = 0 then a₁ else a₂) (fun i => if i = 0 then b₁ else b₂) hN hC hη
    (fun i _ => by
      by_cases hi : i = 0
      · simp only [hi, ite_true]; exact ⟨h₁.1, h₁.2⟩
      · simp only [hi, ite_false]; exact ⟨h₂.1, h₂.2⟩)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp only [ite_true, zero_add, one_ne_zero, ite_false]
      refine ⟨fun _ => 0, fun k => 4 ^ j k, fun k => ⟨hp k, subset_univ _, hc k, hasArm_out hE h₁ (hp k) (hin k hx) (hout k k.2 hb), hasArm_in hE h₂ (hp k) (hin k hy) (hout k k.2 ha)⟩, fun k m hkm => ?_⟩
      rcases lt_or_gt_of_ne (fun h => hkm (Fin.ext h) : (k : ℕ) ≠ m) with h | h
      · exact hdis k m h
      · exact (hdis m k h).symm)
  simp only [ite_true, one_ne_zero, ite_false] at hs ht
  rw [← hs, ← ht]
  refine (E.le_len Q hQ.1).trans (hlen.trans_eq ?_)
  simp [Finset.sum_range_succ]

end AlmostSureLFPP.Lcz
