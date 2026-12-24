import StrongConfluence.AttShell
import StrongConfluence.TktShell

/-!
# The attachment, part 4: the attachment for a crossing `Tkt.ShCrossing` of `z + r A(a, b)`

`attachment_shCrossing` is the form for the short cut (`PrpMain`): in the definitions of `Nrm*` and `Tkt*`, level `k` with the mesh
`r 2^{-k}`, and the conclusion also as a bound for `D_Σ` (`NonposCharge.intDist`).
-/

set_option autoImplicit false
open Set Filter Topology PositiveQMetric NonposCharge HigherDimLFPP.DGZ
open NonposCharge.Proofs (supD supD_le_iff supD_lt_iff)
open scoped ENNReal

namespace StrongConfluence.Att

variable {d : ℕ}

/-- **The attachment for a crossing of `Σ = z + r A(a, b)`.**  The point `P q` is the first point of `P` of its
radius, it lies in `Σ`, and `D_Σ(rep m (P q), P q) ≤ (10 / |I|) Σ_{k ≥ m} 2^{-(1-2σ)k} · len P`,
`|I| = (b - a)/3`, realized by a curve in `Σ`. -/
theorem attachment_shCrossing (D : LSCMetric (Space d)) (hD : Tkt.Reg D.toExtMetric) {z : Space d}
    {r a b σ : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) (hσ : σ < 1 / 2) {m : ℕ}
    (hm : 10 * (1 / 2 : ℝ) ^ m ≤ (b - a) / 3)
    {s : ℕ → Space d → ℝ} {rep : ℕ → Space d → Space d} {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k)
    (hη : Tendsto η atTop (𝓝 0))
    (hlink : ∀ k ≥ m, ∀ x, supD z x ∈ midThird (r * a) (r * b) →
      ∃ (γ : ℝ → Space d) (a' b' : ℝ),
        Connects D.toExtMetric (Nrm.shl z r a b) (rep k x) (rep (k + 1) x)
          (ENNReal.ofReal ((2 : ℝ) ^ (σ * k) * s k x)) γ a' b' ∧
        MapsTo γ (Icc a' b') (cbox x (η k)))
    (hlow : ∀ k ≥ m, ∀ x, supD z x ∈ midThird (r * a) (r * b) →
      ∀ (Q : ℝ → Space d) (a' b' : ℝ), D.toExtMetric.IsCurve Q a' b' →
        D.toExtMetric.len Q a' b' < ∞ → Q a' = x →
        MapsTo Q (Icc a' b') (cbox x (5 * (r * (1 / 2) ^ k))) →
        Q b' ∉ obox x (5 * (r * (1 / 2) ^ k)) →
          ENNReal.ofReal ((2 : ℝ) ^ (-(σ * k)) * s k x) ≤ D.toExtMetric.len Q a' b')
    {P : ℝ → Space d} {u v : ℝ} (hP : Tkt.ShCrossing D.toExtMetric z r a b P u v) :
    ∃ q ∈ Icc u v, supD z (P q) ∈ midThird (r * a) (r * b) ∧ P q ∈ Nrm.shl z r a b ∧
      (∀ q' ∈ Ico u q, supD z (P q') < supD z (P q)) ∧
      (∃ γ : ℝ → Space d, ContinuousOn γ (Icc 0 1) ∧
        Connects D.toExtMetric (Nrm.shl z r a b) (rep m (P q)) (P q)
          (ENNReal.ofReal (10 / ((b - a) / 3) *
            ∑' k : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ)))) *
              D.toExtMetric.len P u v) γ 0 1) ∧
      intDist D.toExtMetric (Nrm.shl z r a b) (rep m (P q)) (P q) ≤
        ENNReal.ofReal (10 / ((b - a) / 3) *
          ∑' k : ℕ, (2 : ℝ) ^ (-((1 - 2 * σ) * ((m + k : ℕ) : ℝ)))) *
            D.toExtMetric.len P u v := by
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨t, ht, q, hq, hqt, hfirst, γ, hγc, hγ⟩ := attachment_shell D (mul_nonneg hr.le ha)
    (mul_lt_mul_of_pos_left hab hr) hr hσ
    (by
      have := mul_le_mul_of_nonneg_left hm hr.le
      calc 10 * (r * (1 / 2) ^ m) = r * (10 * (1 / 2) ^ m) := by ring
        _ ≤ r * ((b - a) / 3) := this
        _ = (r * b - r * a) / 3 := by ring)
    hη0 hη hlink (fun k hk x hx Q a' b' h1 _ h2 h3 h4 h5 => hlow k hk x hx Q a' b' h1 h2 h3 h4 h5)
    hP.curve (NonposCharge.Proofs.isCurve_continuousOn hD hP.curve) hP.finite.lt_top hP.left.1 hP.right.2
  rw [show 10 * r / ((r * b - r * a) / 3) = 10 / ((b - a) / 3) by
    rw [← mul_sub, mul_div_assoc r, mul_comm 10 r, mul_div_mul_left _ _ hr.ne']] at hγ
  subst hqt
  refine ⟨q, hq, ht, hγ.2.2.1 ▸ hγ.2.2.2.1 (right_mem_Icc.2 zero_le_one), hfirst, ⟨γ, hγc, hγ⟩, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hγ
  have h6 := Tkt.intDist_le_len' h1 h4 le_rfl zero_le_one le_rfl
  rw [h2, h3] at h6
  exact h6.trans h5

end StrongConfluence.Att
