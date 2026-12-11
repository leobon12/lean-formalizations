import PositiveQMetric.S21.UnitUpperGeom
import PositiveQMetric.S21.LabelEndpoints

/-!
# SV-21.9: the upper unit range for a visited label

For a visited label `(j, z)` of a unit-speed competitor geodesic with its good central
time `t` (`ρ(Q_t − z) < 64^j/2`, as recorded by `S21VisitedMenuDataFar`) and central
points `≥ 2ρ₁` from both endpoints, the canonical all-arm success fraction about `z` and
the own-region crossing bound give `a·s_r(z) ≤ L q⁻¹ (ρ'/3r)^{-θ}` (`α = C/2`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open S15

/-- **Upper unit range for a visited label on the far event.** -/
theorem s21_label_upper_of_far {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C ε lam r a sz ρ' ρ₁ : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hlam : 1 < lam) (hr : 0 < r)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    {t : ℝ} (ht : t ∈ Icc (L / 4) (3 * L / 4))
    (hgoodT : S21GoodTime E K P L C (C / 2) t)
    (z : Space d) (hzt : cubicalRadius ((P t : Space d) - z) < r / 2)
    (hρ' : 3 * r * lam ≤ ρ') (hρ'le : ρ' + r / 2 ≤ 2 * ρ₁)
    (hfar0 : 2 * ρ₁ ≤ cubicalRadius ((P t : Space d) - (P 0 : Space d)))
    (hfarL : 2 * ρ₁ ≤ cubicalRadius ((P t : Space d) - (P L : Space d)))
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus E
      (HigherDimLFPP.DGZ.cbox z (3 * r * lam ^ (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℤ) - k)))
      (HigherDimLFPP.DGZ.obox z (lam * (3 * r *
        lam ^ (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℤ) - k)))) (buffer k) K (ε / C))
    (hcross : ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * sz) ≤ D (x, y))
    (hdens : (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℝ)) / 2 ≤
      (((Finset.range (⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1)).filter (fun k => good k)).card : ℝ)) :
    a * sz ≤ L * ((ε / (C - C / 2 + ε))⁻¹ *
      (ρ' / (3 * r)) ^ (-(Real.log (ε / (C - C / 2 + ε))⁻¹ / (2 * Real.log lam))))  := by
  have hL : 0 ≤ L := hP.1
  have hτ : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgood : t ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C (C / 2) := by
    rintro ⟨a', b', ha', hat, htb, hb', hlt⟩
    have := hgoodT a' b' ha' hat htb hb'
    linarith
  have htri : ∀ e : Space d, 2 * ρ₁ ≤ cubicalRadius ((P t : Space d) - e) →
      ρ' ≤ cubicalRadius (e - z) := by
    intro e he
    have h1 := s21_cubicalRadius_sub_le' ((P t : Space d) - z) (e - z)
    rw [show (P t : Space d) - z - (e - z) = (P t : Space d) - e by abel] at h1
    linarith
  exact s21_unit_upper_power D E K P hC (by linarith : C / 2 < C) hε hlam hr hCE hP hunit hambient
    hτ hgood z hzt.le hρ' (htri _ hfar0) (htri _ hfarL) good buffer hsuccess hcross hdens

end PositiveQMetric

#print axioms PositiveQMetric.s21_label_upper_of_far
