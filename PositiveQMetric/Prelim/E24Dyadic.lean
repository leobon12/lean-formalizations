import PositiveQMetric.Prelim.E24Annuli
import PositiveQMetric.Prelim.E24Rows

noncomputable section
open HigherDimLFPP
namespace PositiveQMetric

/-- Dyadic physical radius; integer logarithms allow radii larger than one. -/
def e24DyadicRadius (m : ℤ) : Scale := ⟨(1/2:ℝ)^m, zpow_pos (by norm_num) _⟩

/-- The paper's logarithmic gap gives precisely the geometric footprint gap. -/
theorem e24_dyadic_radius_gap {m n : ℤ} {L : ℕ} (h : m+L≤n) :
    (e24DyadicRadius n).1 ≤ (1/2:ℝ)^L*(e24DyadicRadius m).1 := by
  have hh := zpow_le_zpow_right_of_le_one₀ (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)≤1) h
  change (1/2:ℝ)^n ≤ (1/2:ℝ)^L*(1/2:ℝ)^m
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (1/2:ℝ)≠0)]
  simpa only [add_comm] using hh

/-- The adjacent logarithmic gaps in the printed statement suffice for
all pairwise physical separations used by the finite-family theorem. -/
theorem e24_dyadic_separation {N L : ℕ} (m : Fin N → ℤ)
    (hgap : ∀ (i : Fin N) (h : i.val+1<N), m i+L≤m ⟨i.val+1,h⟩) :
    ∀ i j : Fin N, i<j → (e24DyadicRadius (m j)).1 ≤
      (1/2:ℝ)^L*(e24DyadicRadius (m i)).1 := by
  let q := (1/2:ℝ)^L
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd := e24_decay_of_step hq (fun i => (e24DyadicRadius (m i)).1)
    (fun i h => e24_dyadic_radius_gap (hgap i h))
  intro i j hij
  refine (hd i j hij).trans (mul_le_mul_of_nonneg_right ?_ (e24DyadicRadius (m i)).2.le)
  have hdist : 1≤j.val-i.val := by change i.val<j.val at hij; omega
  change q^(j.val-i.val) ≤ q
  simpa only [pow_one] using pow_le_pow_of_le_one hq hq1 hdist

end PositiveQMetric
