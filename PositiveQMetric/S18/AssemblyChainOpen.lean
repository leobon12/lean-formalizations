import PositiveQMetric.S18.ShortcutLedger

/-!
# The shortcut chain with weight bounds on non-degenerate gaps only

`shortcut_chain_on_metrics_open`: `shortcut_chain_on_metrics` with the weight bound `w ≤ 1`
asked only on gaps `[x, y]` with `x < y`. A degenerate gap costs nothing
(`weylDistOn_self`), so nothing is lost; the closed form (`x ≤ y`) would force `w ≤ 1` at every
path point, which the target weight `e^{ξF_Z}` violates inside the restoration windows.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- **The shortcut chain, open gaps.** -/
theorem shortcut_chain_on_metrics_open {X ι : Type*} [DecidableEq ι] (D E : ExtMetric X)
    (K : Set X) (w : X → ℝ) (P : ℝ → X) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (T : Finset ι) (a b cost : ι → ℝ) (hab : ∀ i ∈ T, a i ≤ b i)
    (hsub : ∀ i ∈ T, 0 ≤ a i ∧ b i ≤ L)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hweight : ∀ x y, 0 ≤ x → x < y → y ≤ L →
      (∀ i ∈ T, Disjoint (Ioo x y) (Ioo (a i) (b i))) → ∀ τ ∈ Icc x y, w (P τ) ≤ 1)
    (hcost0 : ∀ i ∈ T, 0 ≤ cost i)
    (hcost : ∀ i ∈ T, E.weightedDistOn w K (P (a i), P (b i)) ≤ ENNReal.ofReal (cost i)) :
    E.weightedDistOn w K (P 0, P L) ≤
      ENNReal.ofReal (C * (L - ∑ i ∈ T, (b i - a i)) + ∑ i ∈ T, cost i) := by
  have hEcont : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → E.IsCurve P x y := by
    intro x y hx hxy hyL
    refine ⟨hxy, ?_⟩
    have hDc : ContinuousOn (D.pt ∘ P) (Icc x y) := hP.2.mono (Icc_subset_Icc hx hyL)
    have hlip := ExtMetric.lipschitz_identity_of_dist_le (k := Real.toNNReal C) hcomp
    exact hlip.continuous.comp_continuousOn hDc
  refine disjoint_replacement (fun x y => E.weightedDistOn w K (P x, P y)) hC.le ?_ T a b cost
    hab hsub hdisj ?_ hcost0 hcost hL
  · intro x y z _ _ _ _
    exact HigherDimLQGMetric.weylDistOn_triangle (E.pt (P x)) (E.pt (P y)) (E.pt (P z))
  · intro x y hx hxy hyL hgap
    rcases hxy.eq_or_lt with hxy' | hxy'
    · subst hxy'
      have hmem : E.pt (P x) ∈ E.pt '' K := ⟨P x, hPK ⟨hx, hyL⟩, rfl⟩
      have h0 : E.weightedDistOn w K (P x, P x) = 0 := HigherDimLQGMetric.weylDistOn_self hmem
      show E.weightedDistOn w K (P x, P x) ≤ _
      rw [h0]; exact bot_le
    have hmaps : MapsTo P (Icc x y) K := hPK.mono_left (Icc_subset_Icc hx hyL)
    calc E.weightedDistOn w K (P x, P y) ≤ E.weightedLen w P x y :=
          E.weightedDistOn_le_weightedLen w K (hEcont x y hx hxy hyL) hmaps
      _ ≤ ENNReal.ofReal 1 * curveLength (E.pt ∘ P) x y :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            (fun τ hτ => hweight x y hx hxy' hyL hgap τ hτ)
      _ = E.len P x y := by rw [ENNReal.ofReal_one, one_mul]; rfl
      _ ≤ ENNReal.ofReal C * D.len P x y := ExtMetric.len_le_mul_of_dist_le hcomp P x y
      _ = ENNReal.ofReal (C * (y - x)) := by
          rw [ExtMetric.len, curveLength_of_hasUnitSpeedOn hunit ⟨hx, hxy.trans hyL⟩
            ⟨hx.trans hxy, hyL⟩, ← ENNReal.ofReal_mul hC.le]

end PositiveQMetric

#print axioms PositiveQMetric.shortcut_chain_on_metrics_open
