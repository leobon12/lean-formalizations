import PositiveQMetric.S18.MicroscopicCover
import PositiveQMetric.S18.ActiveUnion
import PositiveQMetric.S18.Chronological

/-!
# SV-18.21: shortcut insertion and target restoration along the common path

Proposition 13.31, before (13.31), paper text lines 4466–4474 (PDF p. 84),
blueprint SV-18.21: "Every label outside `Z₀` that is active in any shifted
output supplies an `E_h` shortcut along the common path `P` … base D-length
`≥ bqS`, and `E_h` shortcut cost `< c₁` times that length. Choose one such
interval per label. Disjoint working regions make their interiors disjoint.
Insert these shortcuts, then restore the target `Z₀` with its original
certified contacts. The hybrid contract ensures a shortcut is retained whole
or swallowed whole … On retained pieces outside target positive supports,
`E_{h+f_{Z₀}} ≤ E_h ≤ C D_h`. Target restoration adds `≤ 2A_rest kqS`."

* `disjoint_replacement`: generic replacement along a unit-speed parameter
  interval: for a pairwise disjoint family of closed intervals with
  per-interval costs, and cost rate `C` on the gaps between them,
  `δ(0,L) ≤ C(L - Σ|I_j|) + Σ cost_j`.
* `shortcut_restoration_ledger`: with retained shortcuts (cost `≤ c₁|I|`),
  target restorations (cost `≤ R_j`), and swallowed shortcuts lying inside
  restoration intervals, the cost is
  `≤ C L - (C-c₁) Σ_{all shortcuts} |I| + Σ R_j`; combined with
  near-maximality this is `active_union_ledger`'s hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- Generic replacement over a disjoint family of intervals (SV-18.21). -/
theorem disjoint_replacement {ι : Type*} [DecidableEq ι] (δ : ℝ → ℝ → ℝ≥0∞) {L C : ℝ}
    (hC : 0 ≤ C)
    (htri : ∀ x y z, 0 ≤ x → x ≤ y → y ≤ z → z ≤ L → δ x z ≤ δ x y + δ y z)
    (T : Finset ι) (a b cost : ι → ℝ) (hab : ∀ i ∈ T, a i ≤ b i)
    (hsub : ∀ i ∈ T, 0 ≤ a i ∧ b i ≤ L)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hgap : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L →
      (∀ i ∈ T, Disjoint (Ioo x y) (Ioo (a i) (b i))) → δ x y ≤ ENNReal.ofReal (C * (y - x)))
    (hcost0 : ∀ i ∈ T, 0 ≤ cost i) (hcost : ∀ i ∈ T, δ (a i) (b i) ≤ ENNReal.ofReal (cost i))
    (hL : 0 ≤ L) :
    δ 0 L ≤ ENNReal.ofReal (C * (L - ∑ i ∈ T, (b i - a i)) + ∑ i ∈ T, cost i) := by
  have key : ∀ t ⊆ T, ∀ x y, 0 ≤ x → x ≤ y → y ≤ L →
      (∀ i ∈ t, x ≤ a i ∧ b i ≤ y) → (∀ i ∈ T, i ∉ t → b i ≤ x ∨ y ≤ a i) →
      ∑ i ∈ t, (b i - a i) ≤ y - x ∧
      δ x y ≤ ENNReal.ofReal (C * (y - x - ∑ i ∈ t, (b i - a i)) + ∑ i ∈ t, cost i) := by
    intro t
    induction t using Finset.strongInduction with
    | H t ih =>
      intro htT x y hx hxy hyL hin hout
      rcases t.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.sum_empty, sub_zero, add_zero]
        refine ⟨by linarith, hgap x y hx hxy hyL ?_⟩
        intro i hi
        rcases hout i hi (Finset.notMem_empty i) with h | h
        · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.1, hτ'.2]
        · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.2, hτ'.1]
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image t a hne
      have hi₀T := htT hi₀
      obtain ⟨hxa, hby⟩ := hin i₀ hi₀
      have hab₀ := hab i₀ hi₀T
      have hafter : ∀ j ∈ t.erase i₀, b i₀ ≤ a j := by
        intro j hj
        have hjt := Finset.mem_of_mem_erase hj
        have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
        by_contra hlt
        push Not at hlt
        exact Set.disjoint_left.mp (hdisj i₀ hi₀T j (htT hjt) (Ne.symm hji))
          ⟨hmin j hjt, hlt.le⟩ ⟨le_rfl, hab j (htT hjt)⟩
      obtain ⟨hsum', hcost'⟩ := ih (t.erase i₀) (Finset.erase_ssubset hi₀)
        ((Finset.erase_subset _ _).trans htT) (b i₀) y (by linarith) hby hyL
        (fun j hj => ⟨hafter j hj, (hin j (Finset.mem_of_mem_erase hj)).2⟩)
        (fun j hj hjn => by
          by_cases hji : j = i₀
          · left; rw [hji]
          · rcases hout j hj (fun hjt => hjn (Finset.mem_erase.mpr ⟨hji, hjt⟩)) with h | h
            · left; linarith
            · right; exact h)
      have hgap₀ : δ x (a i₀) ≤ ENNReal.ofReal (C * (a i₀ - x)) := by
        apply hgap x (a i₀) hx hxa (hab₀.trans (hby.trans hyL))
        intro j hj
        by_cases hjt : j ∈ t
        · exact Set.disjoint_left.mpr fun τ hτ hτ' => by
            have := hmin j hjt; linarith [hτ.2, hτ'.1]
        · rcases hout j hj hjt with h | h
          · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.1, hτ'.2]
          · exact Set.disjoint_left.mpr fun τ hτ hτ' => by linarith [hτ.2, hτ'.1, hby]
      have hsplit : ∑ i ∈ t, (b i - a i) = (b i₀ - a i₀) + ∑ i ∈ t.erase i₀, (b i - a i) :=
        (Finset.add_sum_erase t (fun i => b i - a i) hi₀).symm
      have hcsplit : ∑ i ∈ t, cost i = cost i₀ + ∑ i ∈ t.erase i₀, cost i :=
        (Finset.add_sum_erase t cost hi₀).symm
      have hc0 : 0 ≤ ∑ i ∈ t.erase i₀, cost i :=
        Finset.sum_nonneg fun j hj => hcost0 j (htT (Finset.mem_of_mem_erase hj))
      have hR : 0 ≤ C * (y - b i₀ - ∑ i ∈ t.erase i₀, (b i - a i)) +
          ∑ i ∈ t.erase i₀, cost i := by
        have : 0 ≤ y - b i₀ - ∑ i ∈ t.erase i₀, (b i - a i) := by linarith
        positivity
      refine ⟨by rw [hsplit]; linarith, ?_⟩
      calc δ x y ≤ δ x (a i₀) + δ (a i₀) y :=
            htri x (a i₀) y hx hxa (hab₀.trans hby) hyL
        _ ≤ δ x (a i₀) + (δ (a i₀) (b i₀) + δ (b i₀) y) :=
            add_le_add le_rfl (htri _ _ _ (hx.trans hxa) hab₀ hby hyL)
        _ ≤ ENNReal.ofReal (C * (a i₀ - x)) + (ENNReal.ofReal (cost i₀) +
            ENNReal.ofReal (C * (y - b i₀ - ∑ i ∈ t.erase i₀, (b i - a i)) +
              ∑ i ∈ t.erase i₀, cost i)) := add_le_add hgap₀ (add_le_add (hcost i₀ hi₀T) hcost')
        _ = ENNReal.ofReal (C * (a i₀ - x) + (cost i₀ +
            (C * (y - b i₀ - ∑ i ∈ t.erase i₀, (b i - a i)) + ∑ i ∈ t.erase i₀, cost i))) := by
            rw [← ENNReal.ofReal_add (hcost0 i₀ hi₀T) hR,
              ← ENNReal.ofReal_add (mul_nonneg hC (by linarith)) (by linarith [hcost0 i₀ hi₀T])]
        _ = ENNReal.ofReal (C * (y - x - ∑ i ∈ t, (b i - a i)) + ∑ i ∈ t, cost i) := by
            rw [hsplit, hcsplit]; ring_nf
  have := key T subset_rfl 0 L le_rfl hL le_rfl (fun i hi => hsub i hi)
    (fun i hi hni => absurd hi hni)
  simpa using this.2

/-- SV-18.21, the shortcut/restoration ledger in real numbers: retained
shortcuts `Sc` cost `≤ c₁` times their length, restorations `Rs` cost `≤ R_j`,
and the swallowed shortcuts `Sw` lie inside the restoration intervals, so
`Σ_{Sw} |I| ≤ Σ_{Rs} |I|`. Then the chain bound
`C(L - Σ_{Sc}|I| - Σ_{Rs}|I|) + c₁ Σ_{Sc}|I| + Σ R_j` is at most
`C L - (C-c₁)(Σ_{Sc}|I| + Σ_{Sw}|I|) + Σ R_j`. -/
theorem shortcut_restoration_ledger {C c₁ L sc rs sw R : ℝ} (hc₁ : 0 ≤ c₁) (hc₁C : c₁ ≤ C)
    (hsw : sw ≤ rs) (hsw0 : 0 ≤ sw) :
    C * (L - sc - rs) + c₁ * sc + R ≤ C * L - (C - c₁) * (sc + sw) + R := by
  nlinarith

/-- SV-18.21, the chain on the actual target metric: along the common
unit-speed `D_h`-geodesic `P` in `K`, the target cost is the weighted
constrained distance of `E_h` with the target weight `w` (`e^{ξ f_{Z₀}}`). On
gap pieces (outside the chosen shortcut/restoration intervals) `w ≤ 1` (all
target positive supports lie in restoration intervals) and `E ≤ C D`, so gaps
cost `≤ C·len`; each chosen interval costs at most its certified cost
(Proposition 13.19's active shortcut / hybrid restoration). -/
theorem shortcut_chain_on_metrics {X ι : Type*} [DecidableEq ι] (D E : ExtMetric X)
    (K : Set X) (w : X → ℝ) (P : ℝ → X) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve P 0 L) (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (T : Finset ι) (a b cost : ι → ℝ) (hab : ∀ i ∈ T, a i ≤ b i)
    (hsub : ∀ i ∈ T, 0 ≤ a i ∧ b i ≤ L)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))
    (hweight : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L →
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
    have hmaps : MapsTo P (Icc x y) K := hPK.mono_left (Icc_subset_Icc hx hyL)
    calc E.weightedDistOn w K (P x, P y) ≤ E.weightedLen w P x y :=
          E.weightedDistOn_le_weightedLen w K (hEcont x y hx hxy hyL) hmaps
      _ ≤ ENNReal.ofReal 1 * curveLength (E.pt ∘ P) x y :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            (fun τ hτ => hweight x y hx hxy hyL hgap τ hτ)
      _ = E.len P x y := by rw [ENNReal.ofReal_one, one_mul]; rfl
      _ ≤ ENNReal.ofReal C * D.len P x y := ExtMetric.len_le_mul_of_dist_le hcomp P x y
      _ = ENNReal.ofReal (C * (y - x)) := by
          rw [ExtMetric.len, curveLength_of_hasUnitSpeedOn hunit ⟨hx, hxy.trans hyL⟩
            ⟨hx.trans hxy, hyL⟩, ← ENNReal.ofReal_mul hC.le]

end PositiveQMetric

#print axioms PositiveQMetric.disjoint_replacement
#print axioms PositiveQMetric.shortcut_restoration_ledger
#print axioms PositiveQMetric.shortcut_chain_on_metrics
