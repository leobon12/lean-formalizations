import PositiveQMetric.S21.Attainment
import PositiveQMetric.S21.Discount

/-!
# SV-21.10: a consistent minimizer for every discounted endpoint problem

Theorem 13.46, paper p. 96, text lines 5082–5086 (SV-21.10 of the blueprint): "Remove a label
whenever the consistently selected discounted minimizer avoids its positive support, recomputing
after removal." The forward prover's deletion theorem `s21_exists_stable_discount_output_of_selector`
takes the selected minimizers of all discounted problems `D_{h-f_J}[K](K₁,K₂)`, `J ⊆ I`, as a
hypothesis (`hsel`). Here that hypothesis is **proved** from SV-21.7's attainment
(`s21_exists_constrained_geodesic`, compact extraction) applied to each discounted competitor
`D_{h-f_J}`, which is a lower-semicontinuous metric (the assignment at the field `h - f_J`) equal,
by Definition 1.1(iii), to the Weyl-weighted metric `D_h` with weight `exp(-ξ f_J)`:

* `s21B_setDist_weighted`: the constrained endpoint-set distance of a weighted metric is the
  weighted constrained distance;
* `s21B_exists_discount_selector`: one choice function `sel J` of minimizers on `[0,1]`, for all
  finite label sets at once;
* `s21B_exists_stable_discount_output`: SV-21.10's output `Z ⊆ I` with `L_Z = L_I`, whose selected
  curve visits every retained support, with no selector hypothesis.

No uniqueness of minimizers is assumed; measurability of the selector (A.8) is not needed for
this deterministic step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
/-- The constrained endpoint-set distance of a Weyl-weighted metric is the weighted constrained
distance `⨅_{x∈K₁, y∈K₂} D.weightedDistOn w K (x,y)` (Definition 1.1(iii) and the actual internal
metric of the weighted metric, `ExtMetric.internal_weighted`). -/
theorem s21B_setDist_weighted (D : ExtMetric X) (w : X → ℝ) (hw : Continuous (w ∘ D.val))
    (hpos : ∀ x, 0 < w x) {K K₁ K₂ : Set X} (hK₁ : K₁ ⊆ K) (hK₂ : K₂ ⊆ K) :
    s21SetDist (D.weighted w hw hpos) K K₁ K₂ =
      ⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn w K (x, y) := by
  unfold s21SetDist
  refine iInf_congr fun x => iInf_congr fun hx => iInf_congr fun y => iInf_congr fun hy => ?_
  exact D.internal_weighted w hw hpos K ⟨x, hK₁ hx⟩ ⟨y, hK₂ hy⟩

/-- **SV-21.7 → SV-21.10.** For a family of positive continuous weights `w J`, each realized by a
lower-semicontinuous metric `DJ J = D.weighted (w J)` (the discounted competitor at `h - f_J`),
with finite constrained endpoint-set distances in compact `K`, there is one selector `sel` of
minimizers on `[0,1]` for every `J`. -/
theorem s21B_exists_discount_selector (D : ExtMetric X) {ι : Type*} (w : Finset ι → X → ℝ)
    (hw : ∀ J, Continuous (w J ∘ D.val)) (hpos : ∀ J x, 0 < w J x)
    (DJ : Finset ι → LSCMetric X)
    (hDJ : ∀ J, (DJ J).toExtMetric = D.weighted (w J) (hw J) (hpos J))
    {K K₁ K₂ : Set X} (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K)
    (hfin : ∀ J, (⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y)) < ⊤) :
    ∃ sel : Finset ι → ℝ → X, ∀ J, D.IsCurve (sel J) 0 1 ∧ MapsTo (sel J) (Icc 0 1) K ∧
      sel J 0 ∈ K₁ ∧ sel J 1 ∈ K₂ ∧
      D.weightedLen (w J) (sel J) 0 1 = ⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y) := by
  have hex : ∀ J, ∃ P : ℝ → X, D.IsCurve P 0 1 ∧ MapsTo P (Icc 0 1) K ∧
      P 0 ∈ K₁ ∧ P 1 ∈ K₂ ∧
      D.weightedLen (w J) P 0 1 = ⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y) := by
    intro J
    have hset : s21SetDist (DJ J).toExtMetric K K₁ K₂ =
        ⨅ x ∈ K₁, ⨅ y ∈ K₂, D.weightedDistOn (w J) K (x, y) := by
      rw [hDJ J]
      exact s21B_setDist_weighted D (w J) (hw J) (hpos J) hK₁K hK₂K
    obtain ⟨Q, hQ0, hQ1, hgeo, hlen⟩ := s21_exists_constrained_geodesic (DJ J) hK hK₁ hK₂ hK₁K
      hK₂K (by rw [hset]; exact hfin J)
    have hcW : (D.weighted (w J) (hw J) (hpos J)).IsCurve (fun t => (Q t : X)) 0 1 := by
      rw [← hDJ J]; exact hgeo.1
    have hcD : D.IsCurve (fun t => (Q t : X)) 0 1 :=
      ⟨zero_le_one, (D.continuous_from_weighted (w J) (hw J) (hpos J)).comp_continuousOn hcW.2⟩
    refine ⟨fun t => (Q t : X), hcD, fun t _ => (Q t).property, hQ0, hQ1, ?_⟩
    calc D.weightedLen (w J) (fun t => (Q t : X)) 0 1
        = (D.weighted (w J) (hw J) (hpos J)).len (fun t => (Q t : X)) 0 1 :=
          (D.len_weighted (w J) (hw J) (hpos J) hcD.2).symm
      _ = (DJ J).toExtMetric.len (fun t => (Q t : X)) 0 1 := by rw [hDJ J]
      _ = s21SetDist (DJ J).toExtMetric K K₁ K₂ := hlen
      _ = _ := hset
  choose sel hsel using hex
  exact ⟨sel, hsel⟩

/-- **SV-21.10 without a selector hypothesis.** For pure discounts `f_i ≥ 0` whose Weyl weights
`exp(-ξ f_J)` are realized by lower-semicontinuous discounted competitors `DJ J`, and a finite
undiscounted endpoint problem in compact `K`, there is a consistent selector of minimizers and an
output `Z ⊆ I` with `L_Z = L_I` whose selected minimizer visits every retained support. -/
theorem s21B_exists_stable_discount_output (D : ExtMetric X) {ι : Type*} [DecidableEq ι]
    {ξ : ℝ} (hξ : 0 ≤ ξ) {f : ι → X → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    (hw : ∀ J, Continuous (s21DiscountWeight ξ f J ∘ D.val))
    (DJ : Finset ι → LSCMetric X)
    (hDJ : ∀ J, (DJ J).toExtMetric =
      D.weighted (s21DiscountWeight ξ f J) (hw J) (fun _ => Real.exp_pos _))
    {K K₁ K₂ : Set X} (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K)
    (hfin : s21DiscountedDist D ξ f K K₁ K₂ ∅ < ⊤) (I : Finset ι) :
    ∃ sel : Finset ι → ℝ → X,
      (∀ J, D.IsCurve (sel J) 0 1 ∧ MapsTo (sel J) (Icc 0 1) K ∧ sel J 0 ∈ K₁ ∧
        sel J 1 ∈ K₂ ∧
        D.weightedLen (s21DiscountWeight ξ f J) (sel J) 0 1 =
          s21DiscountedDist D ξ f K K₁ K₂ J) ∧
      ∃ Z ⊆ I, s21DiscountedDist D ξ f K K₁ K₂ Z = s21DiscountedDist D ξ f K K₁ K₂ I ∧
        ∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (sel Z t) := by
  have hfinJ : ∀ J, s21DiscountedDist D ξ f K K₁ K₂ J < ⊤ := fun J =>
    (s21_discountedDist_anti D hξ hf K K₁ K₂ (Finset.empty_subset J)).trans_lt hfin
  obtain ⟨sel, hsel⟩ := s21B_exists_discount_selector D (fun J => s21DiscountWeight ξ f J) hw
    (fun _ _ => Real.exp_pos _) DJ hDJ hK hK₁ hK₂ hK₁K hK₂K hfinJ
  exact ⟨sel, hsel, s21_exists_stable_discount_output_of_selector D hξ hf K K₁ K₂ I sel
    (fun J _ => hsel J)⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21B_setDist_weighted
#print axioms PositiveQMetric.s21B_exists_discount_selector
#print axioms PositiveQMetric.s21B_exists_stable_discount_output
