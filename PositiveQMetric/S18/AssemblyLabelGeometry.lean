import PositiveQMetric.S18.AssemblySurvivorBuildersA

/-!
# The labels' geometry: cubical regions around sites, separation and the forbidden-partner count

A label `i` of a bin has a site `z i` and a radius `rad i`. Its contact region is the closed cubical
ball `Γ i = s18CBall (z i) (γ rad i)` and its insertion region is `W i = s18CBall (z i) (w rad i)`,
with `2 ≤ γ ≤ w`. Its profile is supported in the open ball `ρ(· − z i) < γ rad i`.

* `labelGeometry_of_cubical` derives the geometric hypotheses of the survivor builders
  (`i11_survivorSceneA_full_on_commonPath`): closed contact regions containing the middle shells,
  disjoint contact regions and supports missing the other insertion regions for non-forbidden
  pairs, menu endpoints outside the contact regions, the far endpoint, supports inside the interior,
  and insertion regions inside the constraint `K`. The inputs are site separation
  `w (rad i + rad j) < ρ(z i − z j)` for non-forbidden pairs, the endpoints' distances, and
  the sites' annular position.
* `card_mul_le_of_disjoint_charges` and `forbidden_card_le`: the separation count of SV-18.16.
  The visited labels within the forbidden distance `Hsep` of `z i` have pairwise disjoint charge
  intervals of length `≥ ℓ` inside the first-to-last visit span of the forbidden ball, of length
  `≤ Λ` (Lemma 13.14 at the mesoscopic scale). Hence their number is `≤ Λ/ℓ`.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric

/-- The closed cubical ball. -/
def s18CBall {d : ℕ} (z : Space d) (r : ℝ) : Set (Space d) := {x | cubicalRadius (x - z) ≤ r}

theorem s18_cubicalRadius_comm {d : ℕ} (a b : Space d) :
    cubicalRadius (a - b) = cubicalRadius (b - a) := by
  unfold cubicalRadius
  rw [← norm_neg]
  congr 1
  funext i
  simp

theorem s18_continuous_cubicalRadius_sub {d : ℕ} (z : Space d) :
    Continuous fun x : Space d => cubicalRadius (x - z) := by
  unfold cubicalRadius
  fun_prop

theorem isClosed_s18CBall {d : ℕ} (z : Space d) (r : ℝ) : IsClosed (s18CBall z r) :=
  isClosed_le (s18_continuous_cubicalRadius_sub z) continuous_const

theorem shell_subset_s18CBall {d : ℕ} (z : Space d) {r γ : ℝ} (hγ : 2 ≤ γ) (hr : 0 ≤ r) :
    {x | r ≤ cubicalRadius (x - z) ∧ cubicalRadius (x - z) ≤ 2 * r} ⊆ s18CBall z (γ * r) :=
  fun _ hx => hx.2.trans (by nlinarith)

theorem s18CBall_disjoint {d : ℕ} {z₁ z₂ : Space d} {a b : ℝ}
    (h : a + b < cubicalRadius (z₁ - z₂)) : Disjoint (s18CBall z₁ a) (s18CBall z₂ b) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  have h1 := cubicalRadius_sub_le z₁ x z₂
  have h2 : cubicalRadius (z₁ - x) = cubicalRadius (x - z₁) := s18_cubical_comm_aux z₁ x
  simp only [s18CBall, mem_ofPred_eq] at hx₁ hx₂
  linarith
where
  s18_cubical_comm_aux (a b : Space d) : cubicalRadius (a - b) = cubicalRadius (b - a) :=
    s18_cubicalRadius_comm a b

theorem lt_subset_interior_s18CBall {d : ℕ} (z : Space d) (r : ℝ) :
    {x | cubicalRadius (x - z) < r} ⊆ interior (s18CBall z r) :=
  interior_maximal (fun u (hu : cubicalRadius (u - z) < r) =>
      (show cubicalRadius (u - z) ≤ r from le_of_lt hu))
    (isOpen_lt (s18_continuous_cubicalRadius_sub z) continuous_const)

theorem notMem_s18CBall {d : ℕ} {x z : Space d} {r : ℝ} (h : r < cubicalRadius (x - z)) :
    x ∉ s18CBall z r :=
  fun hx => absurd hx (not_le.mpr h)

theorem s18CBall_subset_capped {d : ℕ} {z : Space d} {w R : ℝ}
    (hlo : R / 4 + w ≤ cubicalRadius (z - 0)) (hhi : cubicalRadius (z - 0) + w ≤ 4 * R) :
    s18CBall z w ⊆ cappedConstraint (0 : Space d) R := by
  intro x hx
  simp only [s18CBall, mem_ofPred_eq] at hx
  have h1 := cubicalRadius_sub_le z x 0
  have h2 := cubicalRadius_sub_le x z 0
  have h3 : cubicalRadius (z - x) = cubicalRadius (x - z) := s18_cubicalRadius_comm z x
  exact ⟨by linarith, by linarith⟩

/-- **The labels' geometry in the cubical model.** -/
theorem labelGeometry_of_cubical {d : ℕ} {α : Type*} (S0 : Finset α) (Fpair : α → Finset α)
    (z : α → Space d) (rad : α → ℝ) {γ w R : ℝ} (hγ : 2 ≤ γ) (hγw : γ ≤ w)
    (hrad : ∀ i ∈ S0, 0 < rad i) (f : α → Space d → ℝ)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < γ * rad i})
    (hsepZ : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i →
      w * (rad i + rad j) < cubicalRadius (z i - z j))
    (x y : Space d) (hx : ∀ i ∈ S0, γ * rad i < cubicalRadius (x - z i))
    (hy : ∀ i ∈ S0, max (γ * rad i) (3 * rad i) < cubicalRadius (y - z i))
    (hlo : ∀ i ∈ S0, R / 4 + w * rad i ≤ cubicalRadius (z i - 0))
    (hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + w * rad i ≤ 4 * R) :
    (∀ i ∈ S0, IsClosed (s18CBall (z i) (γ * rad i))) ∧
    (∀ i ∈ S0, {x | rad i ≤ cubicalRadius (x - z i) ∧ cubicalRadius (x - z i) ≤ 2 * rad i} ⊆
      s18CBall (z i) (γ * rad i)) ∧
    (∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i →
      Disjoint (s18CBall (z i) (γ * rad i)) (s18CBall (z j) (γ * rad j))) ∧
    (∀ i ∈ S0, x ∉ s18CBall (z i) (γ * rad i)) ∧ (∀ i ∈ S0, y ∉ s18CBall (z i) (γ * rad i)) ∧
    (∀ i ∈ S0, 3 * rad i ≤ cubicalRadius (y - z i)) ∧
    (∀ i ∈ S0, tsupport (f i) ⊆ interior (s18CBall (z i) (γ * rad i))) ∧
    (∀ i ∈ S0, s18CBall (z i) (w * rad i) ⊆ cappedConstraint (0 : Space d) R) ∧
    (∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → j ∉ Fpair i →
      Disjoint (tsupport (f j)) (s18CBall (z i) (w * rad i))) := by
  refine ⟨fun i _ => isClosed_s18CBall _ _, fun i hi => shell_subset_s18CBall _ hγ (hrad i hi).le,
    fun i hi j hj hij hF => ?_, fun i hi => notMem_s18CBall (hx i hi),
    fun i hi => notMem_s18CBall ((le_max_left _ _).trans_lt (hy i hi)),
    fun i hi => ((le_max_right _ _).trans_lt (hy i hi)).le,
    fun i hi => (hsuppf i hi).trans (lt_subset_interior_s18CBall _ _),
    fun i hi => s18CBall_subset_capped (hlo i hi) (hhi i hi), fun i hi j hj hij hF => ?_⟩
  · have h1 := hsepZ i hi j hj hij hF
    have hri := hrad i hi
    have hrj := hrad j hj
    exact s18CBall_disjoint (by nlinarith)
  · have h1 := hsepZ i hi j hj hij hF
    have hri := hrad i hi
    have hrj := hrad j hj
    have hd : Disjoint (s18CBall (z j) (γ * rad j)) (s18CBall (z i) (w * rad i)) := by
      refine s18CBall_disjoint ?_
      rw [s18_cubicalRadius_comm]
      nlinarith
    refine Set.disjoint_left.mpr fun u hu hu' => ?_
    have hu1 : cubicalRadius (u - z j) < γ * rad j := hsuppf j hj hu
    exact Set.disjoint_left.mp hd (show cubicalRadius (u - z j) ≤ γ * rad j from hu1.le) hu'

/-- Disjoint charge intervals inside a span: their number times their minimal length is at most
the span. -/
theorem card_mul_le_of_disjoint_charges {α : Type*} (T : Finset α) (c d : α → ℝ) {t₁ t₂ ℓ : ℝ}
    (hcd : ∀ j ∈ T, c j ≤ d j) (hlen : ∀ j ∈ T, ℓ ≤ d j - c j)
    (hsub : ∀ j ∈ T, t₁ ≤ c j ∧ d j ≤ t₂)
    (hdisj : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → Disjoint (Icc (c j) (d j)) (Icc (c j') (d j')))
    (ht : t₁ ≤ t₂) : (T.card : ℝ) * ℓ ≤ t₂ - t₁ := by
  have hsum := sum_length_disjoint_Icc_le T c d hcd hsub hdisj ht
  calc (T.card : ℝ) * ℓ = ∑ _j ∈ T, ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ T, (d j - c j) := Finset.sum_le_sum hlen
    _ ≤ t₂ - t₁ := hsum

open Classical in
/-- **The separation count** (SV-18.16): the forbidden partners of `i` among the visited labels
`S0` (sites within `Hsep` of `z i`) number at most `Λ/ℓ`, when their charge intervals are
pairwise disjoint, of length `≥ ℓ > 0`, and inside the forbidden ball's visit span `[t₁, t₂]`
of length `≤ Λ`. -/
theorem forbidden_card_le {d : ℕ} {α : Type*} (S0 : Finset α) (z : Space d) (zs : α → Space d)
    {Hsep : ℝ} (c dd : α → ℝ) {t₁ t₂ ℓ Λ : ℝ} (hℓ : 0 < ℓ)
    (hcd : ∀ j ∈ S0, c j ≤ dd j) (hlen : ∀ j ∈ S0, ℓ ≤ dd j - c j)
    (hdisj : ∀ j ∈ S0, ∀ j' ∈ S0, j ≠ j' → Disjoint (Icc (c j) (dd j)) (Icc (c j') (dd j')))
    (hspan : ∀ j ∈ S0, cubicalRadius (zs j - z) < Hsep → t₁ ≤ c j ∧ dd j ≤ t₂)
    (ht : t₁ ≤ t₂) (hΛ : t₂ - t₁ ≤ Λ) :
    ((S0.filter fun j => cubicalRadius (zs j - z) < Hsep).card : ℝ) ≤ Λ / ℓ := by
  set T := S0.filter fun j => cubicalRadius (zs j - z) < Hsep
  have hT : ∀ j ∈ T, j ∈ S0 ∧ cubicalRadius (zs j - z) < Hsep := fun j hj => Finset.mem_filter.mp hj
  have h := card_mul_le_of_disjoint_charges T c dd (fun j hj => hcd j (hT j hj).1)
    (fun j hj => hlen j (hT j hj).1) (fun j hj => hspan j (hT j hj).1 (hT j hj).2)
    (fun j hj j' hj' hjj' => hdisj j (hT j hj).1 j' (hT j' hj').1 hjj') ht
  rw [le_div_iff₀ hℓ]
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.s18_cubicalRadius_comm
#print axioms PositiveQMetric.isClosed_s18CBall
#print axioms PositiveQMetric.s18CBall_disjoint
#print axioms PositiveQMetric.s18CBall_subset_capped
#print axioms PositiveQMetric.labelGeometry_of_cubical
#print axioms PositiveQMetric.card_mul_le_of_disjoint_charges
#print axioms PositiveQMetric.forbidden_card_le
