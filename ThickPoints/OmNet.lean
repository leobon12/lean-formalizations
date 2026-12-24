import ThickPoints.OmDet
import ThickPoints.GcMain

/-! # G10, part 3: the grid of the square, and the uniform lower bound of the drift outside a small event -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open PositiveQMetric
open ThickPoints.RT2
open scoped ENNReal

namespace ThickPoints.Om

/-- The site `v` of the grid `{0,…,m}²` as a point of `[-2,2]²`. -/
def gp (m : ℕ) (v : Fin (m + 1) × Fin (m + 1)) : ℝ × ℝ := (-2 + 4 * (v.1.1 : ℝ) / m, -2 + 4 * (v.2.1 : ℝ) / m)

theorem gp_coord {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) : -2 + 4 * (i.1 : ℝ) / m ∈ Icc (-2 : ℝ) 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hi : (i.1 : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  refine ⟨by have : 0 ≤ 4 * (i.1 : ℝ) / m := by positivity
             linarith, ?_⟩
  have : 4 * (i.1 : ℝ) / m ≤ 4 := by rw [div_le_iff₀ hm']; linarith
  linarith

theorem gp_mem {m : ℕ} (hm : 1 ≤ m) (v : Fin (m + 1) × Fin (m + 1)) : gp m v ∈ Sq := ⟨gp_coord hm v.1, gp_coord hm v.2⟩

theorem gp_near {m : ℕ} {v w : Fin (m + 1) × Fin (m + 1)} (h : StarNear v w) : ‖gp m w - gp m v‖ ≤ 4 / m := by
  have key : ∀ i j : Fin (m + 1), |(i.1 : ℤ) - j.1| ≤ 1 → |(-2 + 4 * (j.1 : ℝ) / m) - (-2 + 4 * (i.1 : ℝ) / m)| ≤ 4 / m := by
    intro i j hij
    have h1 : |(i.1 : ℝ) - j.1| ≤ 1 := by exact_mod_cast hij
    rw [show (-2 + 4 * (j.1 : ℝ) / m) - (-2 + 4 * (i.1 : ℝ) / m) = -(((i.1 : ℝ) - j.1) * (4 / m)) by ring, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 / m by positivity)]
    exact mul_le_of_le_one_left (by positivity) h1
  exact norm_prod_le_iff.2 ⟨key _ _ h.1, key _ _ h.2⟩

theorem exists_gp {m : ℕ} (hm : 1 ≤ m) {u : ℝ × ℝ} (hu : u ∈ Sq) : ∃ v, ‖u - gp m v‖ ≤ 4 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ t ∈ Icc (-2 : ℝ) 2, ∃ i : Fin (m + 1), |t - (-2 + 4 * (i.1 : ℝ) / m)| ≤ 4 / m := by
    intro t ht
    have h0 : 0 ≤ (t + 2) * m / 4 := by have := ht.1; have : 0 ≤ t + 2 := by linarith
                                        positivity
    have h1 : (t + 2) * m / 4 ≤ m := by have := ht.2; nlinarith
    refine ⟨⟨⌊(t + 2) * m / 4⌋₊, Nat.lt_succ_iff.2 (Nat.floor_le_of_le h1)⟩, ?_⟩
    have h2 := Nat.floor_le h0
    have h3 := Nat.lt_floor_add_one ((t + 2) * m / 4)
    simp only
    set f : ℝ := (⌊(t + 2) * m / 4⌋₊ : ℝ)
    have h4 : t - (-2 + 4 * f / m) = ((t + 2) * m / 4 - f) * (4 / m) := by field_simp; ring
    rw [h4, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 / m by positivity)]
    exact mul_le_of_le_one_left (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨i, hi⟩ := key u.1 hu.1
  obtain ⟨j, hj⟩ := key u.2 hu.2
  exact ⟨(i, j), norm_prod_le_iff.2 ⟨hi, hj⟩⟩

variable {d n : ℕ} {J : Type} [Fintype J]
variable {C κ A : ℝ} {N₁ M : ℕ} {c : Fin n → J → Space d} {χ : Fin n → J → Space d → ℝ} {D : Fin n → (Fin n → J → ℝ) → Space d → ℝ}
  {pos : ℕ → (Fin n → J → ℝ) → ℝ × ℝ → Space d}

/-- The rounded reveals. -/
def reveal (A : ℝ) (m : ℕ) (z : Fin n → J → ℝ) : Fin n → J → ℝ := fun k j => rounded A m (z k j)

omit [Fintype J] in
theorem abs_reveal_le (hA : 0 < A) {m : ℕ} (hm : 1 ≤ m) (z : Fin n → J → ℝ) (k : Fin n) (j : J) : |reveal A m z k j| ≤ A := Gc.abs_rounded_le hA hm _

omit [Fintype J] in
theorem measurable_reveal : ∀ (A : ℝ) (m : ℕ), Measurable (reveal (n := n) (J := J) A m) := fun A m =>
  measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun j => (Gc.measurable_rounded A m).comp ((measurable_pi_apply j).comp (measurable_pi_apply k))

theorem finite_range_reveal (hA : 0 < A) (m : ℕ) : (range (reveal (n := n) (J := J) A m)).Finite := by
  have h1 : (range (rounded A m)).Finite := ((Finset.finite_toSet _).subset (Gc.range_rounded_subset hA m))
  refine (Set.Finite.pi' fun _ : Fin n => Set.Finite.pi' fun _ : J => h1).subset ?_
  rintro _ ⟨z, rfl⟩ k j
  exact mem_range_self _

/-- Any function of the reveals is measurable. -/
theorem measurable_comp_reveal (hA : 0 < A) (m : ℕ) (f : (Fin n → J → ℝ) → ℝ) : Measurable fun z => f (reveal A m z) := by
  intro s _
  have h1 : (fun z => f (reveal A m z)) ⁻¹' s = reveal A m ⁻¹' (f ⁻¹' s ∩ range (reveal (n := n) (J := J) A m)) := by ext z; simp
  rw [h1]
  exact measurable_reveal A m (((finite_range_reveal hA m).subset inter_subset_right).measurableSet)

/-- **The gain** `(κ/A)δ²n/2 - 1` holds at all points of the square outside an event of probability `(m'+1)² (2√p)^n`. -/
theorem Surf.net_gain (hS : Surf C κ A N₁ M c χ D pos) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hA : 0 < A) (hM : 1 ≤ M) {m : ℕ} (hm : 1 ≤ m) {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hball : ∀ c : ℝ, (gaussianReal 0 1).real {z | |rounded A m z - c| ≤ δ} ≤ p) {m' : ℕ} (hm' : 1 ≤ m')
    (hnet : 4 * N₁ * A * C * 2 ^ ((M + 1) * n) * (4 / m') ≤ 1) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1).real {z | ∃ u ∈ Sq, drift χ D pos (reveal A m z) u < κ / A * (δ ^ 2 * n / 2) - 1} ≤ (m' + 1) ^ 2 * (2 * √p) ^ n := by
  set μ := Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1
  let E : Fin (m' + 1) × Fin (m' + 1) → Set (Fin n → J → ℝ) := fun v =>
    {z | ∑ k : Fin n, (∑ j, rounded A m (z k j) * χ k j (pos k.1 (reveal A m z) (gp m' v))) ^ 2 < δ ^ 2 * n / 2}
  have hE : ∀ v, μ.real (E v) ≤ (2 * √p) ^ n := by
    intro v
    refine Gc.small_ball (v := rounded A m) (Gc.measurable_rounded A m) (gaussianReal 0 1) (w := fun k j z => χ k j (pos k.1 (reveal A m z) (gp m' v)))
      (fun k j => measurable_comp_reveal hA m fun η => χ k j (pos k.1 η (gp m' v))) hp hp1 hball (fun k j z z' h => ?_) (fun k z => ?_) hδ
    · have := (hS.adapted (reveal A m z) (abs_reveal_le hA hm z) (reveal A m z') (abs_reveal_le hA hm z') k (fun i hi => by funext l; simp only [reveal, h i hi])).2
      simp only [this]
    · exact hS.one _ (abs_reveal_le hA hm z) _ (gp_mem hm' v) k
  have hsub : {z | ∃ u ∈ Sq, drift χ D pos (reveal A m z) u < κ / A * (δ ^ 2 * n / 2) - 1} ⊆ ⋃ v, E v := by
    rintro z ⟨u, hu, hz⟩
    obtain ⟨v, hv⟩ := exists_gp hm' hu
    refine mem_iUnion.2 ⟨v, ?_⟩
    by_contra hnot
    have h1 : δ ^ 2 * n / 2 ≤ ∑ k : Fin n, (∑ j, reveal A m z k j * χ k j (pos k.1 (reveal A m z) (gp m' v))) ^ 2 := not_lt.1 hnot
    have h2 := hS.gain _ (abs_reveal_le hA hm z) _ (gp_mem hm' v)
    have h3 := hS.drift_lip hC hA.le hM (abs_reveal_le hA hm z) u (gp m' v)
    have h4 : 4 * N₁ * A * C * 2 ^ ((M + 1) * n) * ‖u - gp m' v‖ ≤ 1 := le_trans (by gcongr) hnet
    have h5 : κ / A * (δ ^ 2 * n / 2) ≤ drift χ D pos (reveal A m z) (gp m' v) := le_trans (by gcongr) h2
    have h6 := (abs_le.1 (h3.trans h4)).1
    linarith
  calc _ ≤ μ.real (⋃ v, E v) := measureReal_mono hsub
    _ ≤ ∑ v, μ.real (E v) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _v : Fin (m' + 1) × Fin (m' + 1), (2 * √p) ^ n := Finset.sum_le_sum fun v _ => hE v
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end ThickPoints.Om
