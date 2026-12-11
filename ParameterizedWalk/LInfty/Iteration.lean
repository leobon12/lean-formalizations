import ParameterizedWalk.LInfty.OneStep

/-!
# The iteration (Paper §5.3: Definition 5.D and Lemma 5.E)

Blueprint W3 Definition 5.D, Lemma 5.E, for a set `A` (in the applications `A = V[U]`), data `f`, and vertex values
`φ` (in the applications `φ = u_C ∘ pos`):

* `IsIteration`: Definition 5.D; `iterCore` = the sets `S_i`;
* `IsIteration.abs_sub_le_of_notMem` (5.33), `IsIteration.abs_succ_sub_le` (5.34),
  `IsIteration.abs_zero_sub_le_of_notMem` (5.35);
* `exists_isIteration`: an iteration exists, for parameters that depend on the previous set;
* `IsIteration.massArea_le`: the halving of `𝒜(S_i)` from Lemma 5.C.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}
  {f φ : T.V → ℝ} {κ τ : ℕ → ℝ} {u : ℕ → T.V → ℝ}

/-- The set `S_i` of the iteration (5.29/5.57). -/
def iterCore (T : OrthogonalTiling d) (φ : T.V → ℝ) (κ τ : ℕ → ℝ) (u : ℕ → T.V → ℝ) (i : ℕ) : Set T.V :=
  coreSet T (u i - φ) (κ i) (τ i)

/-- **Paper Definition 5.D (iteration)** (blueprint W3): `u₀` is the discrete solution on `A` with data `f` and boundary
values `φ`; `u_{i+1} = φ` off `S_i`, and it is the discrete solution on `S_i`. -/
structure IsIteration (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0) (A : Set T.V)
    (f φ : T.V → ℝ) (κ τ : ℕ → ℝ) (u : ℕ → T.V → ℝ) : Prop where
  sol_zero : IsDiscreteSolution T hfin b A f (u 0)
  eq_zero : ∀ v ∉ A, u 0 v = φ v
  sol_succ : ∀ i, IsDiscreteSolution T hfin b (iterCore T φ κ τ u i) f (u (i + 1))
  eq_succ : ∀ i, ∀ v ∉ iterCore T φ κ τ u i, u (i + 1) v = φ v

namespace IsIteration

variable (h : IsIteration T hfin b A f φ κ τ u) (hκ : ∀ i, 0 ≤ κ i) (hτ : ∀ i, 0 ≤ τ i)

include h hκ

/-- `N_{i+1} ⊆ S_i`. -/
lemma levelSet_succ_subset (i : ℕ) : levelSet (u (i + 1) - φ) (κ (i + 1)) ⊆ iterCore T φ κ τ u i :=
  levelSet_subset (hκ _) fun v hv => by simp [h.eq_succ i v hv]

/-- `S_{i+1} ⊆ S_i`. -/
lemma iterCore_succ_subset (i : ℕ) : iterCore T φ κ τ u (i + 1) ⊆ iterCore T φ κ τ u i :=
  (coreSet_subset_levelSet _ _ _).trans (h.levelSet_succ_subset hκ i)

/-- `S_i ⊆ A`. -/
lemma iterCore_subset (i : ℕ) : iterCore T φ κ τ u i ⊆ A := by
  induction i with
  | zero =>
    exact (coreSet_subset_levelSet _ _ _).trans
      (levelSet_subset (hκ 0) fun v hv => by simp [h.eq_zero v hv])
  | succ i ih => exact (h.iterCore_succ_subset hκ i).trans ih

/-- `u_i` is a discrete solution on `S_i`. -/
lemma sol_iterCore (i : ℕ) : IsDiscreteSolution T hfin b (iterCore T φ κ τ u i) f (u i) := by
  cases i with
  | zero => exact h.sol_zero.mono (h.iterCore_subset hκ 0)
  | succ i => exact (h.sol_succ i).mono (h.iterCore_succ_subset hκ i)

omit h hκ in
/-- (5.33): `|u_i - φ| ≤ κ_i + τ_i` off `S_i`. -/
lemma abs_sub_le_of_notMem {v : T.V} {i : ℕ} (hτ0 : 0 ≤ τ i) (hv : v ∉ iterCore T φ κ τ u i) :
    |u i v - φ v| ≤ κ i + τ i := by
  by_cases hvN : v ∈ levelSet (u i - φ) (κ i)
  · have hex : ∃ w, T.adj v w ∧ w ∉ levelSet (u i - φ) (κ i) ∧ |(u i - φ) v - (u i - φ) w| ≤ τ i := by
      by_contra hcon
      push Not at hcon
      exact hv ⟨hvN, fun w hw hwN => hcon w hw hwN⟩
    obtain ⟨w, -, hwN, hw⟩ := hex
    have hw1 : |(u i - φ) w| ≤ κ i := not_lt.1 hwN
    calc |u i v - φ v| = |(u i - φ) v| := rfl
      _ = |((u i - φ) v - (u i - φ) w) + (u i - φ) w| := by ring_nf
      _ ≤ |(u i - φ) v - (u i - φ) w| + |(u i - φ) w| := abs_add_le _ _
      _ ≤ κ i + τ i := by linarith
  · have hw1 : |(u i - φ) v| ≤ κ i := not_lt.1 hvN
    calc |u i v - φ v| = |(u i - φ) v| := rfl
      _ ≤ κ i + τ i := by linarith

include hτ

/-- (5.34): `|u_{i+1} - u_i| ≤ κ_i + τ_i` everywhere, for an accessible `A`. -/
theorem abs_succ_sub_le (hacc : CellsAccessible T A) (i : ℕ) (v : T.V) :
    |u (i + 1) v - u i v| ≤ κ i + τ i := by
  have hbound : ∀ w ∉ iterCore T φ κ τ u i, |u (i + 1) w - u i w| ≤ κ i + τ i := fun w hw => by
    rw [h.eq_succ i w hw, abs_sub_comm]
    exact abs_sub_le_of_notMem (hτ i) hw
  by_cases hv : v ∈ iterCore T φ κ τ u i
  · have hsol := (h.sol_succ i).sub (h.sol_iterCore hκ i)
    exact IsDiscreteSolution.abs_le (hacc.mono (h.iterCore_subset hκ i)) hsol
      (add_nonneg (hκ i) (hτ i)) (fun w hw => hbound w hw.1) hv
  · exact hbound v hv

/-- `|u_0 - u_i| ≤ ∑_{k < i} (κ_k + τ_k)`. -/
theorem abs_zero_sub_iter_le (hacc : CellsAccessible T A) (i : ℕ) (v : T.V) :
    |u 0 v - u i v| ≤ ∑ k ∈ Finset.range i, (κ k + τ k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    calc |u 0 v - u (i + 1) v| = |(u 0 v - u i v) + (u i v - u (i + 1) v)| := by ring_nf
      _ ≤ |u 0 v - u i v| + |u i v - u (i + 1) v| := abs_add_le _ _
      _ ≤ _ := by
          rw [abs_sub_comm (u i v)]
          exact add_le_add ih (h.abs_succ_sub_le hκ hτ hacc i v)

/-- (5.35): `|u_0 - φ| ≤ ∑_{k ≤ i} (κ_k + τ_k)` off `S_i`. -/
theorem abs_zero_sub_le_of_notMem (hacc : CellsAccessible T A) {i : ℕ} {v : T.V}
    (hv : v ∉ iterCore T φ κ τ u i) : |u 0 v - φ v| ≤ ∑ k ∈ Finset.range (i + 1), (κ k + τ k) := by
  rw [Finset.sum_range_succ]
  calc |u 0 v - φ v| = |(u 0 v - u i v) + (u i v - φ v)| := by ring_nf
    _ ≤ |u 0 v - u i v| + |u i v - φ v| := abs_add_le _ _
    _ ≤ _ := add_le_add (h.abs_zero_sub_iter_le hκ hτ hacc i v) (abs_sub_le_of_notMem (hτ i) hv)

end IsIteration

/-- The recursion producing an iteration: the scale `δ_{i+1} = next(S_i)` of the next step depends on the current
set, and `κ_i = κf(δ_i)`, `τ_i = τf(δ_i)` (Definition 5.D: "the numbers `κ_{i+1}`, `τ_{i+1}` may depend on
`S_0, …, S_i`"). `sol S` is the discrete solution on `S`. -/
noncomputable def iterState (T : OrthogonalTiling d) (φ : T.V → ℝ) (sol : Set T.V → T.V → ℝ)
    (next : Set T.V → ℝ) (κf τf : ℝ → ℝ) (u₀ : T.V → ℝ) (δ₀ : ℝ) : ℕ → (T.V → ℝ) × ℝ
  | 0 => (u₀, δ₀)
  | i + 1 =>
    let s := iterState T φ sol next κf τf u₀ δ₀ i
    let S := coreSet T (s.1 - φ) (κf s.2) (τf s.2)
    (sol S, next S)

/-- **Existence of an iteration**, from the solvability of the discrete problem on subsets of `A` (Lemma 4.D(f)). -/
theorem exists_isIteration
    (hsol : ∀ S ⊆ A, ∃ u', IsDiscreteSolution T hfin b S f u' ∧ ∀ v ∉ S, u' v = φ v) {u₀ : T.V → ℝ}
    (hu₀ : IsDiscreteSolution T hfin b A f u₀) (heq : ∀ v ∉ A, u₀ v = φ v) (next : Set T.V → ℝ)
    (κf τf : ℝ → ℝ) (δ₀ : ℝ) (hκf : ∀ δ, 0 ≤ κf δ) :
    ∃ (u : ℕ → T.V → ℝ) (δ : ℕ → ℝ), IsIteration T hfin b A f φ (fun i => κf (δ i)) (fun i => τf (δ i)) u ∧
      u 0 = u₀ ∧ δ 0 = δ₀ ∧
      ∀ i, δ (i + 1) = next (iterCore T φ (fun i => κf (δ i)) (fun i => τf (δ i)) u i) := by
  classical
  have hsol' : ∀ S : Set T.V, ∃ u', S ⊆ A → IsDiscreteSolution T hfin b S f u' ∧ ∀ v ∉ S, u' v = φ v := by
    intro S
    by_cases hS : S ⊆ A
    · obtain ⟨u', hu'⟩ := hsol S hS
      exact ⟨u', fun _ => hu'⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose sol hsolS using hsol'
  set s := iterState T φ sol next κf τf u₀ δ₀ with hs
  have hs0 : s 0 = (u₀, δ₀) := rfl
  have hss : ∀ i, s (i + 1) = (sol (coreSet T ((s i).1 - φ) (κf (s i).2) (τf (s i).2)),
      next (coreSet T ((s i).1 - φ) (κf (s i).2) (τf (s i).2))) := fun i => rfl
  have hsub : ∀ i, coreSet T ((s i).1 - φ) (κf (s i).2) (τf (s i).2) ⊆ A := by
    intro i
    induction i with
    | zero =>
      exact (coreSet_subset_levelSet _ _ _).trans
        (levelSet_subset (hκf _) fun v hv => by simp [hs0, heq v hv])
    | succ i ih =>
      refine (coreSet_subset_levelSet _ _ _).trans ((levelSet_subset (hκf _) fun v hv => ?_).trans ih)
      have := (hsolS _ ih).2 v hv
      simp [hss, this]
  refine ⟨fun i => (s i).1, fun i => (s i).2, ⟨?_, ?_, fun i => ?_, fun i => ?_⟩, by simp [hs0], by simp [hs0],
    fun i => ?_⟩
  · simpa [hs0] using hu₀
  · simpa [hs0] using heq
  · simp only [hss, iterCore]
    exact (hsolS _ (hsub i)).1
  · simp only [hss, iterCore]
    exact (hsolS _ (hsub i)).2
  · simp only [hss, iterCore]

/-! ### Monotonicity and halving of the area -/

lemma massArea_mono {Z Z' : Set T.V} (hZ : Z ⊆ Z') : massArea T b Z ≤ massArea T b Z' := by
  refine max_le_max (measure_mono (biUnion_subset_biUnion_left hZ)) (ENNReal.tsum_le_tsum fun v => ?_)
  exact Set.indicator_le_indicator_of_subset hZ (fun _ => zero_le) v

lemma volume_starRegion_le_massArea (Z : Set T.V) : volume (starRegion T Z) ≤ massArea T b Z := le_max_left _ _

lemma volume_starCell_le_massArea {Z : Set T.V} {v : T.V} (hv : v ∈ Z) :
    volume (starCell T v) ≤ massArea T b Z :=
  (measure_mono (subset_biUnion_of_mem (u := fun v => starCell T v) hv)).trans (volume_starRegion_le_massArea Z)

lemma massArea_empty : massArea T b ∅ = 0 := by
  simp [massArea, starRegion]

/-- (5.45), (5.62): `𝒜(S_i) ≤ 2^{-i} 𝒜(S_0)`. -/
theorem IsIteration.massArea_le (hstep : ∀ i, massArea T b (iterCore T φ κ τ u (i + 1)) ≤
    massArea T b (iterCore T φ κ τ u i) / 2) (i : ℕ) :
    massArea T b (iterCore T φ κ τ u i) ≤ massArea T b (iterCore T φ κ τ u 0) / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    refine (hstep i).trans ?_
    calc massArea T b (iterCore T φ κ τ u i) / 2
        ≤ massArea T b (iterCore T φ κ τ u 0) / 2 ^ i / 2 := by gcongr
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, pow_succ,
            ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]

end ParameterizedWalk
