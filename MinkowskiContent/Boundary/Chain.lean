import MinkowskiContent.Boundary.Box
import MinkowskiContent.Endgame.Dyadic

/-!
# Deterministic chaining for boxes and connected unions of boxes (blueprint A §A5.1; packet MA-4)

Source: [MC] §5, proof of Lemma 5.1: "Dyadic ancestor chains connect the dense union of grids with diameter at most a
fixed multiple of `Σ_n Z_n`. Continuity of the internal metric extends this bound to the whole face." and "The
intersection graph of the finitely many faces is connected, so a face chain bounds the diameter of their union by a finite
sum of face diameters."

For any `δ : ℝ^d → ℝ^d → [0, ∞]` satisfying the triangle inequality (applied to internal metrics `D^U`):

* `le_sum_diam_of_isPreconnected`: if finitely many closed sets `F_j` have a preconnected union `S`, then
  `δ(x, y) ≤ Σ_j diam_δ(F_j)` for all `x, y ∈ S` (faces reachable from `x` in `m` intersection steps; the reachable faces
  cover `S` by preconnectedness — the closed-set version of the argument of LQGMetric's `DFGPS.internalDiam_le_two_sum`).
* `grid_chain`, `le_of_grid_chain`, `diam_le_of_grid_chain`: ancestor chains in the dyadic grids of a box. If every
  level-`n₀` grid point is `δ`-within `Y` of the corner `a` and every level-`(n+1)` grid point is within `Z n` of its parent
  (`n ≥ n₀`), then every point `x` of the box at which `δ(·, a)` is continuous within the box satisfies
  `δ(x, a) ≤ Y + Σ_k Z(n₀ + k)`; hence `diam_δ(box) ≤ 2(Y + Σ_k Z(n₀ + k))` when `δ` is symmetric.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal

namespace MinkowskiContent.Boundary

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## Connected unions of closed sets -/

section Union

variable {ι : Type*} [DecidableEq ι]

attribute [local instance] Classical.propDecidable

/-- The members of `J` reachable from `x` in at most `m` intersection steps. -/
def reach (J : Finset ι) (F : ι → Set (Rd d)) (x : Rd d) : ℕ → Finset ι
  | 0 => J.filter fun i => x ∈ F i
  | m + 1 => reach J F x m ∪ J.filter fun i => ∃ j ∈ reach J F x m, (F i ∩ F j).Nonempty

theorem reach_subset (J : Finset ι) (F : ι → Set (Rd d)) (x : Rd d) : ∀ m, reach J F x m ⊆ J
  | 0 => Finset.filter_subset _ _
  | m + 1 => Finset.union_subset (reach_subset J F x m) (Finset.filter_subset _ _)

theorem reach_bound (J : Finset ι) (F : ι → Set (Rd d)) (x : Rd d) (δ : Rd d → Rd d → ℝ≥0∞)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) :
    ∀ m, ∀ i ∈ reach J F x m, ∀ u ∈ F i, δ x u ≤ ∑ j ∈ reach J F x m, ⨆ v ∈ F j, ⨆ w ∈ F j, δ v w := by
  intro m
  induction m with
  | zero =>
    intro i hi u hu
    have hi' : i ∈ J ∧ x ∈ F i := by
      simpa [reach] using hi
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ v ∈ F j, ⨆ w ∈ F j, δ v w)
      (fun _ _ => zero_le) hi)
    exact le_iSup₂_of_le (f := fun v (_ : v ∈ F i) => ⨆ w ∈ F i, δ v w) x hi'.2
      (le_iSup₂_of_le (f := fun w (_ : w ∈ F i) => δ x w) u hu le_rfl)
  | succ m ih =>
    intro i hi u hu
    have hsub : reach J F x m ⊆ reach J F x (m + 1) := Finset.subset_union_left
    by_cases him : i ∈ reach J F x m
    · exact (ih i him u hu).trans (Finset.sum_le_sum_of_subset hsub)
    · have hi' : i ∈ J ∧ ∃ j ∈ reach J F x m, (F i ∩ F j).Nonempty := by
        rcases Finset.mem_union.1 hi with h | h
        · exact absurd h him
        · exact Finset.mem_filter.1 h
      obtain ⟨-, j, hj, v, hvi, hvj⟩ := hi'
      calc δ x u ≤ δ x v + δ v u := htri x v u
        _ ≤ ∑ k ∈ reach J F x m, (⨆ v ∈ F k, ⨆ w ∈ F k, δ v w) + ⨆ v' ∈ F i, ⨆ w ∈ F i, δ v' w :=
            add_le_add (ih j hj v hvj)
              (le_iSup₂_of_le (f := fun v' (_ : v' ∈ F i) => ⨆ w ∈ F i, δ v' w) v hvi
                (le_iSup₂_of_le (f := fun w (_ : w ∈ F i) => δ v w) u hu le_rfl))
        _ = ∑ k ∈ insert i (reach J F x m), ⨆ v ∈ F k, ⨆ w ∈ F k, δ v w := by
            rw [Finset.sum_insert him, add_comm]
        _ ≤ ∑ k ∈ reach J F x (m + 1), ⨆ v ∈ F k, ⨆ w ∈ F k, δ v w :=
            Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)

/-- **Face chains**: if finitely many closed sets have a preconnected union `S`, then `δ(x, y) ≤ Σ_j diam_δ(F_j)` for
all `x, y ∈ S`, for every `δ` satisfying the triangle inequality. -/
theorem le_sum_diam_of_isPreconnected (J : Finset ι) (F : ι → Set (Rd d)) (hF : ∀ j ∈ J, IsClosed (F j))
    (hconn : IsPreconnected (⋃ j ∈ J, F j)) (δ : Rd d → Rd d → ℝ≥0∞)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {x y : Rd d} (hx : x ∈ ⋃ j ∈ J, F j)
    (hy : y ∈ ⋃ j ∈ J, F j) : δ x y ≤ ∑ j ∈ J, ⨆ u ∈ F j, ⨆ v ∈ F j, δ u v := by
  classical
  set R : Finset ι := J.filter fun i => ∃ m, i ∈ reach J F x m with hRdef
  obtain ⟨i₀, hi₀J, hxi₀⟩ := mem_iUnion₂.1 hx
  have hi₀R : i₀ ∈ R := by
    refine Finset.mem_filter.2 ⟨hi₀J, 0, ?_⟩
    simp [reach, hi₀J, hxi₀]
  -- every face meeting the union is reachable
  have hyR : y ∈ ⋃ i ∈ R, F i := by
    by_contra hne
    obtain ⟨i₁, hi₁J, hyi₁⟩ := mem_iUnion₂.1 hy
    have hi₁R : i₁ ∉ R := fun h => hne (mem_iUnion₂.2 ⟨i₁, h, hyi₁⟩)
    set t : Set (Rd d) := ⋃ i ∈ R, F i
    set t' : Set (Rd d) := ⋃ i ∈ J.filter (· ∉ R), F i
    have ht : IsClosed t := isClosed_biUnion_finset fun i hi => hF i (Finset.mem_filter.1 hi).1
    have ht' : IsClosed t' := isClosed_biUnion_finset fun i hi => hF i (Finset.mem_filter.1 hi).1
    have hcov : (⋃ j ∈ J, F j) ⊆ t ∪ t' := by
      intro w hw
      obtain ⟨i, hiJ, hwi⟩ := mem_iUnion₂.1 hw
      by_cases hiR : i ∈ R
      · exact Or.inl (mem_iUnion₂.2 ⟨i, hiR, hwi⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hiJ, hiR⟩, hwi⟩)
    obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_closed_iff.1 hconn t t' ht ht' hcov
      ⟨x, hx, mem_iUnion₂.2 ⟨i₀, hi₀R, hxi₀⟩⟩
      ⟨y, hy, mem_iUnion₂.2 ⟨i₁, Finset.mem_filter.2 ⟨hi₁J, hi₁R⟩, hyi₁⟩⟩
    obtain ⟨i, hiR, hwi⟩ := mem_iUnion₂.1 hw1
    obtain ⟨j, hjs, hwj⟩ := mem_iUnion₂.1 hw2
    obtain ⟨hjJ, hjR⟩ := Finset.mem_filter.1 hjs
    obtain ⟨-, m, hm⟩ := Finset.mem_filter.1 hiR
    refine hjR (Finset.mem_filter.2 ⟨hjJ, m + 1, ?_⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hjJ, i, hm, w, hwj, hwi⟩)
  obtain ⟨i, hiR, hyi⟩ := mem_iUnion₂.1 hyR
  obtain ⟨-, m, hm⟩ := Finset.mem_filter.1 hiR
  exact (reach_bound J F x δ htri m i hm y hyi).trans
    (Finset.sum_le_sum_of_subset (reach_subset J F x m))

end Union

/-! ## Ancestor chains in the dyadic grids of a box -/

section Grid

variable {a ℓ : Fin d → ℝ}

/-- **Ancestor chains**: a level-`(n₀ + k)` grid point is within `Y + Σ_{j<k} Z(n₀ + j)` of the corner. -/
theorem grid_chain (δ : Rd d → Rd d → ℝ≥0∞) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {n₀ : ℕ} {Y : ℝ≥0∞}
    {Z : ℕ → ℝ≥0∞} (hY : ∀ m ∈ subIdx ℓ n₀, δ (rpt (subCorner a ℓ n₀ m)) (rpt a) ≤ Y)
    (hZ : ∀ n, n₀ ≤ n → ∀ m ∈ subIdx ℓ (n + 1),
      δ (rpt (subCorner a ℓ (n + 1) m)) (rpt (subCorner a ℓ n fun i => m i / 2)) ≤ Z n) :
    ∀ k : ℕ, ∀ m ∈ subIdx ℓ (n₀ + k),
      δ (rpt (subCorner a ℓ (n₀ + k) m)) (rpt a) ≤ Y + ∑ j ∈ Finset.range k, Z (n₀ + j) := by
  intro k
  induction k with
  | zero => intro m hm; simpa using hY m hm
  | succ k ih =>
    intro m hm
    have hm' : m ∈ subIdx ℓ (n₀ + k + 1) := hm
    calc δ (rpt (subCorner a ℓ (n₀ + (k + 1)) m)) (rpt a)
        ≤ δ (rpt (subCorner a ℓ (n₀ + k + 1) m)) (rpt (subCorner a ℓ (n₀ + k) fun i => m i / 2)) +
            δ (rpt (subCorner a ℓ (n₀ + k) fun i => m i / 2)) (rpt a) := htri _ _ _
      _ ≤ Z (n₀ + k) + (Y + ∑ j ∈ Finset.range k, Z (n₀ + j)) :=
          add_le_add (hZ (n₀ + k) (Nat.le_add_right _ _) m hm') (ih _ (div_two_mem_subIdx hm'))
      _ = Y + ∑ j ∈ Finset.range (k + 1), Z (n₀ + j) := by
          rw [Finset.sum_range_succ]; ring

/-- The level-`N` grid point of the sub-box containing `x` converges to `x`. -/
theorem tendsto_rpt_subCorner_idx (hℓ : 0 ≤ ℓ) {x : Rd d} (hx : x ∈ box a ℓ) :
    Tendsto (fun N : ℕ => rpt (subCorner a ℓ N (idx a ℓ N x))) atTop (𝓝 x) := by
  have hc : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → Rd d) := PiLp.continuous_toLp 2 _
  have h : Tendsto (fun N : ℕ => subCorner a ℓ N (idx a ℓ N x)) atTop (𝓝 (WithLp.ofLp x)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have hmem := fun N => (mem_subBox_idx hℓ hx N) i
    have hlo : Tendsto (fun N : ℕ => x i - ℓ i / 2 ^ N) atTop (𝓝 (x i)) := by
      simpa using tendsto_const_nhds.sub (MinkowskiContent.Endgame.tendsto_div_two_pow (ℓ i))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun N => ?_) (fun N => ?_)
    · have := (hmem N).2
      simp only [subSide] at this
      show x i - ℓ i / 2 ^ N ≤ subCorner a ℓ N (idx a ℓ N x) i
      linarith
    · exact (hmem N).1
  have h' := (hc.tendsto (WithLp.ofLp x)).comp h
  simpa [rpt, Function.comp_def] using h'

/-- **Grid chaining bound**: if `δ(·, a)` is continuous within the box at `x ∈ box a ℓ`, then
`δ(x, a) ≤ Y + Σ_k Z(n₀ + k)`. -/
theorem le_of_grid_chain (hℓ : 0 ≤ ℓ) (δ : Rd d → Rd d → ℝ≥0∞) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {n₀ : ℕ} {Y : ℝ≥0∞} {Z : ℕ → ℝ≥0∞} (hY : ∀ m ∈ subIdx ℓ n₀, δ (rpt (subCorner a ℓ n₀ m)) (rpt a) ≤ Y)
    (hZ : ∀ n, n₀ ≤ n → ∀ m ∈ subIdx ℓ (n + 1),
      δ (rpt (subCorner a ℓ (n + 1) m)) (rpt (subCorner a ℓ n fun i => m i / 2)) ≤ Z n)
    {x : Rd d} (hx : x ∈ box a ℓ) (hc : ContinuousWithinAt (fun p => δ p (rpt a)) (box a ℓ) x) :
    δ x (rpt a) ≤ Y + ∑' k, Z (n₀ + k) := by
  have hlim : Tendsto (fun k : ℕ => rpt (subCorner a ℓ (n₀ + k) (idx a ℓ (n₀ + k) x))) atTop (𝓝[box a ℓ] x) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_rpt_subCorner_idx hℓ hx).comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ h => Nat.add_le_add_left h n₀) fun b => ⟨b, Nat.le_add_left b n₀⟩),
      Eventually.of_forall fun k => rpt_subCorner_mem hℓ (idx_mem_subIdx a ℓ (n₀ + k) x)⟩
  refine le_of_tendsto (hc.tendsto.comp hlim) (Eventually.of_forall fun k => ?_)
  exact (grid_chain δ htri hY hZ k _ (idx_mem_subIdx a ℓ (n₀ + k) x)).trans
    (add_le_add le_rfl (ENNReal.sum_le_tsum _))

/-- **Box diameter from ancestor chains**: `diam_δ(box a ℓ) ≤ 2 (Y + Σ_k Z(n₀ + k))` for a symmetric `δ` with
`δ(·, a)` continuous on the box. -/
theorem diam_le_of_grid_chain (hℓ : 0 ≤ ℓ) (δ : Rd d → Rd d → ℝ≥0∞) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hsymm : ∀ x y, δ x y = δ y x) {n₀ : ℕ} {Y : ℝ≥0∞} {Z : ℕ → ℝ≥0∞}
    (hY : ∀ m ∈ subIdx ℓ n₀, δ (rpt (subCorner a ℓ n₀ m)) (rpt a) ≤ Y)
    (hZ : ∀ n, n₀ ≤ n → ∀ m ∈ subIdx ℓ (n + 1),
      δ (rpt (subCorner a ℓ (n + 1) m)) (rpt (subCorner a ℓ n fun i => m i / 2)) ≤ Z n)
    (hc : ContinuousOn (fun p => δ p (rpt a)) (box a ℓ)) :
    ⨆ x ∈ box a ℓ, ⨆ y ∈ box a ℓ, δ x y ≤ 2 * (Y + ∑' k, Z (n₀ + k)) := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  have h1 := le_of_grid_chain hℓ δ htri hY hZ hx (hc x hx)
  have h2 := le_of_grid_chain hℓ δ htri hY hZ hy (hc y hy)
  calc δ x y ≤ δ x (rpt a) + δ (rpt a) y := htri _ _ _
    _ = δ x (rpt a) + δ y (rpt a) := by rw [hsymm (rpt a) y]
    _ ≤ (Y + ∑' k, Z (n₀ + k)) + (Y + ∑' k, Z (n₀ + k)) := add_le_add h1 h2
    _ = 2 * (Y + ∑' k, Z (n₀ + k)) := (two_mul _).symm

end Grid

end MinkowskiContent.Boundary
