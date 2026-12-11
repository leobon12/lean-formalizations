import PositiveQMetric.S16.Compare
import HigherDimLQGMetric.Coord.RecoveryHelpers
import HigherDimLQGMetric.Sec8.Occupation

/-!
# Actual insertion through the access menu and tree routes

This file proves the path construction and insertion estimate of SV-16.13,
Proposition 13.19(1), paper §13.6, text lines 3654–3657. The standing geometry
supplies actual access paths and actual tree routes, with their original
length bounds. We concatenate these paths, reverse the second access, and
derive the weighted `D` estimate from the shared metric comparison calculus.
The construction of the protected tree and access menu remains SV-16.4–6.
-/

namespace PositiveQMetric

open Set LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal NNReal

/-- A positive lower comparison makes the identity from the `E` topology to
the `D` topology Lipschitz, hence continuous. -/
theorem s16_continuous_metric_map_of_comparison
    {X : Type*} (D E : ExtMetric X) (c : ℝ≥0) (hc : c ≠ 0)
    (hDE : ∀ x y, (c : ℝ≥0∞) * D (x, y) ≤ E (x, y)) :
    Continuous (fun z : E.Space => D.pt (E.val z)) := by
  have hLip : LipschitzWith c⁻¹ (fun z : E.Space => D.pt (E.val z)) := by
    intro x y
    change D (E.val x, E.val y) ≤ (↑c⁻¹ : ℝ≥0∞) * E (E.val x, E.val y)
    rw [ENNReal.coe_inv hc]
    exact (ENNReal.mul_le_iff_le_inv (ENNReal.coe_ne_zero.mpr hc)
      ENNReal.coe_ne_top).mp (hDE (E.val x) (E.val y))
  exact hLip.continuous

private theorem path_weight_upper
    {X : Type*} (E : ExtMetric X) (w : X → ℝ) {x y : X}
    (γ : Path (E.pt x) (E.pt y)) (M : ℝ)
    (hM : ∀ t, w (E.val (γ t)) ≤ M) :
    pathWeightedLength (w ∘ E.val) γ ≤ ENNReal.ofReal M * pathLength γ := by
  apply weightedLength_le_ofReal_mul_curveLength
  intro t ht
  simpa only [Function.comp_apply, Path.extend_apply γ ht] using hM ⟨t, ht⟩

/-- SV-16.13's actual path construction for two accesses and one tree route.
The assumptions describe those three geometric paths, rather than assuming an
insertion witness or a weighted insertion bound. -/
theorem s16_insertion_of_access_tree_paths
    {X : Type*} (D E : ExtMetric X) (w : X → ℝ) (U : Set X)
    (x y p q : X) (cstar lam η₀ L_T a : ℝ)
    (hcstar : 0 < cstar) (hlam : 0 < lam) (_hlamone : lam < 1)
    (hη₀ : 0 ≤ η₀) (hL_T : 0 ≤ L_T) (ha : 0 < a)
    (hDE : ∀ u v, ENNReal.ofReal cstar * D (u, v) ≤ E (u, v))
    (hnum : (2 * η₀ + lam * L_T) / cstar < a / 2)
    (accessₓ : Path (E.pt x) (E.pt p)) (accessᵧ : Path (E.pt y) (E.pt q))
    (tree : Path (E.pt p) (E.pt q))
    (haccessₓ : pathLength accessₓ ≤ ENNReal.ofReal η₀)
    (haccessᵧ : pathLength accessᵧ ≤ ENNReal.ofReal η₀)
    (htree : pathLength tree ≤ ENNReal.ofReal L_T)
    (hweightₓ : ∀ t, w (E.val (accessₓ t)) ≤ 1)
    (hweightᵧ : ∀ t, w (E.val (accessᵧ t)) ≤ 1)
    (hweightTree : ∀ t, w (E.val (tree t)) = lam)
    (hrangeₓ : ∀ t, E.val (accessₓ t) ∈ U)
    (hrangeᵧ : ∀ t, E.val (accessᵧ t) ∈ U)
    (hrangeTree : ∀ t, E.val (tree t) ∈ U) :
    ∃ Q : Path (D.pt x) (D.pt y),
      (∀ t, D.val (Q t) ∈ U) ∧ D.len (D.val ∘ Q.extend) 0 1 ≠ ∞ ∧
        D.weightedLen w (D.val ∘ Q.extend) 0 1 < ENNReal.ofReal (a / 2) := by
  let ζ := (accessₓ.trans tree).trans accessᵧ.symm
  have hζlen : pathLength ζ ≤
      ENNReal.ofReal η₀ + ENNReal.ofReal L_T + ENNReal.ofReal η₀ := by
    dsimp [ζ]
    rw [pathLength_trans, pathLength_trans, pathLength_symm]
    exact add_le_add (add_le_add haccessₓ htree) haccessᵧ
  have hζfinite : pathLength ζ ≠ ∞ := ne_top_of_le_ne_top (by simp) hζlen
  have hweightSymm (t) : w (E.val (accessᵧ.symm t)) ≤ 1 :=
    hweightᵧ (unitInterval.symm t)
  have hweightedₓ : pathWeightedLength (w ∘ E.val) accessₓ ≤ ENNReal.ofReal η₀ :=
    (path_weight_upper E w accessₓ 1 hweightₓ).trans (by simpa using haccessₓ)
  have hweightedᵧ : pathWeightedLength (w ∘ E.val) accessᵧ.symm ≤ ENNReal.ofReal η₀ :=
    (path_weight_upper E w accessᵧ.symm 1 hweightSymm).trans (by
      simpa only [ENNReal.ofReal_one, one_mul, pathLength_symm] using haccessᵧ)
  have hweightedTree : pathWeightedLength (w ∘ E.val) tree ≤
      ENNReal.ofReal (lam * L_T) := by
    calc
      pathWeightedLength (w ∘ E.val) tree ≤ ENNReal.ofReal lam * pathLength tree :=
        path_weight_upper E w tree lam (fun t => (hweightTree t).le)
      _ ≤ ENNReal.ofReal lam * ENNReal.ofReal L_T := mul_le_mul' le_rfl htree
      _ = ENNReal.ofReal (lam * L_T) := (ENNReal.ofReal_mul hlam.le).symm
  have hweightedζ : pathWeightedLength (w ∘ E.val) ζ ≤
      ENNReal.ofReal (2 * η₀ + lam * L_T) := by
    calc
      pathWeightedLength (w ∘ E.val) ζ =
          pathWeightedLength (w ∘ E.val) accessₓ +
            pathWeightedLength (w ∘ E.val) tree +
              pathWeightedLength (w ∘ E.val) accessᵧ.symm := by
        simp only [ζ, pathWeightedLength_trans]
      _ ≤ ENNReal.ofReal η₀ + ENNReal.ofReal (lam * L_T) + ENNReal.ofReal η₀ :=
        add_le_add (add_le_add hweightedₓ hweightedTree) hweightedᵧ
      _ = ENNReal.ofReal (2 * η₀ + lam * L_T) := by
        rw [← ENNReal.ofReal_add hη₀ (mul_nonneg hlam.le hL_T),
          ← ENNReal.ofReal_add (add_nonneg hη₀ (mul_nonneg hlam.le hL_T)) hη₀]
        congr 1
        ring
  have hcNN : Real.toNNReal cstar ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hcstar)
  have hcontinuous : Continuous (fun z : E.Space => D.pt (E.val z)) :=
    s16_continuous_metric_map_of_comparison D E _ hcNN hDE
  let Q : Path (D.pt x) (D.pt y) := ζ.map hcontinuous
  have hc0 : ENNReal.ofReal cstar ≠ 0 := (ENNReal.ofReal_pos.mpr hcstar).ne'
  have hlen : ENNReal.ofReal cstar * pathLength Q ≤ pathLength ζ :=
    s16_mul_len_le D E _ hDE (E.val ∘ ζ.extend) 0 1
  have hQfinite : pathLength Q ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top hc0] at hlen
    exact hζfinite (top_unique hlen)
  have hcomparison : ENNReal.ofReal cstar * pathWeightedLength (w ∘ D.val) Q ≤
      ENNReal.ofReal (2 * η₀ + lam * L_T) :=
    (s16_mul_weightedLen_le D E _ hDE w (E.val ∘ ζ.extend) 0 1).trans hweightedζ
  have hquotient : pathWeightedLength (w ∘ D.val) Q ≤
      ENNReal.ofReal (2 * η₀ + lam * L_T) / ENNReal.ofReal cstar :=
    (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa only [mul_comm] using hcomparison)
  rw [← ENNReal.ofReal_div_of_pos hcstar] at hquotient
  have hcost : pathWeightedLength (w ∘ D.val) Q < ENNReal.ofReal (a / 2) :=
    hquotient.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum)
  refine ⟨Q, ?_, hQfinite, hcost⟩
  intro t
  have ht : ζ t ∈ Set.range ζ := mem_range_self t
  dsimp [ζ] at ht
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
  change E.val (ζ t) ∈ U
  rcases ht with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
  · rw [← hu]
    exact hrangeₓ u
  · rw [← hu]
    exact hrangeTree u
  · rw [← hu]
    exact hrangeᵧ u

/-- SV-16.13 for the entire standing contact menu. Accesses and tree routes
are literal paths, with original-length and pointwise-weight bounds; their
concatenation supplies the insertion witness for every eligible pair. -/
theorem s16_insertion_for_contact_menu
    {X I : Type*} [Fintype I] [Nonempty I]
    (D E : ExtMetric X) (w : X → ℝ) (U C : Set X)
    (p : I → X) (leaf : C → I) (cstar lam η₀ L_T a : ℝ)
    (hcstar : 0 < cstar) (hlam : 0 < lam) (hlamone : lam < 1)
    (hη₀ : 0 ≤ η₀) (hL_T : 0 ≤ L_T) (ha : 0 < a)
    (hDE : ∀ u v, ENNReal.ofReal cstar * D (u, v) ≤ E (u, v))
    (hnum : (2 * η₀ + lam * L_T) / cstar < a / 2)
    (access : ∀ x : C, Path (E.pt x) (E.pt (p (leaf x))))
    (tree : ∀ i j, Path (E.pt (p i)) (E.pt (p j)))
    (haccess : ∀ x, pathLength (access x) ≤ ENNReal.ofReal η₀)
    (htree : ∀ i j, pathLength (tree i j) ≤ ENNReal.ofReal L_T)
    (haccess_weight : ∀ x t, w (E.val (access x t)) ≤ 1)
    (htree_weight : ∀ i j t, w (E.val (tree i j t)) = lam)
    (haccess_range : ∀ x t, E.val (access x t) ∈ U)
    (htree_range : ∀ i j t, E.val (tree i j t) ∈ U) :
    ∀ x y : C, ∃ Q : Path (D.pt x) (D.pt y),
      (∀ t, D.val (Q t) ∈ U) ∧ D.len (D.val ∘ Q.extend) 0 1 ≠ ∞ ∧
        D.weightedLen w (D.val ∘ Q.extend) 0 1 < ENNReal.ofReal (a / 2) := by
  intro x y
  exact s16_insertion_of_access_tree_paths D E w U x y
    (p (leaf x)) (p (leaf y)) cstar lam η₀ L_T a
    hcstar hlam hlamone hη₀ hL_T ha hDE hnum
    (access x) (access y) (tree (leaf x) (leaf y))
    (haccess x) (haccess y) (htree (leaf x) (leaf y))
    (haccess_weight x) (haccess_weight y) (htree_weight (leaf x) (leaf y))
    (haccess_range x) (haccess_range y) (htree_range (leaf x) (leaf y))

/-- SV-16.13, unchanged retained pieces: where the profile weight is one
outside the collector, any original interval staying there keeps its original
`D` length, including intervals of infinite original length. -/
theorem s16_weightedLen_eq_len_outside_collector
    {X : Type*} (D : ExtMetric X) (w : X → ℝ) (V : Set X)
    (hweight : ∀ x ∉ V, w x = 1)
    (P : ℝ → X) {s t : ℝ} (hst : s ≤ t)
    (houtside : ∀ u ∈ Icc s t, P u ∉ V) :
    D.weightedLen w P s t = D.len P s t := by
  rw [D.weightedLen_congr_weight (v := fun _ => 1)
    (fun u hu => hweight (P u) (houtside u hu))]
  exact sec8_weightedLength_one (D.pt ∘ P) hst

end PositiveQMetric
