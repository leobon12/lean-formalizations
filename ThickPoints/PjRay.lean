import ThickPoints.SkelRT4

/-!
# P10, part 1: a proper path to infinity in a set which can be reached from everywhere

`exists_ray`: if every curve is a uniform limit of curves with the same endpoints whose interior times lie in `T`,
then `T ⊆ ℝ^d`, `d ≥ 1`, contains a proper path to infinity. (Direct proof, independent of the steps P2b and P7a.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pj

variable {d : ℕ}

/-- Infinitely many curves, each beginning where the one before ends, make one curve on `[0,∞)`; on `[n, n+1]` it runs through
the `n`-th curve. -/
theorem exists_concat {X : Type*} [TopologicalSpace X] (β : ℕ → C(I, X)) (hβ : ∀ n, β n 1 = β (n + 1) 0) :
    ∃ R : C(ℝ≥0, X), ∀ t : ℝ≥0, R t ∈ range (β ⌊t⌋₊) := by
  let F : ℝ≥0 → X := fun t => β ⌊t⌋₊ (projIcc 0 1 zero_le_one ((t : ℝ) - ⌊t⌋₊))
  have hF : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ≥0) (n + 1), F t = β n (projIcc 0 1 zero_le_one ((t : ℝ) - n)) := by
    intro n t ht
    rcases ht.2.lt_or_eq with h | h
    · have : ⌊t⌋₊ = n := (Nat.floor_eq_iff (zero_le)).2 ⟨ht.1, h⟩
      simp only [F, this]
    · have h1 : ⌊t⌋₊ = n + 1 := by rw [h]; exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (n + 1)
      have h2 : (t : ℝ) = n + 1 := by rw [h]; push_cast; ring
      simp only [F, h1, h2]
      have e1 : projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ) + 1 - (n + 1 : ℕ)) = 0 := projIcc_of_le_left _ (by push_cast; linarith)
      have e2 : projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ) + 1 - n) = 1 := projIcc_of_right_le _ (by linarith)
      rw [e1, e2, hβ]
  have hlf : LocallyFinite fun n : ℕ => Icc (n : ℝ≥0) (n + 1) := by
    intro x
    refine ⟨Iio (⌊x⌋₊ + 1 : ℝ≥0), Iio_mem_nhds (Nat.lt_floor_add_one x), (finite_Iio (⌊x⌋₊ + 1)).subset ?_⟩
    rintro n ⟨y, hy, hy'⟩
    exact_mod_cast hy.1.trans_lt hy'
  have hc : Continuous F := by
    refine hlf.continuous (eq_univ_of_forall fun t => mem_iUnion.2 ⟨⌊t⌋₊, Nat.floor_le (zero_le), (Nat.lt_floor_add_one t).le⟩)
      (fun _ => isClosed_Icc) fun n => ?_
    refine ContinuousOn.congr ?_ (hF n)
    exact ((β n).continuous.comp (continuous_projIcc.comp (NNReal.continuous_coe.sub continuous_const))).continuousOn
  exact ⟨⟨F, hc⟩, fun t => ⟨_, rfl⟩⟩

/-- A set which can be reached from everywhere is dense: more exactly it has a point in each ball. -/
theorem exists_mem_near {T : Set (Space d)} (hT : RT4.Approx fun Q => ∀ t ∈ Ioo (0 : I) 1, Q t ∈ T) (x : Space d) {δ : ℝ}
    (hδ : 0 < δ) : ∃ y ∈ T, ‖y - x‖ < δ := by
  obtain ⟨Q, -, -, h, hQ⟩ := hT (ContinuousMap.const _ x) δ hδ
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨Q m, hQ m ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩, h m⟩

/-- **A proper path to infinity** in a set which can be reached from everywhere, `d ≥ 1`. -/
theorem exists_ray (hd : 1 ≤ d) {T : Set (Space d)} (hT : RT4.Approx fun Q => ∀ t ∈ Ioo (0 : I) 1, Q t ∈ T) : HasPathToInfinity T := by
  obtain ⟨e, he⟩ : ∃ e : Space d, ‖e‖ = 1 := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  choose w hwT hw using fun n : ℕ => exists_mem_near hT ((n : ℝ) • e) one_pos
  have hseg : ∀ n : ℕ, ∃ Q : Curve d, Q 0 = w n ∧ Q 1 = w (n + 1) ∧ (∀ t, Q t ∈ T) ∧ ∀ t, (n : ℝ) - 5 ≤ ‖Q t‖ := by
    intro n
    let P : Curve d := ⟨fun t => w n + (t : ℝ) • (w (n + 1) - w n), by fun_prop⟩
    obtain ⟨Q, h0, h1, hd, hQ⟩ := hT P 1 one_pos
    have h0' : Q 0 = w n := by simp [h0, P]
    have h1' : Q 1 = w (n + 1) := by simp [h1, P]
    refine ⟨Q, h0', h1', fun t => ?_, fun t => ?_⟩
    · rcases eq_or_ne t 0 with rfl | ht0
      · rw [h0']; exact hwT n
      rcases eq_or_ne t 1 with rfl | ht1
      · rw [h1']; exact hwT _
      exact hQ t ⟨unitInterval.pos_iff_ne_zero.2 ht0, unitInterval.lt_one_iff_ne_one.2 ht1⟩
    · have a1 : ‖w (n + 1) - w n‖ ≤ 3 := by
        have : w (n + 1) - w n = (w (n + 1) - ((n + 1 : ℕ) : ℝ) • e) - (w n - (n : ℝ) • e) + e := by push_cast; module
        rw [this]
        have := norm_add_le ((w (n + 1) - ((n + 1 : ℕ) : ℝ) • e) - (w n - (n : ℝ) • e)) e
        have := norm_sub_le (w (n + 1) - ((n + 1 : ℕ) : ℝ) • e) (w n - (n : ℝ) • e)
        linarith [hw n, hw (n + 1)]
      have a2 : ‖(t : ℝ) • (w (n + 1) - w n)‖ ≤ 3 := by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        nlinarith [t.2.1, t.2.2, norm_nonneg (w (n + 1) - w n)]
      have a3 : ‖(n : ℝ) • e‖ = n := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      have a4 : (n : ℝ) • e = Q t - (Q t - P t) - (t : ℝ) • (w (n + 1) - w n) - (w n - (n : ℝ) • e) := by
        simp only [P, ContinuousMap.coe_mk]; module
      have b1 := norm_sub_le (Q t - (Q t - P t) - (t : ℝ) • (w (n + 1) - w n)) (w n - (n : ℝ) • e)
      have b2 := norm_sub_le (Q t - (Q t - P t)) ((t : ℝ) • (w (n + 1) - w n))
      have b3 := norm_sub_le (Q t) (Q t - P t)
      rw [← a4, a3] at b1
      linarith [hw n, hd t]
  choose β h0 h1 hβT hβ using hseg
  obtain ⟨R, hR⟩ := exists_concat β fun n => by rw [h1, h0]
  refine ⟨R, fun t => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hR t
    exact hs ▸ hβT _ s
  · refine tendsto_atTop_mono (f := fun t : ℝ≥0 => (t : ℝ) - 6) (fun t => ?_)
      (tendsto_atTop_add_const_right _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id))
    obtain ⟨s, hs⟩ := hR t
    have := hβ ⌊t⌋₊ s
    have h2 : (t : ℝ) < ⌊t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one t
    rw [← hs]; linarith

end ThickPoints.Pj
