import ThickPoints.SkelRT5
import ThickPoints.StatementCheckField
import ThickPoints.StatementCheckCont

/-!
# D15b: the points of slope above `a` lie in countably many compact pieces

For rational `b > a` and `M ∈ ℕ` the piece is the set of the `x` with `‖x‖ ≤ M` and
`(h ∗ ρ_ε)(x) ≥ b log(1/ε)` for all `ε ≤ 1/(M+1)`: closed, bounded, and contained in `T_b`.
-/

set_option autoImplicit false
open Set Filter Topology
open PositiveQMetric

namespace ThickPoints.Or

variable {j : ℕ}

/-- The compact piece for the level `b` and the number `M`. -/
def piece (ρ : SmoothDensity j) (g : Distribution j) (b : ℝ) (M : ℕ) : Set (Space j) :=
  {x | ‖x‖ ≤ M ∧ ∀ ε : Scale, ε.1 ≤ 1 / ((M : ℝ) + 1) → b * Real.log (1 / ε.1) ≤ smoothed ρ ε g x}

theorem isCompact_piece (ρ : SmoothDensity j) (g : Distribution j) (b : ℝ) (M : ℕ) : IsCompact (piece ρ g b M) := by
  refine (isCompact_closedBall (0 : Space j) M).of_isClosed_subset ?_ fun x hx => mem_closedBall_zero_iff.2 hx.1
  have h : piece ρ g b M = {x | ‖x‖ ≤ M} ∩ ⋂ (ε : Scale) (_ : ε.1 ≤ 1 / ((M : ℝ) + 1)), {x | b * Real.log (1 / ε.1) ≤ smoothed ρ ε g x} := by
    ext x; simp [piece]
  rw [h]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun ε => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((ST.continuous_smoothed ρ g).comp (continuous_const.prodMk continuous_id)))

theorem piece_subset (ρ : SmoothDensity j) (g : Distribution j) (b : ℝ) (M : ℕ) : piece ρ g b M ⊆ thick ρ g b := by
  intro x hx
  refine (ST.mem_thick_iff ρ g b x).2 fun β hβ => ⟨1 / ((M : ℝ) + 1), by positivity, fun ε hε => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right hβ.le (Real.log_nonneg ?_)) (hx.2 ε hε.le)
  rw [le_div_iff₀ ε.2, one_mul]
  exact hε.le.trans ((div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) M]))

/-- A point of slope above `b` lies in a piece for `b`. -/
theorem exists_mem_piece (ρ : SmoothDensity j) (g : Distribution j) {b : ℝ} {x : Space j} (h : (b : EReal) < slope ρ g x) :
    ∃ M, x ∈ piece ρ g b M := by
  obtain ⟨δ, hδ, H⟩ := ST.eventually_smallScales.1 ((eventually_lt_of_lt_liminf h).and (ST.tendsto_log_scale.eventually_gt_atTop 0))
  obtain ⟨M₁, h1⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M₂, h2⟩ := exists_nat_ge ‖x‖
  refine ⟨max M₁ M₂, h2.trans (by exact_mod_cast le_max_right _ _), fun ε hε => ?_⟩
  have h3 : 1 / (((max M₁ M₂ : ℕ) : ℝ) + 1) ≤ 1 / ((M₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by have : (M₁ : ℝ) ≤ ((max M₁ M₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
                                                 linarith)
  obtain ⟨h4, h5⟩ := H ε ((hε.trans h3).trans_lt h1)
  exact ((le_div_iff₀ h5).1 (EReal.coe_lt_coe_iff.1 h4).le)

/-- The countable union without a hypothesis: `{slope > a}` is covered by countably many compact sets, each inside some `T_b`, `b > a`. -/
theorem exists_compact_cover (ρ : SmoothDensity j) (g : Distribution j) (a : ℝ) :
    ∃ K : ℕ → Set (Space j), (∀ n, IsCompact (K n) ∧ ∃ b > a, K n ⊆ thick ρ g b) ∧ {x | (a : EReal) < slope ρ g x} = ⋃ n, K n := by
  have : Nonempty {b : ℚ // a < b} := let ⟨b, hb⟩ := exists_rat_gt a; ⟨⟨b, hb⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat ({b : ℚ // a < b} × ℕ)
  refine ⟨fun n => piece ρ g (f n).1.1 (f n).2, fun n => ⟨isCompact_piece _ _ _ _, _, (f n).1.2, piece_subset _ _ _ _⟩, ?_⟩
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_rat_btwn.1 hx
    obtain ⟨M, hM⟩ := exists_mem_piece ρ g (b := (b : ℝ)) hb2
    obtain ⟨n, hn⟩ := hf (⟨b, EReal.coe_lt_coe_iff.1 hb1⟩, M)
    exact mem_iUnion.2 ⟨n, by simpa only [hn] using hM⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact (EReal.coe_lt_coe_iff.2 (f n).1.2).trans_le (piece_subset ρ g _ _ hn)

/-- **D15b.** -/
theorem main_D15b : RT5.StD15b := by
  intro j ρ g a h
  obtain ⟨K, hK, he⟩ := exists_compact_cover ρ g a
  exact ⟨K, fun n => ⟨(hK n).1, let ⟨b, hb, hs⟩ := (hK n).2; fun t ht => h b hb t (ht.trans hs)⟩, he.le⟩

end ThickPoints.Or
