import AlmostSureLFPP.StatementCutoffs

/-!
# Tests of the lsc convergence, of `HasScalingRatio` and of `ConvergesAlmostSurely`

* `lscConverges_iff`: `LscConverges` is convergence in the topology of `LSCMetric` along the filter `ε ↓ 0`.
* `LscConverges.unique`: the limit is unique, at every pair of points.
* `lscConverges_const`, `not_lscConverges_top`: the notion is neither empty nor always true.
* `hasScalingRatio_rpow`: `ε ↦ c ε^{1-ψq}` has the ratios of Corollary 1.1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.ST

variable {d : ℕ}

instance : (Assembly.smallScales).NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨⟨r / 2, by positivity⟩, h (by simp [abs_of_pos hr, hr])⟩

theorem tendsto_smallScales {ι : Type*} {l : Filter ι} {ε : ι → Scale} : Tendsto ε l Assembly.smallScales ↔ Tendsto (fun i => (ε i).1) l (𝓝 0) := tendsto_comap_iff

/-- There are sequences `ε_i → 0` in `(0,∞)`. -/
theorem exists_seq : ∃ ε : ℕ → Scale, Tendsto (fun i => (ε i).1) atTop (𝓝 0) :=
  ⟨fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩, tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **`LscConverges` is convergence in the topology of the libraries along `ε ↓ 0`.** -/
theorem lscConverges_iff (F : Scale → LSCMetric (Space d)) (D : LSCMetric (Space d)) : LscConverges (fun ε p => F ε p) D ↔ Tendsto F Assembly.smallScales (𝓝 D) := by
  have : (Assembly.smallScales).IsCountablyGenerated := by unfold Assembly.smallScales; infer_instance
  rw [tendsto_iff_seq_tendsto]
  constructor
  · rintro ⟨hL, hR⟩ ε hε
    have hε' := tendsto_smallScales.1 hε
    refine (LSCMetric.tendsto_iff_epigraphCriterion _ _).2 ⟨fun p q hp => hL ε hε' q.1 q.2 (fun n => (p n).1) (fun n => (p n).2) hp.fst_nhds hp.snd_nhds, fun q => ?_⟩
    obtain ⟨xn, yn, hx, hy, h⟩ := hR ε hε' q.1 q.2
    exact ⟨fun n => (xn n, yn n), hx.prodMk_nhds hy, h⟩
  · intro H
    refine ⟨fun ε hε x y xn yn hx hy => ?_, fun ε hε x y => ?_⟩
    · exact ((LSCMetric.tendsto_iff_epigraphCriterion _ _).1 (H ε (tendsto_smallScales.2 hε))).1 (fun n => (xn n, yn n)) (x, y) (hx.prodMk_nhds hy)
    · obtain ⟨p, hp, h⟩ := ((LSCMetric.tendsto_iff_epigraphCriterion _ _).1 (H ε (tendsto_smallScales.2 hε))).2 (x, y)
      exact ⟨fun n => (p n).1, fun n => (p n).2, hp.fst_nhds, hp.snd_nhds, h⟩

/-- The limit is unique, as a function on all pairs. -/
theorem LscConverges.unique {F : Scale → Space d × Space d → ℝ≥0∞} {D D' : Space d × Space d → ℝ≥0∞} (h : LscConverges F D) (h' : LscConverges F D') : D = D' := by
  obtain ⟨ε, hε⟩ := exists_seq
  have key : ∀ {D D' : Space d × Space d → ℝ≥0∞}, LscConverges F D → LscConverges F D' → ∀ p, D p ≤ D' p := fun h h' p => by
    obtain ⟨xs, ys, hx, hy, hl⟩ := h'.recovery ε hε p.1 p.2
    exact (h.lower ε hε p.1 p.2 xs ys hx hy).trans_eq hl.liminf_eq
  exact funext fun p => le_antisymm (key h h' p) (key h' h p)

/-- A constant family converges if (and by (i) only if) the function is lower semicontinuous. -/
theorem lscConverges_const {D : Space d × Space d → ℝ≥0∞} (hD : LowerSemicontinuous D) : LscConverges (fun _ => D) D := by
  refine ⟨fun ε _ x y xs ys hx hy => ?_, fun _ _ x y => ⟨fun _ => x, fun _ => y, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩⟩
  exact (lowerSemicontinuous_iff_le_liminf.1 hD (x, y)).trans (liminf_le_liminf_of_le (hx.prodMk_nhds hy))

/-- `F_ε = ∞` does not converge to `0`: the notion is not empty of content. -/
theorem not_lscConverges_top : ¬ LscConverges (fun _ _ => ∞ : Scale → Space d × Space d → ℝ≥0∞) (fun _ => 0) := fun h => by
  have h1 := LscConverges.unique h (lscConverges_const lowerSemicontinuous_const)
  exact ENNReal.zero_ne_top (congrFun h1 (0, 0))

/-- `m_ε = c ε^{1-ψq}` has the ratios `λ^{1-ψq}`. -/
theorem hasScalingRatio_rpow (ψ q : ℝ) {c : ℝ} (hc : 0 < c) : HasScalingRatio ψ q fun ε => c * ε.1 ^ (1 - ψ * q) := fun l => by
  refine tendsto_const_nhds.congr fun ε => ?_
  have h := Real.rpow_pos_of_pos ε.2 (1 - ψ * q)
  change _ = c * (l.1 * ε.1) ^ (1 - ψ * q) / _
  rw [Real.mul_rpow l.2.le ε.2.le]
  field_simp

/-- The exponent in `HasScalingRatio` is determined by the normalizers: `ψ q` cannot be replaced by another number. -/
theorem HasScalingRatio.unique {ψ q q' : ℝ} {m : Scale → ℝ} (h : HasScalingRatio ψ q m) (h' : HasScalingRatio ψ q' m) : ψ * q = ψ * q' := by
  have h1 := tendsto_nhds_unique (h ⟨2, two_pos⟩) (h' ⟨2, two_pos⟩)
  have h2 := congrArg Real.log h1
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at h2
  have h3 := mul_right_cancel₀ (Real.log_pos one_lt_two).ne' h2
  linarith

end AlmostSureLFPP.ST
