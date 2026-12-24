import ChargeContinuity.StatementModification
import StrongConfluence.StatementLFPP
import Mathlib.Tactic.Linarith

/-!
# Tests of `StatementModification.lean`: the lsc topology, the median, the shell, uniqueness of the modification

* `lscConverges_iff`, `lscContinuous_iff`: (L) and (R) are convergence and continuity in the topology of `LSCMetric`.
* `modification_unique`: two continuous modifications agree at all `ψ > 0` on one event of probability one.
* `lowerMedian_spec`, `lowerMedian_lt`, `lowerMedian_const`, `lowerMedian_mul`: the lower median is a median, and it is multiplied by `c` if the variable is; so (N) can be reached by a deterministic factor if the median is positive and finite.
* `mem_frontier_cube`, `shellCrossing_smul`, `shellCrossing_le`, `le_shellCrossing_euclid`: the shell crossing.
* `isNormalized_smul`: if the median of `T` is `m ∈ (0,∞)`, then `m⁻¹ D` satisfies (N).
* `not_lscContinuous_jump`: a jump of a scalar factor destroys (L), (R) ("Arbitrary scalar choices need not do so").
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped Distributions ENNReal

namespace ChargeContinuity.ST

variable {d : ℕ}

/-! ### The topology -/

theorem lscConverges_iff (Dn : ℕ → LSCMetric (Space d)) (D : LSCMetric (Space d)) : LscConverges Dn D ↔ Tendsto Dn atTop (𝓝 D) := by
  rw [LSCMetric.tendsto_iff_epigraphCriterion]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun p q hp => hL q.1 q.2 (fun n => (p n).1) (fun n => (p n).2) hp.fst_nhds hp.snd_nhds, fun q => ?_⟩
    obtain ⟨xn, yn, hx, hy, h⟩ := hR q.1 q.2
    exact ⟨fun n => (xn n, yn n), hx.prodMk_nhds hy, h⟩
  · rintro ⟨hL, hR⟩
    refine ⟨fun x y xn yn hx hy => hL (fun n => (xn n, yn n)) (x, y) (hx.prodMk_nhds hy), fun x y => ?_⟩
    obtain ⟨p, hp, h⟩ := hR (x, y)
    exact ⟨fun n => (p n).1, fun n => (p n).2, hp.fst_nhds, hp.snd_nhds, h⟩

theorem lscContinuous_iff (M : ℝ → LSCMetric (Space d)) : LscContinuous M ↔ ContinuousOn M (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  constructor
  · intro h u a hu
    exact (lscConverges_iff _ _).1 (h (fun n => (u n : ℝ)) a (fun n => (u n).2) a.2 (continuous_subtype_val.continuousAt.tendsto.comp hu))
  · intro h ψn ψ hn hψ hlim
    exact (lscConverges_iff _ _).2 (@h (fun n => ⟨ψn n, hn n⟩) ⟨ψ, hψ⟩ (tendsto_subtype_rng.2 hlim))

/-- Two families which are continuous and agree at the rational parameters agree everywhere. -/
theorem eq_of_rat {M N : ℝ → LSCMetric (Space d)} (hM : LscContinuous M) (hN : LscContinuous N) (h : ∀ r : ℚ, (0 : ℝ) < r → M r = N r) {ψ : ℝ} (hψ : 0 < ψ) : M ψ = N ψ := by
  have hd : ∀ n : ℕ, ∃ r : ℚ, ψ < r ∧ (r : ℝ) < ψ + 1 / (n + 1) := fun n => exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose r hr1 hr2 using hd
  have hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 ψ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hr1 n).le) fun n => (hr2 n).le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp : ∀ n, (0 : ℝ) < r n := fun n => hψ.trans (hr1 n)
  refine tendsto_nhds_unique ((lscConverges_iff _ _).1 (hM _ ψ hp hψ hlim)) ?_
  simpa only [h _ (hp _)] using (lscConverges_iff _ _).1 (hN _ ψ hp hψ hlim)

/-- **Two continuous modifications of the same family agree almost surely at all `ψ > 0` simultaneously.** So Corollary 8.3 does not depend on the modification. -/
theorem modification_unique {D : ℝ → Distr d → LSCMetric (Space d)} {M N : Distr d → ℝ → LSCMetric (Space d)} (hM : IsContinuousModification D M) (hN : IsContinuousModification D N)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) : ∀ᵐ ω ∂P, ∀ ψ : ℝ, 0 < ψ → M (h ω) ψ = N (h ω) ψ := by
  have h1 : ∀ᵐ ω ∂P, ∀ r : ℚ, (0 : ℝ) < r → M (h ω) r = N (h ω) r := ae_all_iff.2 fun r => by
    by_cases hr : (0 : ℝ) < r
    · filter_upwards [hM.modification P h hh r hr, hN.modification P h hh r hr] with ω a b _
      exact Subtype.ext (funext fun p => (a p.1 p.2).trans (b p.1 p.2).symm)
    · exact Eventually.of_forall fun ω h0 => absurd h0 hr
  filter_upwards [h1, hM.continuous P h hh, hN.continuous P h hh] with ω a b c ψ hψ using eq_of_rat b c a hψ

/-! ### A scalar jump is not continuous -/

/-- `c · D` for `0 < c < ∞`. -/
def smul (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) : LSCMetric (Space d) :=
  ⟨fun p => ENNReal.ofReal c * D p, ⟨fun x => by simp [D.2.1.1 x], fun x y h => D.2.1.2.1 x y ((mul_eq_zero.1 h).resolve_left (ENNReal.ofReal_pos.2 hc).ne'),
    fun x y => congrArg (ENNReal.ofReal c * ·) (D.2.1.2.2.1 x y), fun x y z => by change _ ≤ ENNReal.ofReal c * D (x, y) + ENNReal.ofReal c * D (y, z); rw [← mul_add]; exact mul_le_mul_right (D.2.1.2.2.2 x y z) _⟩,
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous D.2.2 fun _ _ h => mul_le_mul_right h _⟩

theorem smul_apply (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) (p : Space d × Space d) : smul c hc D p = ENNReal.ofReal c * D p := rfl

/-- The Euclidean distance. -/
def euclid (d : ℕ) : LSCMetric (Space d) := ⟨fun p => edist p.1 p.2, (eucl (Space d)).isExtMetric, continuous_edist.lowerSemicontinuous⟩

/-- The family `ψ ↦ |x-y|` for `ψ ≤ 1` and `2|x-y|` for `ψ > 1` is not continuous. -/
theorem not_lscContinuous_jump [NeZero d] : ¬ LscContinuous fun ψ : ℝ => if ψ ≤ 1 then euclid d else smul 2 two_pos (euclid d) := by
  intro h
  let x : Space d := EuclideanSpace.single 0 1
  have hx : (euclid d) (x, 0) = 1 := by change edist x 0 = 1; simp [x, edist_dist]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n + 1)) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 := h (fun n : ℕ => 1 + 1 / (n + 1)) 1 (fun n => by positivity) one_pos hlim
  have hg : ∀ n : ℕ, ¬ (1 : ℝ) + 1 / (n + 1) ≤ 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  simp only [hg, le_refl, ite_true, ite_false] at h1
  obtain ⟨xn, yn, h2, h3, h4⟩ := h1.recovery x 0
  have h5 : Tendsto (fun n => ENNReal.ofReal 2 * edist (xn n) (yn n)) atTop (𝓝 (ENNReal.ofReal 2 * edist x 0)) := ENNReal.Tendsto.const_mul (h2.edist h3) (Or.inr ENNReal.ofReal_ne_top)
  have h6 := tendsto_nhds_unique h4 h5
  rw [hx, show edist x 0 = 1 from hx, mul_one] at h6
  norm_num at h6

/-! ### The lower median -/

section Median
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- The infimum is attained: `P(Y ≤ Med Y) ≥ 1/2`. -/
theorem lowerMedian_spec [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) : 1 / 2 ≤ P {ω | Y ω ≤ lowerMedian P Y} := by
  set A := {a | 1 / 2 ≤ P {ω | Y ω ≤ a}} with hA
  have hne : A.Nonempty := ⟨∞, by simp [hA]⟩
  obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow A)
  have h1 : {ω | Y ω ≤ lowerMedian P Y} = ⋂ n, {ω | Y ω ≤ u n} := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h n => h.trans (sInf_le (hmem n)), fun h => ge_of_tendsto' hlim h⟩
  rw [h1]
  refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun n => (hY.nullMeasurableSet_preimage measurableSet_Iic)) (fun m n hmn ω h => le_trans h (hu hmn)) ⟨0, measure_ne_top _ _⟩) hmem

/-- `P(Y < Med Y) ≤ 1/2`. -/
theorem lowerMedian_lt [IsProbabilityMeasure P] (Y : Ω → ℝ≥0∞) : P {ω | Y ω < lowerMedian P Y} ≤ 1 / 2 := by
  rcases eq_or_ne (lowerMedian P Y) 0 with h0 | h0
  · simp [h0]
  obtain ⟨u, hu, hlt, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
  have h1 : {ω | Y ω < lowerMedian P Y} = ⋃ n, {ω | Y ω ≤ u n} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ((hlim.eventually (lt_mem_nhds h)).exists).imp fun _ h => h.le, fun ⟨n, h⟩ => h.trans_lt (hlt n).2⟩
  rw [h1]
  refine le_of_tendsto' (tendsto_measure_iUnion_atTop fun m n hmn ω h => le_trans h (hu.monotone hmn)) fun n => ?_
  by_contra h
  exact (hlt n).2.not_ge (sInf_le (not_le.1 h).le)

theorem lowerMedian_const [IsProbabilityMeasure P] (c : ℝ≥0∞) : lowerMedian P (fun _ => c) = c := by
  refine le_antisymm (sInf_le (by simp)) (le_sInf fun a ha => ?_)
  by_contra h
  simp [h] at ha

/-- `Med(cY) = c Med Y`. -/
theorem lowerMedian_mul (Y : Ω → ℝ≥0∞) {c : ℝ≥0∞} (h0 : c ≠ 0) (hc : c ≠ ∞) : lowerMedian P (fun ω => c * Y ω) = c * lowerMedian P Y := by
  have h1 : ∀ a, 1 / 2 ≤ P {ω | c * Y ω ≤ a} ↔ 1 / 2 ≤ P {ω | Y ω ≤ c⁻¹ * a} := fun a => by
    have : ∀ y, c * y ≤ a ↔ y ≤ c⁻¹ * a := fun y => by rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hc), mul_comm]
    simp only [this]
  rw [lowerMedian, lowerMedian, sInf_eq_iInf (s := {a | 1 / 2 ≤ P {ω | Y ω ≤ a}})]
  simp only [ENNReal.mul_iInf_of_ne h0 hc]
  refine le_antisymm (le_iInf₂ fun a ha => sInf_le ?_) (le_sInf fun a ha => ?_)
  · rw [mem_ofPred_eq, h1, ← mul_assoc, ENNReal.inv_mul_cancel h0 hc, one_mul]; exact ha
  · refine (iInf₂_le (c⁻¹ * a) ((h1 a).1 ha)).trans_eq ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hc, one_mul]

end Median

/-! ### The shell -/

theorem isClosed_cube (r : ℝ) : IsClosed (cube d r) := by
  simp only [cube, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

/-- `∂C_r` is the set of points with `|x|_∞ = r`, for `r > 0`. -/
theorem mem_frontier_cube {r : ℝ} (hr : 0 < r) (x : Space d) : x ∈ frontier (cube d r) ↔ (∀ i, |x i| ≤ r) ∧ ∃ i, |x i| = r := by
  have ho : IsOpen {x : Space d | ∀ i, |x i| < r} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  rw [(isClosed_cube r).frontier_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    push Not at h
    exact h2 (mem_interior.2 ⟨_, fun y hy i => (hy i).le, ho, fun i => (h1 i).lt_of_ne (h i)⟩)
  · rintro ⟨h1, i, hi⟩
    refine ⟨h1, fun h2 => ?_⟩
    have h3 : Tendsto (fun s : ℝ => s • x) (𝓝[>] 1) (𝓝 x) := by
      have h : Tendsto (fun s : ℝ => s • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) := (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at h; exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h4, h5⟩ := ((h3.eventually (mem_interior_iff_mem_nhds.1 h2)).and self_mem_nhdsWithin).exists
    have h6 := h4 i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, hi, abs_of_pos (zero_lt_one.trans h5)] at h6
    exact h6.not_gt (lt_mul_of_one_lt_left hr h5)

theorem rho_pos [NeZero d] : 0 < rho d := by
  have : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold rho; positivity

/-- The two sets in `T(D)` are not empty and have positive distance; `T(D) ≤ D(0, 2ρ e₁)`. -/
theorem shellCrossing_le [NeZero d] (D : LSCMetric (Space d)) : shellCrossing D ≤ D (0, EuclideanSpace.single 0 (2 * rho d)) := by
  have hr := rho_pos (d := d)
  refine (iInf₂_le (0 : Space d) fun i => by simp [hr.le]).trans (iInf₂_le _ ((mem_frontier_cube (by positivity) _).2 ⟨fun i => ?_, 0, ?_⟩))
  · by_cases h : i = 0
    · subst h; simp [abs_of_pos hr]
    · simp [h, hr.le]
  · simp [abs_of_pos hr]

/-- For the Euclidean metric `T ≥ ρ`: the crossing does not vanish. -/
theorem le_shellCrossing_euclid [NeZero d] : ENNReal.ofReal (rho d) ≤ shellCrossing (euclid d) := by
  have hr := rho_pos (d := d)
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  obtain ⟨-, i, hi⟩ := (mem_frontier_cube (by positivity) y).1 hy
  change _ ≤ edist x y
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : |y i| - |x i| ≤ |x i - y i| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have h2 : |x i - y i| ≤ dist x y := by rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - y) i
  linarith [hx i]

/-- `T(cD) = c T(D)`. -/
theorem shellCrossing_smul (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) : shellCrossing (smul c hc D) = ENNReal.ofReal c * shellCrossing D := by
  simp only [shellCrossing, smul_apply, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]

/-- **(N) can be reached by a deterministic factor**: if the median of the crossing is `m ∈ (0,∞)`, the assignment `m⁻¹ D` is normalized. -/
theorem isNormalized_smul {D : Distr d → LSCMetric (Space d)} {m : ℝ} (hm : 0 < m)
    (h : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → lowerMedian P (fun ω => shellCrossing (D (h ω))) = ENNReal.ofReal m) :
    IsNormalized fun g => smul m⁻¹ (inv_pos.2 hm) (D g) := by
  intro Ω _ P _ g hg
  simp only [shellCrossing_smul]
  rw [lowerMedian_mul P _ (ENNReal.ofReal_pos.2 (inv_pos.2 hm)).ne' ENNReal.ofReal_ne_top, h P g hg, ← ENNReal.ofReal_mul (inv_pos.2 hm).le, inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]

end ChargeContinuity.ST
