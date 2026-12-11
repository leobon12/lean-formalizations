import GMCTilings.Voronoi.Facets
import GMCTilings.Voronoi.LocalGeometry

/-!
# Lemma 3.2: the Poisson tessellation is almost surely good

* `RichDirections`, `isBounded_voronoiCell_of_rich`: T1 Lemma 3.C(a), (b), in the form: if from every point every direction is a limit of directions
  to nuclei, then the cells are bounded.
* `goodSet`: a **measurable** set of configurations, defined through countably many counts (integer masses on balls, infinite masses on a countable family
  of cones, no two atoms at the same distance from `0`).
* `isGoodNuclei_of_mem_goodSet`: on `goodSet`, the nuclei are good (`IsGoodNuclei`, T1 Lemma 3.2 (iii)–(v)).
* `pppLaw_goodSet_compl`: for `M` with the bounds of Lemma 3.1 and infinite mass on cones (Lemma 3.2(i), a hypothesis here: `ConeInfiniteMass`), `goodSet` has
  full measure under the Poisson law at every intensity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk GMCTilings.Poisson

variable {d : ℕ}

/-! ### Directions -/

/-- The direction of a vector. -/
noncomputable def dir (x : Euc d) : Euc d := ‖x‖⁻¹ • x

lemma norm_dir {x : Euc d} (hx : x ≠ 0) : ‖dir x‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)

lemma norm_smul_dir (x : Euc d) : ‖x‖ • dir x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

lemma measurable_dir : Measurable (dir : Euc d → Euc d) := by
  unfold dir
  fun_prop

/-- `|a/|a| - b/|b|| ≤ 2 |a - b| / |b|`. -/
lemma norm_dir_sub_dir_le {a b : Euc d} (ha : a ≠ 0) (hb : b ≠ 0) : ‖dir a - dir b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [le_div_iff₀ hb0]
  have e : ‖b‖ • (dir a - dir b) = (‖b‖ - ‖a‖) • dir a + (a - b) := by
    rw [smul_sub, norm_smul_dir, sub_smul, norm_smul_dir]
    abel
  have h1 : ‖dir a - dir b‖ * ‖b‖ = ‖‖b‖ • (dir a - dir b)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb0.le, mul_comm]
  rw [h1, e]
  calc ‖(‖b‖ - ‖a‖) • dir a + (a - b)‖ ≤ ‖(‖b‖ - ‖a‖) • dir a‖ + ‖a - b‖ := norm_add_le _ _
    _ = |‖b‖ - ‖a‖| + ‖a - b‖ := by rw [norm_smul, norm_dir ha, mul_one, Real.norm_eq_abs]
    _ ≤ ‖a - b‖ + ‖a - b‖ := by
        gcongr
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le a b
    _ = _ := by ring

/-- **T1 Lemma 3.C(a)**, in directions: from every point, every direction is a limit of directions to nuclei. -/
def RichDirections (S : Set (Euc d)) : Prop :=
  ∀ (v u : Euc d), ‖u‖ = 1 → ∀ ε > (0 : ℝ), ∃ p ∈ S, p ≠ v ∧ ‖dir (p - v) - u‖ < ε

/-- **T1 Lemma 3.C(b)**: rich directions make the cells bounded. -/
theorem isBounded_voronoiCell_of_rich {S : Set (Euc d)} (h : RichDirections S) (v : Euc d) :
    Bornology.IsBounded (voronoiCell S v) := by
  obtain ⟨t, ht, htfin, hcover⟩ := (isCompact_sphere (0 : Euc d) 1).finite_cover_balls (by norm_num : (0 : ℝ) < 1 / 4)
  have hpick : ∀ u ∈ t, ∃ p ∈ S, p ≠ v ∧ ‖dir (p - v) - u‖ < 1 / 4 := fun u hu =>
    h v u (by simpa using ht hu) _ (by norm_num)
  choose! p hpS hpv hpd using hpick
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ u ∈ t, ‖p u - v‖ ≤ R := by
    obtain ⟨R, hR⟩ := (htfin.image fun u => ‖p u - v‖).bddAbove
    exact ⟨R, fun u hu => hR (mem_image_of_mem _ hu)⟩
  refine (Metric.isBounded_closedBall (x := v) (r := max R 0)).subset fun x hx => ?_
  rw [mem_closedBall, dist_eq_norm]
  by_cases hxv : x = v
  · simp [hxv]
  have hxv' : x - v ≠ 0 := sub_ne_zero.2 hxv
  have hu : dir (x - v) ∈ sphere (0 : Euc d) 1 := by simpa using norm_dir hxv'
  obtain ⟨u, hut, hball⟩ := mem_iUnion₂.1 (hcover hu)
  have h1 : ‖dir (x - v) - u‖ < 1 / 4 := by simpa [dist_eq_norm] using mem_ball.1 hball
  have hpne : p u - v ≠ 0 := sub_ne_zero.2 (hpv u hut)
  set a := dir (x - v) with ha
  set b := dir (p u - v) with hb
  have hab : ‖a - b‖ ≤ 1 / 2 := by
    have h2 := hpd u hut
    have h3 : ‖a - b‖ ≤ ‖a - u‖ + ‖b - u‖ := by
      have : a - b = (a - u) - (b - u) := by abel
      rw [this]
      exact norm_sub_le _ _
    linarith
  have hna : ‖a‖ = 1 := norm_dir hxv'
  have hnb : ‖b‖ = 1 := norm_dir hpne
  have hinner : 7 / 8 ≤ ⟪a, b⟫ := by
    have h4 := norm_sub_sq_real a b
    rw [hna, hnb] at h4
    have h5 : ‖a - b‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
    nlinarith
  set s := ‖x - v‖ with hs
  set l := ‖p u - v‖ with hl
  have hs0 : 0 < s := norm_pos_iff.2 hxv'
  have hl0 : 0 < l := norm_pos_iff.2 hpne
  have hxvec : x - v = s • a := (norm_smul_dir (x - v)).symm
  have hpvec : p u - v = l • b := (norm_smul_dir (p u - v)).symm
  have hcell : ‖x - v‖ ≤ ‖x - p u‖ := hx (p u) (hpS u hut)
  have hdiff : x - p u = s • a - l • b := by
    rw [← hxvec, ← hpvec]
    abel
  have hsq : s ^ 2 ≤ ‖s • a - l • b‖ ^ 2 := by
    rw [← hdiff]
    exact pow_le_pow_left₀ hs0.le hcell 2
  have hexp : ‖s • a - l • b‖ ^ 2 = s ^ 2 - 2 * (s * l * ⟪a, b⟫) + l ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hna, hnb, inner_smul_left, inner_smul_right]
    simp only [Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hl0.le, conj_trivial]
    ring
  rw [hexp] at hsq
  have hle : s ≤ l := by
    have h6 : 2 * (s * l * ⟪a, b⟫) ≤ l ^ 2 := by linarith
    have h7 : s * l * (7 / 8) ≤ s * l * ⟪a, b⟫ := mul_le_mul_of_nonneg_left hinner (by positivity)
    have h8 : 2 * (s * l * (7 / 8)) ≤ l * l := by nlinarith
    have h9 : s * (7 / 4) ≤ l := by
      have : l * (s * (7 / 4)) ≤ l * l := by nlinarith
      exact le_of_mul_le_mul_left this hl0
    linarith
  exact hle.trans ((hR u hut).trans (le_max_left _ _))

/-! ### Cones -/

/-- The open cone with vertex `0` around the unit vector `u`, of opening `ε` in direction. -/
def dirCone (u : Euc d) (ε : ℝ) : Set (Euc d) := {x | x ≠ 0 ∧ ‖dir x - u‖ < ε}

lemma measurableSet_dirCone (u : Euc d) (ε : ℝ) : MeasurableSet (dirCone u ε) := by
  have h1 : MeasurableSet {x : Euc d | x ≠ 0} := (measurableSet_singleton 0).compl
  have h2 : MeasurableSet {x : Euc d | ‖dir x - u‖ < ε} :=
    measurableSet_lt ((measurable_dir.sub_const u).norm) measurable_const
  exact h1.inter h2

/-- **T1 Lemma 3.2(i)** for `M_h`: infinite mass on every open cone with vertex `0`; other vertices are covered by `RichDirections`. -/
def ConeInfiniteMass (M : Measure (Euc d)) : Prop := ∀ u : Euc d, ‖u‖ = 1 → ∀ ε > (0 : ℝ), M (dirCone u ε) = ⊤

/-- A countable dense subset of the unit sphere. -/
lemma exists_countable_dense_sphere :
    ∃ D : Set (Euc d), D.Countable ∧ D ⊆ sphere 0 1 ∧ sphere (0 : Euc d) 1 ⊆ closure D := by
  obtain ⟨t, h1, h2, h3⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (sphere (0 : Euc d) 1)).exists_countable_dense_subset
  exact ⟨t, h2, h1, h3⟩

/-- The countable family of the cones of `goodSet`. -/
noncomputable def denseSphere (d : ℕ) : Set (Euc d) := (exists_countable_dense_sphere (d := d)).choose

lemma denseSphere_countable : (denseSphere d).Countable := (exists_countable_dense_sphere (d := d)).choose_spec.1

lemma denseSphere_dense : sphere (0 : Euc d) 1 ⊆ closure (denseSphere d) := (exists_countable_dense_sphere (d := d)).choose_spec.2.2

/-! ### The good set -/

/-- Pairs of distinct points at the same distance from `0`. -/
def tiePairs (d : ℕ) : Set (Euc d × Euc d) := {p | ‖p.1‖ = ‖p.2‖ ∧ p.1 ≠ p.2}

lemma measurableSet_tiePairs : MeasurableSet (tiePairs d) :=
  (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter (isClosed_diagonal.measurableSet.compl)

/-- The number of pairs of `tiePairs`, on finite configurations. -/
noncomputable def tieCount (N : Config (Euc d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, (tiePairs d).indicator 1 (x, y) ∂finPart N ∂finPart N

lemma measurable_tieCount : Measurable (tieCount : Config (Euc d) → ℝ≥0∞) := by
  have hg : Measurable fun p : Euc d × Euc d => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) p :=
    measurable_one.indicator measurableSet_tiePairs
  have hin : Measurable fun p : Euc d × Config (Euc d) => ∫⁻ y, (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (p.1, y) ∂finPart p.2 :=
    measurable_lintegral_finPart_param (F := fun x y _ => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, y))
      (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  exact measurable_lintegral_finPart hin

/-- `∑_x N{x}²`, on finite configurations. For a finite sum of Dirac masses, it equals the total mass iff the points are distinct. -/
noncomputable def diagCount (N : Config (Euc d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, (diagonal (Euc d)).indicator 1 (x, y) ∂finPart N ∂finPart N

lemma measurable_diagCount : Measurable (diagCount : Config (Euc d) → ℝ≥0∞) := by
  have hD : MeasurableSet (diagonal (Euc d)) := isClosed_diagonal.measurableSet
  have hg : Measurable fun p : Euc d × Euc d => (diagonal (Euc d)).indicator (1 : Euc d × Euc d → ℝ≥0∞) p :=
    measurable_one.indicator hD
  have hin : Measurable fun p : Euc d × Config (Euc d) => ∫⁻ y, (diagonal (Euc d)).indicator (1 : Euc d × Euc d → ℝ≥0∞) (p.1, y) ∂finPart p.2 :=
    measurable_lintegral_finPart_param (F := fun x y _ => (diagonal (Euc d)).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, y))
      (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  exact measurable_lintegral_finPart hin

/-- The double integral against a finite sum of Dirac masses. -/
lemma lintegral_lintegral_sum_dirac {n : ℕ} (z : Fin n → Euc d) {g : Euc d × Euc d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, g (x, y) ∂(∑ k, Measure.dirac (z k) : Config (Euc d)) ∂(∑ k, Measure.dirac (z k) : Config (Euc d)) =
      ∑ i, ∑ j, g (z i, z j) := by
  have hin : ∀ a, Measurable fun b => g (a, b) := fun a => hg.comp measurable_prodMk_left
  have hval : ∀ a, ∫⁻ y, g (a, y) ∂(∑ k, Measure.dirac (z k) : Config (Euc d)) = ∑ j, g (a, z j) := fun a => by
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun j _ => lintegral_dirac' _ (hin a)
  simp_rw [hval]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine lintegral_dirac' _ (Finset.measurable_sum _ fun j _ => hg.comp (measurable_id.prodMk measurable_const))

/-- **The good configurations**, by countably many conditions on counts. -/
def goodSet (d : ℕ) : Set (Config (Euc d)) :=
  {N | (∀ R : ℕ, NatGood (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d))) ∧
    (∀ q ∈ denseSphere d, ∀ j : ℕ, N (dirCone q (1 / ((j : ℝ) + 1))) = ⊤) ∧
    (∀ R : ℕ, tieCount (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) = 0) ∧
    ∀ R : ℕ, diagCount (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) = N (closedBall 0 (R : ℝ))}

theorem measurableSet_goodSet : MeasurableSet (goodSet d) := by
  have h1 : MeasurableSet {N : Config (Euc d) | ∀ R : ℕ, NatGood (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun R =>
      (measurable_config_restrict measurableSet_closedBall) measurableSet_natGood
  have h2 : MeasurableSet {N : Config (Euc d) | ∀ q ∈ denseSphere d, ∀ j : ℕ, N (dirCone q (1 / ((j : ℝ) + 1))) = ⊤} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.biInter denseSphere_countable fun q _ => MeasurableSet.iInter fun j => ?_
    exact Measure.measurable_coe (measurableSet_dirCone _ _) (measurableSet_singleton ⊤)
  have h3 : MeasurableSet {N : Config (Euc d) | ∀ R : ℕ, tieCount (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) = 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun R =>
      (measurable_tieCount.comp (measurable_config_restrict measurableSet_closedBall)) (measurableSet_singleton 0)
  have h4 : MeasurableSet {N : Config (Euc d) | ∀ R : ℕ, diagCount (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) = N (closedBall 0 (R : ℝ))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun R => measurableSet_eq_fun ?_ (Measure.measurable_coe measurableSet_closedBall)
    exact measurable_diagCount.comp (measurable_config_restrict measurableSet_closedBall)
  exact h1.inter (h2.inter (h3.inter h4))

variable {N : Config (Euc d)}

lemma restrict_isPointMeasure (h : N ∈ goodSet d) (R : ℕ) : IsPointMeasure (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) :=
  isPointMeasure_of_natGood (h.1 R)

/-- On `goodSet`, the nuclei are locally finite. -/
lemma locFin_of_mem_goodSet (h : N ∈ goodSet d) : LocFin (nuclei N) := fun R => by
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact (finite_nuclei_inter (restrict_isPointMeasure h n)).subset
    (inter_subset_inter_right _ (closedBall_subset_closedBall hn))

/-- On `goodSet`, balls have finite mass. -/
lemma measure_closedBall_ne_top_of_mem (h : N ∈ goodSet d) (R : ℕ) : N (closedBall 0 (R : ℝ)) ≠ ⊤ := by
  obtain ⟨k, hk⟩ := (h.1 R).1
  rw [Measure.restrict_apply_univ] at hk
  rw [hk]
  exact ENNReal.natCast_ne_top k

/-- On `goodSet`, every cone has nuclei arbitrarily far out. -/
lemma exists_far_atom (h : N ∈ goodSet d) {q : Euc d} (hq : q ∈ denseSphere d) (j R : ℕ) :
    ∃ x ∈ dirCone q (1 / ((j : ℝ) + 1)), (R : ℝ) < ‖x‖ ∧ N {x} ≠ 0 := by
  classical
  set C := dirCone q (1 / ((j : ℝ) + 1)) with hC
  have hCm : MeasurableSet C := measurableSet_dirCone _ _
  have htop : N C = ⊤ := h.2.1 q hq j
  have hne : N (C \ closedBall 0 (R : ℝ)) ≠ 0 := by
    intro h0
    have hle : N C ≤ N (C \ closedBall 0 (R : ℝ)) + N (closedBall 0 (R : ℝ)) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_cases hxb : x ∈ closedBall (0 : Euc d) (R : ℝ)
      · exact Or.inr hxb
      · exact Or.inl ⟨hx, hxb⟩
    rw [h0, zero_add, htop] at hle
    exact measure_closedBall_ne_top_of_mem h R (top_le_iff.1 hle)
  -- one annulus carries positive mass
  have hunion : C \ closedBall 0 (R : ℝ) ⊆ ⋃ k : ℕ, (C \ closedBall 0 (R : ℝ)) ∩ closedBall 0 (k : ℝ) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.2 ⟨k, hx, by simpa using hk⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N ((C \ closedBall 0 (R : ℝ)) ∩ closedBall 0 (k : ℝ)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (measure_mono_null hunion (measure_iUnion_null hcon))
  obtain ⟨x, hx, hxN⟩ := exists_atom_of_ne_zero (restrict_isPointMeasure h k) inter_subset_right
    ((hCm.diff measurableSet_closedBall).inter measurableSet_closedBall) hk
  refine ⟨x, hx.1.1, ?_, hxN⟩
  have := hx.1.2
  simpa using this

/-- **On `goodSet`, every direction is rich** (T1 Lemma 3.C(a), Lemma 3.2(ii)). -/
theorem richDirections_of_mem_goodSet (h : N ∈ goodSet d) : RichDirections (nuclei N) := by
  intro v u hu ε hε
  -- a cone of the countable family near `u`
  have hu' : u ∈ closure (denseSphere d) := denseSphere_dense (by simpa using hu)
  obtain ⟨q, hq, hqu⟩ := Metric.mem_closure_iff.1 hu' (ε / 4) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨R, hR⟩ := exists_nat_ge (‖v‖ + 8 * ‖v‖ / ε + 1)
  obtain ⟨x, hx, hxR, hxN⟩ := exists_far_atom h hq j R
  have hxv : ‖v‖ + 1 < ‖x‖ := by
    have : 0 ≤ 8 * ‖v‖ / ε := by positivity
    linarith
  have hne : x ≠ v := fun e => by
    rw [e] at hxv
    linarith
  refine ⟨x, hxN, hne, ?_⟩
  have hx0 : x ≠ 0 := hx.1
  have hdir : ‖dir (x - v) - dir x‖ ≤ ε / 4 := by
    refine (norm_dir_sub_dir_le (sub_ne_zero.2 hne) hx0).trans ?_
    have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [div_le_iff₀ hx0']
    have h1 : ‖x - v - x‖ = ‖v‖ := by simp
    rw [h1]
    have h2 : 8 * ‖v‖ / ε ≤ ‖x‖ := by linarith [norm_nonneg v]
    rw [div_le_iff₀ hε] at h2
    linarith
  have h3 : ‖dir x - q‖ < ε / 4 := hx.2.trans hj
  have h4 : ‖q - u‖ < ε / 4 := by
    rw [← dist_eq_norm, dist_comm]
    exact hqu
  have e : dir (x - v) - u = (dir (x - v) - dir x) + (dir x - q) + (q - u) := by abel
  rw [e]
  calc _ ≤ ‖dir (x - v) - dir x + (dir x - q)‖ + ‖q - u‖ := norm_add_le _ _
    _ ≤ ‖dir (x - v) - dir x‖ + ‖dir x - q‖ + ‖q - u‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

/-- Two atoms at the same distance from `0` are excluded on `goodSet`. -/
lemma eq_of_norm_eq_of_mem_goodSet (h : N ∈ goodSet d) {x y : Euc d} (hx : x ∈ nuclei N) (hy : y ∈ nuclei N) (hxy : ‖x‖ = ‖y‖) : x = y := by
  by_contra hne
  obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
  have hxR : x ∈ closedBall (0 : Euc d) (R : ℝ) := by simpa using hR
  have hyR : y ∈ closedBall (0 : Euc d) (R : ℝ) := by simpa [← hxy] using hR
  obtain ⟨n, z, hz⟩ := restrict_isPointMeasure h R
  have hfin : (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) univ ≠ ⊤ := by
    rw [hz]
    simp [Measure.finsetSum_apply]
  have hzero := h.2.2.1 R
  rw [tieCount, finPart_of_ne_top hfin, hz] at hzero
  have hatom : ∀ a ∈ closedBall (0 : Euc d) (R : ℝ), N {a} ≠ 0 → ∃ i, z i = a := by
    intro a ha hne0
    by_contra hcon
    push Not at hcon
    apply hne0
    have hres : (N.restrict (closedBall 0 (R : ℝ))) {a} = N {a} := by
      rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2 (singleton_subset_iff.2 ha)]
    rw [← hres, hz, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    have : z i ∉ ({a} : Set (Euc d)) := fun hi => hcon i hi
    simp [this]
  obtain ⟨i, rfl⟩ := hatom x hxR hx
  obtain ⟨j, rfl⟩ := hatom y hyR hy
  have hg : Measurable fun p : Euc d × Euc d => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) p :=
    measurable_one.indicator measurableSet_tiePairs
  have hin : ∀ a, Measurable fun b => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (a, b) := fun a =>
    hg.comp measurable_prodMk_left
  rw [lintegral_finsetSum_measure] at hzero
  have hterm := (Finset.sum_eq_zero_iff.1 hzero) i (Finset.mem_univ i)
  have hout : Measurable fun a => ∫⁻ b, (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (a, b) ∂(∑ k, Measure.dirac (z k) : Config (Euc d)) := by
    simp_rw [lintegral_finsetSum_measure]
    refine Finset.measurable_sum _ fun k _ => ?_
    simp_rw [lintegral_dirac' _ (hin _)]
    exact hg.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_dirac' _ hout, lintegral_finsetSum_measure] at hterm
  have hterm' := (Finset.sum_eq_zero_iff.1 hterm) j (Finset.mem_univ j)
  rw [lintegral_dirac' _ (hin _)] at hterm'
  have hmem : (z i, z j) ∈ tiePairs d := ⟨hxy, hne⟩
  simp [hmem] at hterm'

/-- **On `goodSet`, the nuclei are good** (T1 Lemma 3.2 (iii)–(v), through Lemma 3.C). -/
theorem isGoodNuclei_of_mem_goodSet (hd : 1 ≤ d) (h : N ∈ goodSet d) : IsGoodNuclei (nuclei N) := by
  have hloc := locFin_of_mem_goodSet h
  have hrich := richDirections_of_mem_goodSet h
  have hb := isBounded_voronoiCell_of_rich hrich
  refine ⟨hloc, fun v _ => hb v, fun v hv => voronoiPi_ne_zero hloc hd hv (hb v), fun v hv => voronoiPi_ne_top hloc hv (hb v), ?_⟩
  have hne : (nuclei N).Nonempty := by
    obtain ⟨u, hu⟩ : ∃ u : Euc d, ‖u‖ = 1 := by
      let i₀ : Fin d := ⟨0, hd⟩
      exact ⟨EuclideanSpace.single i₀ 1, by simp⟩
    obtain ⟨p, hp, -⟩ := hrich 0 u hu 1 one_pos
    exact ⟨p, hp⟩
  obtain ⟨o, ho, ho0⟩ := exists_mem_voronoiCell hloc hne 0
  refine ⟨o, ⟨ho, ho0⟩, fun o' ho' => ?_⟩
  have h1 : ‖(0 : Euc d) - o‖ ≤ ‖(0 : Euc d) - o'‖ := ho0 o' ho'.1
  have h2 : ‖(0 : Euc d) - o'‖ ≤ ‖(0 : Euc d) - o‖ := ho'.2 o ho
  simp only [zero_sub, norm_neg] at h1 h2
  exact eq_of_norm_eq_of_mem_goodSet h ho'.1 ho (le_antisymm h2 h1)

/-! ### The good set has full measure -/

/-- Under the finite law, the number of tied pairs vanishes if `M` does not charge spheres. -/
lemma ae_tieCount_eq_zero (M : Measure (Euc d)) [IsFiniteMeasure M] (hsph : ∀ r : ℝ, 0 < r → M (sphere 0 r) = 0) :
    ∀ᵐ N ∂finiteLaw M, tieCount (N : Config (Euc d)) = 0 := by
  have hg : Measurable fun p : Euc d × Euc d => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) p :=
    measurable_one.indicator measurableSet_tiePairs
  have hFm : Measurable fun p : Euc d × Euc d × Config (Euc d) =>
      (fun x y (_ : Config (Euc d)) => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, y)) p.1 p.2.1 p.2.2 :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hd0 : ∀ x (_ : Config (Euc d)), (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, x) = 0 := fun x _ =>
    indicator_of_notMem (fun hm => hm.2 rfl) _
  have hmecke := lintegral_mecke_two M (F := fun x y _ => (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, y)) hFm hd0
  simp only [lintegral_const, measure_univ, mul_one] at hmecke
  have hzero : ∫⁻ x, ∫⁻ y, (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, y) ∂M ∂M = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
    show ∫⁻ y, (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, y) ∂M = 0
    have hsec : ∀ y, (tiePairs d).indicator (1 : Euc d × Euc d → ℝ≥0∞) (x, y) ≤
        (sphere (0 : Euc d) ‖x‖ \ {x}).indicator 1 y := by
      intro y
      by_cases hy : (x, y) ∈ tiePairs d
      · have hy' : y ∈ sphere (0 : Euc d) ‖x‖ \ {x} := ⟨by simpa using hy.1.symm, fun e => hy.2 e.symm⟩
        rw [indicator_of_mem hy, indicator_of_mem hy']
        simp
      · rw [indicator_of_notMem hy]
        exact bot_le
    refine le_antisymm ((lintegral_mono hsec).trans ?_) bot_le
    rw [lintegral_indicator_one ((isClosed_sphere.measurableSet).diff (measurableSet_singleton x))]
    by_cases hx : x = 0
    · have : sphere (0 : Euc d) ‖x‖ \ {x} = ∅ := by
        ext y
        simp [hx]
      rw [this, measure_empty]
    · exact (measure_mono_null sdiff_subset (hsph ‖x‖ (norm_pos_iff.2 hx))).le
  rw [hzero] at hmecke
  have hmeas := measurable_tieCount (d := d)
  have hint : ∫⁻ N, tieCount (N : Config (Euc d)) ∂finiteLaw M = 0 := by
    rw [← hmecke]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_finiteLaw_univ_ne_top M] with N hN
    simp only [tieCount, finPart_of_ne_top hN]
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 hint] with N hN using hN

/-- For a finite sum of distinct Dirac masses, `∑_x N{x}²` is the total mass. -/
lemma diagCount_eq_of_singleton_le_one {N₀ : Config (Euc d)} (hpt : IsPointMeasure N₀) (hle : ∀ x, N₀ {x} ≤ 1) : diagCount N₀ = N₀ univ := by
  classical
  obtain ⟨n, z, rfl⟩ := hpt
  have hfin : (∑ i, Measure.dirac (z i) : Config (Euc d)) univ ≠ ⊤ := by simp [Measure.finsetSum_apply]
  have hg : Measurable fun p : Euc d × Euc d => (diagonal (Euc d)).indicator (1 : Euc d × Euc d → ℝ≥0∞) p :=
    measurable_one.indicator isClosed_diagonal.measurableSet
  rw [diagCount, finPart_of_ne_top hfin, lintegral_lintegral_sum_dirac z hg, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (∑ j, Measure.dirac (z j) : Config (Euc d)) {z i} = ∑ j, (diagonal (Euc d)).indicator (1 : Euc d × Euc d → ℝ≥0∞) (z i, z j) := by
    rw [Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hj : z j = z i
    · simp [hj]
    · have : (z i, z j) ∉ diagonal (Euc d) := fun h => hj (Eq.symm h)
      simp [this, hj]
  rw [← h1, show (Measure.dirac (z i) : Measure (Euc d)) univ = 1 by simp]
  refine le_antisymm (hle (z i)) ?_
  rw [Measure.finsetSum_apply]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

/-- **T1 Lemma 3.2, at one intensity**: `goodSet` has full measure. -/
theorem pppLaw_goodSet_compl (M : Measure (Euc d)) [IsLocallyFiniteMeasure M] (hcone : ConeInfiniteMass M)
    (hsph : ∀ r : ℝ, 0 < r → M (sphere 0 r) = 0) (hdiff : ∀ x, M {x} = 0) : pppLaw M (goodSet d)ᶜ = 0 := by
  have hL : IsPoissonLaw M (pppLaw M) := isPoissonLaw_pppLaw M
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  have hnat : ∀ᵐ N ∂pppLaw M, ∀ R : ℕ, NatGood (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) := by
    refine ae_all_iff.2 fun R => ?_
    have hA : M (closedBall 0 (R : ℝ)) ≠ ⊤ := measure_closedBall_ne_top _ _
    have hF : IsFiniteMeasure (M.restrict (closedBall 0 (R : ℝ))) := ⟨by rw [Measure.restrict_apply_univ]; exact hA.lt_top⟩
    have hlaw := (hL.restrict (measurableSet_closedBall (x := (0 : Euc d)) (ε := (R : ℝ)))).eq_finiteLaw
    have hg := ae_finiteLaw_natGood (M.restrict (closedBall 0 (R : ℝ)))
    rw [← hlaw] at hg
    exact ae_of_ae_map (measurable_config_restrict measurableSet_closedBall).aemeasurable hg
  have hcones : ∀ᵐ N ∂pppLaw M, ∀ q ∈ denseSphere d, ∀ j : ℕ, N (dirCone q (1 / ((j : ℝ) + 1))) = ⊤ := by
    refine (ae_ball_iff denseSphere_countable).2 fun q hq => ae_all_iff.2 fun j => ?_
    have hqs : ‖q‖ = 1 := by
      have := (exists_countable_dense_sphere (d := d)).choose_spec.2.1 hq
      simpa using this
    exact hL.ae_eq_top (measurableSet_dirCone _ _) (hcone q hqs _ (by positivity))
  have hties : ∀ᵐ N ∂pppLaw M, ∀ R : ℕ, tieCount (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) = 0 := by
    refine ae_all_iff.2 fun R => ?_
    have hA : M (closedBall 0 (R : ℝ)) ≠ ⊤ := measure_closedBall_ne_top _ _
    have hF : IsFiniteMeasure (M.restrict (closedBall 0 (R : ℝ))) := ⟨by rw [Measure.restrict_apply_univ]; exact hA.lt_top⟩
    have hlaw := (hL.restrict (measurableSet_closedBall (x := (0 : Euc d)) (ε := (R : ℝ)))).eq_finiteLaw
    have hsph' : ∀ r : ℝ, 0 < r → M.restrict (closedBall 0 (R : ℝ)) (sphere 0 r) = 0 := fun r hr => by
      rw [Measure.restrict_apply isClosed_sphere.measurableSet]
      exact measure_mono_null inter_subset_left (hsph r hr)
    have hg := ae_tieCount_eq_zero (M.restrict (closedBall 0 (R : ℝ))) hsph'
    rw [← hlaw] at hg
    exact ae_of_ae_map (measurable_config_restrict measurableSet_closedBall).aemeasurable hg
  have hsimple : ∀ᵐ N ∂pppLaw M, ∀ R : ℕ, diagCount (N.restrict (closedBall 0 (R : ℝ)) : Config (Euc d)) = N (closedBall 0 (R : ℝ)) := by
    refine ae_all_iff.2 fun R => ?_
    have hA : M (closedBall 0 (R : ℝ)) ≠ ⊤ := measure_closedBall_ne_top _ _
    have hF : IsFiniteMeasure (M.restrict (closedBall 0 (R : ℝ))) := ⟨by rw [Measure.restrict_apply_univ]; exact hA.lt_top⟩
    have hlaw := (hL.restrict (measurableSet_closedBall (x := (0 : Euc d)) (ε := (R : ℝ)))).eq_finiteLaw
    have hdiff' : ∀ x, M.restrict (closedBall 0 (R : ℝ)) {x} = 0 := fun x => by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null inter_subset_left (hdiff x)
    have hg := (ae_finiteLaw_isPointMeasure (M.restrict (closedBall 0 (R : ℝ)))).and
      (ae_finiteLaw_singleton_le_one isClosed_diagonal.measurableSet (M.restrict (closedBall 0 (R : ℝ))) hdiff')
    have hg' : ∀ᵐ N₀ ∂finiteLaw (M.restrict (closedBall 0 (R : ℝ))), diagCount (N₀ : Config (Euc d)) = N₀ univ := by
      filter_upwards [hg] with N₀ hN₀
      exact diagCount_eq_of_singleton_le_one hN₀.1 hN₀.2
    rw [← hlaw] at hg'
    have := ae_of_ae_map (measurable_config_restrict measurableSet_closedBall).aemeasurable hg'
    filter_upwards [this] with N hN
    rw [hN, Measure.restrict_apply_univ]
  filter_upwards [hnat, hcones, hties, hsimple] with N h1 h2 h3 h4 hcon
  exact hcon ⟨h1, h2, h3, h4⟩

/-- **T1 Lemma 3.2, for all intensities at once.** -/
theorem pppLaw_smul_goodSet_compl (hd : 1 ≤ d) {M ν : Measure (Euc d)} (h : IsMassBounded M ν) (hcone : ConeInfiniteMass M) {c : ℝ} (hc : 0 < c) :
    pppLaw (ENNReal.ofReal c • M) (goodSet d)ᶜ = 0 := by
  have hLF := h.locallyFinite_left
  have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hsmul : IsLocallyFiniteMeasure (ENNReal.ofReal c • M) := by
    have : ENNReal.ofReal c • M = (Real.toNNReal c) • M := by
      ext s _
      rfl
    rw [this]
    infer_instance
  refine pppLaw_goodSet_compl _ (fun u hu ε hε => ?_) (fun r hr => ?_) fun x => ?_
  · rw [Measure.smul_apply, hcone u hu ε hε, smul_eq_mul, ENNReal.mul_top hc']
  · rw [Measure.smul_apply, (h.sphere 0 r hr).1, smul_zero]
  · obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    obtain ⟨C, c, hC, -, hb⟩ := h.bounds R
    have hxR : x ∈ closedBall (0 : Euc d) (R : ℝ) := by simpa using hR
    have hsmall : M {x} = 0 := by
      have hθ : 0 < (d : ℝ) - 3 / 4 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) bot_le
      intro η hη _
      -- `M {x} ≤ C r^θ` for all small `r`
      have hlim : Tendsto (fun r : ℝ => C * r ^ ((d : ℝ) - 3 / 4)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => r ^ ((d : ℝ) - 3 / 4)) (𝓝[>] 0) (𝓝 0) := by
          have := (Real.continuousAt_rpow_const 0 ((d : ℝ) - 3 / 4) (Or.inr hθ.le)).tendsto
          rw [Real.zero_rpow hθ.ne'] at this
          exact this.mono_left nhdsWithin_le_nhds
        simpa using h1.const_mul C
      have hev₁ := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < η from by exact_mod_cast hη))
      have hev₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
      obtain ⟨r, hr, hr0, hr1⟩ := (hev₁.and hev₂).exists
      have h2 : M {x} ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 3 / 4)) :=
        (measure_mono (singleton_subset_iff.2 (mem_ball_self hr0))).trans (le_self_add.trans (hb x hxR r hr0 hr1.le).1)
      simp only [zero_add]
      refine h2.trans ?_
      rw [show (η : ℝ≥0∞) = ENNReal.ofReal η from by simp]
      exact ENNReal.ofReal_le_ofReal hr.le
    rw [Measure.smul_apply, hsmall, smul_zero]

end GMCTilings.Voronoi
