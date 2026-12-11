import GMCTilings.Environment.Translation

/-!
# T5 Lemma 6.4 (6.11) and Lemma 6.N: the exterior cutoff and the exterior determination of the local data

* `exists_kRadE_le_of_cone` (**(6.11)**): for a locally finite configuration with infinite mass in the cones of `goodSet`, the `k`-th
  neighbour radius of `z` is at most `‖z‖ - c` once `‖z‖` is large;
* `extPart R p = (ν|_{U_R}, 𝒫|_{U_R})`, the exterior part of an environment;
* `cutN R k N z = clamp(‖z‖ - R - 1 - R_k^N(z))`, the cutoff `χ_R` of Lemma 6.N computed from the exterior points; it is continuous
  (`continuous_cutN`), takes values in `[0, 1]`, and equals `1` off a bounded set (`exists_cutN_eq_one`);
* `locs_shiftEnv_extPart` (**Lemma 6.N(iii)**): where `χ_R > 0`, the local data at `z` of `p` and of its exterior part agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-! ### (6.11) -/

lemma norm_smul_sub_le_of_dir {v y : Euc d} (hv : ‖v‖ = 1) (hy : y ≠ 0) {t : ℝ} (ht : ‖y‖ ≤ t) :
    ‖t • v - y‖ ≤ t - ‖y‖ + ‖y‖ * ‖v - dir y‖ := by
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hy' : ‖y‖ • dir y = y := by simp [dir, smul_smul, mul_inv_cancel₀ hy0]
  have e : t • v - y = (t - ‖y‖) • v + ‖y‖ • (v - dir y) := by
    rw [smul_sub, hy', sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, hv, Real.norm_of_nonneg (sub_nonneg.2 ht), Real.norm_of_nonneg (norm_nonneg _), mul_one]

/-- One cone of `goodSet` gives the bound for the directions near its axis. -/
lemma exists_kRadE_le_of_cone_one {N : Config (Euc d)} (hN : LocFinite N) {q : Euc d}
    (hq : N (dirCone q (1 / 4)) = ⊤) (k : ℕ) (c : ℝ) :
    ∃ ρ : ℝ, ∀ v : Euc d, ‖v‖ = 1 → ‖v - q‖ < 1 / 4 → ∀ t : ℝ, ρ ≤ t → kRadE k N (t • v) ≤ ENNReal.ofReal (t - c) := by
  set c' := max c 0 with hc'
  set A := dirCone q (1 / 4) ∩ (closedBall (0 : Euc d) (2 * c'))ᶜ with hA
  have hAm : MeasurableSet A := (measurableSet_dirCone _ _).inter measurableSet_closedBall.compl
  have hAtop : N A = ⊤ := by
    have h1 : N (dirCone q (1 / 4)) ≤ N A + N (closedBall (0 : Euc d) (2 * c')) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_cases hx' : x ∈ closedBall (0 : Euc d) (2 * c')
      · exact Or.inr hx'
      · exact Or.inl ⟨hx, hx'⟩
    rw [hq] at h1
    by_contra hne
    exact (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, lt_top_iff_ne_top.2 (hN.closedBall_ne_top _ _)⟩).ne
      (top_le_iff.1 h1)
  have ht : Tendsto (fun n : ℕ => N (A ∩ closedBall (0 : Euc d) (n : ℝ))) atTop (𝓝 (N A)) := by
    have hU : ⋃ n : ℕ, A ∩ closedBall (0 : Euc d) (n : ℝ) = A := by rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
    have hmono : Monotone fun n : ℕ => A ∩ closedBall (0 : Euc d) (n : ℝ) := fun m n hmn =>
      inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast hmn))
    have := tendsto_measure_iUnion_atTop (μ := N) hmono
    rwa [hU] at this
  rw [hAtop] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (ENNReal.natCast_lt_top k))).exists
  refine ⟨max n c', fun v hv hvq t hρ => ?_⟩
  have hnt : (n : ℝ) ≤ t := (le_max_left _ _).trans hρ
  have hct : c' ≤ t := (le_max_right _ _).trans hρ
  have hsub : A ∩ closedBall (0 : Euc d) (n : ℝ) ⊆ closedBall (t • v) (t - c) := by
    rintro y ⟨⟨⟨hy0, hyq⟩, hyc⟩, hyn⟩
    have hyn' : ‖y‖ ≤ n := by simpa using hyn
    have hyc' : 2 * c' < ‖y‖ := by simpa using hyc
    have hdir : ‖v - dir y‖ < 1 / 2 := by
      calc ‖v - dir y‖ ≤ ‖v - q‖ + ‖q - dir y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add hvq (by rw [norm_sub_rev]; exact hyq)
        _ = 1 / 2 := by norm_num
    have h1 := norm_smul_sub_le_of_dir hv hy0 (hyn'.trans hnt)
    have h2 : ‖y‖ * ‖v - dir y‖ ≤ ‖y‖ * (1 / 2) := mul_le_mul_of_nonneg_left hdir.le (norm_nonneg _)
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    have : c ≤ c' := le_max_left _ _
    linarith
  have hk : (k : ℝ≥0∞) ≤ locPart N (closedBall (t • v) (t - c)) := by
    rw [hN.locPart_eq]
    exact hn.le.trans (measure_mono hsub)
  have hc0 : 0 ≤ t - c := by
    have : c ≤ c' := le_max_left _ _
    linarith
  exact kRadE_le_of_le_locPart hc0 hk

/-- **T5 Lemma 6.4, (6.11).** For a locally finite configuration with infinite mass in the cones of `goodSet`, the `k`-th neighbour
radius of `z` is at most `‖z‖ - c` once `‖z‖` is large. -/
theorem exists_kRadE_le_of_cone {N : Config (Euc d)} (hN : LocFinite N)
    (hcone : ∀ q ∈ denseSphere d, ∀ j : ℕ, N (dirCone q (1 / ((j : ℝ) + 1))) = ⊤) (k : ℕ) (c : ℝ) :
    ∃ M : ℝ, ∀ z : Euc d, M ≤ ‖z‖ → kRadE k N z ≤ ENNReal.ofReal (‖z‖ - c) := by
  have hq : ∀ q : denseSphere d, ∃ ρ : ℝ, ∀ v : Euc d, ‖v‖ = 1 → ‖v - q.1‖ < 1 / 4 → ∀ t : ℝ, ρ ≤ t →
      kRadE k N (t • v) ≤ ENNReal.ofReal (t - c) := by
    intro q
    have h := hcone q.1 q.2 3
    norm_num at h
    exact exists_kRadE_le_of_cone_one hN (by norm_num; exact h) k c
  choose ρ hρ using hq
  have hcov : sphere (0 : Euc d) 1 ⊆ ⋃ q : denseSphere d, ball q.1 (1 / 4) := by
    intro v hv
    obtain ⟨q, hq, hvq⟩ := Metric.mem_closure_iff.1 (denseSphere_dense hv) (1 / 4) (by norm_num)
    exact mem_iUnion.2 ⟨⟨q, hq⟩, mem_ball.2 hvq⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : Euc d) 1).elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  refine ⟨1 + ∑ q ∈ s, |ρ q|, fun z hz => ?_⟩
  have hsum : 0 ≤ ∑ q ∈ s, |ρ q| := Finset.sum_nonneg fun q _ => abs_nonneg _
  have hz0 : 0 < ‖z‖ := by linarith
  have hv : ‖dir z‖ = 1 := by
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
  obtain ⟨q, hqs, hvq⟩ := mem_iUnion₂.1 (hs (mem_sphere_zero_iff_norm.2 hv))
  have hρq : ρ q ≤ ‖z‖ := by
    have h1 : |ρ q| ≤ ∑ q ∈ s, |ρ q| := Finset.single_le_sum (f := fun q => |ρ q|) (fun q _ => abs_nonneg _) hqs
    linarith [le_abs_self (ρ q)]
  have h := hρ q (dir z) hv (by rw [← dist_eq_norm]; exact hvq) ‖z‖ hρq
  have hz : ‖z‖ • dir z = z := by simp [dir, smul_smul, mul_inv_cancel₀ hz0.ne']
  rwa [hz] at h

/-! ### The exterior part and the cutoff -/

/-- **The exterior part** `(ν|_{U_R}, 𝒫|_{U_R})` of an environment. -/
noncomputable def extPart (R : ℕ) (p : EnvPair d) : EnvPair d :=
  (p.1.restrict (exteriorSet R), p.2.restrict (exteriorSet R))

lemma measurableSet_exteriorSet (R : ℕ) : MeasurableSet (exteriorSet R : Set (Euc d)) :=
  measurableSet_closedBall.compl

lemma measurable_restrict_exterior (R : ℕ) :
    Measurable fun μ : Measure (Euc d) => μ.restrict (exteriorSet R) :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simp_rw [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter (measurableSet_exteriorSet R))

lemma measurable_extPart (R : ℕ) : Measurable (extPart (d := d) R) :=
  ((measurable_restrict_exterior R).comp measurable_fst).prodMk ((measurable_restrict_exterior R).comp measurable_snd)

lemma regPair_extPart {p : EnvPair d} (hp : RegPair p) {R : ℕ} (hte : p.2 (exteriorSet R) = ⊤) : RegPair (extPart R p) :=
  ⟨hp.1.restrict _, hp.2.1.restrict _, fun x => (Measure.restrict_apply_le _ _).trans (hp.2.2.1 x), by
    show p.2.restrict (exteriorSet R) univ = ⊤
    rw [Measure.restrict_apply_univ, hte]⟩

/-- A locally finite configuration of infinite mass has infinite mass outside every ball. -/
lemma measure_exteriorSet_eq_top {N : Config (Euc d)} (hN : LocFinite N) (htop : N univ = ⊤) (R : ℕ) :
    N (exteriorSet R) = ⊤ := by
  by_contra hne
  have h1 : N univ ≤ N (closedBall 0 (R : ℝ)) + N (exteriorSet R) := by
    rw [show (exteriorSet R : Set (Euc d)) = (closedBall (0 : Euc d) (R : ℝ))ᶜ from rfl,
      ← measure_union disjoint_compl_right measurableSet_closedBall.compl, union_compl_self]
  rw [htop] at h1
  exact (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hN R), lt_top_iff_ne_top.2 hne⟩).ne (top_le_iff.1 h1)

/-- **The cutoff** `χ_R(z) = clamp(‖z‖ - R - 1 - R_k(z))` of T5 Lemma 6.N, computed from a configuration. -/
noncomputable def cutN (R k : ℕ) (N : Config (Euc d)) (z : Euc d) : ℝ :=
  max 0 (min 1 (‖z‖ - R - 1 - (kRadE k N z).toReal))

lemma cutN_nonneg (R k : ℕ) (N : Config (Euc d)) (z : Euc d) : 0 ≤ cutN R k N z := le_max_left _ _

lemma cutN_le_one (R k : ℕ) (N : Config (Euc d)) (z : Euc d) : cutN R k N z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma measurable_cutN (R k : ℕ) : Measurable fun p : Config (Euc d) × Euc d => cutN R k p.1 p.2 := by
  have h := measurable_kRadE (d := d) k
  unfold cutN
  exact measurable_const.max (measurable_const.min
    (((measurable_snd.norm.sub_const _).sub_const _).sub h.ennreal_toReal))

lemma lipschitzWith_toReal_kRadE {N : Config (Euc d)} (hN : LocFinite N) (htop : N univ = ⊤) (k : ℕ) :
    LipschitzWith 1 fun z => (kRadE k N z).toReal := by
  refine LipschitzWith.of_le_add fun z z' => ?_
  have h := kRadE_le_add k N z' z
  rw [dist_comm] at h
  have h1 := kRadE_lt_top hN htop k z'
  rw [← ENNReal.toReal_ofReal (dist_nonneg (x := z) (y := z')),
    ← ENNReal.toReal_add h1.ne ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.ne, ENNReal.ofReal_ne_top⟩) h

lemma continuous_cutN {N : Config (Euc d)} (hN : LocFinite N) (htop : N univ = ⊤) (R k : ℕ) : Continuous (cutN R k N) := by
  have h := (lipschitzWith_toReal_kRadE hN htop k).continuous
  unfold cutN
  exact continuous_const.max (continuous_const.min (((continuous_norm.sub continuous_const).sub continuous_const).sub h))

/-- Where the cutoff is positive, the `k`-th neighbour ball lies outside `B̄_{R+1}`. -/
lemma kRadE_lt_of_cutN_pos {N : Config (Euc d)} {R k : ℕ} {z : Euc d} (h : 0 < cutN R k N z) :
    (kRadE k N z).toReal < ‖z‖ - R - 1 := by
  by_contra hn
  have : ‖z‖ - R - 1 - (kRadE k N z).toReal ≤ 0 := by linarith [not_lt.1 hn]
  have h0 : cutN R k N z = 0 := max_eq_left ((min_le_right _ _).trans this)
  linarith

lemma closedBall_subset_exteriorSet_of_cutN_pos {N : Config (Euc d)} {R k : ℕ} {z : Euc d} (h : 0 < cutN R k N z) :
    closedBall z (kRadE k N z).toReal ⊆ exteriorSet R := by
  have h1 := kRadE_lt_of_cutN_pos h
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  have h2 := norm_sub_norm_le z y
  rw [norm_sub_rev] at hy
  show y ∉ closedBall (0 : Euc d) R
  rw [mem_closedBall, dist_zero_right, not_le]
  linarith

/-- **T5 Lemma 6.N(iii).** Where the cutoff computed from the exterior points is positive, the local data at `z` of an environment and
of its exterior part agree. -/
theorem locs_shiftEnv_extPart {p : EnvPair d} (hp : RegPair p) {R k : ℕ} (hk : 2 ≤ k) {z : Euc d}
    (hz : 0 < cutN R k (extPart R p).2 z) : locs k (shiftEnv z (extPart R p)) = locs k (shiftEnv z p) := by
  have hte := measure_exteriorSet_eq_top hp.2.1 hp.2.2.2 R
  have hpe := regPair_extPart hp hte
  set r := (kRadE k (extPart R p).2 z).toReal with hr
  have hsub := closedBall_subset_exteriorSet_of_cutN_pos hz
  have hbsub : ball z r ⊆ exteriorSet R := ball_subset_closedBall.trans hsub
  rw [shiftEnv_eq hpe.1 hpe.2.1, shiftEnv_eq hp.1 hp.2.1]
  funext j
  refine loc_simPair_eq_of_agree hpe hp hk z ?_ ?_ (Nat.lt_succ_iff.1 j.isLt)
  · show (p.1.restrict (exteriorSet R)).restrict (ball z r) = p.1.restrict (ball z r)
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hbsub]
  · show (p.2.restrict (exteriorSet R)).restrict (closedBall z r) = p.2.restrict (closedBall z r)
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 hsub]

/-- The cones of `goodSet` keep infinite mass outside a ball. -/
lemma cone_restrict_exterior {N : Config (Euc d)} (hN : N ∈ goodSet d) (hlf : LocFinite N) (R : ℕ) :
    ∀ q ∈ denseSphere d, ∀ j : ℕ, N.restrict (exteriorSet R) (dirCone q (1 / ((j : ℝ) + 1))) = ⊤ := by
  intro q hq j
  rw [Measure.restrict_apply (measurableSet_dirCone _ _)]
  have h1 : N (dirCone q (1 / ((j : ℝ) + 1))) ≤ N (dirCone q (1 / ((j : ℝ) + 1)) ∩ exteriorSet R) + N (closedBall 0 (R : ℝ)) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x hx
    by_cases hx' : x ∈ closedBall (0 : Euc d) (R : ℝ)
    · exact Or.inr hx'
    · exact Or.inl ⟨hx, hx'⟩
  rw [hN.2.1 q hq j] at h1
  by_contra hne
  exact (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, lt_top_iff_ne_top.2 (hlf R)⟩).ne (top_le_iff.1 h1)

/-- **The cutoff is `1` off a bounded set** (T5 Lemma 6.N(i), through (6.11)). -/
theorem exists_cutN_eq_one {N : Config (Euc d)} (hN : N ∈ goodSet d) (hlf : LocFinite N) (R k : ℕ) :
    ∃ M : ℝ, ∀ z : Euc d, M ≤ ‖z‖ → cutN R k (N.restrict (exteriorSet R)) z = 1 := by
  obtain ⟨M, hM⟩ := exists_kRadE_le_of_cone (hlf.restrict (exteriorSet R)) (cone_restrict_exterior hN hlf R) k ((R : ℝ) + 2)
  refine ⟨max M ((R : ℝ) + 2), fun z hz => ?_⟩
  have h1 := hM z ((le_max_left _ _).trans hz)
  have h2 : (R : ℝ) + 2 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have h3 : (kRadE k (N.restrict (exteriorSet R)) z).toReal ≤ ‖z‖ - ((R : ℝ) + 2) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  unfold cutN
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

end GMCTilings.Environment
