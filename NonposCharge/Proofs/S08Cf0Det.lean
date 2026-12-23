import NonposCharge.Proofs.S07LipMark
import NonposCharge.Proofs.S07LipLen
import NonposCharge.Proofs.S04AcoBase
import NonposCharge.Defs.S08

/-!
# Lemma 8.1 (`lem:confine0`), deterministic part

`setDistance_le_lintegral`: a connected set `G` which contains `x` and leaves `C_r(x)` satisfies `D_f(x, ∂C_r(x)) ≤ 2 ∫_{G ∩ C_r(x)} e^{ξf} dℋ¹`. The function `u = D_f(x,·)` is
locally Lipschitz with constant close to `e^{ξf}`, and `u(G ∩ C_r(x))` contains an interval, because `G` is connected. No path in `G` is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox obox_subset_cbox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLFPP (lfppDistOn)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `D_f(x,·)` is Lipschitz on a ball about `p`, with a constant `B ≤ 2 e^{ξf}` on this ball. -/
theorem exists_ball_lipschitz (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (x p : Space d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ≥0, LipschitzOnWith B (lfppDistOn ξ f univ x) (Metric.ball p δ) ∧
      ∀ z ∈ Metric.ball p δ, (B : ℝ) ≤ 2 * Real.exp (ξ * f z) := by
  have hw : Continuous fun z => Real.exp (ξ * f z) := Real.continuous_exp.comp (continuous_const.mul hf)
  have h0 := Real.exp_pos (ξ * f p)
  have h1 : ∀ᶠ z in 𝓝 p, Real.exp (ξ * f z) < 4 / 3 * Real.exp (ξ * f p) := hw.continuousAt.eventually_lt_const (by linarith)
  have h2 : ∀ᶠ z in 𝓝 p, 2 / 3 * Real.exp (ξ * f p) < Real.exp (ξ * f z) := hw.continuousAt.eventually_const_lt (by linarith)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨δ, hδ, ⟨4 / 3 * Real.exp (ξ * f p), by positivity⟩, LipschitzOnWith.of_le_add_mul _ fun y hy z hz => ?_, fun z hz => ?_⟩
  · have hj : ∀ u v : Space d, HigherDimLFPP.PcwJoined univ u v := fun u v =>
      HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ u) (mem_univ v)
    refine (HigherDimLFPP.lfppDistOn_triangle hf (hj x z) (hj z y)).trans (add_le_add le_rfl ?_)
    rw [dist_eq_norm]
    exact HigherDimLFPP.lfppDistOn_le_of_segment hf (mapsTo_univ _ _) fun u hu =>
      (h _ (HigherDimLFPP.mapsTo_segPath (convex_ball p δ) hz hy hu)).1.le
  · change 4 / 3 * Real.exp (ξ * f p) ≤ _
    linarith [(h z hz).2]

/-- The image of `E` under `D_f(x,·)` has length at most `2 ∫_E e^{ξf} dℋ¹`. -/
theorem volume_image_le (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (x : Space d) {E : Set (Space d)} (hE : MeasurableSet E) :
    volume (lfppDistOn ξ f univ x '' E) ≤
      2 * ∫⁻ z in E, ENNReal.ofReal (Real.exp (ξ * f z)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d)) := by
  choose δ hδ B hL hB using exists_ball_lipschitz ξ hf x
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds fun p => Metric.ball_mem_nhds p (hδ p)
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hcov
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hcov
    exact (hcov ▸ mem_univ x : x ∈ (∅ : Set (Space d)))
  obtain ⟨e, rfl⟩ := hs.exists_eq_range hne
  set b : ℕ → Set (Space d) := fun n => Metric.ball (e n) (δ (e n)) with hb
  have hbU : ⋃ n, b n = univ := by simpa only [biUnion_range] using hcov
  have hm : ∀ n, MeasurableSet (disjointed b n ∩ E) := fun n =>
    (MeasurableSet.disjointed (fun i => Metric.isOpen_ball.measurableSet) n).inter hE
  have hU : ⋃ n, disjointed b n ∩ E = E := by rw [← iUnion_inter, iUnion_disjointed, hbU, univ_inter]
  have hd : Pairwise (Function.onFun Disjoint fun n => disjointed b n ∩ E) := fun i j hij =>
    (disjoint_disjointed b hij).mono inter_subset_left inter_subset_left
  have hsub : ∀ n, disjointed b n ∩ E ⊆ b n := fun n => inter_subset_left.trans (disjointed_subset b n)
  calc volume (lfppDistOn ξ f univ x '' E) = volume (⋃ n, lfppDistOn ξ f univ x '' (disjointed b n ∩ E)) := by rw [← image_iUnion, hU]
    _ ≤ ∑' n, volume (lfppDistOn ξ f univ x '' (disjointed b n ∩ E)) := measure_iUnion_le _
    _ ≤ ∑' n, 2 * ∫⁻ z in disjointed b n ∩ E, ENNReal.ofReal (Real.exp (ξ * f z)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have h1 := ((hL (e n)).mono (hsub n)).hausdorffMeasure_image_le zero_le_one
        rw [hausdorffMeasure_real, ENNReal.rpow_one] at h1
        refine h1.trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← setLIntegral_const]
        refine setLIntegral_mono' (hm n) fun z hz => ?_
        have h2 := ENNReal.ofReal_le_ofReal (hB (e n) z (hsub n hz))
        rwa [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2
    _ = 2 * ∫⁻ z in E, ENNReal.ofReal (Real.exp (ξ * f z)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d)) := by
        rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hm hd, hU]

/-- A connected set which contains `x` and leaves `C_r(x)` has at least half the length of a crossing from `x` to `∂C_r(x)`. -/
theorem setDistance_le_lintegral (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {G : Set (Space d)} (hG : IsPreconnected G) (hGm : MeasurableSet G)
    {x y : Space d} {r : ℝ} (hr : 0 < r) (hx : x ∈ G) (hy : y ∈ G) (hy' : y ∉ cbox x r) :
    weightedSetDistanceIn ξ f univ {x} (lsph x r) ≤
      2 * ∫⁻ z in G ∩ cbox x r, ENNReal.ofReal (Real.exp (ξ * f z)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d)) := by
  refine le_trans ?_ (volume_image_le ξ hf x (hGm.inter (isClosed_cbox x r).measurableSet))
  set u := lfppDistOn ξ f univ x with hu
  have hc : Continuous u := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨δ, hδ, B, hL, -⟩ := exists_ball_lipschitz ξ hf x p
    exact hL.continuousOn.continuousAt (Metric.ball_mem_nhds p hδ)
  refine ENNReal.le_of_forall_nnreal_lt fun c hcD => ?_
  have hsub : Icc (0 : ℝ) c ⊆ u '' (G ∩ cbox x r) := by
    intro l hl
    by_contra hno
    have hux : u x = 0 := HigherDimLFPP.lfppDistOn_self ξ f univ x
    have hxr : x ∈ obox x r := fun i => by simpa using hr
    have hl0 : 0 < l := lt_of_le_of_ne hl.1 fun h => hno ⟨x, ⟨hx, obox_subset_cbox x r hxr⟩, hux.trans h⟩
    obtain ⟨z, -, ⟨hz1, hz2⟩, hz3⟩ := hG (obox x r ∩ {z | u z < l}) ((cbox x r)ᶜ ∪ {z | l < u z})
      ((isOpen_obox x r).inter (isOpen_lt hc continuous_const)) ((isClosed_cbox x r).isOpen_compl.union (isOpen_lt continuous_const hc))
      (fun z hz => by
        by_cases hzc : z ∈ cbox x r
        · rcases lt_trichotomy (u z) l with h | h | h
          · by_cases hzo : z ∈ obox x r
            · exact Or.inl ⟨hzo, h⟩
            · exfalso
              have h1 := hcD.trans_le (weightedSetDistanceIn_le ξ f (U := univ) (mem_singleton x) (show z ∈ lsph x r from ⟨hzc, hzo⟩))
              rw [weightedDistanceIn_eq_ofReal ξ hf (HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ x) (mem_univ z)),
                ← ENNReal.ofReal_coe_nnreal] at h1
              exact absurd ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.2).1 h1) (not_lt.2 (h.le.trans hl.2))
          · exact absurd ⟨z, ⟨hz, hzc⟩, h⟩ hno
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl hzc))
      ⟨x, hx, hxr, by rw [mem_ofPred_eq, hux]; exact hl0⟩ ⟨y, hy, Or.inl hy'⟩
    rcases hz3 with h | h
    · exact h (obox_subset_cbox x r hz1)
    · exact lt_asymm (show u z < l from hz2) h
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- If `U^𝗐(G) < κ`, then `G` meets the window of the target. -/
theorem exists_mem_win {m : ℕ} (w : Target d m) {α κ : ℝ} (hκ : 0 ≤ κ) {f : ℕ → Space d → ℝ} {n : ℕ} {G : Set (Space d)}
    (h : w.mark α κ f n G < κ) : ∃ y ∈ G, y ∈ w.win := by
  by_contra hno
  push Not at hno
  refine h.ne ?_
  have hpos := sub_pos.2 w.lo_lt_hi
  have hs : ∀ τ, Target.slice w α κ f n G τ = κ := fun τ => by
    have : {x | x ∈ G ∩ w.win ∧ x w.dir = τ} = ∅ := eq_empty_of_forall_notMem fun x hx => hno x hx.1.1 hx.1.2
    rw [Target.slice, this, image_empty, insert_empty_eq, csInf_singleton]
  rw [Target.mark_eq]
  simp only [hs]
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hκ, ENNReal.toReal_ofReal (mul_nonneg hκ hpos.le), mul_div_cancel_right₀ _ hpos.ne']

/-- Scaling: `r Λ_{f(z + r·)}(C_1,1) ≤ D_f(x, ∂C_r(x))` for `x ∈ C_r(z)`. -/
theorem mul_escape_le (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {x z : Space d} {r : ℝ} (hr : 0 < r) (hx : x ∈ cbox z r) :
    ENNReal.ofReal r * escape ξ (fun u => f (z + r • u)) (cbox 0 1) 1 ≤ weightedSetDistanceIn ξ f univ {x} (lsph x r) := by
  refine le_iInf ?_
  rintro ⟨⟨x', hx'⟩, ⟨y, hy⟩⟩
  obtain rfl : x' = x := hx'
  have e : ∀ p : Space d, z + r • (r⁻¹ • (p - z)) = p := fun p => by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have h := weightedDistanceIn_sim ξ hf (LinearIsometryEquiv.refl ℝ (Space d)) z hr univ (r⁻¹ • (x' - z)) (r⁻¹ • (y - z))
  simp only [LinearIsometryEquiv.coe_refl, id_eq, e] at h
  have hU : (fun u : Space d => z + r • u) '' univ = univ := eq_univ_of_forall fun p => ⟨r⁻¹ • (p - z), mem_univ _, e p⟩
  rw [hU] at h
  change _ ≤ weightedDistanceIn ξ f univ x' y
  rw [h]
  gcongr
  have habs : ∀ t : ℝ, |r⁻¹ * t| = r⁻¹ * |t| := fun t => by rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
  refine (iInf₂_le (r⁻¹ • (x' - z)) fun i => ?_).trans (weightedSetDistanceIn_le ξ _ (mem_singleton _) (mem_lsph_iff.2 ⟨fun i => ?_, ?_⟩))
  · have := hx i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, sub_zero]
    rw [habs, inv_mul_le_iff₀ hr]; linarith
  · have := (mem_lsph_iff.1 hy).1 i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [← mul_sub, habs, inv_mul_le_iff₀ hr, sub_sub_sub_cancel_right]; linarith
  · obtain ⟨i, hi⟩ := (mem_lsph_iff.1 hy).2
    refine ⟨i, ?_⟩
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [← mul_sub, habs, sub_sub_sub_cancel_right, hi, inv_mul_cancel₀ hr.ne']

theorem isClosed_of_mem_segGraphs {G : Set (Space d)} (hG : G ∈ segGraphs d) : IsClosed G := by
  obtain ⟨-, -, F, rfl⟩ := hG
  exact (F.isCompact_biUnion fun _ _ => isCompact_segment' _ _).isClosed

/-- A graph with a point `x` at distance at most `r` from `∂V⁺`, which leaves `C_r(x)`, is long. -/
theorem le_graphLen {ξ : ℝ} (hξ : 0 ≤ ξ) (a : ℕ) {F g : Space d → ℝ} (hg : Continuous g) {m₀ : ℝ} (hF : ∀ z ∈ obox (0 : Space d) 8, m₀ + g z ≤ F z)
    {G : Set (Space d)} (hG : G ∈ segGraphs d) {x y : Space d} {r : ℝ} (hr : 0 < r) (hx : x ∈ G) (hxr : x ∉ obox (0 : Space d) (8 - r))
    (hy : y ∈ G) (hy' : y ∉ cbox x r) :
    ENNReal.ofReal (((2 * r) ^ a)⁻¹ * Real.exp (ξ * m₀) / 2) * weightedSetDistanceIn ξ g univ {x} (lsph x r) ≤ graphLen ξ a F G := by
  have hGm := (isClosed_of_mem_segGraphs hG).measurableSet
  have hm := hGm.inter (isClosed_cbox x r).measurableSet
  set A := ((2 * r) ^ a)⁻¹ * Real.exp (ξ * m₀) with hA
  have hA0 : 0 < A := by positivity
  have h2 : ENNReal.ofReal (A / 2) * 2 = ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ two_ne_zero]
  calc _ ≤ ENNReal.ofReal (A / 2) * (2 * ∫⁻ z in G ∩ cbox x r, ENNReal.ofReal (Real.exp (ξ * g z)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d))) := by
        gcongr; exact setDistance_le_lintegral ξ hg hG.1.isPreconnected hGm hr hx hy hy'
    _ = ∫⁻ z in G ∩ cbox x r, ENNReal.ofReal A * ENNReal.ofReal (Real.exp (ξ * g z)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d)) := by
        rw [← mul_assoc, h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ z in G ∩ cbox x r, ENNReal.ofReal (phiW a z * Real.exp (ξ * F z)) ∂(Measure.hausdorffMeasure 1 : Measure (Space d)) := by
        refine setLIntegral_mono' hm fun z hz => ?_
        rw [← ENNReal.ofReal_mul hA0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hz8 := hG.2.1 hz.1
        have h1 : 0 < 8 - ‖WithLp.ofLp z‖ := sub_pos.2 ((mem_obox_iff (by norm_num)).1 hz8)
        have h3 : 8 - ‖WithLp.ofLp z‖ ≤ 2 * r := by
          have : ∃ i, 8 - r ≤ |x i| := by
            by_contra hno
            push Not at hno
            exact hxr fun i => by simpa using hno i
          obtain ⟨i, hi⟩ := this
          have h4 := norm_le_pi_norm (WithLp.ofLp z) i
          rw [Real.norm_eq_abs] at h4
          have h5 := hz.2 i
          have h6 := abs_sub_abs_le_abs_sub (x i) (z i)
          rw [abs_sub_comm] at h6
          linarith
        have h7 : ((2 * r) ^ a)⁻¹ ≤ phiW a z :=
          (inv_anti₀ (pow_pos h1 a) (pow_le_pow_left₀ h1.le h3 a)).trans (le_max_right _ _)
        rw [hA, mul_assoc, ← Real.exp_add]
        refine mul_le_mul h7 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((by positivity : (0 : ℝ) ≤ ((2 * r) ^ a)⁻¹).trans h7)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hF z hz8) hξ
    _ ≤ graphLen ξ a F G := lintegral_mono_set inter_subset_left

end NonposCharge.Proofs
