import NonposCharge.Proofs.S09LocP

/-!
# Lemma 9.3 (`lem:pathmetric`), part (b)

Polygonal approximation of continuous paths in open sets and in finite unions of closed convex sets.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (polygonPath segPath concatPath)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- One step of a chain of chords in `F` with times in `[a,b]`. -/
def Chord (F : Set (Space d)) (P : ℝ → Space d) (a b s t : ℝ) : Prop :=
  a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ segment ℝ (P s) (P t) ⊆ F

/-- Short pieces of `P` can be replaced by chains of chords in `F`. -/
def Chordal (F : Set (Space d)) (P : ℝ → Space d) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a < τ → Relation.ReflTransGen (Chord F P a b) a b

theorem chordal_of_isOpen {F : Set (Space d)} (hF : IsOpen F) {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 1))
    (hPF : MapsTo P (Icc 0 1) F) : Chordal F P := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image_of_continuousOn hP).exists_thickening_subset_open hF hPF.image_subset
  obtain ⟨τ, hτ, hPτ⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hP) δ hδ
  refine ⟨τ, hτ, fun a b ha hab hb hlt => Relation.ReflTransGen.single ⟨le_rfl, hab, le_rfl, ?_⟩⟩
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have h1 : dist (P b) (P a) < δ := hPτ b ⟨ha.trans hab, hb⟩ a ha' (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)]; exact hlt)
  refine ((convex_ball (P a) δ).segment_subset (Metric.mem_ball_self hδ) h1).trans fun z hz => hsub ?_
  exact Metric.mem_thickening_iff.2 ⟨P a, mem_image_of_mem P ha', hz⟩

/-- Last exit times: a path in a finite union of closed convex sets has a chain of chords in the union. -/
theorem chain_of_convex {N : ℕ} (Q : Fin N → Set (Space d)) (hQ : ∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i)) {P : ℝ → Space d} {b : ℝ} :
    ∀ (n : ℕ) (s : Finset (Fin N)), s.card = n → ∀ a : ℝ, a ≤ b → ContinuousOn P (Icc a b) → MapsTo P (Icc a b) (⋃ i ∈ s, Q i) →
      Relation.ReflTransGen (Chord (⋃ i, Q i) P a b) a b := by
  intro n
  induction n with
  | zero =>
    intro s hs a hab _ hPs
    rw [Finset.card_eq_zero.1 hs] at hPs
    simpa using hPs (left_mem_Icc.2 hab)
  | succ n ih =>
    intro s hs a hab hP hPs
    obtain ⟨i, hi, hai⟩ : ∃ i ∈ s, P a ∈ Q i := by simpa using hPs (left_mem_Icc.2 hab)
    have hcl : IsClosed (Icc a b ∩ P ⁻¹' Q i) := hP.preimage_isClosed_of_isClosed isClosed_Icc (hQ i).1
    obtain ⟨t, ⟨ht, hti⟩, hgr⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isGreatest
      ⟨a, left_mem_Icc.2 hab, hai⟩
    have hstep : Chord (⋃ i, Q i) P a b a t :=
      ⟨le_rfl, ht.1, ht.2, ((hQ i).2.segment_subset hai hti).trans (subset_iUnion Q i)⟩
    rcases ht.2.eq_or_lt with rfl | htb
    · exact Relation.ReflTransGen.single hstep
    have hcl' : IsClosed (⋃ j ∈ s.erase i, Q j) := (s.erase i).finite_toSet.isClosed_biUnion fun j _ => (hQ j).1
    have hP' : ContinuousOn P (Icc t b) := hP.mono (Icc_subset_Icc ht.1 le_rfl)
    have hmaps : Icc t b ⊆ Icc t b ∩ P ⁻¹' (⋃ j ∈ s.erase i, Q j) :=
      calc Icc t b = closure (Ioc t b) := (closure_Ioc htb.ne).symm
        _ ⊆ _ := (hP'.preimage_isClosed_of_isClosed isClosed_Icc hcl').closure_subset_iff.2 fun u hu => by
          refine ⟨⟨hu.1.le, hu.2⟩, ?_⟩
          have hu' : u ∈ Icc a b := ⟨ht.1.trans hu.1.le, hu.2⟩
          obtain ⟨j, hj, huj⟩ : ∃ j ∈ s, P u ∈ Q j := by simpa using hPs hu'
          have hji : j ≠ i := by
            rintro rfl
            exact absurd (hgr ⟨hu', huj⟩) (not_le.2 hu.1)
          exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hji, hj⟩)) huj
    have h1 := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi, hs]; rfl) t htb.le hP' fun u hu => (hmaps hu).2
    have h2 : Chord (⋃ i, Q i) P t b ≤ Chord (⋃ i, Q i) P a b := fun u v huv => ⟨ht.1.trans huv.1, huv.2⟩
    exact Relation.ReflTransGen.head hstep (Relation.ReflTransGen.mono h2 _ _ h1)

theorem chordal_of_convex {N : ℕ} (Q : Fin N → Set (Space d)) (hQ : ∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i)) {P : ℝ → Space d}
    (hP : ContinuousOn P (Icc 0 1)) (hPF : MapsTo P (Icc 0 1) (⋃ i, Q i)) : Chordal (⋃ i, Q i) P :=
  ⟨1, one_pos, fun a b ha hab hb _ => chain_of_convex Q hQ _ Finset.univ rfl a hab (hP.mono (Icc_subset_Icc ha hb))
    ((hPF.mono_left (Icc_subset_Icc ha hb)).mono_right (by simp))⟩

/-- The initial point of a polygonal path can be replaced: prepend one edge. -/
theorem isPolygonal_cons {γ : ℝ → Space d} {y z : Space d} (x : Space d) (h : IsPolygonal γ y z) :
    IsPolygonal (concatPath (segPath x y) γ) x z := by
  obtain ⟨n, p, h0, h1, rfl⟩ := h
  subst h0
  exact ⟨n + 1, fun k => Nat.casesOn k x p, rfl, h1, rfl⟩

theorem IsPolygonal.isPcw {γ : ℝ → Space d} {x y : Space d} (h : IsPolygonal γ x y) : IsPiecewiseC1Path γ x y := by
  obtain ⟨n, p, rfl, rfl, rfl⟩ := h
  exact HigherDimLFPP.isPcwC1Path_polygonPath p n

/-- The weight does not change much near a compact set. -/
theorem exists_osc {f : Space d → ℝ} (hf : Continuous f) {K : Set (Space d)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y, dist x y < δ → |f x - f y| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt f (fun x _ => hf.continuousAt) (Metric.dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun x hx y hxy => h hxy hx⟩

/-- Polygonal approximation in `F`, up to the factor `e^{2ε}`. -/
theorem exists_polygonal_le (ξ : ℝ) (f : C(Space d, ℝ)) {F : Set (Space d)} {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 1))
    (hPF : MapsTo P (Icc 0 1) F) (hch : Chordal F P) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → Space d, IsPolygonal γ (P 0) (P 1) ∧ MapsTo γ (Icc 0 1) F ∧
      PositiveQMetric.weightedLength ξ f γ ≤
        ENNReal.ofReal (Real.exp (2 * ε)) * HigherDimLQGMetric.weightedLength (expW ξ f) P 0 1 := by
  obtain ⟨δ, hδ, hosc⟩ := exists_osc (f := fun z => ξ * f z) (continuous_const.mul f.continuous)
    (isCompact_Icc.image_of_continuousOn hP) hε
  obtain ⟨τ₁, hτ₁, hPτ⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hP) δ hδ
  obtain ⟨τ₂, hτ₂, hchain⟩ := hch
  let W := HigherDimLQGMetric.weightedLength (expW ξ f) P
  let Good : ℝ → Prop := fun u => ∃ γ : ℝ → Space d, IsPolygonal γ (P u) (P 1) ∧ MapsTo γ (Icc 0 1) F ∧
    PositiveQMetric.weightedLength ξ f γ ≤ ENNReal.ofReal (Real.exp (2 * ε)) * W u 1
  have hstep : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → v - u < τ₁ → segment ℝ (P u) (P v) ⊆ F → Good v → Good u := by
    rintro u v hu huv hv hlt hseg ⟨γ, hγ, hγF, hγl⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
    have hclose : ∀ s ∈ Icc u v, dist (P u) (P s) < δ := fun s hs =>
      hPτ u hu' s ⟨hu.trans hs.1, hs.2.trans hv⟩ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.1)]; linarith [hs.2])
    have hup : ∀ r ∈ Icc (0 : ℝ) 1, Real.exp (ξ * f (segPath (P u) (P v) r)) ≤ Real.exp (ξ * f (P u) + ε) := fun r hr => by
      have h1 := HigherDimLFPP.norm_segPath_sub (P u) (P v) hr
      have h2 := hclose v (right_mem_Icc.2 huv)
      rw [dist_comm, dist_eq_norm] at h2
      have h3 := hosc _ (mem_image_of_mem P hu') (segPath (P u) (P v) r) (by rw [dist_comm, dist_eq_norm]; linarith)
      exact Real.exp_le_exp.2 (by linarith [(abs_lt.1 h3).1])
    have hlow : ∀ s ∈ Icc u v, Real.exp (ξ * f (P u) - ε) ≤ expW ξ f (P s) := fun s hs =>
      Real.exp_le_exp.2 (by linarith [(abs_lt.1 (hosc _ (mem_image_of_mem P hu') _ (hclose s hs))).2])
    have hedge : PositiveQMetric.weightedLength ξ f (segPath (P u) (P v)) ≤ ENNReal.ofReal (Real.exp (2 * ε)) * W u v := by
      have h1 := ofReal_mul_curveLength_le_weightedLength (P := P) (w := expW ξ f) huv hlow
      have h2 := edist_le_curveLength P huv
      rw [edist_dist, dist_comm, dist_eq_norm] at h2
      calc PositiveQMetric.weightedLength ξ f (segPath (P u) (P v))
          = ENNReal.ofReal (HigherDimLFPP.lfppLength ξ f (segPath (P u) (P v))) :=
            lfppLen_eq_ofReal f.continuous (HigherDimLFPP.isPcwC1Path_segPath _ _)
        _ ≤ ENNReal.ofReal (Real.exp (ξ * f (P u) + ε) * ‖P v - P u‖) :=
            ENNReal.ofReal_le_ofReal (HigherDimLFPP.lfppLength_segPath_le f.continuous _ _ hup)
        _ = ENNReal.ofReal (Real.exp (2 * ε)) * (ENNReal.ofReal (Real.exp (ξ * f (P u) - ε)) * ENNReal.ofReal ‖P v - P u‖) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
            congr 3; ring
        _ ≤ _ := mul_le_mul' le_rfl ((mul_le_mul' le_rfl h2).trans h1)
    refine ⟨concatPath (segPath (P u) (P v)) γ, isPolygonal_cons _ hγ, HigherDimLFPP.mapsTo_concatPath (fun r hr => hseg ?_) hγF, ?_⟩
    · exact HigherDimLFPP.segPath_mem_of_convex (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hr
    · have hs := HigherDimLFPP.isPcwC1Path_segPath (P u) (P v)
      have h1 : PositiveQMetric.weightedLength ξ f (concatPath (segPath (P u) (P v)) γ) =
          PositiveQMetric.weightedLength ξ f (segPath (P u) (P v)) + PositiveQMetric.weightedLength ξ f γ := by
        change lfppLen ξ f _ = lfppLen ξ f _ + lfppLen ξ f _
        rw [lfppLen_eq_ofReal f.continuous (hs.concat (IsPolygonal.isPcw hγ)), lfppLen_eq_ofReal f.continuous hs,
          lfppLen_eq_ofReal f.continuous (IsPolygonal.isPcw hγ), HigherDimLFPP.lfppLength_concatPath f.continuous hs
          (IsPolygonal.isPcw hγ), ENNReal.ofReal_add (HigherDimLFPP.lfppLength_nonneg _ _ _) (HigherDimLFPP.lfppLength_nonneg _ _ _)]
      have h2 : W u v + W v 1 = W u 1 := HigherDimLQGMetric.weightedLength_add huv hv
      rw [h1, ← h2, mul_add]
      exact add_le_add hedge hγl
  have hpiece : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → v - u < min τ₁ τ₂ → Good v → Good u := fun u v hu huv hv hlt hg => by
    refine Relation.ReflTransGen.head_induction_on (motive := fun s _ => Good s)
      (hchain u v hu huv hv (hlt.trans_le (min_le_right _ _))) hg fun {s t} hst _ ht => ?_
    exact hstep s t (hu.trans hst.1) hst.2.1 (hst.2.2.1.trans hv)
      (by linarith [hst.1, hst.2.2.1, min_le_left τ₁ τ₂]) hst.2.2.2 ht
  have hgood1 : Good 1 := ⟨polygonPath (fun _ => P 1) 0, ⟨0, fun _ => P 1, rfl, rfl, rfl⟩,
    HigherDimLFPP.mapsTo_polygonPath _ _ (hPF (right_mem_Icc.2 zero_le_one)) (by simp), by
      have h1 : PositiveQMetric.weightedLength ξ f (segPath (P 1) (P 1)) = 0 := by
        change lfppLen ξ f _ = 0
        rw [lfppLen_eq_ofReal f.continuous (HigherDimLFPP.isPcwC1Path_segPath _ _), HigherDimLFPP.lfppLength_segPath_self,
          ENNReal.ofReal_zero]
      change PositiveQMetric.weightedLength ξ f (segPath (P 1) (P 1)) ≤ _
      rw [h1]; exact zero_le⟩
  obtain ⟨N, hN, hfine⟩ := exists_uniform_fine (zero_le_one' ℝ) (lt_min hτ₁ hτ₂)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hall : ∀ k : ℕ, k ≤ N → Good (1 - k * ((1 - 0) / N)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hgood1
    | succ k ih =>
      intro hk
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      have h1 : ((k + 1 : ℕ) : ℝ) * ((1 - 0) / N) ≤ 1 := by
        rw [sub_zero, mul_one_div, div_le_one hN']; exact hk'
      have h2 : (0 : ℝ) < (1 - 0) / N := by rw [sub_zero]; positivity
      have h3 : ((k + 1 : ℕ) : ℝ) * ((1 - 0) / N) = k * ((1 - 0) / N) + (1 - 0) / N := by push_cast; ring
      have h4 : (0 : ℝ) ≤ k * ((1 - 0) / N) := by positivity
      exact hpiece _ _ (by linarith) (by linarith) (by linarith) (by linarith) (ih (by omega))
  have h0 := hall N le_rfl
  have he : (1 : ℝ) - N * ((1 - 0) / N) = 0 := by field_simp; ring
  rwa [he] at h0

end NonposCharge.Proofs
