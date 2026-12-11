import PositiveQMetric.S16.Connectivity
import HigherDimLQGMetric.Coord.RecoveryHelpers
import HigherDimLQGMetric.Metric.Reparam

/-!
# Simple one-sided accesses

The sidewise loop erasure in SV-16.3–4 (Lemma 13.16, text lines 3538–3544)
is performed in the actual finite `E` component, using SV-16.2. The resulting
normalized paths have the same endpoints and stay in the original images.
-/

namespace PositiveQMetric

open Set Filter Topology LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

/-- Normalize the simple subarc supplied by SV-16.2 to an injective path on
the unit interval, retaining its range and no-greater original metric length. -/
theorem s16_exists_injective_path_of_finite_path
    {X : Type*} (E : ExtMetric X) {x y : X} (hxy : x ≠ y)
    (P : Path (E.pt x) (E.pt y)) (hP : pathLength P ≠ ∞) :
    ∃ Q : Path (E.pt x) (E.pt y), Function.Injective Q ∧
      (E.val '' range Q) ⊆ (E.val '' range P) ∧ pathLength Q ≤ pathLength P := by
  obtain ⟨ℓ, R, hℓ, hR, hRange, hR0, hR1, hRinj, hRlen⟩ :=
    E.s16_exists_simple_connector hxy P hP
  have hparam (t : unitInterval) : ℓ * (t : ℝ) ∈ Icc 0 ℓ :=
    ⟨mul_nonneg hℓ.le t.2.1, by nlinarith [t.2.2]⟩
  let Q : Path (E.pt x) (E.pt y) :=
    { toFun := fun t => E.pt (R (ℓ * (t : ℝ)))
      continuous_toFun := hR.2.comp_continuous
        (continuous_const.mul continuous_subtype_val) hparam
      source' := by simpa using congrArg E.pt hR0
      target' := by simpa using congrArg E.pt hR1 }
  have hQlen : pathLength Q = E.len R 0 ℓ := by
    unfold pathLength
    rw [curveLength_congr (Q := (E.pt ∘ R) ∘ fun t => ℓ * t)
      (fun t ht => by rw [Path.extend_apply Q ht]; rfl)]
    rw [curveLength_comp_of_continuousOn_monotoneOn _ (φ := fun t : ℝ => ℓ * t) zero_le_one
      (continuous_const.mul continuous_id).continuousOn
      (fun s _ t _ hst => mul_le_mul_of_nonneg_left hst hℓ.le)]
    simp only [mul_zero, mul_one]
    rfl
  refine ⟨Q, ?_, ?_, hQlen.le.trans hRlen⟩
  · intro s t hst
    apply Subtype.ext
    apply mul_left_cancel₀ hℓ.ne'
    exact hRinj (hparam s) (hparam t) (congrArg E.val hst)
  · rintro z ⟨_, ⟨t, rfl⟩, rfl⟩
    exact hRange (hparam t)

/-- Two simple side paths meeting only at their common endpoint concatenate
to a simple path. This is the deterministic injectivity argument used when
joining the strict exterior and interior accesses of Lemma 13.16. -/
theorem s16_injective_path_trans
    {X : Type*} [TopologicalSpace X] {x y z : X}
    (P : Path x y) (Q : Path y z)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hintersection : ∀ s t, P s = Q t → P s = y) :
    Function.Injective (P.trans Q) := by
  intro s t hst
  simp only [Path.trans_apply] at hst
  split_ifs at hst with hs ht
  · have h := congrArg (fun u : unitInterval => (u : ℝ)) (hP hst)
    apply Subtype.ext
    dsimp at h
    linarith
  · have hmiddle := hintersection _ _ hst
    have hl := congrArg (fun u : unitInterval => (u : ℝ))
      (hP (hmiddle.trans P.target.symm))
    have hr := congrArg (fun u : unitInterval => (u : ℝ))
      (hQ ((hst.symm.trans hmiddle).trans Q.source.symm))
    apply Subtype.ext
    change 2 * (s : ℝ) = 1 at hl
    change 2 * (t : ℝ) - 1 = 0 at hr
    linarith
  · have hmiddle := hintersection _ _ hst.symm
    have hr := congrArg (fun u : unitInterval => (u : ℝ))
      (hP (hmiddle.trans P.target.symm))
    have hl := congrArg (fun u : unitInterval => (u : ℝ))
      (hQ ((hst.trans hmiddle).trans Q.source.symm))
    apply Subtype.ext
    change 2 * (t : ℝ) = 1 at hr
    change 2 * (s : ℝ) - 1 = 0 at hl
    linarith
  · have h := congrArg (fun u : unitInterval => (u : ℝ)) (hQ hst)
    apply Subtype.ext
    dsimp at h
    linarith

/-- Sidewise loop erasure preserves strict containment away from the initial
boundary point: injectivity excludes a return to that initial point. -/
theorem s16_exists_simple_strict_side_path
    {X : Type*} (E : ExtMetric X) (side : Set X) {y q : X}
    (hy : y ∉ side) (hq : q ∈ side)
    (P : Path (E.pt y) (E.pt q)) (hP : pathLength P ≠ ∞)
    (hside : ∀ t : unitInterval, t ≠ 0 → E.val (P t) ∈ side) :
    ∃ Q : Path (E.pt y) (E.pt q), Function.Injective Q ∧
      (E.val '' range Q) ⊆ (E.val '' range P) ∧ pathLength Q ≤ pathLength P ∧
      ∀ t : unitInterval, t ≠ 0 → E.val (Q t) ∈ side := by
  have hyq : y ≠ q := fun heq => hy (heq.symm ▸ hq)
  obtain ⟨Q, hQinj, hQrange, hQlen⟩ := s16_exists_injective_path_of_finite_path E hyq P hP
  refine ⟨Q, hQinj, hQrange, hQlen, ?_⟩
  intro t ht
  obtain ⟨_, ⟨u, rfl⟩, heq⟩ := hQrange ⟨Q t, mem_range_self t, rfl⟩
  by_cases hu : u = 0
  · have hQt : Q t = Q 0 := by
      change E.val (Q t) = E.val (Q 0)
      simpa only [hu, P.source, Q.source] using heq.symm
    exact (ht (hQinj hQt)).elim
  · rw [← heq]
    exact hside u hu

/-- The two strict sides of an anchored clipped-core event produce an actual
simple pendant arc, with its single boundary contact at parameter `1/2`.
Both loop erasures are performed before concatenation, so every remaining
point has the required strict side and the original cost does not increase. -/
theorem s16_exists_simple_pendant_from_side_paths
    {X : Type*} [TopologicalSpace X] (E : ExtMetric X) (V : Set X) (hV : IsOpen V)
    {y q p : X} (hy : y ∈ frontier V) (hq : q ∉ closure V) (hp : p ∈ V)
    (outward : Path (E.pt y) (E.pt q)) (inward : Path (E.pt y) (E.pt p))
    (houtward : pathLength outward ≠ ∞) (hinward : pathLength inward ≠ ∞)
    (houtward_side : ∀ t : unitInterval, t ≠ 0 → E.val (outward t) ∉ closure V)
    (hinward_side : ∀ t : unitInterval, t ≠ 0 → E.val (inward t) ∈ V) :
    ∃ F : Path (E.pt q) (E.pt p), Function.Injective F ∧
      pathLength F ≤ pathLength outward + pathLength inward ∧
      (E.val '' range F) ⊆ (E.val '' range outward) ∪ (E.val '' range inward) ∧
      E.val (F ⟨1 / 2, by constructor <;> norm_num⟩) = y ∧
      (∀ t : unitInterval, (t : ℝ) < 1 / 2 → E.val (F t) ∉ closure V) ∧
      (∀ t : unitInterval, 1 / 2 < (t : ℝ) → E.val (F t) ∈ V) := by
  have hyclosure : y ∈ closure V := frontier_subset_closure hy
  have hynotin : y ∉ V := by
    have h := hy
    rw [hV.frontier_eq] at h
    exact h.2
  obtain ⟨A, hAinj, hArange, hAlen, hAside⟩ :=
    s16_exists_simple_strict_side_path E (closure V)ᶜ
      (by simpa only [mem_compl_iff, not_not] using hyclosure) hq
      outward houtward houtward_side
  obtain ⟨B, hBinj, hBrange, hBlen, hBside⟩ :=
    s16_exists_simple_strict_side_path E V hynotin hp inward hinward hinward_side
  let F := A.symm.trans B
  have hsymminj : Function.Injective A.symm := hAinj.comp unitInterval.symm_involutive.injective
  have hintersection (s t : unitInterval) (heq : A.symm s = B t) : A.symm s = E.pt y := by
    by_cases hs : s = 1
    · simpa only [hs, Path.target] using (A.symm.target : A.symm 1 = E.pt y)
    by_cases ht : t = 0
    · simpa only [ht, Path.source] using heq
    have hs0 : unitInterval.symm s ≠ 0 := by
      intro hbad
      apply hs
      have h := congrArg unitInterval.symm hbad
      simpa only [unitInterval.symm_symm, unitInterval.symm_zero] using h
    have hout : E.val (A.symm s) ∉ closure V := hAside _ hs0
    have hin : E.val (B t) ∈ closure V := subset_closure (hBside t ht)
    exact (hout ((congrArg E.val heq).symm ▸ hin)).elim
  refine ⟨F, s16_injective_path_trans A.symm B hsymminj hBinj hintersection, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [F]
    rw [pathLength_trans, pathLength_symm]
    exact add_le_add hAlen hBlen
  · rintro z ⟨v, hv, rfl⟩
    change v ∈ range (A.symm.trans B) at hv
    rw [Path.trans_range, Path.symm_range] at hv
    rcases hv with hA | hB
    · exact Or.inl (hArange ⟨v, hA, rfl⟩)
    · exact Or.inr (hBrange ⟨v, hB, rfl⟩)
  · change E.val ((A.symm.trans B) ⟨1 / 2, by constructor <;> norm_num⟩) = y
    rw [Path.trans_apply, dite_eq_left (by norm_num)]
    have hparam : (⟨2 * ((1 / 2 : ℝ)), by constructor <;> norm_num⟩ : unitInterval) = 1 :=
      Subtype.ext (by norm_num)
    simp only [hparam, Path.target]
    rfl
  · intro t ht
    change E.val ((A.symm.trans B) t) ∉ closure V
    rw [Path.trans_apply, dite_eq_left ht.le]
    apply hAside
    intro hbad
    have hreal := congrArg (fun z : unitInterval => (z : ℝ)) hbad
    change 1 - 2 * (t : ℝ) = 0 at hreal
    linarith
  · intro t ht
    change E.val ((A.symm.trans B) t) ∈ V
    rw [Path.trans_apply, dite_eq_right (not_le.mpr ht)]
    apply hBside
    intro hbad
    have hreal := congrArg (fun z : unitInterval => (z : ℝ)) hbad
    change 2 * (t : ℝ) - 1 = 0 at hreal
    linarith

/-- A finite simple metric arc has arbitrarily short nonconstant initial
subarcs inside any prescribed ambient neighborhood of its initial point.
This is the short-germ choice preceding the successful clipped-annulus test
in the proof of Lemma 13.16. -/
theorem s16_exists_short_initial_subarc
    {X : Type*} [TopologicalSpace X] (E : ExtMetric X)
    (hEuclidean : Continuous E.val) (P : ℝ → X) (L : ℝ) (hL : 0 < L)
    (hP : E.IsCurve P 0 L) (hPfinite : E.len P 0 L ≠ ∞)
    (hPinj : InjOn P (Icc 0 L)) (G : Set X) (hG : IsOpen G) (hP0 : P 0 ∈ G)
    (η : ℝ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ L ∧ P t ≠ P 0 ∧ MapsTo P (Icc 0 t) G ∧
      E.len P 0 t < ENNReal.ofReal η := by
  let σ := variationOnFromTo (E.pt ∘ P) (Icc 0 L) 0
  have hσ : ContinuousOn σ (Icc 0 L) :=
    continuousOn_variationOnFromTo hL.le hP.2 hPfinite
  have hσ0 : σ 0 = 0 := variationOnFromTo.self _ _ _
  have hambient : ContinuousOn P (Icc 0 L) := hEuclidean.comp_continuousOn hP.2
  have hgood : {t : ℝ | σ t < η ∧ P t ∈ G} ∈ 𝓝[Icc 0 L] 0 :=
    Filter.inter_mem
      ((hσ 0 ⟨le_rfl, hL.le⟩).eventually (gt_mem_nhds (by rwa [hσ0])))
      ((hambient 0 ⟨le_rfl, hL.le⟩).eventually (hG.mem_nhds hP0))
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp hgood
  let t : ℝ := min (r / 2) (L / 2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htL : t ≤ L := (min_le_right _ _).trans (by linarith)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist (u : ℝ) (hu : u ∈ Icc 0 t) : u ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt htr
  have hlocal_u (u : ℝ) (hu : u ∈ Icc 0 t) : σ u < η ∧ P u ∈ G :=
    hlocal ⟨hdist u hu, ⟨hu.1, hu.2.trans htL⟩⟩
  have hfinite : E.len P 0 t ≠ ∞ :=
    ne_top_of_le_ne_top hPfinite (curveLength_mono (E.pt ∘ P) le_rfl htL)
  have hσt : σ t = (E.len P 0 t).toReal := by
    change variationOnFromTo (E.pt ∘ P) (Icc 0 L) 0 t = (E.len P 0 t).toReal
    rw [variationOnFromTo.eq_of_le _ _ ht.le,
      inter_eq_right.mpr (Icc_subset_Icc le_rfl htL)]
    rfl
  refine ⟨t, ht, htL, ?_, fun u hu => (hlocal_u u hu).2, ?_⟩
  · intro heq
    exact ht.ne' (hPinj ⟨ht.le, htL⟩ ⟨le_rfl, hL.le⟩ heq)
  · rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr
      (hσt ▸ (hlocal_u t ⟨ht.le, le_rfl⟩).1)

end PositiveQMetric
