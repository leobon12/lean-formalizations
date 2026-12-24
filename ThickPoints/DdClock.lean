import ThickPoints.DdDefs

/-!
# A path whose fibres are intervals is an arc, up to a change of time

`h : [0,1] → X` is continuous and constant on `[s,t]` as soon as `h s = h t`. The clock
`φ(t) = ∑ 2^{-n} sup {dist (h q_n) (h u) : q_n ≤ u ≤ t}`, with `q_n` dense, is continuous and nondecreasing,
and it has the same fibres as `h`.
-/

open Set Topology
open scoped unitInterval

namespace ThickPoints.Dd

variable {X : Type*} [MetricSpace X]

/-- the largest distance from `h q` to a point `h u`, `q ≤ u ≤ t` (zero if `t < q`) -/
noncomputable def osc (h : C(I, X)) (q t : I) : ℝ :=
  sSup ((fun u : I => dist (h q) (h (max q (min u t)))) '' univ)

theorem osc_bdd (h : C(I, X)) (q t : I) :
    BddAbove ((fun u : I => dist (h q) (h (max q (min u t)))) '' univ) :=
  (isCompact_univ.image (by fun_prop)).bddAbove

theorem le_osc (h : C(I, X)) (q t u : I) : dist (h q) (h (max q (min u t))) ≤ osc h q t :=
  le_csSup (osc_bdd h q t) ⟨u, mem_univ _, rfl⟩

theorem osc_le {h : C(I, X)} {q t : I} {c : ℝ} (H : ∀ u, dist (h q) (h (max q (min u t))) ≤ c) :
    osc h q t ≤ c :=
  csSup_le (univ_nonempty.image _) (by rintro _ ⟨u, -, rfl⟩; exact H u)

theorem osc_nonneg (h : C(I, X)) (q t : I) : 0 ≤ osc h q t := dist_nonneg.trans (le_osc h q t 0)

theorem osc_continuous (h : C(I, X)) (q : I) : Continuous (osc h q) := by
  refine IsCompact.continuous_sSup (f := fun t u : I => dist (h q) (h (max q (min u t))))
    isCompact_univ ?_
  simp only [Function.HasUncurry.uncurry, id]
  fun_prop

theorem osc_mono (h : C(I, X)) (q : I) : Monotone (osc h q) := fun s t hst =>
  osc_le fun u => by
    have := le_osc h q t (min u s)
    rwa [min_assoc, min_eq_left hst] at this

theorem osc_eq_zero (h : C(I, X)) {q t : I} (ht : t ≤ q) : osc h q t = 0 :=
  le_antisymm (osc_le fun u => by rw [max_eq_left ((min_le_right u t).trans ht), dist_self])
    (osc_nonneg h q t)

theorem osc_le_diam (h : C(I, X)) (q t : I) : osc h q t ≤ Metric.diam (range h) :=
  osc_le fun _ => Metric.dist_le_diam_of_mem (isCompact_range h.continuous).isBounded
    (mem_range_self _) (mem_range_self _)

theorem osc_eq {h : C(I, X)} (H : ∀ s t, s ≤ t → h s = h t → ∀ u ∈ Icc s t, h u = h s) (q : I)
    {s t : I} (hst : s ≤ t) (e : h s = h t) : osc h q s = osc h q t := by
  refine le_antisymm (osc_mono h q hst) (osc_le fun u => ?_)
  rcases le_total (min u t) s with h1 | h1
  · have := le_osc h q s (min u t)
    rwa [min_eq_left h1] at this
  · have hm := H s t hst e _ ⟨h1, min_le_right u t⟩
    rcases le_total q (min u t) with h2 | h2
    · rw [max_eq_right h2, hm]
      rcases le_total q s with h3 | h3
      · have := le_osc h q s s
        rwa [min_self, max_eq_right h3] at this
      · rw [H s t hst e q ⟨h3, h2.trans (min_le_right u t)⟩, dist_self]
        exact osc_nonneg h q s
    · rw [max_eq_left h2, dist_self]
      exact osc_nonneg h q s

/-- the clock -/
noncomputable def clock (h : C(I, X)) (t : I) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * osc h (TopologicalSpace.denseSeq I n) t

theorem clock_bound (h : C(I, X)) (n : ℕ) (t : I) :
    ‖(1 / 2 : ℝ) ^ n * osc h (TopologicalSpace.denseSeq I n) t‖ ≤
      (1 / 2 : ℝ) ^ n * Metric.diam (range h) := by
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (osc_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_left (osc_le_diam _ _ _) (by positivity)

theorem bound_summable (h : C(I, X)) :
    Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * Metric.diam (range h) :=
  summable_geometric_two.mul_right _

theorem clock_summable (h : C(I, X)) (t : I) :
    Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * osc h (TopologicalSpace.denseSeq I n) t :=
  Summable.of_norm_bounded (bound_summable h) fun n => clock_bound h n t

theorem clock_continuous (h : C(I, X)) : Continuous (clock h) :=
  continuous_tsum (fun _ => (osc_continuous h _).const_mul _) (bound_summable h) (clock_bound h)

theorem clock_mono (h : C(I, X)) : Monotone (clock h) := fun s t hst =>
  (clock_summable h s).tsum_le_tsum
    (fun _ => mul_le_mul_of_nonneg_left (osc_mono h _ hst) (by positivity)) (clock_summable h t)

theorem clock_zero (h : C(I, X)) : clock h 0 = 0 := by
  simp [clock, osc_eq_zero h unitInterval.nonneg']

theorem clock_lt (h : C(I, X)) {s t : I} (hst : s < t) (hne : h s ≠ h t) : clock h s < clock h t := by
  have ho : {u : I | h u ≠ h t} ∈ 𝓝 s :=
    (isOpen_ne_fun h.continuous continuous_const).mem_nhds hne
  obtain ⟨c, hc, hsub⟩ := exists_Ico_subset_of_mem_nhds ho ⟨t, hst⟩
  obtain ⟨n, hn1, hn2⟩ := (TopologicalSpace.denseRange_denseSeq I).exists_mem_open
    (isOpen_Ioo (a := s) (b := min c t)) (nonempty_Ioo.2 (lt_min hc hst))
  refine (clock_summable h s).tsum_lt_tsum (i := n)
    (fun _ => mul_le_mul_of_nonneg_left (osc_mono h _ hst.le) (by positivity)) ?_ (clock_summable h t)
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [osc_eq_zero h hn1.le]
  have h1 := le_osc h (TopologicalSpace.denseSeq I n) t t
  rw [min_self, max_eq_right (hn2.le.trans (min_le_right c t))] at h1
  exact (dist_pos.2 (hsub ⟨hn1.le, hn2.trans_le (min_le_left c t)⟩)).trans_le h1

theorem clock_eq_iff {h : C(I, X)} (H : ∀ s t, s ≤ t → h s = h t → ∀ u ∈ Icc s t, h u = h s)
    (s t : I) : clock h s = clock h t ↔ h s = h t := by
  wlog hst : s ≤ t generalizing s t
  · rw [eq_comm, this t s (le_of_not_ge hst), eq_comm]
  constructor
  · intro e
    by_contra hne
    exact (clock_lt h (lt_of_le_of_ne hst fun h' => hne (by rw [h'])) hne).ne e
  · intro e
    simp only [clock, osc_eq H _ hst e]

/-- **A path whose fibres are intervals is an arc run through by a nondecreasing clock.** -/
theorem exists_arc_of_fibres (h : C(I, X))
    (H : ∀ s t, s ≤ t → h s = h t → ∀ u ∈ Icc s t, h u = h s) (hne : h 0 ≠ h 1) :
    ∃ (g : C(I, X)) (Φ : C(I, I)), Function.Injective g ∧ Monotone Φ ∧ Function.Surjective Φ ∧
      Φ 0 = 0 ∧ Φ 1 = 1 ∧ ∀ t, g (Φ t) = h t := by
  have hM : 0 < clock h 1 := by simpa [clock_zero] using clock_lt h zero_lt_one hne
  have h0 : ∀ t, 0 ≤ clock h t := fun t => by
    simpa [clock_zero] using clock_mono h (unitInterval.nonneg' (t := t))
  let Φ : C(I, I) := ⟨fun t => ⟨clock h t / clock h 1, div_nonneg (h0 t) hM.le,
    (div_le_one hM).2 (clock_mono h unitInterval.le_one')⟩,
    ((clock_continuous h).div_const _).subtype_mk _⟩
  have hΦ0 : Φ 0 = 0 := Subtype.ext (by simp [Φ, clock_zero])
  have hΦ1 : Φ 1 = 1 := Subtype.ext (by simp [Φ, hM.ne'])
  have hs : Function.Surjective Φ := fun x =>
    mem_range_of_exists_le_of_exists_ge Φ.continuous ⟨0, by rw [hΦ0]; exact unitInterval.nonneg'⟩
      ⟨1, by rw [hΦ1]; exact unitInterval.le_one'⟩
  have hΦ : ∀ s t, Φ s = Φ t ↔ h s = h t := fun s t => by
    rw [← clock_eq_iff H, Subtype.ext_iff]
    exact div_left_inj' hM.ne'
  have hq : IsQuotientMap Φ := Φ.continuous.isClosedMap.isQuotientMap Φ.continuous hs
  have hg : ∀ t, hq.lift h (fun a b e => (hΦ a b).1 e) (Φ t) = h t := fun t =>
    DFunLike.congr_fun (hq.lift_comp h fun a b e => (hΦ a b).1 e) t
  refine ⟨hq.lift h fun a b e => (hΦ a b).1 e, Φ, ?_, ?_, hs, hΦ0, hΦ1, hg⟩
  · intro x y e
    obtain ⟨s, rfl⟩ := hs x
    obtain ⟨t, rfl⟩ := hs y
    rw [hg, hg] at e
    exact (hΦ s t).2 e
  · exact fun s t hst => Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right (clock_mono h hst) hM.le)

end ThickPoints.Dd
