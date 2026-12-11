import PositiveQMetric.S20.S20CoreMeas

/-!
# S20c-SupBorel, generic lemmas

* `s20sb_measurableSet_of_relOpen`: a relatively open subset of a measurable set is measurable.
* `s20sb_mem_of_rat`: a continuous curve on `[a, b]` lies in a closed set as soon as its rational
  times in `(a, b)` do.
* `s20sb_curveLength_eq_iSup_grid`: the length of a continuous curve on `[0, 1]` is the supremum of
  its uniform-grid sums.
* `s20sbTube`, `s20sb_exists_tube`: finite unions of sets of a countable basis (the "rational
  tubes"); a compact subset of an open set lies in such a tube inside the open set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- A relatively open subset of a measurable set is measurable. -/
theorem s20sb_measurableSet_of_relOpen {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E A : Set X} (hE : MeasurableSet E) (hAE : A ⊆ E)
    (h : ∀ o ∈ A, ∀ᶠ o' in 𝓝[E] o, o' ∈ A) : MeasurableSet A := by
  have key : ∀ o ∈ A, ∃ U : Set X, IsOpen U ∧ o ∈ U ∧ U ∩ E ⊆ A := by
    intro o ho
    have h1 := h o ho
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨U, hU, hUo, hoU⟩ := eventually_nhds_iff.mp h1
    exact ⟨U, hUo, hoU, fun x hx => hU x hx.1 hx.2⟩
  choose! U hUo hoU hUA using key
  have hA : A = (⋃ o ∈ A, U o) ∩ E := by
    ext x
    constructor
    · intro hx
      exact ⟨mem_biUnion hx (hoU x hx), hAE hx⟩
    · rintro ⟨hx, hxE⟩
      obtain ⟨o, ho, hxo⟩ := mem_iUnion₂.mp hx
      exact hUA o ho ⟨hxo, hxE⟩
  rw [hA]
  exact (isOpen_biUnion fun o ho => hUo o ho).measurableSet.inter hE

/-- A curve continuous on `[a, b]` (`a < b`) lies in a closed set on `[a, b]` as soon as it does at
the rational times of `(a, b)`. -/
theorem s20sb_mem_of_rat {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {C : Set X} (hC : IsClosed C)
    (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo a b → f q ∈ C) : ∀ t ∈ Icc a b, f t ∈ C := by
  intro t ht
  by_contra hft
  have hopen : (Cᶜ : Set X) ∈ 𝓝 (f t) := hC.isOpen_compl.mem_nhds hft
  have h2 : f ⁻¹' Cᶜ ∈ 𝓝[Icc a b] t := hf t ht hopen
  rw [Metric.mem_nhdsWithin_iff] at h2
  obtain ⟨ε, hε, hsub⟩ := h2
  have hlt : max a (t - ε) < min b (t + ε) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht.1]⟩, by linarith [ht.2], by linarith⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hqI : (q : ℝ) ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hq1, lt_of_lt_of_le hq2 (min_le_left _ _)⟩
  have hqball : (q : ℝ) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right a (t - ε)]
    · linarith [min_le_right b (t + ε)]
  exact hsub ⟨hqball, Ioo_subset_Icc_self hqI⟩ (h q hqI)

/-! ### Lengths through uniform grids -/

/-- Telescoping of consecutive `Ico` sums along a monotone chain. -/
theorem s20sb_sum_Ico_chain {M : Type*} [AddCommMonoid M] (g : ℕ → M) {a : ℕ → ℕ}
    (ha : Monotone a) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Ico (a i) (a (i + 1)), g k =
      ∑ k ∈ Finset.Ico (a 0) (a n), g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_Ico_consecutive _ (ha (Nat.zero_le n)) (ha (Nat.le_succ n))]

/-- The uniform grid point `k / (N + 1)`. -/
def s20sbGrid (N k : ℕ) : ℝ := (k : ℝ) / ((N : ℝ) + 1)

/-- The grid sum of `f` at mesh `1 / (N + 1)`. -/
def s20sbGridSum {X : Type*} [PseudoEMetricSpace X] (f : ℝ → X) (N : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (N + 1), edist (f (s20sbGrid N (k + 1))) (f (s20sbGrid N k))

/-- The floor approximation `⌊(N + 1) x⌋ / (N + 1)` of `x ∈ [0, 1]`. -/
theorem s20sb_floor_approx (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    s20sbGrid N ⌊((N : ℝ) + 1) * x⌋₊ ∈ Icc (0 : ℝ) 1 ∧
      |s20sbGrid N ⌊((N : ℝ) + 1) * x⌋₊ - x| ≤ 1 / ((N : ℝ) + 1) ∧
      ⌊((N : ℝ) + 1) * x⌋₊ ≤ N + 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hy0 : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx.1
  have hfl := Nat.floor_le hy0
  have hlt := Nat.lt_floor_add_one (((N : ℝ) + 1) * x)
  have hle : ((N : ℝ) + 1) * x ≤ (N : ℝ) + 1 := by nlinarith [hx.2]
  have hfN : ⌊((N : ℝ) + 1) * x⌋₊ ≤ N + 1 := by
    have h2 : ⌊((N : ℝ) + 1)⌋₊ = N + 1 := by
      rw [show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring]
      exact Nat.floor_natCast _
    exact (Nat.floor_le_floor hle).trans h2.le
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hN.le, ?_⟩, ?_, hfN⟩
  · rw [s20sbGrid, div_le_one hN]
    exact_mod_cast hfN
  · have key : s20sbGrid N ⌊((N : ℝ) + 1) * x⌋₊ - x =
        ((⌊((N : ℝ) + 1) * x⌋₊ : ℝ) - ((N : ℝ) + 1) * x) / ((N : ℝ) + 1) := by
      unfold s20sbGrid
      rw [eq_div_iff hN.ne', sub_mul, div_mul_cancel₀ _ hN.ne']
      ring
    rw [key, abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    rw [abs_le]
    constructor <;> linarith

/-- **The length of a continuous curve on `[0, 1]` is the supremum of its uniform-grid sums.** -/
theorem s20sb_curveLength_eq_iSup_grid {X : Type*} [PseudoEMetricSpace X] {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 1)) :
    curveLength f 0 1 = ⨆ N : ℕ, s20sbGridSum f N := by
  apply le_antisymm
  · -- every partition sum is a limit of grid-point partition sums, each below a grid sum
    unfold curveLength eVariationOn
    refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
    dsimp only
    let a : ℕ → ℕ → ℕ := fun N i => ⌊((N : ℝ) + 1) * u i⌋₊
    have ha : ∀ N, Monotone (a N) := fun N i j hij =>
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hu hij) (by positivity))
    have hbound : ∀ N, ∑ i ∈ Finset.range n,
        edist (f (s20sbGrid N (a N (i + 1)))) (f (s20sbGrid N (a N i))) ≤ s20sbGridSum f N := by
      intro N
      calc ∑ i ∈ Finset.range n, edist (f (s20sbGrid N (a N (i + 1)))) (f (s20sbGrid N (a N i)))
          ≤ ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Ico (a N i) (a N (i + 1)),
              edist (f (s20sbGrid N k)) (f (s20sbGrid N (k + 1))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [edist_comm]
            exact edist_le_Ico_sum_edist (fun k => f (s20sbGrid N k)) (ha N (Nat.le_succ i))
        _ = ∑ k ∈ Finset.Ico (a N 0) (a N n),
              edist (f (s20sbGrid N k)) (f (s20sbGrid N (k + 1))) :=
            s20sb_sum_Ico_chain _ (ha N) n
        _ ≤ ∑ k ∈ Finset.range (N + 1), edist (f (s20sbGrid N k)) (f (s20sbGrid N (k + 1))) := by
            apply Finset.sum_le_sum_of_subset
            intro k hk
            rw [Finset.mem_Ico] at hk
            rw [Finset.mem_range]
            exact lt_of_lt_of_le hk.2 (s20sb_floor_approx N (us n)).2.2
        _ = s20sbGridSum f N := by
            unfold s20sbGridSum
            exact Finset.sum_congr rfl fun k _ => edist_comm _ _
    have hconv : ∀ i, Tendsto (fun N => f (s20sbGrid N (a N i))) atTop (𝓝 (f (u i))) := by
      intro i
      have hlim : Tendsto (fun N : ℕ => s20sbGrid N (a N i)) atTop (𝓝[Icc 0 1] (u i)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, Eventually.of_forall fun N => (s20sb_floor_approx N (us i)).1⟩
        have h0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h0
        rw [Real.norm_eq_abs]
        exact (s20sb_floor_approx N (us i)).2.1
      exact (hf (u i) (us i)).tendsto.comp hlim
    have hsum : Tendsto (fun N => ∑ i ∈ Finset.range n,
        edist (f (s20sbGrid N (a N (i + 1)))) (f (s20sbGrid N (a N i)))) atTop
        (𝓝 (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)))) :=
      tendsto_finsetSum _ fun i _ => (hconv (i + 1)).edist (hconv i)
    exact le_of_tendsto' hsum fun N => (hbound N).trans (le_iSup (s20sbGridSum f) N)
  · refine iSup_le fun N => ?_
    unfold curveLength s20sbGridSum
    let u : ℕ → ℝ := fun k => s20sbGrid N (min k (N + 1))
    have hu : Monotone u := fun i j hij => by
      unfold u s20sbGrid
      gcongr
    have us : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k => by
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, ?_⟩
      show s20sbGrid N (min k (N + 1)) ≤ 1
      unfold s20sbGrid
      rw [div_le_one hN]
      exact_mod_cast min_le_right k (N + 1)
    have h := eVariationOn.sum_le (f := f) (n := N + 1) hu us
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) h
    rw [Finset.mem_range] at hk
    simp only [u, min_eq_left (Nat.succ_le_of_lt hk), min_eq_left hk.le]

/-! ### Rational tubes -/

/-- The index type of the tubes: finite sets of members of the countable basis. -/
abbrev S20sbTubeIx (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :=
  Finset (TopologicalSpace.countableBasis X)

instance s20sb_countable_tubeIx (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    Countable (S20sbTubeIx X) := by
  have : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  exact Finset.countable

/-- The tube of an index: the union of its basis sets. -/
def s20sbTube {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (s : S20sbTubeIx X) : Set X :=
  ⋃ b ∈ s, (b : Set X)

theorem s20sb_isOpen_tube {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (s : S20sbTubeIx X) : IsOpen (s20sbTube s) :=
  isOpen_biUnion fun b _ => TopologicalSpace.isOpen_of_mem_countableBasis b.2

/-- A compact subset of an open set lies in a tube inside the open set. -/
theorem s20sb_exists_tube {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ s : S20sbTubeIx X, K ⊆ s20sbTube s ∧ s20sbTube s ⊆ U := by
  classical
  let ι := {b : TopologicalSpace.countableBasis X // (b : Set X) ⊆ U}
  have hcov : K ⊆ ⋃ i : ι, (i.1 : Set X) := by
    intro x hx
    obtain ⟨v, hv, hxv, hvU⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
      (hKU hx) hU
    exact mem_iUnion.mpr ⟨⟨⟨v, hv⟩, hvU⟩, hxv⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : ι => (i.1 : Set X))
    (fun i => TopologicalSpace.isOpen_of_mem_countableBasis i.1.2) hcov
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨i.1, Finset.mem_image_of_mem _ hi, hxi⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    exact i.2 hxb

end PositiveQMetric
