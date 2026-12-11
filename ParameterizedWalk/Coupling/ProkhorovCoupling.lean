import BouRabeeGwynne.SubcouplingCompletion
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# A coupling from a small Lévy–Prokhorov distance (a weak form of Strassen's theorem)

Blueprint W4, proof of Theorem 7.1: "Strassen's theorem gives a coupling". Strassen's theorem is not in Mathlib; only the following weak form
is used, and it is proved here from Hall's marriage theorem:

* `exists_flow_of_forall_sum_le`: Hall's theorem with a defect, for real weights;
* `exists_coupling_of_levyProkhorovEDist_lt`: if `d^Pr(μ, ν) < η` for two probability measures on a separable metric space, there is a coupling
  `γ` of `μ` and `ν` with `γ[dist ≥ 3η] ≤ 4η`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ParameterizedWalk

section Flow

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Hall's theorem with a defect, for natural-number weights.** -/
theorem exists_nat_flow_of_forall_sum_le (A : ι → ℕ) (B : κ → ℕ) (D : ℕ) (R : ι → Finset κ)
    (hall : ∀ S : Finset ι, ∑ i ∈ S, A i ≤ ∑ j ∈ S.biUnion R, B j + D) :
    ∃ n : ι → κ → ℕ, (∀ i j, j ∉ R i → n i j = 0) ∧ (∀ i, ∑ j, n i j ≤ A i) ∧ (∀ j, ∑ i, n i j ≤ B j) ∧
      ∑ i, A i ≤ ∑ i, ∑ j, n i j + D := by
  classical
  let t : (Σ i, Fin (A i)) → Finset ((Σ j, Fin (B j)) ⊕ Fin D) := fun ℓ =>
    ((R ℓ.1).sigma fun j => (Finset.univ : Finset (Fin (B j)))).disjSum (Finset.univ : Finset (Fin D))
  have hHall : ∀ s : Finset (Σ i, Fin (A i)), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hsets : s.biUnion t =
        (((s.image Sigma.fst).biUnion R).sigma fun j => (Finset.univ : Finset (Fin (B j)))).disjSum
          (Finset.univ : Finset (Fin D)) := by
      ext r
      rcases r with ⟨j, l⟩ | r
      · simp only [t, Finset.mem_biUnion, Finset.inl_mem_disjSum, Finset.mem_sigma, Finset.mem_univ, and_true,
          Finset.mem_image]
        constructor
        · rintro ⟨ℓ, hℓ, hj⟩
          exact ⟨ℓ.1, ⟨ℓ, hℓ, rfl⟩, hj⟩
        · rintro ⟨i, ⟨ℓ, hℓ, rfl⟩, hj⟩
          exact ⟨ℓ, hℓ, hj⟩
      · obtain ⟨ℓ, hℓ⟩ := hs
        simp only [t, Finset.mem_biUnion, Finset.inr_mem_disjSum, Finset.mem_univ, iff_true]
        exact ⟨ℓ, hℓ, trivial⟩
    rw [hsets, Finset.card_disjSum, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hsub : s ⊆ (s.image Sigma.fst).sigma fun i => (Finset.univ : Finset (Fin (A i))) := by
      intro ℓ hℓ
      exact Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hℓ, Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_sigma] at this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact this.trans (hall _)
  obtain ⟨φ, hφinj, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  let g : (Σ i, Fin (A i)) → Option κ := fun ℓ => (φ ℓ).elim (fun r => some r.1) fun _ => none
  have hgsome : ∀ ℓ j, g ℓ = some j → φ ℓ ∈ (({j} : Finset κ).sigma fun j => (Finset.univ : Finset (Fin (B j)))).disjSum
      (∅ : Finset (Fin D)) := by
    intro ℓ j hj
    rcases hr : φ ℓ with ⟨j', l'⟩ | r
    · have : j' = j := by simpa [g, hr] using hj
      subst this
      simp
    · simp [g, hr] at hj
  have hgR : ∀ ℓ j, g ℓ = some j → j ∈ R ℓ.1 := by
    intro ℓ j hj
    have hm := hφt ℓ
    rcases hr : φ ℓ with ⟨j', l'⟩ | r
    · have : j' = j := by simpa [g, hr] using hj
      subst this
      rw [hr] at hm
      exact (Finset.mem_sigma.1 (Finset.inl_mem_disjSum.1 hm)).1
    · simp [g, hr] at hj
  have hgnone : ∀ ℓ, g ℓ = none → φ ℓ ∈ (∅ : Finset (Σ j, Fin (B j))).disjSum (Finset.univ : Finset (Fin D)) := by
    intro ℓ hℓ
    rcases hr : φ ℓ with ⟨j', l'⟩ | r
    · simp [g, hr] at hℓ
    · simp
  let n : ι → κ → ℕ := fun i j => (Finset.univ.filter fun k : Fin (A i) => g ⟨i, k⟩ = some j).card
  have hsig : ∀ j, (Finset.univ.filter fun ℓ : Σ i, Fin (A i) => g ℓ = some j) =
      Finset.univ.sigma fun i => Finset.univ.filter fun k : Fin (A i) => g ⟨i, k⟩ = some j := by
    intro j
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma]
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · intro i j hj
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk => hj ?_)
    exact hgR ⟨i, k⟩ j hk
  · intro i
    have hdisj : (∑ j, n i j) =
        (Finset.univ.biUnion fun j => Finset.univ.filter fun k : Fin (A i) => g ⟨i, k⟩ = some j).card := by
      rw [Finset.card_biUnion]
      intro j _ j' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro k _ hk hk'
      exact hne (Option.some.inj (hk.symm.trans hk'))
    rw [hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  · intro j
    have hu : (∑ i, n i j) = (Finset.univ.filter fun ℓ : Σ i, Fin (A i) => g ℓ = some j).card := by
      rw [hsig, Finset.card_sigma]
    rw [hu]
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun ℓ : Σ i, Fin (A i) => g ℓ = some j)
      (t := (({j} : Finset κ).sigma fun j => (Finset.univ : Finset (Fin (B j)))).disjSum (∅ : Finset (Fin D))) φ
      (fun ℓ hℓ => hgsome ℓ j (Finset.mem_filter.1 hℓ).2) hφinj.injOn
    simpa [Finset.card_disjSum, Finset.card_sigma] using this
  · have hnone : (Finset.univ.filter fun ℓ : Σ i, Fin (A i) => g ℓ = none).card ≤ D := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun ℓ : Σ i, Fin (A i) => g ℓ = none)
        (t := (∅ : Finset (Σ j, Fin (B j))).disjSum (Finset.univ : Finset (Fin D))) φ
        (fun ℓ hℓ => hgnone ℓ (Finset.mem_filter.1 hℓ).2) hφinj.injOn
      simpa [Finset.card_disjSum] using this
    have hcardL : (Finset.univ : Finset (Σ i, Fin (A i))).card = ∑ i, A i := by
      simp [Fintype.card_sigma]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Σ i, Fin (A i))))
      (t := (Finset.univ : Finset (Option κ))) (f := g) (fun _ _ => Finset.mem_univ _)
    rw [hcardL, Fintype.sum_option] at hfib
    have hsum : ∑ j, (Finset.univ.filter fun ℓ : Σ i, Fin (A i) => g ℓ = some j).card = ∑ i, ∑ j, n i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsig, Finset.card_sigma]
    rw [hfib, hsum]
    omega

/-- **Hall's theorem with a defect, for real weights.** If `a(S) ≤ b(R(S)) + c` for all sets `S`, then for each `ε > 0` there is a flow `f ≥ 0`
supported on the relation `R`, with row sums at most `a`, column sums at most `b` and total mass at least `a(ι) - c - ε`. -/
theorem exists_flow_of_forall_sum_le (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (R : ι → Finset κ)
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hall : ∀ S : Finset ι, ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion R, b j + c) :
    ∃ f : ι → κ → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, j ∉ R i → f i j = 0) ∧ (∀ i, ∑ j, f i j ≤ a i) ∧
      (∀ j, ∑ i, f i j ≤ b j) ∧ ∑ i, a i - c - ε ≤ ∑ i, ∑ j, f i j := by
  classical
  -- the scale `M`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ((Fintype.card ι : ℝ) + Fintype.card κ + 1) / ε < M := exists_nat_gt _
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  let A : ι → ℕ := fun i => ⌊(M : ℝ) * a i⌋₊
  let B : κ → ℕ := fun j => ⌊(M : ℝ) * b j⌋₊
  let D : ℕ := ⌈(M : ℝ) * c⌉₊ + Fintype.card κ
  have hA : ∀ i, (A i : ℝ) ≤ M * a i := fun i => Nat.floor_le (mul_nonneg hMpos.le (ha i))
  have hA' : ∀ i, (M : ℝ) * a i < A i + 1 := fun i => Nat.lt_floor_add_one _
  have hB : ∀ j, (B j : ℝ) ≤ M * b j := fun j => Nat.floor_le (mul_nonneg hMpos.le (hb j))
  have hB' : ∀ j, (M : ℝ) * b j < B j + 1 := fun j => Nat.lt_floor_add_one _
  have hHall : ∀ S : Finset ι, ∑ i ∈ S, A i ≤ ∑ j ∈ S.biUnion R, B j + D := by
    intro S
    have h₁ : ∑ i ∈ S, (A i : ℝ) ≤ M * ∑ i ∈ S, a i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hA i
    have h₂ : (M : ℝ) * ∑ i ∈ S, a i ≤ M * ∑ j ∈ S.biUnion R, b j + M * c := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hall S) hMpos.le
    have h₃ : (M : ℝ) * ∑ j ∈ S.biUnion R, b j ≤ ∑ j ∈ S.biUnion R, (B j : ℝ) + Fintype.card κ := by
      calc (M : ℝ) * ∑ j ∈ S.biUnion R, b j = ∑ j ∈ S.biUnion R, (M : ℝ) * b j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ S.biUnion R, ((B j : ℝ) + 1) := Finset.sum_le_sum fun j _ => (hB' j).le
        _ = ∑ j ∈ S.biUnion R, (B j : ℝ) + (S.biUnion R).card := by
          rw [Finset.sum_add_distrib]; simp
        _ ≤ ∑ j ∈ S.biUnion R, (B j : ℝ) + Fintype.card κ := by
          gcongr
          exact Finset.card_le_univ _
    have h₄ : (M : ℝ) * c ≤ ⌈(M : ℝ) * c⌉₊ := Nat.le_ceil _
    have hreal : (∑ i ∈ S, (A i : ℝ)) ≤ ∑ j ∈ S.biUnion R, (B j : ℝ) + D := by
      simp only [D]
      push_cast
      linarith
    exact_mod_cast hreal
  obtain ⟨n, hnR, hnrow, hncol, hntot⟩ := exists_nat_flow_of_forall_sum_le A B D R hHall
  refine ⟨fun i j => (n i j : ℝ) / M, fun i j => by positivity, ?_, ?_, ?_, ?_⟩
  · intro i j hj
    simp [hnR i j hj]
  · intro i
    have hreal : (∑ j, (n i j : ℝ)) ≤ A i := by exact_mod_cast hnrow i
    calc ∑ j, (n i j : ℝ) / M = (∑ j, (n i j : ℝ)) / M := by rw [Finset.sum_div]
      _ ≤ (A i : ℝ) / M := by gcongr
      _ ≤ a i := by
        rw [div_le_iff₀ hMpos, mul_comm]
        exact hA i
  · intro j
    have hreal : (∑ i, (n i j : ℝ)) ≤ B j := by exact_mod_cast hncol j
    calc ∑ i, (n i j : ℝ) / M = (∑ i, (n i j : ℝ)) / M := by rw [Finset.sum_div]
      _ ≤ (B j : ℝ) / M := by gcongr
      _ ≤ b j := by
        rw [div_le_iff₀ hMpos, mul_comm]
        exact hB j
  · have hsplitR : (∑ i, (A i : ℝ)) ≤ ∑ i, ∑ j, (n i j : ℝ) + D := by
      exact_mod_cast hntot
    have hlow : (M : ℝ) * ∑ i, a i ≤ ∑ i, (A i : ℝ) + Fintype.card ι := by
      calc (M : ℝ) * ∑ i, a i = ∑ i, (M : ℝ) * a i := Finset.mul_sum _ _ _
        _ ≤ ∑ i, ((A i : ℝ) + 1) := Finset.sum_le_sum fun i _ => (hA' i).le
        _ = ∑ i, (A i : ℝ) + Fintype.card ι := by
          rw [Finset.sum_add_distrib]; simp
    have hDle : (D : ℝ) ≤ M * c + 1 + Fintype.card κ := by
      simp only [D]
      push_cast
      have := (Nat.ceil_lt_add_one (mul_nonneg hMpos.le hc)).le
      linarith
    have hMε : (Fintype.card ι : ℝ) + Fintype.card κ + 1 ≤ M * ε := by
      rw [div_lt_iff₀ hε] at hM
      exact hM.le
    have hsum : ∑ i, ∑ j, (n i j : ℝ) / M = (∑ i, ∑ j, (n i j : ℝ)) / M := by
      simp only [Finset.sum_div]
    rw [hsum, le_div_iff₀ hMpos]
    have : (∑ i, a i - c - ε) * (M : ℝ) = (M : ℝ) * ∑ i, a i - M * c - M * ε := by ring
    rw [this]
    linarith

end Flow

section Coupling

variable {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A separable pseudo-metric space has a measurable partition into countably many cells on which the distance is `< 2r`, indexed by `ℕ`. -/
lemma exists_measurable_partition_of_dist_lt (r : ℝ) (hr : 0 < r) [Nonempty E] :
    ∃ C : ℕ → Set E, (∀ k, MeasurableSet (C k)) ∧ Pairwise (Function.onFun Disjoint C) ∧ (⋃ k, C k) = univ ∧
      ∀ k, ∀ x ∈ C k, ∀ y ∈ C k, dist x y < 2 * r := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  let b : ℕ → Set E := fun k => ball (u k) r
  refine ⟨disjointed b, fun k => MeasurableSet.disjointed (fun k => isOpen_ball.measurableSet) k, disjoint_disjointed b, ?_, ?_⟩
  · rw [iUnion_disjointed]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := hu.exists_dist_lt x hr
    exact mem_iUnion.2 ⟨k, hk⟩
  · intro k x hx y hy
    have hx' := disjointed_subset b k hx
    have hy' := disjointed_subset b k hy
    calc dist x y ≤ dist x (u k) + dist (u k) y := dist_triangle _ _ _
      _ < r + r := by
        rw [dist_comm (u k) y]
        exact add_lt_add hx' hy'
      _ = 2 * r := by ring

/-- **A coupling from a small Lévy–Prokhorov distance** (weak form of Strassen's theorem). -/
theorem exists_coupling_of_levyProkhorovEDist_lt (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (h : levyProkhorovEDist μ ν < ENNReal.ofReal η) :
    ∃ γ : Measure (E × E), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      γ {p | 3 * η ≤ dist p.1 p.2} ≤ ENNReal.ofReal (4 * η) := by
  classical
  have : Nonempty E := nonempty_of_isProbabilityMeasure μ
  obtain ⟨C, hCm, hCd, hCu, hCdist⟩ := exists_measurable_partition_of_dist_lt (E := E) (η / 2) (by positivity)
  -- finitely many cells carry most of the mass
  have hlim : ∀ m : Measure E, IsProbabilityMeasure m →
      ∃ N₀, ∀ N ≥ N₀, m (⋃ k ∈ Finset.range N, C k)ᶜ ≤ ENNReal.ofReal η := by
    intro m hm
    have hmono : Monotone fun N => ⋃ k ∈ Finset.range N, C k := by
      intro N N' hNN'
      exact biUnion_subset_biUnion_left fun k hk => by
        simp only [Finset.coe_range, mem_Iio] at hk ⊢
        omega
    have hunion : (⋃ N, ⋃ k ∈ Finset.range N, C k) = univ := by
      rw [← hCu]
      ext x
      simp only [mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨N, k, -, hk⟩
        exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, k, by omega, hk⟩
    have ht : Tendsto (fun N => m (⋃ k ∈ Finset.range N, C k)ᶜ) atTop (𝓝 0) := by
      have hanti : Antitone fun N => (⋃ k ∈ Finset.range N, C k)ᶜ := fun _ _ hNN' => compl_subset_compl.2 (hmono hNN')
      have hmeas : ∀ N, MeasurableSet (⋃ k ∈ Finset.range N, C k)ᶜ := fun N =>
        (Finset.measurableSet_biUnion _ fun k _ => hCm k).compl
      have := tendsto_measure_iInter_atTop (μ := m) (fun N => (hmeas N).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      rwa [← compl_iUnion, hunion, compl_univ, measure_empty] at this
    have hev : ∀ᶠ N in atTop, m (⋃ k ∈ Finset.range N, C k)ᶜ ≤ ENNReal.ofReal η :=
      ht.eventually_le_const (ENNReal.ofReal_pos.2 hη)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    exact ⟨N₀, hN₀⟩
  obtain ⟨N₁, hN₁⟩ := hlim μ inferInstance
  obtain ⟨N₂, hN₂⟩ := hlim ν inferInstance
  set N := max N₁ N₂ with hN
  have hμtail := hN₁ N (le_max_left _ _)
  have hνtail := hN₂ N (le_max_right _ _)
  set Cell : Set E := ⋃ k ∈ Finset.range N, C k with hCell
  have hCellm : MeasurableSet Cell := Finset.measurableSet_biUnion _ fun k _ => hCm k
  let I : Fin N → Set E := fun i => C i
  have hIm : ∀ i, MeasurableSet (I i) := fun i => hCm i
  have hId : Pairwise (Function.onFun Disjoint I) := fun i j hij => hCd (fun h => hij (Fin.ext h))
  have hIu : (⋃ i, I i) = Cell := by
    ext x
    simp only [I, hCell, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, i.2, hi⟩
    · rintro ⟨k, hk, hx⟩
      exact ⟨⟨k, hk⟩, hx⟩
  let a : Fin N → ℝ := fun i => (μ (I i)).toReal
  let b : Fin N → ℝ := fun j => (ν (I j)).toReal
  let R : Fin N → Finset (Fin N) := fun i => Finset.univ.filter fun j => ∃ x ∈ I i, ∃ y ∈ I j, dist x y < η
  have hsumμ : ∀ S : Finset (Fin N), μ (⋃ i ∈ S, I i) = ENNReal.ofReal (∑ i ∈ S, a i) := by
    intro S
    rw [measure_biUnion_finset (fun i _ j _ hij => hId hij) fun i _ => hIm i,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hsumν : ∀ S : Finset (Fin N), ν (⋃ i ∈ S, I i) = ENNReal.ofReal (∑ i ∈ S, b i) := by
    intro S
    rw [measure_biUnion_finset (fun i _ j _ hij => hId hij) fun i _ => hIm i,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hall : ∀ S : Finset (Fin N), ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion R, b j + 2 * η := by
    intro S
    set B : Set E := ⋃ i ∈ S, I i with hB
    have hBm : MeasurableSet B := Finset.measurableSet_biUnion _ fun i _ => hIm i
    have h₁ := left_measure_le_of_levyProkhorovEDist_lt h hBm
    rw [ENNReal.toReal_ofReal hη.le] at h₁
    have hthick : thickening η B ⊆ (⋃ j ∈ S.biUnion R, I j) ∪ Cellᶜ := by
      intro y hy
      by_cases hyC : y ∈ Cell
      · left
        rw [← hIu] at hyC
        obtain ⟨j, hj⟩ := mem_iUnion.1 hyC
        obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        refine mem_iUnion₂.2 ⟨j, Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hxi, y, hj, ?_⟩⟩, hj⟩
        rwa [dist_comm]
      · exact Or.inr hyC
    have h₂ : ν (thickening η B) ≤ ENNReal.ofReal (∑ j ∈ S.biUnion R, b j) + ENNReal.ofReal η := by
      calc ν (thickening η B) ≤ ν ((⋃ j ∈ S.biUnion R, I j) ∪ Cellᶜ) := measure_mono hthick
        _ ≤ ν (⋃ j ∈ S.biUnion R, I j) + ν Cellᶜ := measure_union_le _ _
        _ ≤ _ := by rw [hsumν]; gcongr
    have h₃ : ENNReal.ofReal (∑ i ∈ S, a i) ≤ ENNReal.ofReal (∑ j ∈ S.biUnion R, b j + 2 * η) := by
      have hb0 : 0 ≤ ∑ j ∈ S.biUnion R, b j := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      rw [← hsumμ, two_mul, ← add_assoc, ENNReal.ofReal_add (by positivity) hη.le, ENNReal.ofReal_add hb0 hη.le]
      exact h₁.trans (by gcongr)
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have hb0 : 0 ≤ ∑ j ∈ S.biUnion R, b j := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      positivity)).1 h₃
  obtain ⟨f, hf0, hfR, hfrow, hfcol, hftot⟩ := exists_flow_of_forall_sum_le a b (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) R (c := 2 * η) (ε := η) (by positivity) hη hall
  -- the sub-coupling
  let wt : Fin N → Fin N → ℝ≥0∞ := fun i j => ENNReal.ofReal (f i j / (a i * b j))
  let ρ : Measure (E × E) := ∑ i, ∑ j, wt i j • (μ.restrict (I i)).prod (ν.restrict (I j))
  have hfa : ∀ i j, f i j ≤ a i := fun i j =>
    (Finset.single_le_sum (fun j _ => hf0 i j) (Finset.mem_univ j)).trans (hfrow i)
  have hfb : ∀ i j, f i j ≤ b j := fun i j =>
    (Finset.single_le_sum (f := fun i => f i j) (fun i _ => hf0 i j) (Finset.mem_univ i)).trans (hfcol j)
  -- the mass of a term
  have hwt : ∀ i j, wt i j * ENNReal.ofReal (b j) = ENNReal.ofReal (f i j / a i) := by
    intro i j
    rw [← ENNReal.ofReal_mul (by have := hf0 i j; have : 0 ≤ a i := ENNReal.toReal_nonneg; have : 0 ≤ b j := ENNReal.toReal_nonneg; positivity)]
    congr 1
    by_cases hb : b j = 0
    · have : f i j = 0 := le_antisymm (by simpa [hb] using hfb i j) (hf0 i j)
      simp [this]
    · field_simp
  have hwt' : ∀ i j, wt i j * ENNReal.ofReal (a i) = ENNReal.ofReal (f i j / b j) := by
    intro i j
    rw [← ENNReal.ofReal_mul (by have := hf0 i j; have : 0 ≤ a i := ENNReal.toReal_nonneg; have : 0 ≤ b j := ENNReal.toReal_nonneg; positivity)]
    congr 1
    by_cases ha : a i = 0
    · have : f i j = 0 := le_antisymm (by simpa [ha] using hfa i j) (hf0 i j)
      simp [this]
    · field_simp
  have hνI : ∀ j, ν (I j) = ENNReal.ofReal (b j) := fun j => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hμI : ∀ i, μ (I i) = ENNReal.ofReal (a i) := fun i => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  -- the mass of a rectangle
  have hrect : ∀ {s t : Set E}, MeasurableSet s → MeasurableSet t →
      ρ (s ×ˢ t) = ∑ i, ∑ j, wt i j * (μ (s ∩ I i) * ν (t ∩ I j)) := by
    intro s t hs ht
    simp only [ρ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.restrict_apply hs, Measure.restrict_apply ht]
  have hsum_le : ∀ (w : Fin N → ℝ≥0∞) {s : Set E} (m : Measure E), MeasurableSet s → (∀ i, w i ≤ 1) →
      ∑ i, w i * m (s ∩ I i) ≤ m s := by
    intro w s m hs hw
    calc ∑ i, w i * m (s ∩ I i) ≤ ∑ i, m (s ∩ I i) :=
          Finset.sum_le_sum fun i _ => (mul_le_of_le_one_left' (hw i))
      _ = m (⋃ i ∈ (Finset.univ : Finset (Fin N)), s ∩ I i) :=
          (measure_biUnion_finset (fun i _ j _ hij => (hId hij).mono inter_subset_right inter_subset_right)
            fun i _ => hs.inter (hIm i)).symm
      _ ≤ m s := measure_mono (iUnion₂_subset fun i _ => inter_subset_left)
  have hrow1 : ∀ i, ∑ j, ENNReal.ofReal (f i j / a i) ≤ 1 := by
    intro i
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hf0 i j) ENNReal.toReal_nonneg), ← Finset.sum_div]
    refine ENNReal.ofReal_le_one.2 ?_
    change (∑ j, f i j) / a i ≤ 1
    by_cases ha : a i = 0
    · rw [ha, div_zero]
      exact zero_le_one
    · have ha' : 0 < a i := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)
      rw [div_le_one ha']
      exact hfrow i
  have hcol1 : ∀ j, ∑ i, ENNReal.ofReal (f i j / b j) ≤ 1 := by
    intro j
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hf0 i j) ENNReal.toReal_nonneg), ← Finset.sum_div]
    refine ENNReal.ofReal_le_one.2 ?_
    change (∑ i, f i j) / b j ≤ 1
    by_cases hb : b j = 0
    · rw [hb, div_zero]
      exact zero_le_one
    · have hb' : 0 < b j := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
      rw [div_le_one hb']
      exact hfcol j
  have hρfst : ρ.fst ≤ μ := by
    refine Measure.le_iff.2 fun s hs => ?_
    have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set E) := by ext p; simp
    rw [Measure.fst_apply hs, hset, hrect hs MeasurableSet.univ]
    have hterm : ∀ i j, wt i j * (μ (s ∩ I i) * ν (univ ∩ I j)) = ENNReal.ofReal (f i j / a i) * μ (s ∩ I i) := by
      intro i j
      rw [univ_inter, hνI, ← hwt, mul_comm (μ _), mul_assoc]
    calc ∑ i, ∑ j, wt i j * (μ (s ∩ I i) * ν (univ ∩ I j))
        = ∑ i, (∑ j, ENNReal.ofReal (f i j / a i)) * μ (s ∩ I i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => hterm i j
      _ ≤ μ s := hsum_le _ μ hs hrow1
  have hρsnd : ρ.snd ≤ ν := by
    refine Measure.le_iff.2 fun t ht => ?_
    have hset : Prod.snd ⁻¹' t = (univ : Set E) ×ˢ t := by ext p; simp
    rw [Measure.snd_apply ht, hset, hrect MeasurableSet.univ ht, Finset.sum_comm]
    have hterm : ∀ i j, wt i j * (μ (univ ∩ I i) * ν (t ∩ I j)) = ENNReal.ofReal (f i j / b j) * ν (t ∩ I j) := by
      intro i j
      rw [univ_inter, hμI, ← hwt']
      ring
    calc ∑ j, ∑ i, wt i j * (μ (univ ∩ I i) * ν (t ∩ I j))
        = ∑ j, (∑ i, ENNReal.ofReal (f i j / b j)) * ν (t ∩ I j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => hterm i j
      _ ≤ ν t := hsum_le _ ν ht hcol1
  have hρfin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [← Measure.fst_univ]
    exact (hρfst _).trans_lt (measure_lt_top _ _)
  -- the total mass of the sub-coupling
  have hρuniv : ENNReal.ofReal (1 - 4 * η) ≤ ρ univ := by
    have hterm : ∀ i j, wt i j * (μ (univ ∩ I i) * ν (univ ∩ I j)) = ENNReal.ofReal (f i j) := by
      intro i j
      rw [univ_inter, univ_inter, hνI, hμI, mul_comm (ENNReal.ofReal (a i)), ← mul_assoc, hwt,
        ← ENNReal.ofReal_mul (div_nonneg (hf0 i j) ENNReal.toReal_nonneg)]
      congr 1
      by_cases ha : a i = 0
      · have : f i j = 0 := le_antisymm (by simpa [ha] using hfa i j) (hf0 i j)
        simp [this]
      · exact div_mul_cancel₀ (f i j) ha
    have hu : ρ univ = ENNReal.ofReal (∑ i, ∑ j, f i j) := by
      rw [← univ_prod_univ, hrect MeasurableSet.univ MeasurableSet.univ]
      simp_rw [hterm]
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf0 i j]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_sum_of_nonneg fun j _ => hf0 i j).symm
    rw [hu]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmass : 1 - η ≤ ∑ i, a i := by
      have hle : (1 : ℝ≥0∞) ≤ μ Cell + ENNReal.ofReal η := by
        calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
          _ = μ (Cell ∪ Cellᶜ) := by rw [union_compl_self]
          _ ≤ μ Cell + μ Cellᶜ := measure_union_le _ _
          _ ≤ _ := by gcongr
      have hsumC : μ Cell = ENNReal.ofReal (∑ i, a i) := by
        rw [← hsumμ, ← hIu]
        simp
      rw [hsumC, ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hη.le,
        ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by
          have : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
          positivity)] at hle
      linarith
    linarith
  -- the bad event is not charged
  have hbad : ρ {p | 3 * η ≤ dist p.1 p.2} = 0 := by
    simp only [ρ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ R i
    · have hprod : (μ.restrict (I i)).prod (ν.restrict (I j)) {p | 3 * η ≤ dist p.1 p.2} = 0 := by
        rw [Measure.prod_restrict, Measure.restrict_apply' ((hIm i).prod (hIm j))]
        convert measure_empty (μ := μ.prod ν)
        refine eq_empty_iff_forall_notMem.2 ?_
        rintro p ⟨hp, hpi, hpj⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.1 hj).2
        have h₁ := hCdist i p.1 hpi x hx
        have h₂ := hCdist j y hy p.2 hpj
        have h₃ : dist p.1 p.2 ≤ dist p.1 x + dist x y + dist y p.2 := dist_triangle4 _ _ _ _
        have h₄ : 3 * η ≤ dist p.1 p.2 := hp
        linarith
      rw [hprod, mul_zero]
    · have : wt i j = 0 := by simp [wt, hfR i j hj]
      rw [this, zero_mul]
  refine ⟨BouRabeeGwynne.completeSubcoupling μ ν ρ,
    BouRabeeGwynne.completeSubcoupling_isProbabilityMeasure μ ν ρ hρfst hρsnd,
    BouRabeeGwynne.completeSubcoupling_fst μ ν ρ hρfst hρsnd,
    BouRabeeGwynne.completeSubcoupling_snd μ ν ρ hρfst hρsnd, ?_⟩
  refine (BouRabeeGwynne.completeSubcoupling_bad_event_le μ ν ρ hρfst hρsnd hbad).trans ?_
  refine (tsub_le_iff_right.2 ?_)
  by_cases hsm : 4 * η ≤ 1
  · have : (1 : ℝ≥0∞) = ENNReal.ofReal (4 * η) + ENNReal.ofReal (1 - 4 * η) := by
      rw [← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_one]
      congr 1
      ring
    rw [this]
    gcongr
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 * η) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (not_le.1 hsm).le
    exact h1.trans le_self_add

end Coupling

end ParameterizedWalk
