import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import ParameterizedWalk.Coupling.StepChain
import ParameterizedWalk.Coupling.Grid

/-!
# The limit of the chain variables (abstract form of Paper Lemma 7.B)

Blueprint W4 §7. The states of the chains are in `ChainState d = ℝ^d × [0, ∞)`, a state `(x, s)` being a position and a time increment. From
the first `m + 2` states `(x_k, T_k - T_{k-1})`, `1 ≤ k ≤ m + 2`, the start `x₀` and the first grid point `γ`, the map `chainVariable` computes
the random variable `𝒴 = (K ∧ (m + 1), (x_k, T_k)_{k ≤ m + 2})` of the blueprint. It is continuous at the chains with all positions off the cuts `H`
(`tendsto_chainVariable`). Hence two chains with kernels continuous off `H` and with the same limit laws have asymptotically equal `𝒴`
(`tendsto_levyProkhorovEDist_chainVariable`).

* `weakTendsto_of_tendsto_levyProkhorovEDist`, `WeakTendsto.tendsto_levyProkhorovEDist`: Lévy–Prokhorov and weak convergence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

section Bridge

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Convergence in the Lévy–Prokhorov distance implies weak convergence. -/
theorem weakTendsto_of_tendsto_levyProkhorovEDist {ι : Type*} {F : Filter ι} {μs : ι → Measure S} {μ : Measure S}
    [hμs : ∀ i, IsProbabilityMeasure (μs i)] [hμ : IsProbabilityMeasure μ]
    (h : Tendsto (fun i => levyProkhorovEDist (μs i) μ) F (𝓝 0)) : WeakTendsto F μs μ := by
  let Ps : ι → ProbabilityMeasure S := fun i => ⟨μs i, hμs i⟩
  let P : ProbabilityMeasure S := ⟨μ, hμ⟩
  have hLP : Tendsto (fun i => LevyProkhorov.ofMeasure (Ps i)) F (𝓝 (LevyProkhorov.ofMeasure P)) :=
    tendsto_iff_edist_tendsto_0.2 h
  have hc := (LevyProkhorov.continuous_toMeasure_probabilityMeasure (Ω := S)).continuousAt.tendsto.comp hLP
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hc

/-- Weak convergence implies convergence in the Lévy–Prokhorov distance, in a separable space. -/
theorem WeakTendsto.tendsto_levyProkhorovEDist [SeparableSpace S] {ι : Type*} {F : Filter ι} {μs : ι → Measure S}
    {μ : Measure S} [hμs : ∀ i, IsProbabilityMeasure (μs i)] [hμ : IsProbabilityMeasure μ] (h : WeakTendsto F μs μ) :
    Tendsto (fun i => levyProkhorovEDist (μs i) μ) F (𝓝 0) := by
  have hLP := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := S)).continuousAt.tendsto.comp
    h.tendsto_probabilityMeasure
  exact tendsto_iff_edist_tendsto_0.1 hLP

end Bridge

/-- The first `k < N` with `p k`, and `N` if there is none (`K ∧ N`, for `K` the first `k` with `p k`). -/
noncomputable def firstIndex (p : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | N + 1 => if firstIndex p N < N then firstIndex p N else if p N then N else N + 1

lemma firstIndex_congr {p q : ℕ → Prop} {N : ℕ} (h : ∀ k < N, p k ↔ q k) : firstIndex p N = firstIndex q N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have := ih fun k hk => h k (by omega)
    simp only [firstIndex, this, h N (by omega)]

lemma firstIndex_le (p : ℕ → Prop) (N : ℕ) : firstIndex p N ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    rw [firstIndex]
    split_ifs <;> omega

lemma firstIndex_lt_iff {p : ℕ → Prop} {N : ℕ} : firstIndex p N < N ↔ ∃ k < N, p k := by
  induction N with
  | zero => simp [firstIndex]
  | succ N ih =>
    rw [firstIndex]
    split_ifs with h₁ h₂
    · have := ih.mp h₁
      obtain ⟨k, hk, hpk⟩ := this
      exact ⟨fun _ => ⟨k, by omega, hpk⟩, fun _ => by omega⟩
    · exact ⟨fun _ => ⟨N, by omega, h₂⟩, fun _ => by omega⟩
    · refine ⟨fun h => absurd h (lt_irrefl _), ?_⟩
      rintro ⟨k, hk, hpk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact absurd (ih.mpr ⟨k, hk', hpk⟩) h₁
      · exact absurd hpk h₂

lemma firstIndex_spec {p : ℕ → Prop} {N : ℕ} (h : firstIndex p N < N) : p (firstIndex p N) := by
  induction N with
  | zero => simp [firstIndex] at h
  | succ N ih =>
    rw [firstIndex] at h ⊢
    split_ifs at h ⊢ with h₁ h₂
    · exact ih h₁
    · exact h₂
    · exact absurd h (lt_irrefl _)

lemma not_of_lt_firstIndex {p : ℕ → Prop} {N k : ℕ} (hk : k < firstIndex p N) : ¬ p k := by
  induction N with
  | zero => simp [firstIndex] at hk
  | succ N ih =>
    rw [firstIndex] at hk
    split_ifs at hk with h₁ h₂
    · exact ih hk
    · have h₃ : firstIndex p N = N := le_antisymm (firstIndex_le p N) (not_lt.mp h₁)
      exact ih (by rw [h₃]; exact hk)
    · have h₃ : firstIndex p N = N := le_antisymm (firstIndex_le p N) (not_lt.mp h₁)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact ih (by rw [h₃]; exact hk')
      · exact h₂

lemma measurable_firstIndex {α : Type*} [MeasurableSpace α] {p : α → ℕ → Prop} (hp : ∀ k, MeasurableSet {a | p a k}) (N : ℕ) :
    Measurable fun a => firstIndex (p a) N := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    simp only [firstIndex]
    refine Measurable.ite (measurableSet_lt ih measurable_const) ih ?_
    exact Measurable.ite (hp N) measurable_const measurable_const

variable {d : ℕ}

/-- The states of the chains: a position and a time increment. -/
abbrev ChainState (d : ℕ) := Euc d × ℝ≥0

/-- The grid points `ω_k` of a chain: `ω_0 = γ`, `ω_{k+1} = ϖ(x_{k+1})`. -/
noncomputable def chainOmega (h : ℝ) (γ : Euc d) {n : ℕ} (y : Fin n → ChainState d) : ℕ → Euc d
  | 0 => γ
  | k + 1 => if hk : k < n then gridRound h (y ⟨k, hk⟩).1 else 0

/-- The time `T_k` of a chain, the sum of the first `k` increments. -/
noncomputable def chainTime {m : ℕ} (y : Fin (m + 2) → ChainState d) (k : ℕ) : ℝ≥0 :=
  ∑ j : Fin (m + 2), if (j : ℕ) < k then (y j).2 else 0

/-- `K ∧ (m + 1)`, for `K` the first `k` with `ω_k ∉ S`. -/
noncomputable def chainStepCount (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (y : Fin (m + 2) → ChainState d) : ℕ :=
  firstIndex (fun k => chainOmega h γ y k ∉ S) (m + 1)

/-- The positions and times of a chain, `(x_k, T_k)_{k ≤ m + 2}`. -/
noncomputable def chainTrack (x₀ : Euc d) {m : ℕ} (y : Fin (m + 2) → ChainState d) : Fin (m + 3) → ChainState d :=
  Fin.cases (x₀, 0) fun i => ((y i).1, chainTime y (i + 1))

/-- The random variable `𝒴 = (K ∧ (m + 1), (x_k, T_k)_{k ≤ m + 2})` of the blueprint, in `ℕ × (ℝ^d × [0,∞))^{m+3}` with the maximum metric (distinct first
coordinates have distance at least `1`). -/
noncomputable def chainVariable (h : ℝ) (γ : Euc d) (S : Set (Euc d)) (x₀ : Euc d) {m : ℕ} (y : Fin (m + 2) → ChainState d) :
    ℕ × (Fin (m + 3) → ChainState d) :=
  (chainStepCount h γ S y, chainTrack x₀ y)

lemma measurable_chainOmega (h : ℝ) (γ : Euc d) {n : ℕ} (k : ℕ) :
    Measurable fun y : Fin n → ChainState d => chainOmega h γ y k := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
    by_cases hk : k < n
    · simp only [chainOmega, hk, ↓reduceDIte]
      exact (measurable_gridRound h).comp (measurable_fst.comp (measurable_pi_apply _))
    · simp only [chainOmega, hk, ↓reduceDIte]
      exact measurable_const

lemma measurable_chainTime {m : ℕ} (k : ℕ) : Measurable fun y : Fin (m + 2) → ChainState d => chainTime y k := by
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hj : (j : ℕ) < k
  · simp only [hj, ↓reduceIte]
    exact measurable_snd.comp (measurable_pi_apply _)
  · simp only [hj, ↓reduceIte]
    exact measurable_const

lemma measurable_chainVariable (h : ℝ) (γ : Euc d) {S : Set (Euc d)} (hS : MeasurableSet S) {m : ℕ} :
    Measurable fun p : Euc d × (Fin (m + 2) → ChainState d) => chainVariable h γ S p.1 p.2 := by
  refine Measurable.prodMk ?_ ?_
  · refine (measurable_firstIndex (p := fun (a : Euc d × (Fin (m + 2) → ChainState d)) k => chainOmega h γ a.2 k ∉ S)
      (fun k => ?_) (m + 1))
    exact ((measurable_chainOmega h γ k).comp measurable_snd) hS.compl
  · refine measurable_pi_iff.mpr fun i => ?_
    induction i using Fin.cases with
    | zero => exact measurable_fst.prodMk measurable_const
    | succ i =>
      exact (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
        ((measurable_chainTime _).comp measurable_snd)

/-- Off the cuts, `chainVariable` is continuous in the chain and the start. -/
theorem tendsto_chainVariable {h : ℝ} {γ : Euc d} {S : Set (Euc d)} {m : ℕ} {x₀ : Euc d}
    {y : Fin (m + 2) → ChainState d} (hy : ∀ i, (y i).1 ∉ gridCuts h) {ι : Type*} {F : Filter ι}
    {x₀s : ι → Euc d} {ys : ι → Fin (m + 2) → ChainState d} (hx : Tendsto x₀s F (𝓝 x₀)) (hys : Tendsto ys F (𝓝 y)) :
    Tendsto (fun i => chainVariable h γ S (x₀s i) (ys i)) F (𝓝 (chainVariable h γ S x₀ y)) := by
  have hcoord : ∀ j, Tendsto (fun i => ys i j) F (𝓝 (y j)) := fun j => (continuous_apply j).continuousAt.tendsto.comp hys
  have hpos : ∀ j, Tendsto (fun i => (ys i j).1) F (𝓝 (y j).1) := fun j => continuous_fst.continuousAt.tendsto.comp (hcoord j)
  refine Tendsto.prodMk_nhds ?_ ?_
  · -- the first coordinate is eventually constant
    have hconst : ∀ j, ∀ᶠ i in F, gridRound h (ys i j).1 = gridRound h (y j).1 := fun j =>
      (hpos j).eventually (eventually_gridRound_eq (hy j))
    have hall := eventually_all.mpr hconst
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hall] with i hi
    refine firstIndex_congr fun k _ => ?_
    have : chainOmega h γ (ys i) k = chainOmega h γ y k := by
      cases k with
      | zero => rfl
      | succ k =>
        simp only [chainOmega]
        split_ifs with hk
        · exact hi _
        · rfl
    rw [this]
  · refine tendsto_pi_nhds.mpr fun j => ?_
    induction j using Fin.cases with
    | zero => exact hx.prodMk_nhds tendsto_const_nhds
    | succ j =>
      refine Tendsto.prodMk_nhds (hpos j) ?_
      refine tendsto_finsetSum _ fun l _ => ?_
      by_cases hl : (l : ℕ) < j + 1
      · simp only [hl, ↓reduceIte]
        exact (continuous_snd.tendsto (y l)).comp (hcoord l)
      · simpa only [hl, ↓reduceIte] using tendsto_const_nhds

/-- Two chains with the same limit have asymptotically equal `𝒴` (the core of Paper Lemma 7.B). The first chain has kernels `Ps j`, the second
has the limit kernel `P`, both with kernels continuous off `H × [0,∞)`. -/
theorem tendsto_levyProkhorovEDist_chainVariable {h : ℝ} {γ : Euc d} {S : Set (Euc d)} (hS : MeasurableSet S) {m : ℕ}
    {P : Kernel (ChainState d) (ChainState d)} [IsMarkovKernel P] {Ps : ℕ → Kernel (ChainState d) (ChainState d)}
    [∀ j, IsMarkovKernel (Ps j)] {Es : ℕ → Set (ChainState d)} (hEs : ∀ j, MeasurableSet (Es j))
    (hstay : ∀ j, ∀ y ∈ Es j, Ps j y (Es j)ᶜ = 0)
    (ha : ∀ y : ChainState d, y.1 ∉ gridCuts h → ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ yk : ℕ → ChainState d,
      (∀ k, yk k ∈ Es (u k)) → Tendsto yk atTop (𝓝 y) → WeakTendsto atTop (fun k => Ps (u k) (yk k)) (P y))
    (ha' : ∀ y : ChainState d, y.1 ∉ gridCuts h → ∀ yk : ℕ → ChainState d, Tendsto yk atTop (𝓝 y) →
      WeakTendsto atTop (fun k => P (yk k)) (P y))
    (hb : ∀ y : ChainState d, y.1 ∉ gridCuts h → P y (Prod.fst ⁻¹' gridCuts h) = 0)
    {νs νs' : ℕ → Measure (ChainState d)} {ν : Measure (ChainState d)} [∀ j, IsProbabilityMeasure (νs j)]
    [∀ j, IsProbabilityMeasure (νs' j)] [IsProbabilityMeasure ν] (hν : WeakTendsto atTop νs ν) (hν' : WeakTendsto atTop νs' ν)
    (hνE : ∀ j, νs j (Es j)ᶜ = 0) (hνH : ν (Prod.fst ⁻¹' gridCuts h) = 0)
    {x₀s x₀s' : ℕ → Euc d} {x₀ : Euc d} (hx : Tendsto x₀s atTop (𝓝 x₀)) (hx' : Tendsto x₀s' atTop (𝓝 x₀)) :
    Tendsto (fun j => levyProkhorovEDist ((chainLaw (νs j) (Ps j) (m + 1)).map (chainVariable h γ S (x₀s j)))
      ((chainLaw (νs' j) P (m + 1)).map (chainVariable h γ S (x₀s' j)))) atTop (𝓝 0) := by
  have hH : IsClosed (Prod.fst ⁻¹' gridCuts h : Set (ChainState d)) := (isClosed_gridCuts h).preimage continuous_fst
  have hmeasVar : ∀ x : Euc d, Measurable (chainVariable (m := m) h γ S x) := fun x =>
    Measurable.comp (g := fun p : Euc d × (Fin (m + 2) → ChainState d) => chainVariable h γ S p.1 p.2)
      (f := fun y => (x, y)) (measurable_chainVariable h γ hS) (measurable_const.prodMk measurable_id)
  -- the first chain
  obtain ⟨h₁, h₂⟩ := weakTendsto_chainLaw hEs hH hstay
    (fun y hy u hu yk hyk hykt => ha y hy u hu yk hyk hykt) (fun y hy => hb y hy) hν hνE hνH (m + 1)
  -- the second chain
  have hsec : WeakTendsto atTop (fun j => chainLaw (νs' j) P (m + 1)) (chainLaw ν P (m + 1)) :=
    (weakTendsto_chainLaw (Es := fun _ => univ) (fun _ => MeasurableSet.univ) hH (fun _ _ _ => by simp)
      (fun y hy u _ yk _ hykt => ha' y hy yk hykt) (fun y hy => hb y hy) hν' (by simp) hνH (m + 1)).1
  -- both variables tend to the same limit
  have hnull : chainLaw ν P (m + 1) {y | ∃ i, (y i).1 ∈ gridCuts h} = 0 := by
    have : {y : Fin (m + 2) → ChainState d | ∃ i, (y i).1 ∈ gridCuts h} =
        ⋃ i, {y | y i ∈ (Prod.fst ⁻¹' gridCuts h : Set (ChainState d))} := by
      ext y; simp
    rw [this]
    exact measure_iUnion_null h₂
  have hlim : ∀ {Ls : ℕ → Measure (Fin (m + 2) → ChainState d)} [∀ j, IsProbabilityMeasure (Ls j)]
      {xs : ℕ → Euc d}, WeakTendsto atTop Ls (chainLaw ν P (m + 1)) → Tendsto xs atTop (𝓝 x₀) →
      WeakTendsto atTop (fun j => (Ls j).map (chainVariable h γ S (xs j)))
        ((chainLaw ν P (m + 1)).map (chainVariable h γ S x₀)) := by
    intro Ls _ xs hL hxs
    refine weakTendsto_map_of_continuous_convergence hL (S := fun _ => univ) (by simp) (fun j => hmeasVar _) (hmeasVar _)
      hnull ?_
    intro y hy u hu yk _ hyk
    refine tendsto_chainVariable (fun i hi => hy ⟨i, hi⟩) (hxs.comp hu) hyk
  have hprob : ∀ {Ls : Measure (Fin (m + 2) → ChainState d)} [IsProbabilityMeasure Ls] (x : Euc d),
      IsProbabilityMeasure (Ls.map (chainVariable h γ S x)) := fun x =>
    (Measure.isProbabilityMeasure_map_iff (hmeasVar x).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((chainLaw ν P (m + 1)).map (chainVariable h γ S x₀)) := hprob x₀
  have : ∀ j, IsProbabilityMeasure ((chainLaw (νs j) (Ps j) (m + 1)).map (chainVariable h γ S (x₀s j))) := fun j => hprob _
  have : ∀ j, IsProbabilityMeasure ((chainLaw (νs' j) P (m + 1)).map (chainVariable h γ S (x₀s' j))) := fun j => hprob _
  have hL₁ := (hlim h₁ hx).tendsto_levyProkhorovEDist
  have hL₂ := (hlim hsec hx').tendsto_levyProkhorovEDist
  have hsum := hL₁.add hL₂
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) (fun j => ?_)
  have htri := levyProkhorovEDist_triangle
    ((chainLaw (νs j) (Ps j) (m + 1)).map (chainVariable h γ S (x₀s j)))
    ((chainLaw ν P (m + 1)).map (chainVariable h γ S x₀))
    ((chainLaw (νs' j) P (m + 1)).map (chainVariable h γ S (x₀s' j)))
  rwa [levyProkhorovEDist_comm ((chainLaw ν P (m + 1)).map (chainVariable h γ S x₀))] at htri

end ParameterizedWalk
