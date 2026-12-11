import ParameterizedWalk.Coupling.ChainLimit
import ParameterizedWalk.Joint.SamplingTime

/-!
# The first step of the walk chain

Blueprint W4 §7, *The walk chain* and *Kernels*, Lemma 6.B(d). The sampling time `S = δ⌈T/δ⌉` of a trajectory is not a measurable function on the cylinder σ-algebra of
trajectories. We use the version `detTime`, which detects the hitting of `A` at dyadic times: it is measurable, `{detTime = kδ}` is exactly an event of the past
up to `kδ`, and it agrees almost surely with `samplingTime` (`ae_detTime_eq_samplingTime`). Then the first step `(walkVal, walkShift)` of the walk has the Markov property
(`firstStepMarkov_walk`), and the walk chain is a Markov chain (`map_walkChain_eq_chainLaw`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

universe u

variable {V : Type u}

/-! ### The detected sampling time -/

/-- The set `A` is seen at a dyadic time before `(k + 1) δ`. -/
def detHits (A : Set V) (δ : ℝ≥0) (k : ℕ) (γ : Trajectory V) : Prop :=
  ∃ i j, dyadicTime i j < ((k + 1 : ℕ) : ℝ≥0) * δ ∧ γ (dyadicTime i j) ∈ some '' A

/-- The index of the sampling time: `k + 1` for the first `k` such that `A` is seen before `(k + 1) δ`, and `0` if there is none. -/
noncomputable def detCount (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : ℕ :=
  if h : ∃ k, detHits A δ k γ then Nat.find h + 1 else 0

/-- The detected sampling time. -/
noncomputable def detTime (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : ℝ≥0 := (detCount A δ γ : ℝ≥0) * δ

lemma detCount_eq_succ_iff {A : Set V} {δ : ℝ≥0} {γ : Trajectory V} {k : ℕ} :
    detCount A δ γ = k + 1 ↔ detHits A δ k γ ∧ ∀ i < k, ¬ detHits A δ i γ := by
  unfold detCount
  split_ifs with h
  · rw [add_left_inj, Nat.find_eq_iff]
  · simp only [not_exists] at h
    simp [h]

lemma measurableSet_detHits (A : Set V) (δ : ℝ≥0) (k : ℕ) : MeasurableSet {γ : Trajectory V | detHits A δ k γ} := by
  have : {γ : Trajectory V | detHits A δ k γ} =
      ⋃ i, ⋃ j, ⋃ (_ : dyadicTime i j < ((k + 1 : ℕ) : ℝ≥0) * δ), {γ | γ (dyadicTime i j) ∈ some '' A} := by
    ext γ; simp [detHits]
  rw [this]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurable_pi_apply _ MeasurableSpace.measurableSet_top

lemma measurableSet_detCount_eq_succ (A : Set V) (δ : ℝ≥0) (k : ℕ) :
    MeasurableSet {γ : Trajectory V | detCount A δ γ = k + 1} := by
  have : {γ : Trajectory V | detCount A δ γ = k + 1} =
      {γ | detHits A δ k γ} ∩ ⋂ i, ⋂ (_ : i < k), {γ | detHits A δ i γ}ᶜ := by
    ext γ
    simp [detCount_eq_succ_iff]
  rw [this]
  exact (measurableSet_detHits A δ k).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (measurableSet_detHits A δ i).compl)

lemma measurable_detCount (A : Set V) (δ : ℝ≥0) : Measurable (detCount (V := V) A δ) := by
  refine measurable_to_countable' fun n => ?_
  cases n with
  | succ k => exact measurableSet_detCount_eq_succ A δ k
  | zero =>
    have : detCount (V := V) A δ ⁻¹' {0} = (⋃ k, {γ | detHits A δ k γ})ᶜ := by
      ext γ
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq, detCount]
      split_ifs with h
      · simp [h]
      · simpa using h
    rw [this]
    exact (MeasurableSet.iUnion fun k => measurableSet_detHits A δ k).compl

/-! ### The step -/

variable {X : Type*}

/-- The position and the time at the sampling time of `A`. -/
noncomputable def walkVal [Zero X] (pos : V → X) (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : X × ℝ≥0 :=
  ((γ (detTime A δ γ)).elim 0 pos, detTime A δ γ)

/-- The trajectory after the sampling time of `A`. -/
noncomputable def walkShift (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : Trajectory V :=
  fun s => γ (s + detTime A δ γ)

/-- A functional of a trajectory and of the index `detCount`, read at the index of the trajectory. -/
lemma measurable_at_detCount {α : Type*} [MeasurableSpace α] (A : Set V) (δ : ℝ≥0) {F : ℕ → Trajectory V → α}
    (hF : ∀ n, Measurable (F n)) : Measurable fun γ => F (detCount A δ γ) γ := by
  have hΦ : Measurable fun q : Trajectory V × ℕ => F q.2 q.1 := measurable_from_prod_countable_left fun n => hF n
  exact hΦ.comp (measurable_id.prodMk (measurable_detCount A δ))

lemma measurable_detTime (A : Set V) (δ : ℝ≥0) : Measurable (detTime (V := V) A δ) :=
  measurable_at_detCount (F := fun n _ => (n : ℝ≥0) * δ) A δ fun _ => measurable_const

lemma measurable_walkVal [Zero X] [MeasurableSpace X] (pos : V → X) (A : Set V) (δ : ℝ≥0) :
    Measurable (walkVal pos A δ) := by
  refine Measurable.prodMk ?_ (measurable_detTime A δ)
  refine measurable_at_detCount (F := fun n γ => (γ ((n : ℝ≥0) * δ)).elim 0 pos) A δ fun n => ?_
  exact (measurable_from_top (f := fun o : Option V => o.elim 0 pos)).comp (measurable_pi_apply _)

lemma measurable_walkShift (A : Set V) (δ : ℝ≥0) : Measurable (walkShift (V := V) A δ) := by
  refine measurable_pi_iff.mpr fun s => ?_
  exact measurable_at_detCount (F := fun n γ => γ (s + (n : ℝ≥0) * δ)) A δ fun n => measurable_pi_apply _

/-! ### The Markov property -/

section Markov

set_option linter.unusedSectionVars false

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

/-- `{detCount = k + 1}` is an event of the past up to `(k + 1) δ`. -/
lemma measurableSet_pastSigma_detCount (h : IsReflectedWalk G w hmin 𝓧) (A : Set V) {δ : ℝ≥0} (k : ℕ) :
    MeasurableSet[pastSigma 𝓧.X (((k + 1 : ℕ) : ℝ≥0) * δ)] {ω | detCount A δ (𝓧.trajectory ω) = k + 1} := by
  have hhits : ∀ l ≤ k, MeasurableSet[pastSigma 𝓧.X (((k + 1 : ℕ) : ℝ≥0) * δ)] {ω | detHits A δ l (𝓧.trajectory ω)} := by
    intro l hl
    have hset : {ω | detHits A δ l (𝓧.trajectory ω)} =
        ⋃ i, ⋃ j, ⋃ (_ : dyadicTime i j < ((l + 1 : ℕ) : ℝ≥0) * δ), {ω | 𝓧.X (dyadicTime i j) ω ∈ some '' A} := by
      ext ω; simp [detHits, ProcessFamily.trajectory]
    rw [hset]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hlt => ?_
    refine measurableSet_pastSigma_eval h (hlt.le.trans ?_) A
    gcongr
  have hset : {ω | detCount A δ (𝓧.trajectory ω) = k + 1} =
      {ω | detHits A δ k (𝓧.trajectory ω)} ∩ ⋂ i, ⋂ (_ : i < k), {ω | detHits A δ i (𝓧.trajectory ω)}ᶜ := by
    ext ω
    simp [detCount_eq_succ_iff]
  rw [hset]
  exact (hhits k le_rfl).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => (hhits i hi.le).compl)

lemma measurableSet_cell (A : Set V) (δ : ℝ≥0) (k : ℕ) (x : V) :
    MeasurableSet {γ : Trajectory V | detCount A δ γ = k + 1 ∧ γ (((k + 1 : ℕ) : ℝ≥0) * δ) = some x} := by
  have h₂ : MeasurableSet ((fun γ : Trajectory V => γ (((k + 1 : ℕ) : ℝ≥0) * δ)) ⁻¹' {some x}) :=
    measurable_pi_apply _ MeasurableSpace.measurableSet_top
  exact (measurableSet_detCount_eq_succ A δ k).inter h₂

/-- The cells of the partition by the value of the step. -/
def walkCell (A : Set V) (δ : ℝ≥0) (p : ℕ × V) : Set (Trajectory V) :=
  {γ | detCount A δ γ = p.1 + 1 ∧ γ (((p.1 + 1 : ℕ) : ℝ≥0) * δ) = some p.2}

lemma disjoint_walkCell (A : Set V) (δ : ℝ≥0) : Pairwise (Function.onFun Disjoint (walkCell (V := V) A δ)) := by
  rintro ⟨k, x⟩ ⟨l, y⟩ hne
  refine Set.disjoint_left.mpr ?_
  rintro γ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
  have hkl : k = l := by
    have := h₁.symm.trans h₃
    omega
  subst hkl
  have hxy : x = y := by
    have := h₂.symm.trans h₄
    exact Option.some.inj this
  exact hne (by simp [hxy])

lemma walkVal_of_mem_cell [Zero X] (pos : V → X) {A : Set V} {δ : ℝ≥0} {p : ℕ × V} {γ : Trajectory V} (hγ : γ ∈ walkCell A δ p) :
    walkVal pos A δ γ = (pos p.2, ((p.1 + 1 : ℕ) : ℝ≥0) * δ) := by
  have ht : detTime A δ γ = ((p.1 + 1 : ℕ) : ℝ≥0) * δ := by
    rw [detTime, hγ.1]
  rw [walkVal, ht, hγ.2]
  rfl

lemma walkShift_of_mem_cell {A : Set V} {δ : ℝ≥0} {p : ℕ × V} {γ : Trajectory V} (hγ : γ ∈ walkCell A δ p) :
    walkShift A δ γ = fun s => γ (s + ((p.1 + 1 : ℕ) : ℝ≥0) * δ) := by
  have ht : detTime A δ γ = ((p.1 + 1 : ℕ) : ℝ≥0) * δ := by
    rw [detTime, hγ.1]
  unfold walkShift
  rw [ht]

/-- The Markov property on one cell. -/
theorem law_cell_inter_shift (h : IsReflectedWalk G w hmin 𝓧) (A : Set V) {δ : ℝ≥0} (v : V) (p : ℕ × V)
    {B : Set (Trajectory V)} (hB : MeasurableSet B) :
    𝓧.law v (walkCell A δ p ∩ walkShift A δ ⁻¹' B) = 𝓧.law v (walkCell A δ p) * 𝓧.law p.2 B := by
  have hS : ∀ s, MeasurableSet s → 𝓧.law v s = 𝓧.P v (𝓧.trajectory ⁻¹' s) := fun s hs =>
    Measure.map_apply 𝓧.measurable_trajectory hs
  have hcell : MeasurableSet (walkCell (V := V) A δ p) := measurableSet_cell A δ p.1 p.2
  have hfin : ∀ y, SFinite (𝓧.law y) := fun y => by
    rw [ProcessFamily.law]; infer_instance
  rw [hS _ (hcell.inter (measurable_walkShift A δ hB)), hS _ hcell]
  obtain ⟨S, hSm, hSeq⟩ := measurableSet_pastSigma_iff.mp (measurableSet_pastSigma_detCount (δ := δ) h A p.1)
  have hrect := markov_rectangle 𝓧.measurable_X (h v).2.2.2.2.2.1 (((p.1 + 1 : ℕ) : ℝ≥0) * δ) p.2 hSm hB
  rw [hSeq] at hrect
  have h₁ : 𝓧.trajectory ⁻¹' walkCell A δ p = {ω | detCount A δ (𝓧.trajectory ω) = p.1 + 1} ∩
      {ω | 𝓧.X (((p.1 + 1 : ℕ) : ℝ≥0) * δ) ω = some p.2} := rfl
  have h₂ : 𝓧.trajectory ⁻¹' (walkCell A δ p ∩ walkShift A δ ⁻¹' B) =
      {ω | detCount A δ (𝓧.trajectory ω) = p.1 + 1} ∩ {ω | 𝓧.X (((p.1 + 1 : ℕ) : ℝ≥0) * δ) ω = some p.2} ∩
        shiftedPath 𝓧.X (((p.1 + 1 : ℕ) : ℝ≥0) * δ) ⁻¹' B := by
    ext ω
    constructor
    · rintro ⟨hω, hωB⟩
      refine ⟨hω, ?_⟩
      have := walkShift_of_mem_cell hω
      change walkShift A δ (𝓧.trajectory ω) ∈ B at hωB
      rw [this] at hωB
      exact hωB
    · rintro ⟨hω, hωB⟩
      refine ⟨hω, ?_⟩
      have := walkShift_of_mem_cell (A := A) (δ := δ) (p := p) (γ := 𝓧.trajectory ω) hω
      change walkShift A δ (𝓧.trajectory ω) ∈ B
      rw [this]
      exact hωB
  rw [h₂, h₁]
  exact hrect

/-- The cells cover the trajectories almost surely, when `A` is nonempty. -/
theorem ae_mem_walkCell (h : IsReflectedWalk G w hmin 𝓧) {A : Set V} (hA : A.Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) (v : V) :
    ∀ᵐ γ ∂𝓧.law v, ∃ p, γ ∈ walkCell A δ p := by
  have hm : MeasurableSet {γ : Trajectory V | ∃ p, γ ∈ walkCell A δ p} := by
    have : {γ : Trajectory V | ∃ p, γ ∈ walkCell A δ p} = ⋃ p, walkCell A δ p := by
      ext γ; simp
    rw [this]
    exact MeasurableSet.iUnion fun p => measurableSet_cell A δ p.1 p.2
  refine (ae_map_iff 𝓧.measurable_trajectory.aemeasurable hm).mpr ?_
  obtain ⟨-, -, hrc, -⟩ := h v
  filter_upwards [ae_hitT_ne_top h hA v, ae_grid_vertex h v δ, hrc] with ω hT hgrid hrc'
  have hex : ∃ k, detHits A δ k (𝓧.trajectory ω) := by
    induction hTω : hitT A (𝓧.trajectory ω) using WithTop.recTopCoe with
    | top => exact absurd hTω hT
    | coe T =>
      obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
      refine ⟨k, ?_⟩
      have hlt : hitT A (𝓧.trajectory ω) < (((k + 1 : ℕ) : ℝ≥0) * δ : ℝ≥0) := by
        rw [hTω, WithTop.coe_lt_coe]
        rw [div_lt_iff₀ hδ] at hk
        refine hk.trans_le ?_
        gcongr
        omega
      obtain ⟨i, j, hij, y, hy, hyγ⟩ := (hitT_lt_coe_iff_of_rightRegular hrc').mp hlt
      exact ⟨i, j, hij, y, hy, hyγ.symm⟩
  obtain ⟨y, hy⟩ := hgrid (Nat.find hex + 1)
  refine ⟨(Nat.find hex, y), ?_, hy⟩
  simp only [detCount, hex, ↓reduceDIte]

variable {E : Type*} [MeasurableSpace E]

/-- **The first-step Markov property of the walk**, at the sampling time of a nonempty set `A`. `Q` is a kernel with `Q (pos x, s) = 𝓧.law x`. -/
theorem firstStepMarkov_walk [Zero X] [MeasurableSpace X] (h : IsReflectedWalk G w hmin 𝓧) {pos : V → X}
    {Q : Kernel (X × ℝ≥0) (Trajectory V)} [IsMarkovKernel Q] (hQ : ∀ x s, Q (pos x, s) = 𝓧.law x) {A : Set V} (hA : A.Nonempty)
    {δ : ℝ≥0} (hδ : 0 < δ) (v : V) :
    FirstStepMarkov (𝓧.law v) (walkVal pos A δ) (walkShift A δ) Q := by
  have hprob : IsProbabilityMeasure (𝓧.law v) := by
    rw [ProcessFamily.law]
    exact (Measure.isProbabilityMeasure_map_iff 𝓧.measurable_trajectory.aemeasurable).mpr inferInstance
  refine firstStepMarkov_of_rect (measurable_walkVal pos A δ) (measurable_walkShift A δ) fun {C B} hC hB => ?_
  have hcover := ae_mem_walkCell h hA hδ v
  have hcm : ∀ p, MeasurableSet (walkCell (V := V) A δ p) := fun p => measurableSet_cell A δ p.1 p.2
  have hUnion : 𝓧.law v (⋃ p, walkCell A δ p)ᶜ = 0 := by
    rw [← ae_iff.mp (by simpa using hcover)]
    congr 1
    ext γ
    simp
  have hae : ∀ T : Set (Trajectory V), (⋃ p, walkCell A δ p) ∩ T =ᵐ[𝓧.law v] T := fun T => by
    refine (ae_eq_set_inter (ae_eq_univ.mpr hUnion) (ae_eq_refl _)).trans ?_
    rw [univ_inter]
  have hmval := measurable_walkVal pos A δ hC
  have hmsh := measurable_walkShift A δ hB
  -- decompose along the cells
  have hl : 𝓧.law v (walkVal pos A δ ⁻¹' C ∩ walkShift A δ ⁻¹' B) =
      ∑' p, 𝓧.law v (walkCell A δ p ∩ (walkVal pos A δ ⁻¹' C ∩ walkShift A δ ⁻¹' B)) := by
    rw [← measure_iUnion (fun p q hpq => (disjoint_walkCell A δ hpq).mono inter_subset_left inter_subset_left)
      (fun p => (hcm p).inter (hmval.inter hmsh)), ← iUnion_inter]
    exact (measure_congr (hae _)).symm
  have hr : ∫⁻ f in walkVal pos A δ ⁻¹' C, Q (walkVal pos A δ f) B ∂𝓧.law v =
      ∑' p, ∫⁻ f in walkCell A δ p ∩ walkVal pos A δ ⁻¹' C, Q (walkVal pos A δ f) B ∂𝓧.law v := by
    rw [← lintegral_iUnion (fun p => (hcm p).inter hmval)
      (fun p q hpq => (disjoint_walkCell A δ hpq).mono inter_subset_left inter_subset_left), ← iUnion_inter]
    exact setLIntegral_congr (hae _).symm
  rw [hl, hr]
  refine tsum_congr fun p => ?_
  by_cases hp : (pos p.2, ((p.1 + 1 : ℕ) : ℝ≥0) * δ) ∈ C
  · have hsub : walkCell A δ p ⊆ walkVal pos A δ ⁻¹' C := fun γ hγ => by
      rw [mem_preimage, walkVal_of_mem_cell pos hγ]
      exact hp
    have h₁ : walkCell A δ p ∩ (walkVal pos A δ ⁻¹' C ∩ walkShift A δ ⁻¹' B) = walkCell A δ p ∩ walkShift A δ ⁻¹' B := by
      rw [← inter_assoc, inter_eq_left.mpr hsub]
    have h₂ : walkCell A δ p ∩ walkVal pos A δ ⁻¹' C = walkCell A δ p := inter_eq_left.mpr hsub
    rw [h₁, h₂, law_cell_inter_shift h A v p hB]
    have hconst : ∀ f ∈ walkCell A δ p, Q (walkVal pos A δ f) B = 𝓧.law p.2 B := fun f hf => by
      rw [walkVal_of_mem_cell pos hf, hQ]
    rw [setLIntegral_congr_fun (hcm p) hconst, setLIntegral_const, mul_comm]
  · have hdisj : walkCell A δ p ∩ walkVal pos A δ ⁻¹' C = ∅ := by
      ext γ
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hγ hγC
      rw [walkVal_of_mem_cell pos hγ] at hγC
      exact hp hγC
    have h₁ : walkCell A δ p ∩ (walkVal pos A δ ⁻¹' C ∩ walkShift A δ ⁻¹' B) = ∅ := by
      rw [← inter_assoc, hdisj, empty_inter]
    rw [h₁, hdisj]
    simp

/-! ### The step of the walk chain -/

/-- The law of the trajectory under the walk starts at the start point. -/
lemma ae_law_zero (h : IsReflectedWalk G w hmin 𝓧) (v : V) : ∀ᵐ γ ∂𝓧.law v, γ 0 = some v := by
  have hm' : MeasurableSet ((fun γ : Trajectory V => γ 0) ⁻¹' {some v}) :=
    measurable_pi_apply (0 : ℝ≥0) MeasurableSpace.measurableSet_top
  have hm : MeasurableSet {γ : Trajectory V | γ 0 = some v} := hm'
  exact (ae_map_iff 𝓧.measurable_trajectory.aemeasurable hm).mpr (h v).1

/-- The step of the walk chain: from a start at `v`, the sampling of the set `S v` if `v` is active (`ϖ(v)` is in the grid `𝔊`, with `S v = ∂V_n[B_ρ(ϖ(v))]`), and the point `(v, 0)`
otherwise. -/
noncomputable def walkGridVal [Zero X] (pos : V → X) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) (γ : Trajectory V) : X × ℝ≥0 :=
  match γ 0 with
  | some v => if active v then walkVal pos (S v) δ γ else (pos v, 0)
  | none => (0, 0)

/-- The trajectory after the step of the walk chain. -/
noncomputable def walkGridShift (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) (γ : Trajectory V) : Trajectory V :=
  match γ 0 with
  | some v => if active v then walkShift (S v) δ γ else γ
  | none => γ

lemma measurable_walkGridVal [Zero X] [MeasurableSpace X] (pos : V → X) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) :
    Measurable (walkGridVal pos active S δ) := by
  have hΦ : Measurable fun q : Trajectory V × Option V =>
      (match q.2 with
        | some v => if active v then walkVal pos (S v) δ q.1 else (pos v, 0)
        | none => (0, 0) : X × ℝ≥0) := by
    refine measurable_from_prod_countable_left fun o => ?_
    cases o with
    | none => exact measurable_const
    | some v =>
      by_cases hv : active v
      · simpa [hv] using measurable_walkVal pos (S v) δ
      · simp [hv]
  exact hΦ.comp (measurable_id.prodMk (measurable_pi_apply (0 : ℝ≥0)))

lemma measurable_walkGridShift (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) :
    Measurable (walkGridShift active S δ) := by
  have hΦ : Measurable fun q : Trajectory V × Option V =>
      (match q.2 with
        | some v => if active v then walkShift (S v) δ q.1 else q.1
        | none => q.1 : Trajectory V) := by
    refine measurable_from_prod_countable_left fun o => ?_
    cases o with
    | none => exact measurable_id
    | some v =>
      by_cases hv : active v
      · simpa [hv] using measurable_walkShift (S v) δ
      · simpa [hv] using (measurable_id' : Measurable fun γ : Trajectory V => γ)
  exact hΦ.comp (measurable_id.prodMk (measurable_pi_apply (0 : ℝ≥0)))

/-- The first-step Markov property for the step of the walk chain, from every start. -/
theorem firstStepMarkov_walkGrid [Zero X] [MeasurableSpace X] (h : IsReflectedWalk G w hmin 𝓧) {pos : V → X}
    {Q : Kernel (X × ℝ≥0) (Trajectory V)} [IsMarkovKernel Q] (hQ : ∀ x s, Q (pos x, s) = 𝓧.law x) {active : V → Prop}
    {S : V → Set V} (hS : ∀ v, active v → (S v).Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) (v : V) :
    FirstStepMarkov (𝓧.law v) (walkGridVal pos active S δ) (walkGridShift active S δ) Q := by
  have hprob : IsProbabilityMeasure (𝓧.law v) := by
    rw [ProcessFamily.law]
    exact (Measure.isProbabilityMeasure_map_iff 𝓧.measurable_trajectory.aemeasurable).mpr inferInstance
  intro F hF
  have h0 := ae_law_zero h v
  by_cases hv : active v
  · have hae₁ : ∀ᵐ γ ∂𝓧.law v, walkGridVal pos active S δ γ = walkVal pos (S v) δ γ := by
      filter_upwards [h0] with γ hγ
      simp [walkGridVal, hγ, hv]
    have hae₂ : ∀ᵐ γ ∂𝓧.law v, walkGridShift active S δ γ = walkShift (S v) δ γ := by
      filter_upwards [h0] with γ hγ
      simp [walkGridShift, hγ, hv]
    have hM := firstStepMarkov_walk h hQ (hS v hv) hδ v F hF
    calc ∫⁻ γ, F (walkGridVal pos active S δ γ, walkGridShift active S δ γ) ∂𝓧.law v
        = ∫⁻ γ, F (walkVal pos (S v) δ γ, walkShift (S v) δ γ) ∂𝓧.law v :=
          lintegral_congr_ae (by filter_upwards [hae₁, hae₂] with γ h₁ h₂; rw [h₁, h₂])
      _ = _ := hM
      _ = _ := lintegral_congr_ae (by filter_upwards [hae₁] with γ h₁; rw [h₁])
  · have hae₁ : ∀ᵐ γ ∂𝓧.law v, walkGridVal pos active S δ γ = (pos v, 0) := by
      filter_upwards [h0] with γ hγ
      simp [walkGridVal, hγ, hv]
    have hae₂ : ∀ᵐ γ ∂𝓧.law v, walkGridShift active S δ γ = γ := by
      filter_upwards [h0] with γ hγ
      simp [walkGridShift, hγ, hv]
    calc ∫⁻ γ, F (walkGridVal pos active S δ γ, walkGridShift active S δ γ) ∂𝓧.law v
        = ∫⁻ γ, F ((pos v, 0), γ) ∂𝓧.law v :=
          lintegral_congr_ae (by filter_upwards [hae₁, hae₂] with γ h₁ h₂; rw [h₁, h₂])
      _ = ∫⁻ _, ∫⁻ γ', F ((pos v, 0), γ') ∂𝓧.law v ∂𝓧.law v := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = _ := lintegral_congr_ae (by filter_upwards [hae₁] with γ h₁; rw [h₁, hQ])

/-! ### The kernels -/

/-- The vertex at a position: the inverse of `pos`, with the default `v₀` off the range. -/
noncomputable def vertexAt (pos : V → X) (v₀ : V) (x : X) : V :=
  if h : ∃ v, pos v = x then h.choose else v₀

lemma vertexAt_pos {pos : V → X} (hpos : Function.Injective pos) (v₀ v : V) : vertexAt pos v₀ (pos v) = v := by
  have h : ∃ u, pos u = pos v := ⟨v, rfl⟩
  rw [vertexAt, dif_pos h]
  exact hpos h.choose_spec

lemma measurable_vertexAt [MeasurableSpace X] [MeasurableSingletonClass X] {pos : V → X} (hpos : Function.Injective pos) (v₀ : V) :
    @Measurable _ _ _ ⊤ (vertexAt pos v₀) := by
  let _ : MeasurableSpace V := ⊤
  have hrange : MeasurableSet (range pos) := (countable_range pos).measurableSet
  refine measurable_to_countable' fun v => ?_
  have hset : vertexAt pos v₀ ⁻¹' {v} = {pos v} ∪ ((range pos)ᶜ ∩ {_x | v₀ = v}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro rfl
      by_cases hx : ∃ u, pos u = x
      · obtain ⟨u, rfl⟩ := hx
        rw [vertexAt_pos hpos]
        exact Or.inl rfl
      · refine Or.inr ⟨hx, ?_⟩
        rw [vertexAt, dif_neg hx]
    · rintro (rfl | ⟨hx, rfl⟩)
      · exact vertexAt_pos hpos _ _
      · have hx' : ¬ ∃ u, pos u = x := hx
        rw [vertexAt, dif_neg hx']
  rw [hset]
  by_cases hv : v₀ = v
  · simpa [hv] using (measurableSet_singleton (pos v)).union hrange.compl
  · simp [hv]

/-- The laws of the walk, as a kernel on the states of the chain. -/
noncomputable def walkKernel [MeasurableSpace X] [MeasurableSingletonClass X] (𝓧 : ProcessFamily V) {pos : V → X} (hpos : Function.Injective pos) (v₀ : V) :
    Kernel (X × ℝ≥0) (Trajectory V) where
  toFun y := 𝓧.law (vertexAt pos v₀ y.1)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    have hm := measurable_vertexAt hpos v₀
    have hg : @Measurable _ _ ⊤ _ fun v : V => 𝓧.law v s := measurable_from_top
    exact (hg.comp hm).comp measurable_fst

lemma walkKernel_apply [MeasurableSpace X] [MeasurableSingletonClass X] {pos : V → X} (hpos : Function.Injective pos) (v₀ : V)
    (x : V) (s : ℝ≥0) : walkKernel 𝓧 hpos v₀ (pos x, s) = 𝓧.law x := by
  change 𝓧.law (vertexAt pos v₀ (pos x)) = _
  rw [vertexAt_pos hpos]

instance [MeasurableSpace X] [MeasurableSingletonClass X] {pos : V → X} (hpos : Function.Injective pos) (v₀ : V) :
    IsMarkovKernel (walkKernel 𝓧 hpos v₀) :=
  ⟨fun y => by
    change IsProbabilityMeasure (𝓧.law _)
    rw [ProcessFamily.law]
    exact (Measure.isProbabilityMeasure_map_iff 𝓧.measurable_trajectory.aemeasurable).mpr inferInstance⟩

/-- The kernel `P_n` of the walk chain. -/
noncomputable def walkStepKernel [Zero X] [MeasurableSpace X] [MeasurableSingletonClass X] (𝓧 : ProcessFamily V) {pos : V → X}
    (hpos : Function.Injective pos) (v₀ : V) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) :
    Kernel (X × ℝ≥0) (X × ℝ≥0) :=
  (walkKernel 𝓧 hpos v₀).map (walkGridVal pos active S δ)

lemma isMarkovKernel_walkStepKernel [Zero X] [MeasurableSpace X] [MeasurableSingletonClass X] {pos : V → X}
    (hpos : Function.Injective pos) (v₀ : V) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) :
    IsMarkovKernel (walkStepKernel 𝓧 hpos v₀ active S δ) :=
  Kernel.IsMarkovKernel.map _ (measurable_walkGridVal pos active S δ)

lemma walkStepKernel_apply [Zero X] [MeasurableSpace X] [MeasurableSingletonClass X] {pos : V → X}
    (hpos : Function.Injective pos) (v₀ : V) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) (x : V) (s : ℝ≥0) :
    walkStepKernel 𝓧 hpos v₀ active S δ (pos x, s) = (𝓧.law x).map (walkGridVal pos active S δ) := by
  rw [walkStepKernel, Kernel.map_apply _ (measurable_walkGridVal pos active S δ), walkKernel_apply]

/-- The tuple of the first `m + 2` states of the walk chain, whose first sampling is that of the set `A₀`: `(x^n_k, T^n_k - T^n_{k-1})_{1 ≤ k ≤ m + 2}`. -/
noncomputable def walkChainTuple [Zero X] (pos : V → X) (A₀ : Set V) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) (m : ℕ) (γ : Trajectory V) :
    Fin (m + 2) → X × ℝ≥0 :=
  chainCons (walkVal pos A₀ δ γ,
    stepTuple (walkGridVal pos active S δ) (walkGridShift active S δ) m (walkShift A₀ δ γ))

/-- The walk chain of the blueprint is a Markov chain (Lemma 6.B(d)): the law under `P_v` of the first `m + 2` states of the walk chain is the chain law with the kernel `P_n`. -/
theorem map_walkChain_eq_chainLaw [Zero X] [MeasurableSpace X] [MeasurableSingletonClass X] (h : IsReflectedWalk G w hmin 𝓧)
    {pos : V → X} (hpos : Function.Injective pos) (v₀ : V) {A₀ : Set V} (hA₀ : A₀.Nonempty) {active : V → Prop} {S : V → Set V}
    (hS : ∀ v, active v → (S v).Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) (v : V) (m : ℕ) :
    (𝓧.law v).map (walkChainTuple pos A₀ active S δ m) =
      chainLaw ((𝓧.law v).map (walkVal pos A₀ δ)) (walkStepKernel 𝓧 hpos v₀ active S δ) (m + 1) := by
  have hprob : IsProbabilityMeasure (𝓧.law v) := by
    rw [ProcessFamily.law]
    exact (Measure.isProbabilityMeasure_map_iff 𝓧.measurable_trajectory.aemeasurable).mpr inferInstance
  refine map_firstStepTuple_eq_chainLaw (Q := walkKernel 𝓧 hpos v₀) (measurable_walkGridVal pos active S δ)
    (measurable_walkGridShift active S δ) (measurable_walkVal pos A₀ δ) (measurable_walkShift A₀ δ)
    (firstStepMarkov_walk h (walkKernel_apply hpos v₀) hA₀ hδ v) (fun y => ?_) m
  exact firstStepMarkov_walkGrid h (walkKernel_apply hpos v₀) hS hδ _

/-! ### The state space and the sampling time -/

/-- The step of the walk stays on the vertices. -/
theorem ae_walkVal_mem [Zero X] {pos : V → X} (h : IsReflectedWalk G w hmin 𝓧) {A : Set V} (hA : A.Nonempty) {δ : ℝ≥0} (hδ : 0 < δ)
    (v : V) : ∀ᵐ γ ∂𝓧.law v, (walkVal pos A δ γ).1 ∈ range pos := by
  filter_upwards [ae_mem_walkCell h hA hδ v] with γ ⟨p, hp⟩
  rw [walkVal_of_mem_cell pos hp]
  exact ⟨p.2, rfl⟩

/-- The step of the walk chain stays on the vertices. -/
theorem ae_walkGridVal_mem [Zero X] {pos : V → X} (h : IsReflectedWalk G w hmin 𝓧) {active : V → Prop} {S : V → Set V}
    (hS : ∀ v, active v → (S v).Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) (v : V) :
    ∀ᵐ γ ∂𝓧.law v, (walkGridVal pos active S δ γ).1 ∈ range pos := by
  by_cases hv : active v
  · filter_upwards [ae_law_zero h v, ae_walkVal_mem (pos := pos) h (hS v hv) hδ v] with γ hγ hγ'
    simpa [walkGridVal, hγ, hv] using hγ'
  · filter_upwards [ae_law_zero h v] with γ hγ
    simp [walkGridVal, hγ, hv]

/-- `detTime` is almost surely the sampling time `S = δ⌈T/δ⌉` of Paper Lemma 6.B, for a start `v ∉ A`. -/
theorem ae_samplingTime_eq_detTime (h : IsReflectedWalk G w hmin 𝓧) {A : Set V} (hA : A.Nonempty) {δ : ℝ≥0} (hδ : 0 < δ) {v : V}
    (hv : v ∉ A) : ∀ᵐ ω ∂𝓧.P v, samplingTime A δ (𝓧.trajectory ω) = detTime A δ (𝓧.trajectory ω) := by
  obtain ⟨-, -, hrc, -⟩ := h v
  filter_upwards [ae_hitT_ne_top h hA v, ae_sampling_bounds h hv hδ, hrc] with ω hT hb hrc'
  induction hTω : hitT A (𝓧.trajectory ω) using WithTop.recTopCoe with
  | top => exact absurd hTω hT
  | coe T =>
    obtain ⟨hb₁, hb₂, hb₃⟩ := hb T hTω
    have hc : 0 < ⌈T / δ⌉₊ := by
      by_contra hc
      have : ⌈T / δ⌉₊ = 0 := by omega
      have h0 : gridCeil δ T = 0 := by simp [gridCeil, this]
      rw [h0] at hb₃
      exact absurd hb₃ (not_le.mpr hδ)
    obtain ⟨k, hk⟩ : ∃ k, ⌈T / δ⌉₊ = k + 1 := ⟨⌈T / δ⌉₊ - 1, by omega⟩
    have hG : gridCeil δ T = ((k + 1 : ℕ) : ℝ≥0) * δ := by rw [gridCeil, hk]
    have hiff : ∀ i, detHits A δ i (𝓧.trajectory ω) ↔ T < ((i + 1 : ℕ) : ℝ≥0) * δ := by
      intro i
      have hkey := hitT_lt_coe_iff_of_rightRegular (A := A) (γ := 𝓧.trajectory ω) (t := ((i + 1 : ℕ) : ℝ≥0) * δ) hrc'
      rw [hTω, WithTop.coe_lt_coe] at hkey
      rw [hkey]
      constructor
      · rintro ⟨a, b, hab, y, hy, hyγ⟩
        exact ⟨a, b, hab, y, hy, hyγ.symm⟩
      · rintro ⟨a, b, hab, y, hy, hyγ⟩
        exact ⟨a, b, hab, y, hy, hyγ.symm⟩
    have hcount : detCount A δ (𝓧.trajectory ω) = k + 1 := by
      rw [detCount_eq_succ_iff]
      refine ⟨(hiff k).mpr (hG ▸ hb₂), fun i hi hlt₀ => ?_⟩
      have hlt := (hiff i).mp hlt₀
      have hlow : ((k : ℕ) : ℝ≥0) * δ ≤ T := by
        have : gridCeil δ T - δ = (k : ℝ≥0) * δ := by
          rw [hG]
          push_cast
          rw [add_mul, one_mul, add_tsub_cancel_right]
        rw [← this]
        exact hb₁.le
      have hmono : ((i + 1 : ℕ) : ℝ≥0) * δ ≤ (k : ℝ≥0) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) zero_le
      exact absurd (hlt.trans_le hmono) (not_lt.mpr hlow)
    rw [samplingTime, hTω, WithTop.map_coe, detTime, hcount, hG]

end Markov

end ParameterizedWalk
