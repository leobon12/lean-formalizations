import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import ParameterizedWalk.Coupling.ContinuousConvergence

/-!
# Chains with kernels continuous off a null set (Paper Lemma 7.A)

Blueprint W4 §7, Lemma 7.A. `chainLaw ν P m` is the law of the first `m + 1` states of the Markov chain with initial law `ν` and
kernel `P`. The blueprint's use of the Skorokhod representation is replaced by the extended continuous mapping theorem
(`ContinuousConvergence.lean`).

* `chainLaw`, `integral_chainLaw_succ`, `chainLaw_succ_apply`;
* `weakTendsto_chainLaw`: Paper Lemma 7.A.
-/

open MeasureTheory Filter Topology Set BoundedContinuousFunction TopologicalSpace ProbabilityTheory
open scoped ENNReal

namespace ParameterizedWalk

section Snoc

variable {E : Type*}

/-- Appending a state to a history. -/
def chainSnoc {m : ℕ} (p : (Fin (m + 1) → E) × E) : Fin (m + 2) → E := Fin.snoc (α := fun _ => E) p.1 p.2

@[simp] lemma chainSnoc_last {m : ℕ} (p : (Fin (m + 1) → E) × E) : chainSnoc p (Fin.last (m + 1)) = p.2 := by
  simp [chainSnoc]

@[simp] lemma chainSnoc_castSucc {m : ℕ} (p : (Fin (m + 1) → E) × E) (i : Fin (m + 1)) :
    chainSnoc p i.castSucc = p.1 i := by
  simp [chainSnoc]

lemma measurable_chainSnoc [MeasurableSpace E] {m : ℕ} : Measurable (chainSnoc (E := E) (m := m)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using measurable_snd
  | cast j => simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_fst (β := E))

lemma continuous_chainSnoc [TopologicalSpace E] {m : ℕ} : Continuous (chainSnoc (E := E) (m := m)) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using continuous_snd
  | cast j => simpa [Function.comp_def] using (continuous_apply j).comp (continuous_fst (Y := E))

end Snoc

variable {E : Type*} [MeasurableSpace E]

lemma measurableSet_coord {k : ℕ} (i : Fin k) {s : Set E} (hs : MeasurableSet s) :
    MeasurableSet {y : Fin k → E | y i ∈ s} :=
  measurable_pi_apply i hs

/-- The kernel of a chain, read off the last state of the history. -/
noncomputable def lastKernel (P : Kernel E E) (m : ℕ) : Kernel (Fin (m + 1) → E) E :=
  P.comap (fun y => y (Fin.last m)) (measurable_pi_apply _)

@[simp] lemma lastKernel_apply (P : Kernel E E) (m : ℕ) (y : Fin (m + 1) → E) :
    lastKernel P m y = P (y (Fin.last m)) := rfl

instance (P : Kernel E E) [IsMarkovKernel P] (m : ℕ) : IsMarkovKernel (lastKernel P m) := by
  unfold lastKernel; infer_instance

/-- The law of the first `m + 1` states of the Markov chain with initial law `ν` and kernel `P`. -/
noncomputable def chainLaw (ν : Measure E) (P : Kernel E E) : (m : ℕ) → Measure (Fin (m + 1) → E)
  | 0 => ν.map fun x _ => x
  | m + 1 => (chainLaw ν P m ⊗ₘ lastKernel P m).map chainSnoc

lemma measurable_const_fin {m : ℕ} : Measurable (fun (x : E) (_ : Fin (m + 1)) => x) :=
  measurable_pi_iff.mpr fun _ => measurable_id

instance isProbabilityMeasure_chainLaw (ν : Measure E) [IsProbabilityMeasure ν] (P : Kernel E E) [IsMarkovKernel P]
    (m : ℕ) : IsProbabilityMeasure (chainLaw ν P m) := by
  induction m with
  | zero => exact (Measure.isProbabilityMeasure_map_iff measurable_const_fin.aemeasurable).mpr inferInstance
  | succ m ih =>
    exact (Measure.isProbabilityMeasure_map_iff measurable_chainSnoc.aemeasurable).mpr inferInstance

lemma chainLaw_succ_apply (ν : Measure E) [IsProbabilityMeasure ν] (P : Kernel E E) [IsMarkovKernel P] (m : ℕ)
    {s : Set (Fin (m + 2) → E)} (hs : MeasurableSet s) :
    chainLaw ν P (m + 1) s =
      ∫⁻ y, P (y (Fin.last m)) ((fun y' => chainSnoc (y, y')) ⁻¹' s) ∂chainLaw ν P m := by
  change ((chainLaw ν P m ⊗ₘ lastKernel P m).map chainSnoc) s = _
  rw [Measure.map_apply measurable_chainSnoc hs, Measure.compProd_apply (measurable_chainSnoc hs)]
  rfl

/-- If the last state of the chain lies off `H` almost surely, and the kernel does not charge `H` from off `H`, the next state
also lies off `H` almost surely. -/
lemma chainLaw_succ_last_eq_zero (ν : Measure E) [IsProbabilityMeasure ν] (P : Kernel E E) [IsMarkovKernel P] (m : ℕ)
    {H : Set E} (hHm : MeasurableSet H) (hb : ∀ y ∉ H, P y H = 0)
    (hlast : chainLaw ν P m {y | y (Fin.last m) ∈ H} = 0) :
    chainLaw ν P (m + 1) {y | y (Fin.last (m + 1)) ∈ H} = 0 := by
  rw [chainLaw_succ_apply ν P m (measurableSet_coord _ hHm)]
  have : ∀ᵐ y ∂chainLaw ν P m, y (Fin.last m) ∉ H := by
    rw [ae_iff]
    simpa using hlast
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [this] with y hy
  have : (fun y' => chainSnoc (y, y')) ⁻¹' {y | y (Fin.last (m + 1)) ∈ H} = H := by
    ext y'
    simp
  simpa [this] using hb _ hy

variable [TopologicalSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E] [BorelSpace E]

/-- A single step of Paper Lemma 7.A. -/
theorem weakTendsto_chainStep {m : ℕ} {Ls : ℕ → Measure (Fin (m + 1) → E)} {L : Measure (Fin (m + 1) → E)}
    [∀ n, IsProbabilityMeasure (Ls n)] [IsProbabilityMeasure L] (hL : WeakTendsto atTop Ls L)
    {Es : ℕ → Set E} {H : Set E} {P : Kernel E E} [IsMarkovKernel P] {Ps : ℕ → Kernel E E}
    [∀ n, IsMarkovKernel (Ps n)]
    (ha : ∀ y ∉ H, ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ yk : ℕ → E, (∀ k, yk k ∈ Es (u k)) →
      Tendsto yk atTop (𝓝 y) → WeakTendsto atTop (fun k => Ps (u k) (yk k)) (P y))
    (hLs : ∀ n, Ls n {y | y (Fin.last m) ∈ Es n}ᶜ = 0) (hLH : L {y | y (Fin.last m) ∈ H} = 0) :
    WeakTendsto atTop (fun n => (Ls n ⊗ₘ lastKernel (Ps n) m).map chainSnoc) ((L ⊗ₘ lastKernel P m).map chainSnoc) := by
  intro φ
  have hφm : Measurable (φ ∘ chainSnoc (E := E) (m := m)) := φ.continuous.measurable.comp measurable_chainSnoc
  have hφsm : StronglyMeasurable (φ ∘ chainSnoc (E := E) (m := m)) := hφm.stronglyMeasurable
  have hbound : ∀ x, ‖φ x‖ ≤ ‖φ‖ := φ.norm_coe_le_norm
  have hint : ∀ {M : Measure (Fin (m + 1) → E)} [IsProbabilityMeasure M] {κ : Kernel (Fin (m + 1) → E) E}
      [IsMarkovKernel κ], ∫ x, φ x ∂(M ⊗ₘ κ).map chainSnoc = ∫ y, ∫ y', φ (chainSnoc (y, y')) ∂κ y ∂M := by
    intro M _ κ _
    rw [integral_map measurable_chainSnoc.aemeasurable φ.continuous.aestronglyMeasurable]
    refine Measure.integral_compProd (f := φ ∘ chainSnoc) ?_
    exact (integrable_const ‖φ‖).mono' hφsm.aestronglyMeasurable (Eventually.of_forall fun _ => hbound _)
  simp only [hint]
  have hmeas : ∀ (κ : Kernel (Fin (m + 1) → E) E) [IsMarkovKernel κ],
      Measurable fun y => ∫ y', φ (chainSnoc (y, y')) ∂κ y := fun κ _ =>
    (hφsm.integral_kernel_prod_right' (κ := κ)).measurable
  have hbd : ∀ (κ : Kernel (Fin (m + 1) → E) E) [IsMarkovKernel κ] (y : Fin (m + 1) → E),
      |∫ y', φ (chainSnoc (y, y')) ∂κ y| ≤ ‖φ‖ := by
    intro κ _ y
    have := norm_integral_le_of_norm_le_const (μ := κ y) (Eventually.of_forall fun y' => hbound (chainSnoc (y, y')))
    simpa using this
  refine tendsto_integral_of_continuous_convergence hL (S := fun n => {y | y (Fin.last m) ∈ Es n}) hLs
    (fun n => hmeas _) (hmeas _) (C := ‖φ‖) (fun n => hbd _) (hbd _) hLH ?_
  intro y hy u hu yk hykS hyk
  have hlast : Tendsto (fun k => yk k (Fin.last m)) atTop (𝓝 (y (Fin.last m))) :=
    (continuous_apply (Fin.last m)).continuousAt.tendsto.comp hyk
  have hweak : WeakTendsto atTop (fun k => Ps (u k) (yk k (Fin.last m))) (P (y (Fin.last m))) :=
    ha _ hy u hu _ hykS hlast
  refine tendsto_integral_of_continuous_convergence hweak (S := fun _ => univ) (by simp)
    (fun k => (hφm.comp measurable_prodMk_left)) (hφm.comp measurable_prodMk_left) (C := ‖φ‖)
    (fun _ _ => hbound _) (fun _ => hbound _) (N := ∅) (by simp) ?_
  intro y' _ v hv yk' _ hyk'
  have hpair : Tendsto (fun j => (yk (v j), yk' j)) atTop (𝓝 (y, y')) := (hyk.comp hv).prodMk_nhds hyk'
  exact (φ.continuous.comp continuous_chainSnoc).continuousAt.tendsto.comp hpair

/-- Paper Lemma 7.A (chains with kernels continuous off a null set). Let `E` be second countable and pseudo-metrizable (in the paper:
Polish), `Es n ⊆ E` measurable, `H` closed, and let `Ps n`, `P` be Markov kernels such that (a) `Ps n (y n) → P y` weakly whenever
`y n ∈ Es n` and `y n → y ∉ H`, also along subsequences of `n`; (b) `P y H = 0` for `y ∉ H`. Let `νs n → ν` weakly, `νs n` carried by
`Es n`, `ν H = 0`. Then for each `m` the law of the first `m + 1` states of the chain `(νs n, Ps n)` tends weakly to that of
`(ν, P)`, under which almost surely all states are off `H`. -/
theorem weakTendsto_chainLaw {Es : ℕ → Set E} (hEs : ∀ n, MeasurableSet (Es n)) {H : Set E} (hH : IsClosed H)
    {P : Kernel E E} [IsMarkovKernel P] {Ps : ℕ → Kernel E E} [∀ n, IsMarkovKernel (Ps n)]
    (hstay : ∀ n, ∀ y ∈ Es n, Ps n y (Es n)ᶜ = 0)
    (ha : ∀ y ∉ H, ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ yk : ℕ → E, (∀ k, yk k ∈ Es (u k)) →
      Tendsto yk atTop (𝓝 y) → WeakTendsto atTop (fun k => Ps (u k) (yk k)) (P y))
    (hb : ∀ y ∉ H, P y H = 0) {νs : ℕ → Measure E} {ν : Measure E} [∀ n, IsProbabilityMeasure (νs n)]
    [IsProbabilityMeasure ν] (hν : WeakTendsto atTop νs ν) (hνE : ∀ n, νs n (Es n)ᶜ = 0) (hνH : ν H = 0) (m : ℕ) :
    WeakTendsto atTop (fun n => chainLaw (νs n) (Ps n) m) (chainLaw ν P m) ∧
      ∀ i, chainLaw ν P m {y | y i ∈ H} = 0 := by
  have hHm := hH.measurableSet
  -- the auxiliary statement on the last coordinate
  have key : ∀ m, WeakTendsto atTop (fun n => chainLaw (νs n) (Ps n) m) (chainLaw ν P m) ∧
      chainLaw ν P m {y | y (Fin.last m) ∈ H} = 0 ∧
      ∀ n, chainLaw (νs n) (Ps n) m {y | y (Fin.last m) ∈ Es n}ᶜ = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro g
        have hc : Continuous (fun (x : E) (_ : Fin 1) => x) := continuous_pi fun _ => continuous_id
        have hint : ∀ μ : Measure E, ∫ x, g x ∂(μ.map fun x _ => x) = ∫ x, g fun _ => x ∂μ := fun μ =>
          integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable
        change Tendsto (fun n => ∫ x, g x ∂((νs n).map fun x _ => x)) atTop (𝓝 (∫ x, g x ∂(ν.map fun x _ => x)))
        simp only [hint]
        exact hν (g.compContinuous ⟨_, hc⟩)
      · change (ν.map fun x _ => x) _ = 0
        rw [Measure.map_apply measurable_const_fin (measurableSet_coord _ hHm)]
        simpa using hνH
      · intro n
        change ((νs n).map fun x _ => x) _ = 0
        rw [Measure.map_apply measurable_const_fin (measurableSet_coord _ (hEs n)).compl]
        simpa using hνE n
    | succ m ih =>
      obtain ⟨ih₁, ih₂, ih₃⟩ := ih
      refine ⟨weakTendsto_chainStep ih₁ ha ih₃ ih₂, chainLaw_succ_last_eq_zero ν P m hHm hb ih₂, ?_⟩
      intro n
      have hmeas : MeasurableSet {y : Fin (m + 2) → E | y (Fin.last (m + 1)) ∈ Es n}ᶜ :=
        (measurableSet_coord _ (hEs n)).compl
      rw [chainLaw_succ_apply _ _ m hmeas]
      have hy : ∀ᵐ y ∂chainLaw (νs n) (Ps n) m, y (Fin.last m) ∈ Es n := by
        rw [ae_iff]
        exact ih₃ n
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      filter_upwards [hy] with y hy
      have : (fun y' => chainSnoc (y, y')) ⁻¹' {y | y (Fin.last (m + 1)) ∈ Es n}ᶜ = (Es n)ᶜ := by
        ext y'
        simp
      simpa [this] using hstay n _ hy
  refine ⟨(key m).1, ?_⟩
  -- all coordinates: induction on `m`
  clear hstay ha
  induction m with
  | zero =>
    intro i
    obtain rfl : i = Fin.last 0 := Fin.fin_one_eq_zero i
    exact (key 0).2.1
  | succ m ih =>
    intro i
    refine Fin.lastCases (key (m + 1)).2.1 (fun j => ?_) i
    have hmeas : MeasurableSet {y : Fin (m + 2) → E | y j.castSucc ∈ H} := measurableSet_coord _ hHm
    rw [chainLaw_succ_apply _ _ m hmeas]
    have hy : ∀ᵐ y ∂chainLaw ν P m, y j ∉ H := by
      rw [ae_iff]
      simpa using ih j
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hy] with y hy
    have : (fun y' => chainSnoc (y, y')) ⁻¹' {y | y j.castSucc ∈ H} = ∅ := by
      ext y'
      simpa using hy
    simp [this]

end ParameterizedWalk
