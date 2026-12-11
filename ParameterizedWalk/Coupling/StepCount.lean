import ParameterizedWalk.Coupling.ChainLimit

/-!
# The number of steps of a chain, abstractly (Paper Lemma 7.C)

Blueprint W4 §7, Lemma 7.C. We work with the law of the first `m + 1` states `y_0, …, y_m`, where `y_k = (x_{k+1}, T_{k+1} - T_k)`; the positions are `x_0 = x₀` and `x_{k+1} = (y_k).1`, the grid
points `ω_k = chainOmega`, and `stopIndex = K ∧ (m + 1)`, where `K` is the first `k` with `ω_k ∉ S`.

* `energy_add_mul_lintegral_stopIndex_le`: the orthogonality of increments in (7.16), for a potential `Ψ` with `P Ψ ≥ Ψ + c` before `K`;
* `ae_stepOK`: a.s., each position `x_{k+1}` lies within `ρ` of `ω_k`, when `ω_k` is in the grid;
* `chain_geometry`: Paper Lemma 7.C(c), the deterministic part;
* `measure_exists_small_le`: the counting in (7.17).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

/-- The positions of a chain: `x_0 = x₀` and `x_{k+1} = (y_k).1`. -/
noncomputable def chainPos (x₀ : Euc d) {n : ℕ} (y : Fin n → ChainState d) : ℕ → Euc d
  | 0 => x₀
  | k + 1 => if hk : k < n then (y ⟨k, hk⟩).1 else 0

/-- `K ∧ (m + 1)` for the first `m + 1` states of a chain. -/
noncomputable def stopIndex (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (y : Fin (m + 1) → ChainState d) : ℕ :=
  firstIndex (fun k => chainOmega h γ y k ∉ S) (m + 1)

lemma chainPos_snoc (x₀ : Euc d) {m : ℕ} (y : Fin (m + 1) → ChainState d) (y' : ChainState d) {k : ℕ} (hk : k ≤ m + 1) :
    chainPos x₀ (chainSnoc (y, y')) k = chainPos x₀ y k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h₁ : k < m + 2 := by omega
    have h₂ : k < m + 1 := by omega
    simp only [chainPos, h₁, h₂, ↓reduceDIte]
    have : (⟨k, h₁⟩ : Fin (m + 2)) = (⟨k, h₂⟩ : Fin (m + 1)).castSucc := rfl
    rw [this, chainSnoc_castSucc]

lemma chainPos_snoc_last (x₀ : Euc d) {m : ℕ} (y : Fin (m + 1) → ChainState d) (y' : ChainState d) :
    chainPos x₀ (chainSnoc (y, y')) (m + 2) = y'.1 := by
  have h₁ : m + 1 < m + 2 := by omega
  simp only [chainPos, h₁, ↓reduceDIte]
  have : (⟨m + 1, h₁⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  rw [this, chainSnoc_last]

lemma chainPos_last (x₀ : Euc d) {m : ℕ} (y : Fin (m + 1) → ChainState d) : chainPos x₀ y (m + 1) = (y (Fin.last m)).1 := by
  have h₁ : m < m + 1 := by omega
  simp only [chainPos, h₁, ↓reduceDIte]
  rfl

lemma chainOmega_snoc (h : ℝ) (γ : Euc d) {m : ℕ} (y : Fin (m + 1) → ChainState d) (y' : ChainState d) {k : ℕ} (hk : k ≤ m + 1) :
    chainOmega h γ (chainSnoc (y, y')) k = chainOmega h γ y k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h₁ : k < m + 2 := by omega
    have h₂ : k < m + 1 := by omega
    simp only [chainOmega, h₁, h₂, ↓reduceDIte]
    have : (⟨k, h₁⟩ : Fin (m + 2)) = (⟨k, h₂⟩ : Fin (m + 1)).castSucc := rfl
    rw [this, chainSnoc_castSucc]

lemma chainOmega_last (h : ℝ) (γ : Euc d) {m : ℕ} (y : Fin (m + 1) → ChainState d) :
    chainOmega h γ y (m + 1) = gridRound h (y (Fin.last m)).1 := by
  have h₁ : m < m + 1 := by omega
  simp only [chainOmega, h₁, ↓reduceDIte]
  rfl

lemma chainOmega_eq_gridRound (h : ℝ) (γ : Euc d) {n : ℕ} (y : Fin n → ChainState d) {k : ℕ} (hk : k < n) :
    chainOmega h γ y (k + 1) = gridRound h (chainPos γ y (k + 1)) := by
  simp only [chainOmega, chainPos, hk, ↓reduceDIte]

lemma stopIndex_snoc (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (y : Fin (m + 1) → ChainState d) (y' : ChainState d) :
    stopIndex h γ S (chainSnoc (y, y')) =
      if stopIndex h γ S y < m + 1 then stopIndex h γ S y
      else if chainOmega h γ y (m + 1) ∉ S then m + 1 else m + 2 := by
  have hcongr : stopIndex h γ S (chainSnoc (y, y')) = firstIndex (fun k => chainOmega h γ y k ∉ S) (m + 2) :=
    firstIndex_congr fun k hk => by rw [chainOmega_snoc h γ y y' (by omega)]
  rw [hcongr]
  change firstIndex _ ((m + 1) + 1) = _
  rw [firstIndex]
  unfold stopIndex
  congr!

lemma stopIndex_le (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (y : Fin (m + 1) → ChainState d) : stopIndex h γ S y ≤ m + 1 :=
  firstIndex_le _ _

lemma measurable_natCast_ennreal : Measurable fun n : ℕ => (n : ℝ≥0∞) := measurable_from_top

lemma measurable_chainPos (x₀ : Euc d) {n : ℕ} (k : ℕ) : Measurable fun y : Fin n → ChainState d => chainPos x₀ y k := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
    by_cases hk : k < n
    · simp only [chainPos, hk, ↓reduceDIte]
      exact measurable_fst.comp (measurable_pi_apply _)
    · simp only [chainPos, hk, ↓reduceDIte]
      exact measurable_const

lemma measurable_stopIndex (h : ℝ) (γ : Euc d) {S : Set (Euc d)} (hS : MeasurableSet S) {m : ℕ} :
    Measurable (stopIndex (m := m) h γ S) :=
  measurable_firstIndex (p := fun (y : Fin (m + 1) → ChainState d) k => chainOmega h γ y k ∉ S)
    (fun k => (measurable_chainOmega h γ k) hS.compl) (m + 1)

/-- A functional of the position at the stop index is measurable. -/
lemma measurable_chainPos_stopIndex (h : ℝ) (γ x₀ : Euc d) {S : Set (Euc d)} (hS : MeasurableSet S) {m : ℕ} :
    Measurable fun y : Fin (m + 1) → ChainState d => chainPos x₀ y (stopIndex h γ S y) := by
  have hΦ : Measurable fun q : (Fin (m + 1) → ChainState d) × ℕ => chainPos x₀ q.1 q.2 :=
    measurable_from_prod_countable_left fun k => measurable_chainPos x₀ k
  exact hΦ.comp (measurable_id.prodMk (measurable_stopIndex h γ hS))

lemma lintegral_stopIndex_ne_top (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (L : Measure (Fin (m + 1) → ChainState d))
    [IsProbabilityMeasure L] : ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂L ≠ ⊤ := by
  have hle : ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂L ≤ ∫⁻ _, ((m + 1 : ℕ) : ℝ≥0∞) ∂L := by
    refine lintegral_mono fun y => ?_
    exact Nat.mono_cast (stopIndex_le h γ S y)
  refine ne_top_of_le_ne_top ?_ hle
  simp [lintegral_const]

/-- **The orthogonality of the increments in (7.16).** Let `Ψ` be a potential with `∫ Ψ dν ≥ Ψ(x₀) + c` and `∫ Ψ(y'.1) dP(y, dy') ≥ Ψ(y.1) + c` when `ϖ(y.1) ∈ S`. Then
`Ψ(x₀) + c E[K ∧ (m + 1)] ≤ E[Ψ(x_{K ∧ (m + 1)})]`. -/
theorem energy_add_mul_lintegral_stopIndex_le {h : ℝ} {γ x₀ : Euc d} {S : Set (Euc d)} (hS : MeasurableSet S) (hγ : γ ∈ S)
    {ν : Measure (ChainState d)} [IsProbabilityMeasure ν] {P : Kernel (ChainState d) (ChainState d)} [IsMarkovKernel P]
    {Ψ : Euc d → ℝ≥0∞} (hΨ : Measurable Ψ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hν : Ψ x₀ + c ≤ ∫⁻ y, Ψ y.1 ∂ν) (hP : ∀ y : ChainState d, gridRound h y.1 ∈ S → Ψ y.1 + c ≤ ∫⁻ y', Ψ y'.1 ∂P y) (m : ℕ) :
    Ψ x₀ + c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P m ≤
      ∫⁻ y, Ψ (chainPos x₀ y (stopIndex h γ S y)) ∂chainLaw ν P m := by
  have hprob : ∀ y : ChainState d, IsProbabilityMeasure (P y) := fun y => inferInstance
  induction m with
  | zero =>
    have hone : ∀ y₀ : ChainState d, stopIndex h γ S (fun _ : Fin 1 => y₀) = 1 := by
      intro y₀
      simp [stopIndex, firstIndex, chainOmega, hγ]
    rw [lintegral_chainLaw_zero ν (g := fun y => (stopIndex h γ S y : ℝ≥0∞)) ((measurable_natCast_ennreal).comp (measurable_stopIndex h γ hS)),
      lintegral_chainLaw_zero ν (g := fun y => Ψ (chainPos x₀ y (stopIndex h γ S y))) (hΨ.comp (measurable_chainPos_stopIndex h γ x₀ hS))]
    simp only [hone]
    simpa [chainPos] using hν
  | succ m ih =>
    have hstopm : Measurable fun y : Fin (m + 1) → ChainState d => (stopIndex h γ S y : ℝ≥0∞) :=
      (measurable_natCast_ennreal).comp (measurable_stopIndex h γ hS)
    have hstopm' : Measurable fun y : Fin (m + 2) → ChainState d => (stopIndex h γ S y : ℝ≥0∞) :=
      (measurable_natCast_ennreal).comp (measurable_stopIndex h γ hS)
    have hA' : Measurable fun y : Fin (m + 2) → ChainState d => Ψ (chainPos x₀ y (stopIndex h γ S y)) :=
      hΨ.comp (measurable_chainPos_stopIndex h γ x₀ hS)
    have hA : Measurable fun y : Fin (m + 1) → ChainState d => Ψ (chainPos x₀ y (stopIndex h γ S y)) :=
      hΨ.comp (measurable_chainPos_stopIndex h γ x₀ hS)
    -- the next stop index does not depend on the new state
    have hE' : ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P (m + 1) =
        ∫⁻ y, ((if stopIndex h γ S y < m + 1 then stopIndex h γ S y
          else if chainOmega h γ y (m + 1) ∉ S then m + 1 else m + 2 : ℕ) : ℝ≥0∞) ∂chainLaw ν P m := by
      rw [lintegral_chainLaw_succ ν P m hstopm']
      refine lintegral_congr fun y => ?_
      simp only [stopIndex_snoc, lintegral_const, measure_univ, mul_one]
    have hA₁ : ∫⁻ y, Ψ (chainPos x₀ y (stopIndex h γ S y)) ∂chainLaw ν P (m + 1) =
        ∫⁻ y, ∫⁻ y', Ψ (chainPos x₀ (chainSnoc (y, y')) (stopIndex h γ S (chainSnoc (y, y')))) ∂P (y (Fin.last m))
          ∂chainLaw ν P m := lintegral_chainLaw_succ ν P m hA'
    -- the pointwise inequality
    have hpt : ∀ y : Fin (m + 1) → ChainState d,
        Ψ (chainPos x₀ y (stopIndex h γ S y)) + c * ((if stopIndex h γ S y < m + 1 then stopIndex h γ S y
          else if chainOmega h γ y (m + 1) ∉ S then m + 1 else m + 2 : ℕ) : ℝ≥0∞) ≤
        ∫⁻ y', Ψ (chainPos x₀ (chainSnoc (y, y')) (stopIndex h γ S (chainSnoc (y, y')))) ∂P (y (Fin.last m)) +
          c * (stopIndex h γ S y : ℝ≥0∞) := by
      intro y
      have hle : stopIndex h γ S y ≤ m + 1 := firstIndex_le _ _
      simp only [stopIndex_snoc]
      split_ifs with h₁ h₂
      · have hsnoc : ∀ y', chainPos x₀ (chainSnoc (y, y')) (stopIndex h γ S y) = chainPos x₀ y (stopIndex h γ S y) :=
          fun y' => chainPos_snoc x₀ y y' hle
        simp only [hsnoc, lintegral_const, measure_univ, mul_one, le_refl]
      · have heq : stopIndex h γ S y = m + 1 := by omega
        simp only [heq, chainPos_snoc_last]
        have hkey := hP _ (show gridRound h (y (Fin.last m)).1 ∈ S by
          rw [← chainOmega_last h γ y]
          exact h₂)
        rw [chainPos_last]
        calc Ψ (y (Fin.last m)).1 + c * ((m + 2 : ℕ) : ℝ≥0∞)
            = Ψ (y (Fin.last m)).1 + c + c * ((m + 1 : ℕ) : ℝ≥0∞) := by
              push_cast
              ring
          _ ≤ _ := by gcongr
      · have heq : stopIndex h γ S y = m + 1 := by omega
        have hsnoc : ∀ y', chainPos x₀ (chainSnoc (y, y')) (m + 1) = chainPos x₀ y (m + 1) :=
          fun y' => chainPos_snoc x₀ y y' le_rfl
        simp only [heq, hsnoc, lintegral_const, measure_univ, mul_one, le_refl]
    have hintegrated := lintegral_mono (μ := chainLaw ν P m) hpt
    have hmeasif : Measurable fun y : Fin (m + 1) → ChainState d => ((if stopIndex h γ S y < m + 1 then stopIndex h γ S y
          else if chainOmega h γ y (m + 1) ∉ S then m + 1 else m + 2 : ℕ) : ℝ≥0∞) := by
      refine (measurable_natCast_ennreal).comp ?_
      exact Measurable.ite (measurableSet_lt (measurable_stopIndex h γ hS) measurable_const) (measurable_stopIndex h γ hS)
        (Measurable.ite ((measurable_chainOmega h γ _) hS.compl) measurable_const measurable_const)
    have hinner : Measurable fun y : Fin (m + 1) → ChainState d =>
        ∫⁻ y', Ψ (chainPos x₀ (chainSnoc (y, y')) (stopIndex h γ S (chainSnoc (y, y')))) ∂P (y (Fin.last m)) :=
      (hA'.comp measurable_chainSnoc).lintegral_kernel_prod_right' (κ := lastKernel P m)
    rw [lintegral_add_left hA, lintegral_const_mul _ hmeasif, lintegral_add_right _ (hstopm.const_mul c),
      lintegral_const_mul _ hstopm, ← hE', ← hA₁] at hintegrated
    have hfin : c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P m ≠ ⊤ :=
      ENNReal.mul_ne_top hc (lintegral_stopIndex_ne_top h γ S _)
    refine (ENNReal.add_le_add_iff_right hfin).mp ?_
    calc Ψ x₀ + c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P (m + 1) + c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P m
        = (Ψ x₀ + c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P m) + c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P (m + 1) := by
          ring
      _ ≤ ∫⁻ y, Ψ (chainPos x₀ y (stopIndex h γ S y)) ∂chainLaw ν P m + c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P (m + 1) := by
          gcongr
      _ ≤ _ := hintegrated

/-! ### The steps stay in the balls -/

/-- If `ω_k` is in the grid, then `x_{k+1}` lies within `ρ` of `ω_k`. -/
def StepOK (ρ h : ℝ) (γ x₀ : Euc d) (𝔊 : Set (Euc d)) {n : ℕ} (y : Fin n → ChainState d) (k : ℕ) : Prop :=
  chainOmega h γ y k ∈ 𝔊 → ‖chainPos x₀ y (k + 1) - chainOmega h γ y k‖ ≤ ρ

lemma measurableSet_stepOK (ρ h : ℝ) (γ x₀ : Euc d) {𝔊 : Set (Euc d)} (h𝔊 : MeasurableSet 𝔊) {n : ℕ} (k : ℕ) :
    MeasurableSet {y : Fin n → ChainState d | StepOK ρ h γ x₀ 𝔊 y k} := by
  have h₁ : MeasurableSet {y : Fin n → ChainState d | chainOmega h γ y k ∈ 𝔊} := (measurable_chainOmega h γ k) h𝔊
  have h₂ : MeasurableSet {y : Fin n → ChainState d | ‖chainPos x₀ y (k + 1) - chainOmega h γ y k‖ ≤ ρ} :=
    measurableSet_le (((measurable_chainPos x₀ (k + 1)).sub (measurable_chainOmega h γ k)).norm) measurable_const
  have : {y : Fin n → ChainState d | StepOK ρ h γ x₀ 𝔊 y k} =
      {y | chainOmega h γ y k ∈ 𝔊}ᶜ ∪ {y | ‖chainPos x₀ y (k + 1) - chainOmega h γ y k‖ ≤ ρ} := by
    ext y
    simp only [StepOK, mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  rw [this]
  exact h₁.compl.union h₂

/-- Almost surely, every step of the chain stays in its ball. -/
theorem ae_stepOK {ρ h : ℝ} {γ x₀ : Euc d} {𝔊 : Set (Euc d)} (h𝔊 : MeasurableSet 𝔊) {ν : Measure (ChainState d)} [IsProbabilityMeasure ν]
    {P : Kernel (ChainState d) (ChainState d)} [IsMarkovKernel P] (hν : γ ∈ 𝔊 → ∀ᵐ y ∂ν, ‖y.1 - γ‖ ≤ ρ)
    (hP : ∀ y : ChainState d, gridRound h y.1 ∈ 𝔊 → ∀ᵐ y' ∂P y, ‖y'.1 - gridRound h y.1‖ ≤ ρ) (m : ℕ) :
    ∀ᵐ y ∂chainLaw ν P m, ∀ k ≤ m, StepOK ρ h γ x₀ 𝔊 y k := by
  induction m with
  | zero =>
    have hm : MeasurableSet {y : Fin 1 → ChainState d | ∀ k ≤ 0, StepOK ρ h γ x₀ 𝔊 y k} := by
      have : {y : Fin 1 → ChainState d | ∀ k ≤ 0, StepOK ρ h γ x₀ 𝔊 y k} = {y | StepOK ρ h γ x₀ 𝔊 y 0} := by
        ext y; simp
      rw [this]
      exact measurableSet_stepOK ρ h γ x₀ h𝔊 0
    refine (ae_map_iff measurable_const_fin.aemeasurable hm).mpr ?_
    by_cases hγ : γ ∈ 𝔊
    · filter_upwards [hν hγ] with y₀ hy₀ k hk
      obtain rfl : k = 0 := by omega
      intro _
      simpa [chainPos, chainOmega] using hy₀
    · refine Eventually.of_forall fun y₀ k hk hmem => ?_
      obtain rfl : k = 0 := by omega
      exact absurd hmem hγ
  | succ m ih =>
    have hm : MeasurableSet {y : Fin (m + 2) → ChainState d | ∀ k ≤ m + 1, StepOK ρ h γ x₀ 𝔊 y k} := by
      have : {y : Fin (m + 2) → ChainState d | ∀ k ≤ m + 1, StepOK ρ h γ x₀ 𝔊 y k} =
          ⋂ k, ⋂ (_ : k ≤ m + 1), {y | StepOK ρ h γ x₀ 𝔊 y k} := by
        ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_stepOK ρ h γ x₀ h𝔊 k
    rw [ae_iff]
    have hm' : MeasurableSet {y : Fin (m + 2) → ChainState d | ¬ ∀ k ≤ m + 1, StepOK ρ h γ x₀ 𝔊 y k} := hm.compl
    rw [chainLaw_succ_apply ν P m hm']
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [ih] with y hy
    by_cases hω : gridRound h (y (Fin.last m)).1 ∈ 𝔊
    · refine measure_mono_null ?_ (ae_iff.mp (hP _ hω))
      intro y' hy' hgood
      apply hy'
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hk' | rfl
      · have hk'' : k ≤ m := by omega
        intro hmem
        rw [chainOmega_snoc h γ y y' (by omega)] at hmem ⊢
        rw [chainPos_snoc x₀ y y' (by omega)]
        exact hy k hk'' hmem
      · intro hmem
        rw [chainOmega_snoc h γ y y' le_rfl, chainOmega_last] at hmem ⊢
        rw [chainPos_snoc_last]
        exact hgood
    · have hempty : (fun y' => chainSnoc (y, y')) ⁻¹' {y | ¬ ∀ k ≤ m + 1, StepOK ρ h γ x₀ 𝔊 y k} = ∅ := by
        ext y'
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hk' | rfl
        · have hk'' : k ≤ m := by omega
          intro hmem
          rw [chainOmega_snoc h γ y y' (by omega)] at hmem ⊢
          rw [chainPos_snoc x₀ y y' (by omega)]
          exact hy k hk'' hmem
        · intro hmem
          rw [chainOmega_snoc h γ y y' le_rfl, chainOmega_last] at hmem
          exact absurd hmem hω
      rw [hempty, measure_empty]

/-! ### Paper Lemma 7.C(c): the geometry -/

section Geometry

variable {U 𝔊 : Set (Euc d)} {ρ : ℝ}

/-- One step of the grid points. -/
lemma norm_omega_succ_sub_le {x ω ω' : Euc d} (h₁ : ‖x - ω‖ ≤ ρ) (h₂ : ‖x - ω'‖ ≤ ρ / 2) : ‖ω' - ω‖ ≤ 3 * ρ / 2 := by
  calc ‖ω' - ω‖ = ‖-(x - ω') + (x - ω)‖ := by congr 1; abel
    _ ≤ ‖x - ω'‖ + ‖x - ω‖ := (norm_add_le _ _).trans (by rw [norm_neg])
    _ ≤ 3 * ρ / 2 := by linarith

lemma exists_norm_sub_lt_succ {ω ω' : Euc d} {c : ℝ} (hc : ∃ u ∈ U, ‖ω - u‖ < c) (h : ‖ω' - ω‖ ≤ 3 * ρ / 2) :
    ∃ u ∈ U, ‖ω' - u‖ < c + 3 * ρ / 2 := by
  obtain ⟨u, hu, hlt⟩ := hc
  refine ⟨u, hu, ?_⟩
  calc ‖ω' - u‖ = ‖(ω' - ω) + (ω - u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖ω' - ω‖ + ‖ω - u‖ := norm_add_le _ _
    _ < _ := by linarith

/-- **Paper Lemma 7.C(c), first claims.** For a sequence of positions `x` and grid points `ω` with `‖x k - ω k‖ ≤ ρ / 2` and with `x (k + 1)` within `ρ` of `ω k` if `ω k` is in the grid, if
`ω_{K-1} ∈ B_ρ(U)` and `𝔊` contains the grid points of `B_{12ρ}(U)`, then `ω_K, ω_{K+1}, ω_{K+2}` lie in `B_{5.5ρ}(U)`, and in `𝔊`. -/
theorem chain_geometry {x ω : ℕ → Euc d} (hρ : 0 < ρ) {K : ℕ} (hK : ∃ u ∈ U, ‖ω K - u‖ < ρ)
    (h𝔊 : ∀ k, K ≤ k → k ≤ K + 3 → (∃ u ∈ U, ‖ω k - u‖ < 12 * ρ) → ω k ∈ 𝔊)
    (hnear : ∀ k, K < k → k ≤ K + 3 → ‖x k - ω k‖ ≤ ρ / 2)
    (hstep : ∀ k, K ≤ k → k ≤ K + 2 → ω k ∈ 𝔊 → ‖x (k + 1) - ω k‖ ≤ ρ) :
    (∃ u ∈ U, ‖ω (K + 1) - u‖ < 5.5 * ρ) ∧ (∃ u ∈ U, ‖ω (K + 2) - u‖ < 5.5 * ρ) ∧ (∃ u ∈ U, ‖ω (K + 3) - u‖ < 5.5 * ρ) ∧
      ω K ∈ 𝔊 ∧ ω (K + 1) ∈ 𝔊 ∧ ω (K + 2) ∈ 𝔊 ∧ ω (K + 3) ∈ 𝔊 := by
  have hK𝔊 : ω K ∈ 𝔊 := by
    obtain ⟨u, hu, hlt⟩ := hK
    exact h𝔊 K le_rfl (by omega) ⟨u, hu, by linarith⟩
  have h₁ := exists_norm_sub_lt_succ hK (norm_omega_succ_sub_le (hstep K le_rfl (by omega) hK𝔊) (hnear (K + 1) (by omega) (by omega)))
  have h₁𝔊 : ω (K + 1) ∈ 𝔊 := by
    obtain ⟨u, hu, hlt⟩ := h₁
    exact h𝔊 _ (by omega) (by omega) ⟨u, hu, by linarith⟩
  have h₂ := exists_norm_sub_lt_succ h₁ (norm_omega_succ_sub_le (hstep (K + 1) (by omega) (by omega) h₁𝔊) (hnear (K + 2) (by omega) (by omega)))
  have h₂𝔊 : ω (K + 2) ∈ 𝔊 := by
    obtain ⟨u, hu, hlt⟩ := h₂
    exact h𝔊 _ (by omega) (by omega) ⟨u, hu, by linarith⟩
  have h₃ := exists_norm_sub_lt_succ h₂ (norm_omega_succ_sub_le (hstep (K + 2) (by omega) (by omega) h₂𝔊) (hnear (K + 3) (by omega) (by omega)))
  have h₃𝔊 : ω (K + 3) ∈ 𝔊 := by
    obtain ⟨u, hu, hlt⟩ := h₃
    exact h𝔊 _ (by omega) (by omega) ⟨u, hu, by linarith⟩
  refine ⟨?_, ?_, ?_, hK𝔊, h₁𝔊, h₂𝔊, h₃𝔊⟩
  · obtain ⟨u, hu, hlt⟩ := h₁
    exact ⟨u, hu, by linarith⟩
  · obtain ⟨u, hu, hlt⟩ := h₂
    exact ⟨u, hu, by linarith⟩
  · obtain ⟨u, hu, hlt⟩ := h₃
    exact ⟨u, hu, by linarith⟩

/-- **Paper Lemma 7.C(c), last claim**: `d(x_K, U) ≥ ρ / 2` if `ω_K ∉ B_ρ(U)`. -/
theorem half_le_norm_sub_of_forall_le {x ω u : Euc d} (hx : ‖x - ω‖ ≤ ρ / 2) (hω : ρ ≤ ‖ω - u‖) : ρ / 2 ≤ ‖x - u‖ := by
  have : ‖ω - u‖ ≤ ‖ω - x‖ + ‖x - u‖ := by
    calc ‖ω - u‖ = ‖(ω - x) + (x - u)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [norm_sub_rev ω x] at this
  linarith

end Geometry

/-! ### The counting in (7.17) -/

/-- `k ≤ K + 1`: all the grid points up to `ω_{k-2}` lie in `S`. -/
def AllowedStep (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {n : ℕ} (y : Fin n → ChainState d) (k : ℕ) : Prop :=
  ∀ j, j + 2 ≤ k → chainOmega h γ y j ∈ S

lemma measurableSet_allowedStep (h : ℝ) (γ : Euc d) {S : Set (Euc d)} (hS : MeasurableSet S) {n : ℕ} (k : ℕ) :
    MeasurableSet {y : Fin n → ChainState d | AllowedStep h γ S y k} := by
  have : {y : Fin n → ChainState d | AllowedStep h γ S y k} =
      ⋂ j, ⋂ (_ : j + 2 ≤ k), {y | chainOmega h γ y j ∈ S} := by
    ext y; simp [AllowedStep]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurable_chainOmega h γ j) hS

lemma allowedStep_snoc (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (y : Fin (m + 1) → ChainState d) (y' : ChainState d)
    {k : ℕ} (hk : k ≤ m + 1) : AllowedStep h γ S (chainSnoc (y, y')) k ↔ AllowedStep h γ S y k := by
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [chainOmega_snoc h γ y y' (by omega)]

/-- `AllowedStep y k` implies `k ≤ K + 1`. -/
lemma le_stopIndex_add_one_of_allowedStep {h : ℝ} {γ : Euc d} {S : Set (Euc d)} {m : ℕ} {y : Fin (m + 1) → ChainState d} {k : ℕ}
    (hk : k ≤ m) (hy : AllowedStep h γ S y k) : k ≤ stopIndex h γ S y + 1 := by
  by_contra hcon
  have hlt : stopIndex h γ S y + 2 ≤ k := by omega
  have hspec := firstIndex_spec (p := fun k => chainOmega h γ y k ∉ S) (N := m + 1) (by
    change stopIndex h γ S y < m + 1
    omega)
  exact hspec (hy _ hlt)

/-- The number of allowed steps is at most `K ∧ (m + 1) + 2`. -/
lemma sum_indicator_allowedStep_le (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (y : Fin (m + 1) → ChainState d) :
    ∑ k : Fin (m + 1), (if AllowedStep h γ S y k then (1 : ℝ≥0∞) else 0) ≤ (stopIndex h γ S y : ℝ≥0∞) + 2 := by
  have hcount : ∑ k : Fin (m + 1), (if AllowedStep h γ S y k then (1 : ℕ) else 0) ≤ stopIndex h γ S y + 2 := by
    rw [← Finset.card_filter]
    have hcard : (Finset.univ.filter fun k : Fin (m + 1) => AllowedStep h γ S y k).card ≤ (Finset.range (stopIndex h γ S y + 2)).card := by
      refine Finset.card_le_card_of_injOn (fun k => (k : ℕ)) ?_ (fun a _ b _ hab => Fin.ext hab)
      intro k hk
      have hk' : AllowedStep h γ S y k := (Finset.mem_filter.mp hk).2
      have := le_stopIndex_add_one_of_allowedStep (Nat.lt_succ_iff.mp k.2) hk'
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
    simpa using hcard
  have hcast := Nat.mono_cast (α := ℝ≥0∞) hcount
  push_cast at hcast
  refine le_trans (le_of_eq ?_) hcast
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **The counting in (7.17)**: if each step allowed by the past has a clock at most `r` with probability at most `p`, then the probability that one of the steps `k ≤ K + 1` has a clock at most
`r` is at most `p (E[K ∧ (m + 1)] + 2)`. -/
theorem measure_exists_small_le {h : ℝ} {γ : Euc d} {S : Set (Euc d)} (hS : MeasurableSet S)
    {ν : Measure (ChainState d)} [IsProbabilityMeasure ν] {P : Kernel (ChainState d) (ChainState d)} [IsMarkovKernel P] {r : ℝ≥0} {p : ℝ≥0∞}
    (hν : ν {y | y.2 ≤ r} ≤ p)
    (hP : ∀ m, ∀ᵐ y ∂chainLaw ν P m, AllowedStep h γ S y (m + 1) → P (y (Fin.last m)) {y' | y'.2 ≤ r} ≤ p) (m : ℕ) :
    chainLaw ν P m {y | ∃ k : Fin (m + 1), AllowedStep h γ S y k ∧ (y k).2 ≤ r} ≤
      p * (∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw ν P m + 2) := by
  have hsmall : ∀ {n : ℕ} (k : Fin n), MeasurableSet {y : Fin n → ChainState d | (y k).2 ≤ r} := fun k =>
    measurableSet_le (measurable_snd.comp (measurable_pi_apply k)) measurable_const
  -- the event
  let Ev : ∀ m : ℕ, Set (Fin (m + 1) → ChainState d) := fun m => {y | ∃ k : Fin (m + 1), AllowedStep h γ S y k ∧ (y k).2 ≤ r}
  have hEv : ∀ m, MeasurableSet (Ev m) := fun m => by
    have : Ev m = ⋃ k : Fin (m + 1), {y | AllowedStep h γ S y k} ∩ {y | (y k).2 ≤ r} := by
      ext y; simp [Ev]
    rw [this]
    exact MeasurableSet.iUnion fun k => (measurableSet_allowedStep h γ hS k).inter (hsmall k)
  -- the sum of the indicators
  let H : ∀ m : ℕ, (Fin (m + 1) → ChainState d) → ℝ≥0∞ := fun m y =>
    ∑ k : Fin (m + 1), (if AllowedStep h γ S y k then (1 : ℝ≥0∞) else 0)
  have hA : ∀ {n : ℕ} (k : ℕ), Measurable fun y : Fin n → ChainState d => (if AllowedStep h γ S y k then (1 : ℝ≥0∞) else 0) :=
    fun k => Measurable.ite (measurableSet_allowedStep h γ hS k) measurable_const measurable_const
  have hH : ∀ m, Measurable (H m) := fun m => Finset.measurable_sum _ fun k _ => hA _
  have hmain : ∀ m, chainLaw ν P m (Ev m) ≤ p * ∫⁻ y, H m y ∂chainLaw ν P m := by
    intro m
    induction m with
    | zero =>
      have hset : chainLaw ν P 0 (Ev 0) ≤ ν {y | y.2 ≤ r} := by
        change (ν.map fun x _ => x) (Ev 0) ≤ _
        rw [Measure.map_apply measurable_const_fin (hEv 0)]
        refine measure_mono ?_
        rintro y₀ ⟨k, -, hk⟩
        exact hk
      have hone : ∀ y : Fin 1 → ChainState d, H 0 y = 1 := by
        intro y
        simp [H, AllowedStep]
      simp only [hone, lintegral_const, measure_univ, mul_one]
      exact hset.trans hν
    | succ m ih =>
      rw [chainLaw_succ_apply ν P m (hEv (m + 1)), lintegral_chainLaw_succ ν P m (hH (m + 1))]
      have hbound : ∀ᵐ y ∂chainLaw ν P m, P (y (Fin.last m)) ((fun y' => chainSnoc (y, y')) ⁻¹' Ev (m + 1)) ≤
          (Ev m).indicator 1 y + p * (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) := by
        filter_upwards [hP m] with y hy
        by_cases hyE : y ∈ Ev m
        · simp only [indicator_of_mem hyE, Pi.one_apply]
          exact prob_le_one.trans (le_self_add)
        · simp only [indicator_of_notMem hyE, zero_add]
          by_cases hall : AllowedStep h γ S y (m + 1)
          · simp only [hall, ↓reduceIte, mul_one]
            refine (measure_mono ?_).trans (hy hall)
            rintro y' ⟨k, hk₁, hk₂⟩
            induction k using Fin.lastCases with
            | last => simpa using hk₂
            | cast j =>
              exfalso
              apply hyE
              refine ⟨j, ?_, by simpa using hk₂⟩
              have : ((j.castSucc : Fin (m + 2)) : ℕ) = j := rfl
              rw [this] at hk₁
              exact (allowedStep_snoc h γ S y y' (by omega)).mp hk₁
          · simp only [hall, ↓reduceIte, mul_zero, nonpos_iff_eq_zero]
            refine measure_mono_null ?_ measure_empty
            rintro y' ⟨k, hk₁, hk₂⟩
            induction k using Fin.lastCases with
            | last =>
              exact hall ((allowedStep_snoc h γ S y y' le_rfl).mp hk₁)
            | cast j =>
              apply hyE
              refine ⟨j, ?_, by simpa using hk₂⟩
              have : ((j.castSucc : Fin (m + 2)) : ℕ) = j := rfl
              rw [this] at hk₁
              exact (allowedStep_snoc h γ S y y' (by omega)).mp hk₁
      have hsplit : ∀ y : Fin (m + 1) → ChainState d, ∫⁻ y', H (m + 1) (chainSnoc (y, y')) ∂P (y (Fin.last m)) =
          H m y + (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) := by
        intro y
        have hconst : ∀ y', H (m + 1) (chainSnoc (y, y')) = H m y + (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) := by
          intro y'
          simp only [H]
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Fin.val_castSucc, allowedStep_snoc h γ S y y' (show (j : ℕ) ≤ m + 1 by omega)]
          · simp only [Fin.val_last, allowedStep_snoc h γ S y y' le_rfl]
        simp [hconst]
      simp only [hsplit]
      have hAm : Measurable fun y : Fin (m + 1) → ChainState d => (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) := hA _
      have hind : Measurable ((Ev m).indicator (1 : (Fin (m + 1) → ChainState d) → ℝ≥0∞)) := measurable_one.indicator (hEv m)
      calc ∫⁻ y, P (y (Fin.last m)) ((fun y' => chainSnoc (y, y')) ⁻¹' Ev (m + 1)) ∂chainLaw ν P m
          ≤ ∫⁻ y, (Ev m).indicator 1 y + p * (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) ∂chainLaw ν P m :=
            lintegral_mono_ae hbound
        _ = chainLaw ν P m (Ev m) + p * ∫⁻ y, (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) ∂chainLaw ν P m := by
            rw [lintegral_add_left hind, lintegral_indicator_one (hEv m), lintegral_const_mul _ hAm]
        _ ≤ p * ∫⁻ y, H m y ∂chainLaw ν P m + p * ∫⁻ y, (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) ∂chainLaw ν P m := by
            gcongr
        _ = p * ∫⁻ y, H m y + (if AllowedStep h γ S y (m + 1) then (1 : ℝ≥0∞) else 0) ∂chainLaw ν P m := by
            rw [lintegral_add_left (hH m), mul_add]
  refine (hmain m).trans ?_
  gcongr
  calc ∫⁻ y, H m y ∂chainLaw ν P m ≤ ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) + 2 ∂chainLaw ν P m :=
        lintegral_mono fun y => sum_indicator_allowedStep_le h γ S y
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end ParameterizedWalk
