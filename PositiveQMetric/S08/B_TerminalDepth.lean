import PositiveQMetric.S08.B_Bridge
import PositiveQMetric.S08.B_Template

/-!
# SV-08.13 with a success-event depth that never selects the terminal level (PR-SV-08-B)

Proposition 8.2, (8.2)–(8.3), paper text lines 1691–1735; blueprint SV-08.4/SV-08.13. The blueprint
selects the good core whenever the first good depth `M ≤ N`, including `M = N` (terminal level-`N`
good component). The forward prover's SV-08.4–SV-08.7 theorems (`s08Success_tail`, `s08_good_branch`)
are stated for a single success event `s08Success … N m` at depths `m < N` only. This file closes that
gap *without* changing those theorems:

* `s08SuccessDepth N L Succ` — the least `m ∈ [L, N)` with `ω ∈ Succ N m`, and `N+1` if none
  (terminal failure). It never equals `N`; on `M ≤ N` the success event at `M` holds and `M < N`.
* `S08SuccessTailInput` — the per-depth failure bound `μ (Succ N m)ᶜ ≤ C e^{-c m²/log(m+2)}` for
  `L₀ ≤ m < N`, the exact shape of `s08Success_tail`; it gives the tail of `s08SuccessDepth` below `N`.
* `armDepthRate_pred_ge` — `rate(N-1) ≥ rate(N)/4` for `N ≥ 2`.
* **`commonCore_budget_moment_terminal`** — the variant moment lemma: the three-branch budget has
  `E Y^q ≤ e^{C_q L}` when the depth tail is known only for `L ≤ m < N`. Terminal failure `{M = N+1}`
  is bounded through the tail at `N-1` (when `L < N`), and by the fallback moment alone when `N = L`
  (where no good depth is available). Good depths are handled through `min(M, N)`.
* `S08GoodBranchSuccInput` — SV-08.5–SV-08.7 on the success event at depth `m < N` (shape of
  `s08_good_branch`).
* **`s08_commonCore_assembly_succ`** — Proposition 8.2 / (8.2) with the blueprint's quantifier order
  `∃ L₀ C c ∃ (𝒦_{N,L}, Y_{N,L})_{N, L ≥ L₀} ∀ ω ∀ finite arm families`, from the success-form inputs.
* **`s08_prop82_template_terminal`** — the bridge to the cubical template of `B_Template.lean`
  (`s08_prop82_template_envelope`'s data): fallback branch from the forward prover's
  `s08_fallback_branch`, fallback moments from `fallback_budget_moment`, envelope moments from
  `goodDepth_envelope_moment`; the §8 inputs left are the success-form SV-08.4 tail and the
  success-form SV-08.5–SV-08.7 good branch, exactly the shapes of `s08Success_tail` and
  `s08_good_branch`.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type*}

/-! ### The success-event depth -/

/-- The success events at depths `L ≤ m < N`, and `∅` elsewhere. -/
def s08SuccessEvents (N L : ℕ) (Succ : ℕ → ℕ → Set Ω) (m : ℕ) : Set Ω :=
  if L ≤ m ∧ m < N then Succ N m else ∅

/-- **The first successful depth** `M_{N,L}`: least `m ∈ [L, N)` with `ω ∈ Succ N m`, else `N+1`. -/
def s08SuccessDepth (N L : ℕ) (Succ : ℕ → ℕ → Set Ω) : Ω → ℕ :=
  firstGoodDepth L N (s08SuccessEvents N L Succ)

theorem s08SuccessDepth_le_succ (N L : ℕ) (Succ : ℕ → ℕ → Set Ω) (ω : Ω) :
    s08SuccessDepth N L Succ ω ≤ N + 1 := firstGoodDepth_le_succ _ _ _ _

/-- On `M ≤ N` the success event holds at `M`, and `L ≤ M < N`. -/
theorem s08SuccessDepth_good {N L : ℕ} {Succ : ℕ → ℕ → Set Ω} {ω : Ω}
    (h : s08SuccessDepth N L Succ ω ≤ N) :
    L ≤ s08SuccessDepth N L Succ ω ∧ s08SuccessDepth N L Succ ω < N ∧
      ω ∈ Succ N (s08SuccessDepth N L Succ ω) := by
  obtain ⟨h1, h2⟩ := firstGoodDepth_good h
  unfold s08SuccessEvents at h2
  split_ifs at h2 with hc
  · exact ⟨h1, hc.2, h2⟩
  · exact absurd h2 (notMem_empty ω)

theorem le_s08SuccessDepth {N L : ℕ} (hLN : L ≤ N) (Succ : ℕ → ℕ → Set Ω) (ω : Ω) :
    L ≤ s08SuccessDepth N L Succ ω := by
  by_cases h : s08SuccessDepth N L Succ ω ≤ N
  · exact (s08SuccessDepth_good h).1
  · omega

theorem measurable_s08SuccessDepth [MeasurableSpace Ω] {N L : ℕ} {Succ : ℕ → ℕ → Set Ω}
    (hS : ∀ m, L ≤ m → m < N → MeasurableSet (Succ N m)) :
    Measurable (s08SuccessDepth N L Succ) := by
  apply measurable_firstGoodDepth
  intro m
  unfold s08SuccessEvents
  split_ifs with hc
  · exact hS m hc.1 hc.2
  · exact MeasurableSet.empty

/-- Below the cutoff, failing to stop by depth `m` means failing the success event at `m`. -/
theorem s08SuccessDepth_tail_subset {N L m : ℕ} {Succ : ℕ → ℕ → Set Ω} (hLm : L ≤ m)
    (hmN : m < N) : {ω | m < s08SuccessDepth N L Succ ω} ⊆ (Succ N m)ᶜ := by
  have h := firstGoodDepth_tail_subset (j₀ := L) (n := N) (j := m)
    (E := s08SuccessEvents N L Succ) hLm hmN.le
  unfold s08SuccessEvents at h
  rw [if_pos ⟨hLm, hmN⟩] at h
  exact h

/-- The first successful depth reads only the success memberships. -/
theorem s08SuccessDepth_congr {N L : ℕ} {Succ : ℕ → ℕ → Set Ω} {ω ω' : Ω}
    (h : ∀ m, L ≤ m → m < N → (ω ∈ Succ N m ↔ ω' ∈ Succ N m)) :
    s08SuccessDepth N L Succ ω = s08SuccessDepth N L Succ ω' := by
  have hE : ∀ k, (ω ∈ s08SuccessEvents N L Succ k ↔ ω' ∈ s08SuccessEvents N L Succ k) := by
    intro k
    unfold s08SuccessEvents
    split_ifs with hc
    · exact h k hc.1 hc.2
    · simp
  have hj : ∀ j, s08SuccessDepth N L Succ ω ≤ j ↔ s08SuccessDepth N L Succ ω' ≤ j := by
    intro j
    unfold s08SuccessDepth
    rw [firstGoodDepth_le_iff, firstGoodDepth_le_iff]
    refine or_congr Iff.rfl (exists_congr fun k => ?_)
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, (hE k).mp h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, (hE k).mpr h4⟩
  exact le_antisymm ((hj _).mpr le_rfl) ((hj _).mp le_rfl)

/-! ### The variant moment lemma -/

/-- `rate(N-1) ≥ rate(N)/4` for `N ≥ 2`, `rate(n) = n²/log(n+2)`. -/
theorem armDepthRate_pred_ge {N : ℕ} (hN : 2 ≤ N) :
    armDepthRate N / 4 ≤ armDepthRate (N - 1) := by
  unfold armDepthRate
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl1 : 0 < Real.log ((N : ℝ) - 1 + 2) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  have hle : Real.log ((N : ℝ) - 1 + 2) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq : (N : ℝ) ^ 2 / 4 ≤ ((N : ℝ) - 1) ^ 2 := by nlinarith
  calc (N : ℝ) ^ 2 / Real.log ((N : ℝ) + 2) / 4
      = ((N : ℝ) ^ 2 / 4) / Real.log ((N : ℝ) + 2) := by ring
    _ ≤ ((N : ℝ) - 1) ^ 2 / Real.log ((N : ℝ) + 2) :=
        div_le_div_of_nonneg_right hsq hl2.le
    _ ≤ ((N : ℝ) - 1) ^ 2 / Real.log ((N : ℝ) - 1 + 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hl1 hle

/-- **The variant moment lemma (terminal depth).** As `commonCore_budget_moment`, but the depth tail
is assumed only for `L ≤ m < N`: the depth may never select the terminal level. Terminal failure is
bounded through the tail at `N-1` when `L < N`, and by the fallback moment alone when `N = L`. -/
theorem commonCore_budget_moment_terminal [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A AF D c q : ℝ} (hA : 0 ≤ A) (hAF : 0 ≤ AF) (hc : 0 < c)
    (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ N L : ℕ, 1 ≤ L →
      ∀ (M : Ω → ℕ) (Z : ℕ → Ω → ℝ≥0∞) (F : Ω → ℝ≥0∞), Measurable M →
        (∀ m, AEMeasurable (Z m) μ) → AEMeasurable F μ →
        (∀ ω, L ≤ N → L ≤ M ω) → (∀ ω, M ω ≤ N + 1) →
        (∀ m ∈ Finset.Icc L N, (∫⁻ ω, Z m ω ^ (2 * q) ∂μ) ≤
          ENNReal.ofReal (Real.exp (A * (m + 1)))) →
        (∀ m, L ≤ m → m < N → μ {ω | m < M ω} ≤
          ENNReal.ofReal (Real.exp (D - c * armDepthRate m))) →
        (∫⁻ ω, F ω ^ (2 * q) ∂μ) ≤ ENNReal.ofReal (Real.exp (AF * ((N : ℝ) + L + 1))) →
        (∫⁻ ω, commonCoreBudget N L M Z F ω ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (C * L)) := by
  obtain ⟨C₁, hC₁, hgood⟩ := moment_goodCore_at_firstDepth μ (D := D) hA hc hq
  obtain ⟨C₂, hC₂, hfb⟩ := fallback_on_terminalFailure_moment μ (q := q) (D := D) hAF
    (by linarith : 0 < c / 4)
  set Cb := max C₁ C₂ + 2 * AF with hCb
  have hCb0 : 0 ≤ Cb := by
    have : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁.le
    rw [hCb]; linarith
  refine ⟨Cb + 1, by linarith, fun N L hL M Z F hM hZ hF hML hMN hZm htail hFm => ?_⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hexpL : ∀ x : ℝ, x ≤ Cb * L → ENNReal.ofReal (Real.exp x) ≤
      ENNReal.ofReal (Real.exp (Cb * L)) := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
  have htwo : ENNReal.ofReal (Real.exp (Cb * L)) + ENNReal.ofReal (Real.exp (Cb * L)) ≤
      ENNReal.ofReal (Real.exp ((Cb + 1) * L)) := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h2le : (2 : ℝ) ≤ Real.exp L := by
      have := Real.add_one_le_exp (L : ℝ); linarith
    calc Real.exp (Cb * L) + Real.exp (Cb * L) = 2 * Real.exp (Cb * L) := by ring
      _ ≤ Real.exp L * Real.exp (Cb * L) := by gcongr
      _ = Real.exp ((Cb + 1) * L) := by rw [← Real.exp_add]; ring_nf
  by_cases hNL : N < L
  · -- deterministic fallback branch
    have hY : ∀ ω, commonCoreBudget N L M Z F ω = F ω := fun ω => by
      simp [commonCoreBudget, hNL]
    simp_rw [hY]
    have hp : μ univ ≤ ENNReal.ofReal (Real.exp 0) := by simp
    have hcs := indicator_moment_le_exp_of_moment_and_tail μ MeasurableSet.univ hF q
      (AF * ((N : ℝ) + L + 1)) 0 hFm hp
    simp only [indicator_univ] at hcs
    refine hcs.trans ((hexpL _ ?_).trans ?_)
    · have hN : (N : ℝ) + 1 ≤ L := by exact_mod_cast hNL
      have hm : C₁ ≤ max C₁ C₂ := le_max_left _ _
      rw [hCb]; nlinarith
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  push Not at hNL
  -- split into the good-depth part and terminal failure
  have hsplit : ∀ ω, commonCoreBudget N L M Z F ω ^ q =
      finiteSelectedArmBudget (Finset.Icc L N) M Z ω ^ q +
        {ω | N < M ω}.indicator (fun ω => F ω ^ q) ω := by
    intro ω
    have h1 := hML ω hNL
    by_cases hm : M ω ≤ N
    · have hmem : M ω ∈ Finset.Icc L N := Finset.mem_Icc.mpr ⟨h1, hm⟩
      have hnot : ω ∉ {ω | N < M ω} := by simp only [mem_ofPred_eq, not_lt]; exact hm
      simp [commonCoreBudget, not_lt.mpr hNL, hm, finiteSelectedArmBudget, hmem,
        indicator_of_notMem hnot]
    · have hnotmem : M ω ∉ Finset.Icc L N := fun h => hm (Finset.mem_Icc.mp h).2
      have hin : ω ∈ {ω | N < M ω} := by simp only [mem_ofPred_eq]; omega
      simp [commonCoreBudget, not_lt.mpr hNL, hm, finiteSelectedArmBudget, hnotmem,
        indicator_of_mem hin, ENNReal.zero_rpow_of_pos hq]
  simp_rw [hsplit]
  have hmeasZ : AEMeasurable (fun ω => finiteSelectedArmBudget (Finset.Icc L N) M Z ω ^ q) μ := by
    have hsum : AEMeasurable (fun ω => finiteSelectedArmBudget (Finset.Icc L N) M Z ω) μ := by
      have : (fun ω => finiteSelectedArmBudget (Finset.Icc L N) M Z ω) =
          fun ω => ∑ m ∈ Finset.Icc L N, {ω | M ω = m}.indicator (Z m) ω :=
        funext (finiteSelectedArmBudget_eq_sum _ M Z)
      rw [this]
      exact Finset.aemeasurable_fun_sum _ fun m _ =>
        (hZ m).indicator (measurableSet_eq_fun hM measurable_const)
    exact hsum.pow_const q
  rw [lintegral_add_left' hmeasZ]
  -- good part, through the truncated depth `min M N`
  set Mt : Ω → ℕ := fun ω => min (M ω) N with hMt
  have hMtm : Measurable Mt := hM.min measurable_const
  have hle : ∀ ω, finiteSelectedArmBudget (Finset.Icc L N) M Z ω ≤
      finiteSelectedArmBudget (Finset.Icc L N) Mt Z ω := by
    intro ω
    unfold finiteSelectedArmBudget
    by_cases hm : M ω ∈ Finset.Icc L N
    · have : Mt ω = M ω := min_eq_left (Finset.mem_Icc.mp hm).2
      rw [if_pos hm, this, if_pos hm]
    · rw [if_neg hm]; exact zero_le
  have htailt : ∀ m, L ≤ m → μ {ω | m < Mt ω} ≤
      ENNReal.ofReal (Real.exp (D - c * armDepthRate m)) := by
    intro m hm
    by_cases hmN : m < N
    · refine (measure_mono fun ω hω => ?_).trans (htail m hm hmN)
      exact lt_of_lt_of_le (show m < min (M ω) N from hω) (min_le_left _ _)
    · have : {ω | m < Mt ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (min_le_right _ _).trans (not_lt.mp hmN)
      rw [this, measure_empty]; exact zero_le
  have hgood' := hgood N L hL Mt Z hMtm hZ hZm htailt
  have h1 : (∫⁻ ω, finiteSelectedArmBudget (Finset.Icc L N) M Z ω ^ q ∂μ) ≤
      ENNReal.ofReal (Real.exp (Cb * L)) := by
    refine (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hle ω) hq.le).trans
      (hgood'.trans (hexpL _ ?_))
    have : C₁ ≤ max C₁ C₂ := le_max_left _ _
    rw [hCb]; nlinarith
  -- terminal failure
  have hE : MeasurableSet {ω | N < M ω} := measurableSet_lt measurable_const hM
  have h2 : (∫⁻ ω, {ω | N < M ω}.indicator (fun ω => F ω ^ q) ω ∂μ) ≤
      ENNReal.ofReal (Real.exp (Cb * L)) := by
    rcases Nat.lt_or_ge L N with hLN | hLN
    · -- `L < N`: through the tail at `N-1`
      have hN2 : 2 ≤ N := by omega
      have htN : μ {ω | N < M ω} ≤ ENNReal.ofReal (Real.exp (D - c / 4 * armDepthRate N)) := by
        have hsub : {ω | N < M ω} ⊆ {ω | N - 1 < M ω} := fun ω hω => by
          simp only [mem_ofPred_eq] at hω ⊢; omega
        refine (measure_mono hsub).trans ((htail (N - 1) (by omega) (by omega)).trans ?_)
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have := armDepthRate_pred_ge hN2
        nlinarith
      refine (hfb N L hL F _ hF hE hFm htN).trans (hexpL _ ?_)
      have : C₂ ≤ max C₁ C₂ := le_max_right _ _
      rw [hCb]; nlinarith
    · -- `N = L`: the fallback moment alone
      have hNe : N = L := le_antisymm hLN hNL
      have hp : μ {ω | N < M ω} ≤ ENNReal.ofReal (Real.exp 0) := by
        simpa using prob_le_one (μ := μ) (s := {ω | N < M ω})
      refine (indicator_moment_le_exp_of_moment_and_tail μ hE hF q _ 0 hFm hp).trans
        (hexpL _ ?_)
      rw [hNe]
      have : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁.le
      rw [hCb]; nlinarith
  calc _ ≤ ENNReal.ofReal (Real.exp (Cb * L)) + ENNReal.ofReal (Real.exp (Cb * L)) :=
        add_le_add h1 h2
    _ ≤ _ := htwo

/-! ### Success-form inputs and the assembly -/

/-- **Input from SV-08.4, success form** (shape of the forward prover's `s08Success_tail`): there are
`C, c > 0` such that for `L₀ ≤ m < N` the success event at depth `m` is Borel and fails with
probability at most `C e^{-c m²/log(m+2)}`. -/
def S08SuccessTailInput [MeasurableSpace Ω] (μ : Measure Ω) (Succ : ℕ → ℕ → Set Ω) (L₀ : ℕ) :
    Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N m : ℕ, L₀ ≤ m → m < N →
    MeasurableSet (Succ N m) ∧ μ (Succ N m)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * armDepthRate m))

/-- **Input from SV-08.5–SV-08.7, success form** (shape of the forward prover's `s08_good_branch`):
there are `C, c > 0` such that on the success event at a depth `L₀ ≤ m < N` one finite connected
polygonal core in `V`, with the requested crossing and mass at most `B_N Z_{N,m}`, attaches every
crossing arm at cost at most `C R_N 2^{-cm} len_{D_N}(P)`. -/
def S08GoodBranchSuccInput (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ)
    (Succ : ℕ → ℕ → Set Ω) (L₀ : ℕ) (Z : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ N m : ℕ, L₀ ≤ m → m < N → ∀ ω ∈ Succ N m,
    ∃ G : PolygonalTrace (Space d), G.trace ⊆ V ∧ IsConnected G.trace ∧ Cross G ∧
      G.mass (w N ω) ≤ ENNReal.ofReal (B N) * Z N m ω ∧
      ∀ P, Arm N ω P →
        att N ω P G.trace ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (m : ℝ)))) * len N ω P

/-- The per-outcome clauses of (8.2), as a predicate of the core and budget at `(N, L, ω)`. -/
def S08CommonCoreClauses (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ)
    (C c : ℝ) (N L : ℕ) (ω : Ω) (K : PolygonalTrace (Space d)) (Y : ℝ≥0∞) : Prop :=
  K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
    K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
    (∀ P, Arm N ω P →
      att N ω P K.trace ≤ ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * len N ω P) ∧
    ∀ (k : ℕ) (P : Fin k → ℝ → Space d), (∀ j, Arm N ω (P j)) →
      ∑ j, att N ω (P j) K.trace + K.mass (w N ω) ≤
        ENNReal.ofReal (C * R N * (2 : ℝ) ^ (-(c * (L : ℝ)))) * ∑ j, len N ω (P j) +
          ENNReal.ofReal (B N) * Y

/-- The chosen good core on the success events. -/
def s08ChosenGoodSucc (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞) (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (C c : ℝ) (N m : ℕ) (ω : Ω) : PolygonalTrace (Space d) :=
  s08ChosenGood V Cross Arm att len w B R Z C c N m ω

/-- **SV-08.13, Proposition 8.2 / (8.2) with the blueprint's quantifiers, success-form depth.**
From the success-event tail (SV-08.4), the good branch on success events at depths `m < N`
(SV-08.5–SV-08.7), the envelope moments (SV-08.7), the fallback branch (SV-08.9) and its moments
(SV-08.10): there are `L₀ ≥ 1`, `C, c > 0`, a core `𝒦_{N,L}` and a budget `Y_{N,L}` for all `N` and
`L ≥ L₀` such that every `Y_{N,L}` is measurable, every fixed positive moment is at most
`e^{C_q L}` uniformly in `N`, and on **every** outcome the core is in `V`, connected, carries the
crossing, has mass at most `B_N Y_{N,L}`, attaches each arm at cost `≤ C R_N 2^{-cL} len(P)`, and
attaches every finite arm family at total cost `≤ C R_N 2^{-cL} ∑ len(P_j) + B_N Y_{N,L}`. The
witnesses are `s08CommonCore N L (s08SuccessDepth N L Succ) (good N) (fb N L)` and
`commonCoreBudget N L (s08SuccessDepth N L Succ) (Z N) (F N L)` (`s08_commonCore_assembly_succ'`). -/
theorem s08_commonCore_assembly_succ' [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (hanti : ∀ N ω P S S', S ⊆ S' → att N ω P S' ≤ att N ω P S)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ) (hR : ∀ N, 1 ≤ R N)
    (L₀ : ℕ) (Succ : ℕ → ℕ → Set Ω) (htail : S08SuccessTailInput μ Succ L₀)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : S08EnvelopeMomentInput μ Z)
    (hgood : S08GoodBranchSuccInput V Cross Arm att len w B R Succ L₀ Z)
    (F : ℕ → ℕ → Ω → ℝ≥0∞) (hfb : S08FallbackBranchInput V Cross Arm att len w B F)
    (hF : S08FallbackMomentInput μ F) :
    ∃ (good : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (fb : ℕ → ℕ → Ω → PolygonalTrace (Space d)),
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ L₀ ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ N L, L₁ ≤ L →
        Measurable (commonCoreBudget N L (s08SuccessDepth N L Succ) (Z N) (F N L))) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, commonCoreBudget N L (s08SuccessDepth N L Succ) (Z N) (F N L) ω ^ q ∂μ) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        S08CommonCoreClauses V Cross Arm att len w B R C c N L ω
          (s08CommonCore N L (s08SuccessDepth N L Succ) (good N) (fb N L) ω)
          (commonCoreBudget N L (s08SuccessDepth N L Succ) (Z N) (F N L) ω) := by
  classical
  obtain ⟨Cd, cd, hCd, hcd, htail'⟩ := htail
  obtain ⟨hZm, hZmom⟩ := hZ
  obtain ⟨hFm, hFmom⟩ := hF
  obtain ⟨Cg, cg, hCg, hcg, hg⟩ := hgood
  obtain ⟨Cf, bf, hCf, hbf, hf⟩ := hfb
  set good := s08ChosenGood V Cross Arm att len w B R Z Cg cg with hgood_def
  set fb := s08ChosenFallback V Cross Arm att len w B F Cf bf with hfb_def
  have hgoodSpec : ∀ N m, L₀ ≤ m → m < N → ∀ ω ∈ Succ N m,
      (good N m ω).trace ⊆ V ∧ IsConnected (good N m ω).trace ∧ Cross (good N m ω) ∧
      (good N m ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * Z N m ω ∧
      ∀ P, Arm N ω P → att N ω P (good N m ω).trace ≤
        ENNReal.ofReal (Cg * R N * (2 : ℝ) ^ (-(cg * (m : ℝ)))) * len N ω P := by
    intro N m hm hmN ω hω
    have hex := hg N m hm hmN ω hω
    simp only [good, s08ChosenGood, dif_pos hex]
    exact hex.choose_spec
  have hfbSpec : ∀ N L, 1 ≤ L → ∀ ω,
      (fb N L ω).trace ⊆ V ∧ IsConnected (fb N L ω).trace ∧ Cross (fb N L ω) ∧
      (fb N L ω).mass (w N ω) ≤ ENNReal.ofReal (B N) * F N L ω ∧
      ∀ P, Arm N ω P → att N ω P (fb N L ω).trace ≤
        ENNReal.ofReal (Cf * (2 : ℝ) ^ (-(bf * (L : ℝ)))) * len N ω P := by
    intro N L hL ω
    have hex := hf N L hL ω
    simp only [fb, s08ChosenFallback, dif_pos hex]
    exact hex.choose_spec
  have hMm : ∀ N L, L₀ ≤ L → Measurable (s08SuccessDepth N L Succ) := fun N L hL =>
    measurable_s08SuccessDepth fun m hm hmN => (htail' N m (hL.trans hm) hmN).1
  refine ⟨good, fb, max L₀ 1, le_max_right _ _, le_max_left _ _, max Cg Cf, min cg bf,
    hCg.trans_le (le_max_left _ _), lt_min hcg hbf, fun N L hL => ?_, fun q hq => ?_,
    fun N L hL ω => ?_⟩
  · exact measurable_commonCoreBudget (hMm N L ((le_max_left _ _).trans hL)) (hZm N) (hFm N L)
  · obtain ⟨A, hA, hZq⟩ := hZmom (2 * q) (by linarith)
    obtain ⟨AF, hAF, hFq⟩ := hFmom (2 * q) (by linarith)
    obtain ⟨Cq, hCq, hmom⟩ := commonCore_budget_moment_terminal μ (D := Real.log Cd) hA hAF hcd hq
    refine ⟨Cq, hCq, fun N L hL => ?_⟩
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
    refine hmom N L hL1 _ (Z N) (F N L) (hMm N L hL0) (fun m => (hZm N m).aemeasurable)
      (hFm N L).aemeasurable (fun ω hLN => le_s08SuccessDepth hLN Succ ω)
      (fun ω => s08SuccessDepth_le_succ _ _ _ ω)
      (fun m hm => hZq N m (Finset.mem_Icc.mp hm).2) (fun m hm hmN => ?_) (hFq N L hL1)
    refine (measure_mono (s08SuccessDepth_tail_subset hm hmN)).trans
      ((htail' N m (hL0.trans hm) hmN).2.trans (le_of_eq ?_))
    rw [← depthTail_form_eq hCd m, armDepthRate]
    congr 3
    ring
  -- per-outcome clauses
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL
  set M := s08SuccessDepth N L Succ with hM_def
  set K := s08CommonCore N L M (good N) (fb N L) ω with hK_def
  set Y := commonCoreBudget N L M (Z N) (F N L) ω with hY_def
  set coef := ENNReal.ofReal (max Cg Cf * R N * (2 : ℝ) ^ (-(min cg bf * (L : ℝ)))) with hcoef
  have hcoefF : ENNReal.ofReal (Cf * (2 : ℝ) ^ (-(bf * (L : ℝ)))) ≤ coef := by
    apply ENNReal.ofReal_le_ofReal
    have h2 : (2 : ℝ) ^ (-(bf * (L : ℝ))) ≤ (2 : ℝ) ^ (-(min cg bf * (L : ℝ))) :=
      rpow_two_neg_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hC : Cf ≤ max Cg Cf * R N := by
      calc Cf ≤ max Cg Cf := le_max_right _ _
        _ = max Cg Cf * 1 := (mul_one _).symm
        _ ≤ max Cg Cf * R N := mul_le_mul_of_nonneg_left (hR N) (hCg.le.trans (le_max_left _ _))
    calc Cf * (2 : ℝ) ^ (-(bf * (L : ℝ))) ≤ (max Cg Cf * R N) * (2 : ℝ) ^ (-(bf * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ (max Cg Cf * R N) * (2 : ℝ) ^ (-(min cg bf * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith [le_max_left Cg Cf, hR N])
  have hmain : K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
      K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
      ∀ P, Arm N ω P → att N ω P K.trace ≤ coef * len N ω P := by
    have hfbBranch : K = fb N L ω → Y = F N L ω →
        K.trace ⊆ V ∧ IsConnected K.trace ∧ Cross K ∧
        K.mass (w N ω) ≤ ENNReal.ofReal (B N) * Y ∧
        ∀ P, Arm N ω P → att N ω P K.trace ≤ coef * len N ω P := by
      intro hK hY
      rw [hK, hY]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfbSpec N L hL1 ω
      exact ⟨h1, h2, h3, h4, fun P hP => (h5 P hP).trans (mul_le_mul' hcoefF le_rfl)⟩
    by_cases hNL : N < L
    · exact hfbBranch (by simp [K, s08CommonCore, hNL]) (by simp [Y, commonCoreBudget, hNL])
    by_cases hMN : M ω ≤ N
    · push Not at hNL
      obtain ⟨hLM, hMlt, hsucc⟩ := s08SuccessDepth_good hMN
      have hK : K = good N (M ω) ω := by simp [K, s08CommonCore, not_lt.mpr hNL, hMN]
      have hY : Y = Z N (M ω) ω := by simp [Y, commonCoreBudget, not_lt.mpr hNL, hMN]
      have hm₀ : L₀ ≤ M ω := hL0.trans hLM
      rw [hK, hY]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hgoodSpec N (M ω) hm₀ hMlt ω hsucc
      refine ⟨h1, h2, h3, h4, fun P hP => (h5 P hP).trans (mul_le_mul' ?_ le_rfl)⟩
      apply ENNReal.ofReal_le_ofReal
      have h2' : (2 : ℝ) ^ (-(cg * (M ω : ℝ))) ≤ (2 : ℝ) ^ (-(min cg bf * (L : ℝ))) := by
        apply rpow_two_neg_le
        have hLM' : (L : ℝ) ≤ M ω := by exact_mod_cast hLM
        calc min cg bf * (L : ℝ) ≤ cg * L :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
          _ ≤ cg * M ω := mul_le_mul_of_nonneg_left hLM' hcg.le
      have hp : 0 ≤ (2 : ℝ) ^ (-(cg * (M ω : ℝ))) := by positivity
      have hR0 : 0 ≤ R N := zero_le_one.trans (hR N)
      calc Cg * R N * (2 : ℝ) ^ (-(cg * (M ω : ℝ)))
          ≤ max Cg Cf * R N * (2 : ℝ) ^ (-(cg * (M ω : ℝ))) := by
            gcongr; exact le_max_left _ _
        _ ≤ max Cg Cf * R N * (2 : ℝ) ^ (-(min cg bf * (L : ℝ))) := by gcongr
    · push Not at hNL
      exact hfbBranch (by simp [K, s08CommonCore, not_lt.mpr hNL, hMN])
        (by simp [Y, commonCoreBudget, not_lt.mpr hNL, hMN])
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain
  refine ⟨h1, h2, h3, h4, h5, fun k P hP => ?_⟩
  calc ∑ j, att N ω (P j) K.trace + K.mass (w N ω)
      ≤ ∑ j, coef * len N ω (P j) + ENNReal.ofReal (B N) * Y :=
        add_le_add (Finset.sum_le_sum fun j _ => h5 (P j) (hP j)) h4
    _ = coef * ∑ j, len N ω (P j) + ENNReal.ofReal (B N) * Y := by rw [Finset.mul_sum]

/-- **SV-08.13, Proposition 8.2 / (8.2), blueprint quantifier order** (success-form depth):
`∃ L₀ ≥ 1, ∃ C c > 0, ∃ (𝒦_{N,L}, Y_{N,L})`, measurable `Y`, `E Y^q ≤ e^{C_q L}` for every `q > 0`
uniformly in `N`, and the per-outcome clauses (8.2) on every outcome for every finite arm family. -/
theorem s08_commonCore_assembly_succ [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Set (Space d)) (Cross : PolygonalTrace (Space d) → Prop)
    (Arm : ℕ → Ω → (ℝ → Space d) → Prop)
    (att : ℕ → Ω → (ℝ → Space d) → Set (Space d) → ℝ≥0∞)
    (hanti : ∀ N ω P S S', S ⊆ S' → att N ω P S' ≤ att N ω P S)
    (len : ℕ → Ω → (ℝ → Space d) → ℝ≥0∞)
    (w : ℕ → Ω → Space d → ℝ≥0∞) (B R : ℕ → ℝ) (hR : ∀ N, 1 ≤ R N)
    (L₀ : ℕ) (Succ : ℕ → ℕ → Set Ω) (htail : S08SuccessTailInput μ Succ L₀)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : S08EnvelopeMomentInput μ Z)
    (hgood : S08GoodBranchSuccInput V Cross Arm att len w B R Succ L₀ Z)
    (F : ℕ → ℕ → Ω → ℝ≥0∞) (hfb : S08FallbackBranchInput V Cross Arm att len w B F)
    (hF : S08FallbackMomentInput μ F) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ (K : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N L, L₁ ≤ L → Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, Y N L ω ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        S08CommonCoreClauses V Cross Arm att len w B R C c N L ω (K N L ω) (Y N L ω) := by
  obtain ⟨good, fb, L₁, hL1, -, C, c, hC, hc, hmeas, hmom, hmain⟩ :=
    s08_commonCore_assembly_succ' μ V Cross Arm att hanti len w B R hR L₀ Succ htail Z hZ hgood F
      hfb hF
  exact ⟨L₁, hL1, C, c, hC, hc,
    fun N L ω => s08CommonCore N L (s08SuccessDepth N L Succ) (good N) (fb N L) ω,
    fun N L => commonCoreBudget N L (s08SuccessDepth N L Succ) (Z N) (F N L), hmeas, hmom, hmain⟩

/-! ### The bridge to the cubical template -/

/-- **SV-08.13: Proposition 8.2 for the cubical template, blueprint quantifiers, terminal depth
covered.** The template data of `s08_prop82_template_envelope` (`V = s08Band (r₀-η) (r₁+η)`, arms
`S08TemplateArm`, internal-distance attachments `s08InternalAtt`, envelope
`Z_{N,m} = armGoodDepthEnvelope A ξ V' H m`), with the depth taken from success events at depths
`m < N` (`s08SuccessDepth`). Inputs left from §8: `S08SuccessTailInput` (SV-08.4, shape of
`s08Success_tail`) and `S08GoodBranchSuccInput` (SV-08.5–SV-08.7, shape of `s08_good_branch`); the
§2/§7 inputs are discharged for the actual field in `B_Source.lean`. -/
theorem s08_prop82_template_terminal (hd : 3 ≤ d) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η)
    (hηr : η ≤ r₀) {ξ : ℝ} (hξ : 0 < ξ) (J₀ : ℕ) (hJ₀η : rscale J₀ ≤ η / 4)
    (hJ₀r : rscale J₀ ≤ r₀ / 4) {B Cn R : ℕ → ℝ} {χ ηe : ℝ} (hB : ∀ n, 0 < B n)
    (hR : ∀ N, 1 ≤ R N) (hratio : S08EnvelopeRatiosInput B Cn χ ηe)
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ N x, Measurable fun ω => X N ω x)
    (hsup : S08AbsoluteSupMomentInput μ X)
    (H : ℕ → Ω → C(Space d, ℝ)) (hH : ∀ m, Measurable (H m))
    (hHsup : S08AbsoluteSupMomentInput μ H) (A : ℝ) {buffer : Set (Space d)}
    (hbuf : IsCompact buffer) {Rb : ℝ} (hRb : 0 < Rb)
    (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) Rb)
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ N ω (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      (D N ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y)
    (hDlow : ∀ N ω x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤
      D N ω (x, y))
    (L₀ : ℕ) (Succ : ℕ → ℕ → Set Ω) (htail : S08SuccessTailInput μ Succ L₀)
    (hgood : S08GoodBranchSuccInput (s08Band (r₀ - η) (r₁ + η)) (fun _ => True)
      (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P) (s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D)
      (fun N ω P => (D N ω).len P 0 1) (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x)))
      B R Succ L₀ (fun _ m => armGoodDepthEnvelope A ξ buffer H m)) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ (K : ℕ → ℕ → Ω → PolygonalTrace (Space d)) (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N L, L₁ ≤ L → Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₁ ≤ L →
        (∫⁻ ω, Y N L ω ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L : ℕ, L₁ ≤ L → ∀ ω,
        S08CommonCoreClauses (s08Band (r₀ - η) (r₁ + η)) (fun _ => True)
          (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P)
          (s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D) (fun N ω P => (D N ω).len P 0 1)
          (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) B R C c N L ω (K N L ω) (Y N L ω) :=
  s08_commonCore_assembly_succ μ (s08Band (r₀ - η) (r₁ + η)) (fun _ => True)
    (fun N ω P => S08TemplateArm (D N ω) r₀ r₁ P) (s08InternalAtt (s08Band (r₀ - η) (r₁ + η)) D)
    (fun N ω P S S' h => s08InternalAtt_anti _ D N ω P h) (fun N ω P => (D N ω).len P 0 1)
    (fun N ω x => ENNReal.ofReal (Real.exp (ξ * X N ω x))) B R hR L₀ Succ htail _
    (s08_envelopeMomentInput_of_sup μ H hH hHsup A ξ hξ hbuf hRb hfit) hgood
    (s08TemplateFbBudget r₁ η J₀ 1 ξ B X)
    (s08_template_fallbackBranchInput hd hr₀ hr hη hηr hξ one_pos J₀ hJ₀η hJ₀r B hB X D hDup hDlow)
    (s08_template_fallbackMomentInput hd μ hr₀ hr hη J₀ hξ zero_le_one hB hratio X hX hsup)

end PositiveQMetric

#print axioms PositiveQMetric.armDepthRate_pred_ge
#print axioms PositiveQMetric.commonCore_budget_moment_terminal
#print axioms PositiveQMetric.s08SuccessDepth_congr
#print axioms PositiveQMetric.s08_commonCore_assembly_succ'
#print axioms PositiveQMetric.s08_commonCore_assembly_succ
#print axioms PositiveQMetric.s08_prop82_template_terminal
