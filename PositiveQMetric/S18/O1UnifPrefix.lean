import PositiveQMetric.S18.FinitePrefix

/-!
# O1-Unif, part 1: Lemma 13.27 for level-dependent, null-measurable working events

`sequential_finite_prefix` (`S18/FinitePrefix.lean`, Lemma 13.27, paper 4055–4089) is stated for one family of
**measurable** working events `A j` in a common space and a family of laws. Lemma 13.28's uniformity (4159–4166)
is applied in the O1 chain to working events that

* depend on the capped level and the centre (the events are placed at `(z + v(j+σ), 64^(j+σ))`), while the field
  has the same pinned law `i11Law p` at every level;
* are only **null-measurable** (completed-local measurability, Lemma 13.26; AUD-SPLIT2 N1).

This file proves Lemma 13.27 in that form, for a family `B i n` of *bad* sets that decrease in the menu index `n`
(`o1unif_finite_prefix`). Its sequential hypothesis is exactly the paper's: every sequence of indices has a
subsequence and a coupling of copies of the field such that, outside probability `η`, each realization eventually
avoids the bad set of one fixed menu index ("some finite strict certificate for some `A_j` implies `A_j` for all
sufficiently late approximations", 4057–4059).

Two details differ from `sequential_finite_prefix`, both in the direction of a weaker hypothesis:
* the set of good realizations is measured by the **outer** measure, so no measurable construction event has to be
  exhibited; the proof only uses continuity from below for arbitrary sets (`Monotone.measure_iUnion`);
* the bad sets are null-measurable, which is all that `μ Bᶜ = 1 − μ B` needs. Under a coupling only
  `P(X ∈ S) ≤ μ S` holds for arbitrary `S` (`Measure.le_map_apply`), and that is the direction used.

`o1unif_finite_prefix_conv` is the same result with the coupling split as in Lemma 13.28's proof and in
`finite_signed_profiles_uniform`: an extraction to a limit object (`Conv`), a limit certificate (`Cert`), and
pointwise persistence (Lemma 13.25).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- `1 − μ B ≤ ofReal (1 − η)` as soon as `ofReal η ≤ μ B`, for a null-measurable `B` under a probability
measure. -/
theorem o1unif_compl_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {B : Set Y} (hB : NullMeasurableSet B μ) {η : ℝ} (hη : ENNReal.ofReal η ≤ μ B) :
    μ Bᶜ ≤ ENNReal.ofReal (1 - η) := by
  rw [prob_compl_eq_one_sub₀ hB]
  calc 1 - μ B ≤ 1 - ENNReal.ofReal η := tsub_le_tsub_left hη 1
    _ ≤ ENNReal.ofReal (1 - η) := by
      rcases le_or_gt 0 η with h0 | h0
      · rw [ENNReal.ofReal_sub 1 h0, ENNReal.ofReal_one]
      · rw [ENNReal.ofReal_of_nonpos h0.le, tsub_zero, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lemma 13.27 for index-dependent, decreasing, null-measurable bad sets.** Let `μ` be a probability measure and,
for every index `i`, let `B i n` be null-measurable bad sets, decreasing in the menu index `n`. Suppose every
sequence of indices `ι` has a strictly increasing subsequence `φ` and a coupling `X k` of copies of `μ` such that the
realizations which eventually avoid `B (ι (φ k)) n` for one fixed `n` have outer probability `> 1 − η`. Then one
menu index `n` has `μ (B i n) ≤ η` for **every** index `i`. -/
theorem o1unif_finite_prefix {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {I : Type*} (B : I → ℕ → Set Y) (hB : ∀ i, Antitone (B i))
    (hBm : ∀ i n, NullMeasurableSet (B i n) μ) (η : ℝ)
    (hseq : ∀ ι : ℕ → I, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        letI := mΩ
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℕ → Ω → Y, (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = μ) ∧
            ENNReal.ofReal (1 - η) < P {ω | ∃ n K : ℕ, ∀ k ≥ K, X k ω ∉ B (ι (φ k)) n}) :
    ∃ n, ∀ i, μ (B i n) ≤ ENNReal.ofReal η := by
  by_contra hcon
  push Not at hcon
  choose ι hι using hcon
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, hS⟩ := hseq ι
  let _ : MeasurableSpace Ω := mΩ
  -- the bad set met by the `k`-th copy
  set B' : ℕ → Set Y := fun k => B (ι (φ k)) (φ k) with hB'
  have hcomp : ∀ k, μ (B' k)ᶜ ≤ ENNReal.ofReal (1 - η) := fun k =>
    o1unif_compl_le (hBm _ _) (hι (φ k)).le
  -- realizations that avoid every bad set from index `m` on
  set H : ℕ → Set Ω := fun m => ⋂ k ≥ m, X k ⁻¹' (B' k)ᶜ with hH
  have hHm : Monotone H := by
    intro m m' hmm ω hω
    simp only [hH, mem_iInter] at hω ⊢
    exact fun k hk => hω k (hmm.trans hk)
  have hHle : ∀ m, P (H m) ≤ ENNReal.ofReal (1 - η) := by
    intro m
    have hsub : H m ⊆ X m ⁻¹' (B' m)ᶜ := fun ω hω => by
      simp only [hH, mem_iInter] at hω
      exact hω m le_rfl
    calc P (H m) ≤ P (X m ⁻¹' (B' m)ᶜ) := measure_mono hsub
      _ ≤ P.map (X m) (B' m)ᶜ := Measure.le_map_apply (hX m).aemeasurable _
      _ = μ (B' m)ᶜ := by rw [hlaw m]
      _ ≤ _ := hcomp m
  -- eventual avoidance at one menu index gives avoidance of the diagonal bad sets
  have hSsub : {ω | ∃ n K : ℕ, ∀ k ≥ K, X k ω ∉ B (ι (φ k)) n} ⊆ ⋃ m, H m := by
    rintro ω ⟨n, K, hK⟩
    refine mem_iUnion.2 ⟨max n K, ?_⟩
    simp only [hH, mem_iInter, mem_preimage, mem_compl_iff]
    intro k hk hmem
    have hnk : n ≤ φ k := (le_max_left n K).trans (hk.trans (hφ.id_le k))
    exact hK k ((le_max_right n K).trans hk) (hB (ι (φ k)) hnk hmem)
  have hle := (measure_mono hSsub).trans (hHm.measure_iUnion.trans_le (iSup_le hHle))
  exact absurd hS (not_lt.2 hle)

/-- **Lemma 13.27 with the coupling split as in Lemma 13.28's proof** (and as in
`finite_signed_profiles_uniform`):
* `hext` — the enhanced extraction: every sequence of indices has a subsequence, a coupling of copies of `μ` and
  a limit object `Xlim` to which the copies converge in the sense `Conv`, and the limit has a certificate for some
  menu index with outer probability `> 1 − η` (the construction rerun on the limit);
* `hpersist` — Lemma 13.25: a limit certificate for menu index `n` makes every convergent sequence avoid the bad
  set of index `n` eventually. -/
theorem o1unif_finite_prefix_conv {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {I Z : Type*} (B : I → ℕ → Set Y) (hB : ∀ i, Antitone (B i))
    (hBm : ∀ i n, NullMeasurableSet (B i n) μ) (η : ℝ)
    (Conv : (ℕ → I) → (ℕ → Y) → Z → Prop) (Cert : ℕ → Z → Prop)
    (hpersist : ∀ (ι : ℕ → I) (x : ℕ → Y) (y : Z) (n : ℕ), Conv ι x y → Cert n y →
      ∃ K : ℕ, ∀ k ≥ K, x k ∉ B (ι k) n)
    (hext : ∀ ι : ℕ → I, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        letI := mΩ
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ (X : ℕ → Ω → Y) (Xlim : Ω → Z), (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = μ) ∧
            (∀ ω, Conv (ι ∘ φ) (fun k => X k ω) (Xlim ω)) ∧
            ENNReal.ofReal (1 - η) < P {ω | ∃ n, Cert n (Xlim ω)}) :
    ∃ n, ∀ i, μ (B i n) ≤ ENNReal.ofReal η := by
  refine o1unif_finite_prefix μ B hB hBm η fun ι => ?_
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, X, Xlim, hX, hlaw, hconv, hcert⟩ := hext ι
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨φ, hφ, Ω, mΩ, P, hP, X, hX, hlaw, lt_of_lt_of_le hcert (measure_mono ?_)⟩
  rintro ω ⟨n, hn⟩
  obtain ⟨K, hK⟩ := hpersist (ι ∘ φ) (fun k => X k ω) (Xlim ω) n (hconv ω) hn
  exact ⟨n, K, hK⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1unif_compl_le
#print axioms PositiveQMetric.o1unif_finite_prefix
#print axioms PositiveQMetric.o1unif_finite_prefix_conv
