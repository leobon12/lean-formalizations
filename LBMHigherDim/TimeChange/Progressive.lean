import Mathlib

/-!
# Right-continuous adapted processes are progressively measurable (blueprint L2A, Lemma L2A.1b, (P1))

Mathlib (a4c8ef0a) proves `StronglyAdapted.isStronglyProgressive_of_continuous` for CONTINUOUS processes only. Here: a process
`u : ℝ≥0 → Ω → β` (`β` pseudo-metrizable, Borel) that is adapted to a filtration `f` and right-continuous in time for every
`ω` is progressively measurable ([KS91, Proposition 1.1.13]; the blueprint's proof (P1)).

Proof: for a horizon `i`, the dyadic right approximation `s ↦ rightGrid i n s ∈ {k i 2⁻ⁿ : 1 ≤ k ≤ 2ⁿ}` satisfies
`s ≤ rightGrid i n s ≤ min i (s + i 2⁻ⁿ)` on `[0, i]`; `(s, ω) ↦ u (rightGrid i n s) ω` is measurable for
`𝓑([0,i]) ⊗ f i` (a countable-valued time), and converges to `u s ω` by right-continuity.

* `isProgressive_of_rightContinuous`, `isStronglyProgressive_of_rightContinuous`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal

namespace LBMHigherDim

/-- The dyadic right approximation of `s` on `[0, i]`: `min i ((⌊2ⁿ s / i⌋ + 1) · i / 2ⁿ)`. -/
noncomputable def rightGrid (i : ℝ≥0) (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  min i (((⌊(2 : ℝ≥0) ^ n * s / i⌋₊ : ℝ≥0) + 1) * (i / 2 ^ n))

theorem rightGrid_le (i : ℝ≥0) (n : ℕ) (s : ℝ≥0) : rightGrid i n s ≤ i := min_le_left _ _

theorem le_rightGrid {i s : ℝ≥0} (n : ℕ) (hs : s ≤ i) : s ≤ rightGrid i n s := by
  rcases eq_zero_or_pos i with hi | hi
  · subst hi
    have : s = 0 := le_antisymm hs bot_le
    simp [this]
  refine le_min hs ?_
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
  have hlt : (2 : ℝ≥0) ^ n * s / i < (⌊(2 : ℝ≥0) ^ n * s / i⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  have key : s = (2 : ℝ≥0) ^ n * s / i * (i / 2 ^ n) := by
    field_simp
  calc s = (2 : ℝ≥0) ^ n * s / i * (i / 2 ^ n) := key
    _ ≤ ((⌊(2 : ℝ≥0) ^ n * s / i⌋₊ : ℝ≥0) + 1) * (i / 2 ^ n) := by gcongr

theorem rightGrid_le_add (i : ℝ≥0) (n : ℕ) (s : ℝ≥0) : rightGrid i n s ≤ s + i / 2 ^ n := by
  rcases eq_zero_or_pos i with hi | hi
  · subst hi
    simp [rightGrid]
  refine (min_le_right _ _).trans ?_
  have hfl : (⌊(2 : ℝ≥0) ^ n * s / i⌋₊ : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s / i := Nat.floor_le bot_le
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
  calc ((⌊(2 : ℝ≥0) ^ n * s / i⌋₊ : ℝ≥0) + 1) * (i / 2 ^ n)
      ≤ ((2 : ℝ≥0) ^ n * s / i + 1) * (i / 2 ^ n) := by gcongr
    _ = s + i / 2 ^ n := by
      rw [add_mul, one_mul]
      congr 1
      field_simp

theorem measurable_rightGrid (i : ℝ≥0) (n : ℕ) : Measurable (rightGrid i n) := by
  unfold rightGrid
  have hfl : Measurable fun s : ℝ≥0 => (⌊(2 : ℝ≥0) ^ n * s / i⌋₊ : ℝ≥0) :=
    measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_const.mul measurable_id).div_const _))
  exact measurable_const.min ((hfl.add measurable_const).mul measurable_const)

theorem tendsto_rightGrid {i s : ℝ≥0} (hs : s ≤ i) :
    Tendsto (fun n => rightGrid i n s) atTop (𝓝[≥] s) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => le_rightGrid n hs⟩
  have h0 : Tendsto (fun n : ℕ => s + i / 2 ^ n) atTop (𝓝 (s + 0)) := by
    refine tendsto_const_nhds.add ?_
    have : Tendsto (fun n : ℕ => i * ((1 : ℝ≥0) / 2) ^ n) atTop (𝓝 (i * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [div_pow, one_pow, mul_one_div]
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => le_rightGrid n hs)
    (fun n => rightGrid_le_add i n s)

/-- (P1) at a fixed horizon `i`, for a measurable space `mΩ` on `Ω` in which `u t` is measurable for `t ≤ i`. -/
theorem measurable_uncurry_Iic_of_rightContinuous {Ω β : Type*} [TopologicalSpace β] [PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] (mΩ : MeasurableSpace Ω) {u : ℝ≥0 → Ω → β} (i : ℝ≥0)
    (hu : ∀ t ≤ i, Measurable[mΩ] (u t)) (hrc : ∀ ω t, ContinuousWithinAt (fun s => u s ω) (Ici t) t) :
    Measurable[Subtype.instMeasurableSpace.prod mΩ] fun p : Iic i × Ω => u p.1 p.2 := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : Iic i × Ω) => u (rightGrid i n p.1) p.2)
    (fun n => ?_) ?_
  · -- a countable-valued time
    have hgm : Measurable fun q : Ω × ℕ => u (min i (((q.2 : ℝ≥0) + 1) * (i / 2 ^ n))) q.1 := by
      refine measurable_from_prod_countable_left fun k => ?_
      show Measurable fun x => u (min i (((k : ℝ≥0) + 1) * (i / 2 ^ n))) x
      exact hu _ (min_le_left _ _)
    have hk : Measurable fun p : Iic i × Ω => (p.2, ⌊(2 : ℝ≥0) ^ n * (p.1 : ℝ≥0) / i⌋₊) :=
      measurable_snd.prodMk ((Nat.measurable_floor.comp ((measurable_const.mul measurable_id).div_const _)).comp
        (measurable_subtype_coe.comp measurable_fst))
    have e : (fun p : Iic i × Ω => u (rightGrid i n p.1) p.2) =
        (fun q : Ω × ℕ => u (min i (((q.2 : ℝ≥0) + 1) * (i / 2 ^ n))) q.1) ∘
          (fun p : Iic i × Ω => (p.2, ⌊(2 : ℝ≥0) ^ n * (p.1 : ℝ≥0) / i⌋₊)) := by
      funext p; rfl
    show Measurable fun p : Iic i × Ω => u (rightGrid i n p.1) p.2
    rw [e]
    exact hgm.comp hk
  · rw [tendsto_pi_nhds]
    intro p
    exact (hrc p.2 p.1).tendsto.comp (tendsto_rightGrid p.1.2)

variable {Ω β : Type*} {m : MeasurableSpace Ω} [TopologicalSpace β] [PseudoMetrizableSpace β] [MeasurableSpace β]
  [BorelSpace β]

/-- **Right-continuous adapted processes are progressively measurable** ([KS91, Prop 1.1.13]; blueprint L2A, Lemma
L2A.1b, (P1)). The time index is `ℝ≥0`; right-continuity is `ContinuousWithinAt · (Ici t) t` for every `ω` and `t`. -/
theorem isProgressive_of_rightContinuous {f : MeasureTheory.Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → β}
    (hadapt : ∀ t, Measurable[f t] (u t)) (hrc : ∀ ω t, ContinuousWithinAt (fun s => u s ω) (Ici t) t) :
    IsProgressive f u := fun i =>
  measurable_uncurry_Iic_of_rightContinuous (f i) i (fun t ht => (hadapt t).mono (f.mono ht) le_rfl) hrc

/-- The strongly measurable form (`β` second countable), as Mathlib's `IsStronglyProgressive`. -/
theorem isStronglyProgressive_of_rightContinuous [SecondCountableTopology β] {f : MeasureTheory.Filtration ℝ≥0 m}
    {u : ℝ≥0 → Ω → β} (hadapt : ∀ t, Measurable[f t] (u t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => u s ω) (Ici t) t) : IsStronglyProgressive f u :=
  (isProgressive_of_rightContinuous hadapt hrc).isStronglyProgressive

end LBMHigherDim
