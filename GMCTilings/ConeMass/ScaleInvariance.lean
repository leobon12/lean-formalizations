import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# A law on `[0, ∞]` that is invariant under multiplication by `c > 1` lives on `{0, ∞}`

The probabilistic core of `ConeMassInput` (GST-CONEMASS). If `Y` and `c Y` have the same law, with `1 < c < ∞`, then for every finite
`t`, `P(0 < Y ≤ t) = P(0 < Y ≤ t c⁻ⁿ)` for all `n`, and the right side tends to `P(∅) = 0`. So `Y ∈ {0, ∞}` almost surely.

* `measure_Ioo_zero_top_eq_zero`: a finite measure `ρ` on `ℝ≥0∞` with `ρ.map (c * ·) = ρ` gives no mass to `(0, ∞)`;
* `ae_eq_zero_or_eq_top_of_map_mul`: the same for a random variable `Y` with `law(c Y) = law(Y)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings.ConeMass

/-- **A finite law on `[0, ∞]` invariant under `y ↦ c y`, `1 < c < ∞`, gives no mass to `(0, ∞)`.** -/
theorem measure_Ioo_zero_top_eq_zero {ρ : Measure ℝ≥0∞} [IsFiniteMeasure ρ] {c : ℝ≥0∞} (hc : 1 < c)
    (hρ : ρ.map (fun y => c * y) = ρ) : ρ (Ioo 0 ⊤) = 0 := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
  have hmeas : ∀ n : ℕ, Measurable (fun y : ℝ≥0∞ => c ^ n * y) := fun n => measurable_const_mul _
  have hpow : ∀ n : ℕ, ρ.map (fun y => c ^ n * y) = ρ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (fun y : ℝ≥0∞ => c ^ (n + 1) * y) = (fun y => c ^ n * y) ∘ (fun y => c * y) := by
        funext y
        simp [pow_succ, mul_assoc]
      rw [e, ← Measure.map_map (hmeas n) (measurable_const_mul c), hρ, ih]
  have hIoc : ∀ t : ℝ≥0∞, t ≠ ⊤ → ρ (Ioc 0 t) = 0 := by
    intro t ht
    set s : ℕ → Set ℝ≥0∞ := fun n => (fun y => c ^ n * y) ⁻¹' Ioc 0 t with hs
    have hsm : ∀ n, MeasurableSet (s n) := fun n => hmeas n measurableSet_Ioc
    have hval : ∀ n, ρ (s n) = ρ (Ioc 0 t) := by
      intro n
      rw [hs]
      dsimp only
      rw [← Measure.map_apply (hmeas n) measurableSet_Ioc, hpow n]
    have hanti : Antitone s := by
      intro m n hmn y hy
      simp only [hs, mem_preimage, mem_Ioc] at hy ⊢
      have hle : c ^ m ≤ c ^ n := pow_le_pow_right₀ hc.le hmn
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at hy
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ hc0) hy0, (mul_le_mul_left hle y).trans hy.2⟩
    have hempty : (⋂ n, s n) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
      simp only [hs, mem_iInter, mem_preimage, mem_Ioc] at hy
      have hy0 : y ≠ 0 := by simpa using (hy 0).1.ne'
      have htend : Tendsto (fun n : ℕ => c ^ n * y) atTop (𝓝 (⊤ * y)) :=
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_top_iff.2 hc) (Or.inl ENNReal.top_ne_zero)
      rw [ENNReal.top_mul hy0] at htend
      exact ht (top_le_iff.1 (le_of_tendsto' htend fun n => (hy n).2))
    have htend := tendsto_measure_iInter_atTop (μ := ρ) (fun n => (hsm n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top ρ _⟩
    rw [hempty, measure_empty] at htend
    have e : (ρ ∘ s) = fun _ => ρ (Ioc 0 t) := funext hval
    rw [e] at htend
    exact tendsto_nhds_unique tendsto_const_nhds htend
  have hsub : Ioo (0 : ℝ≥0∞) ⊤ ⊆ ⋃ n : ℕ, Ioc 0 (n : ℝ≥0∞) := by
    intro y hy
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hy.2.ne
    exact mem_iUnion.2 ⟨n, hy.1, hn.le⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n => hIoc n (ENNReal.natCast_ne_top n))

/-- **The zero–infinity law of a scale-invariant variable.** If `c Y` has the law of `Y`, with `1 < c`, then `Y ∈ {0, ∞}` almost
surely. -/
theorem ae_eq_zero_or_eq_top_of_map_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ≥0∞} (hY : Measurable Y) {c : ℝ≥0∞} (hc : 1 < c) (h : P.map (fun ω => c * Y ω) = P.map Y) :
    ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = ⊤ := by
  have hρ : (P.map Y).map (fun y => c * y) = P.map Y := by
    rw [Measure.map_map (measurable_const_mul c) hY]
    exact h
  have h0 := measure_Ioo_zero_top_eq_zero hc hρ
  rw [Measure.map_apply hY measurableSet_Ioo] at h0
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [mem_ofPred_eq, not_or] at hω
  exact ⟨pos_iff_ne_zero.2 hω.1, lt_top_iff_ne_top.2 hω.2⟩

end GMCTilings.ConeMass
