import LBMHigherDim.TimeChange.Path
import LBMHigherDim.PCAF.RevuzExt

/-!
# The change of variables `t = F_s` along a full clock (blueprint L2A, Lemma L2A.4, first identity)

On `Λ*` the clock `F = pcafClock ν ω` is an increasing homeomorphism of `[0, ∞)` with inverse `C`; the image of Lebesgue
measure on `(0, ∞)` under `C` is the Lebesgue–Stieltjes measure `dF` (`map_volume_invClock_eq_clockMeasure`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- For an order automorphism `e` of `[0, ∞)`: `0 < t ∧ a < e⁻¹(t) ≤ b ⟺ e(a⁺) < t ≤ e(b⁺)`. -/
theorem orderIso_Ioc_iff (e : ℝ≥0 ≃o ℝ≥0) (a b t : ℝ) :
    (0 < t ∧ a < ((e.symm t.toNNReal : ℝ≥0) : ℝ) ∧ ((e.symm t.toNNReal : ℝ≥0) : ℝ) ≤ b) ↔
      (((e a.toNNReal : ℝ≥0) : ℝ) < t ∧ t ≤ ((e b.toNNReal : ℝ≥0) : ℝ)) := by
  have he0 : e 0 = 0 := e.map_bot
  constructor
  · rintro ⟨ht, hat, htb⟩
    have hb : 0 ≤ b := le_trans (NNReal.coe_nonneg _) htb
    refine ⟨?_, ?_⟩
    · have h1 : a.toNNReal < e.symm t.toNNReal := by
        rcases le_or_gt a 0 with ha | ha
        · rw [Real.toNNReal_of_nonpos ha]
          refine lt_of_le_of_ne zero_le fun h => ?_
          have : e (e.symm t.toNNReal) = e 0 := by rw [← h]
          rw [OrderIso.apply_symm_apply, he0, Real.toNNReal_eq_zero] at this
          linarith
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ha.le]; exact hat
      have h2 := (e.lt_symm_apply).1 h1
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.le] at h2
      exact h2
    · have h1 : e.symm t.toNNReal ≤ b.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb]; exact htb
      have h2 := (e.symm_apply_le).1 h1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.le] at h2
      exact h2
  · rintro ⟨hat, htb⟩
    have ht : 0 < t := lt_of_le_of_lt (NNReal.coe_nonneg _) hat
    refine ⟨ht, ?_, ?_⟩
    · have h1 : e a.toNNReal < t.toNNReal := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.le]; exact hat
      have h2 := (e.lt_symm_apply).2 h1
      calc a ≤ (a.toNNReal : ℝ) := Real.le_coe_toNNReal a
        _ < _ := NNReal.coe_lt_coe.2 h2
    · have hb : 0 ≤ b := by
        by_contra hb
        push_neg at hb
        rw [Real.toNNReal_of_nonpos hb.le, he0, NNReal.coe_zero] at htb
        linarith
      have h1 : t.toNNReal ≤ e b.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.le]; exact htb
      have h2 := (e.symm_apply_le).2 h1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb] at h2
      exact h2

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

/-- **Change of variables** on `Λ*`: `Leb|_{(0,∞)} ∘ C⁻¹ = dF`. -/
theorem map_volume_invClock_eq_clockMeasure {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) :
    (volume.restrict (Ioi (0 : ℝ))).map
        (fun t : ℝ => (((isFullClock_clock_of_mem h).inv.symm t.toNNReal : ℝ≥0) : ℝ)) =
      clockMeasure (pcafClock ν ω) := by
  set e := (isFullClock_clock_of_mem h).inv with he
  have hcont : Continuous fun t : ℝ => ((e.symm t.toNNReal : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (e.symm.continuous.comp continuous_real_toNNReal)
  have hIoc : ∀ a b : ℝ, ((volume.restrict (Ioi (0 : ℝ))).map
      (fun t : ℝ => ((e.symm t.toNNReal : ℝ≥0) : ℝ))) (Ioc a b) =
        ENNReal.ofReal (((e b.toNNReal : ℝ≥0) : ℝ) - ((e a.toNNReal : ℝ≥0) : ℝ)) := by
    intro a b
    rw [Measure.map_apply hcont.measurable measurableSet_Ioc, Measure.restrict_apply (hcont.measurable measurableSet_Ioc)]
    have hset : (fun t : ℝ => ((e.symm t.toNNReal : ℝ≥0) : ℝ)) ⁻¹' Ioc a b ∩ Ioi 0 =
        Ioc ((e a.toNNReal : ℝ≥0) : ℝ) ((e b.toNNReal : ℝ≥0) : ℝ) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ioi]
      have := orderIso_Ioc_iff e a b t
      tauto
    rw [hset, Real.volume_Ioc]
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => by rw [hIoc]; exact ENNReal.ofReal_ne_top) (fun a b _ => ?_)
  rw [hIoc, PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock ω) (PCAF.ClockExists.continuous_pcafClock h.1)
    (PCAF.ClockExists.pcafClock_ne_top h.1)]
  congr 1
  simp only [PCAF.pathReal, pcafClock_eq_coe_clock h.1, ENNReal.coe_toReal, he, IsFullClock.inv_apply]

end LBMHigherDim.Spectral
