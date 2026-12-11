import LBMHigherDim.Spectral.Past.Pred

/-!
# The clock measure after a fixed time, and (Br1) in integrated form (blueprint L3, Lemma L3.8, Step 1)

* `restrict_Ioi_clockMeasure_eq_map`: on `Λ`, `dF(ω)|_{(a,∞)}` is the image of `dF(θ_a ω)` under `u ↦ a + u`
  (Lemma L3.0b(b) in measure form; from the additivity `F_{a+u}(ω) = F_a(ω) + F_u(θ_a ω)`).
* `setLIntegral_Ioi_clockMeasure_shift`: the corresponding change of variables in `∫ g dF`.
* `setLIntegral_heat_eq_bridge`: `E_x[1_Γ p_u(B_a, z)] = p_{a+u}(x,z) P_{x,z,a+u}(Γ)` for `Γ ∈ 𝓕⁰_a`, `u > 0` ((Br1)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem toNNReal_max_coe_eq (a : ℝ≥0) (e : ℝ) : (max e (a : ℝ)).toNNReal = a + (e - a).toNNReal := by
  rcases le_or_gt (a : ℝ) e with h | h
  · rw [max_eq_left h]
    have := Real.toNNReal_add a.coe_nonneg (sub_nonneg.mpr h)
    rw [add_sub_cancel, Real.toNNReal_coe] at this
    exact this
  · rw [max_eq_right h.le, Real.toNNReal_coe, Real.toNNReal_of_nonpos (by linarith), add_zero]

/-- **The clock measure after time `a`** (on `Λ`): `dF(ω)|_{(a,∞)} = (u ↦ a + u)_* dF(θ_a ω)`. -/
theorem restrict_Ioi_clockMeasure_eq_map [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω)
    (a : ℝ≥0) :
    (clockMeasure (pcafClock ν ω)).restrict (Ioi (a : ℝ)) =
      (clockMeasure (pcafClock ν (shiftPath a ω))).map fun u => (a : ℝ) + u := by
  have hθ := hω.shift a
  refine Measure.ext_of_Ioc' _ _ (fun c e _ => ?_) (fun c e hce => ?_)
  · refine ne_top_of_le_ne_top (PCAF.ClockExists.pcafClock_ne_top hω e.toNNReal) ?_
    rw [← PCAF.clockMeasure_Iic_eq hω e, Measure.restrict_apply measurableSet_Ioc]
    exact measure_mono (inter_subset_left.trans Ioc_subset_Iic_self)
  · have hI : Ioc c e ∩ Ioi (a : ℝ) = Ioc (max c a) (max e a) := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, le_max_of_le_left h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, (le_max_iff.mp h2).resolve_right (not_le.mpr h3)⟩, h3⟩
    rw [Measure.restrict_apply measurableSet_Ioc, hI,
      PCAF.clockMeasure_Ioc_eq_sub hω (max_le_max hce.le le_rfl),
      Measure.map_apply (measurable_const_add _) measurableSet_Ioc, preimage_const_add_Ioc,
      PCAF.clockMeasure_Ioc_eq_sub hθ (by linarith), toNNReal_max_coe_eq, toNNReal_max_coe_eq,
      PCAF.ClockExists.pcafClock_add hω, PCAF.ClockExists.pcafClock_add hω,
      ENNReal.add_sub_add_eq_sub_left (PCAF.ClockExists.pcafClock_ne_top hω a)]

/-- Change of variables `s = a + u` in `∫_{(a,∞)} g dF(ω)` (on `Λ`). -/
theorem setLIntegral_Ioi_clockMeasure_shift [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω)
    (a : ℝ≥0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in Ioi (a : ℝ), g s ∂clockMeasure (pcafClock ν ω) =
      ∫⁻ u, g ((a : ℝ) + u) ∂clockMeasure (pcafClock ν (shiftPath a ω)) := by
  rw [restrict_Ioi_clockMeasure_eq_map hω a, lintegral_map hg (measurable_const_add _)]

/-- **(Br1), integrated**: for `Γ ∈ 𝓕⁰_a` and `u > 0`, `E_x[1_Γ p_u(B_a, z)] = p_{a+u}(x,z) P_{x,z,a+u}(Γ)`. -/
theorem setLIntegral_heat_eq_bridge (x z : Euc d) (a : ℝ≥0) {u : ℝ} (hu : 0 < u) {Γ : Set (BrownianPath d)}
    (hΓ : MeasurableSet[pathSigma d a] Γ) :
    ∫⁻ ω in Γ, ENNReal.ofReal (heat u (ω a) z) ∂(bm x) =
      ENNReal.ofReal (heat ((a : ℝ) + u) x z) * bridge x z ((a : ℝ) + u).toNNReal Γ := by
  have hu' : (0 : ℝ) ≤ u := hu.le
  set t : ℝ≥0 := ((a : ℝ) + u).toNNReal with ht
  have htR : (t : ℝ) = a + u := Real.coe_toNNReal _ (by positivity)
  have hat : a < t := by rw [← NNReal.coe_lt_coe, htR]; linarith
  have hts : (t : ℝ) - a = u := by rw [htR]; ring
  have hp : 0 < heat ((a : ℝ) + u) x z := heat_pos (by positivity) x z
  rw [bridge_eq_withDensity' x z hat hΓ, hts, htR]
  simp_rw [ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (by simpa using hp)), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (by simpa using hp) ENNReal.ofReal_ne_top, mul_one]

end LBMHigherDim
