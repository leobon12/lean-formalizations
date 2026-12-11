import LBMHigherDim.PCAF.EnergyPath

/-!
# The energy inequality for continuous additive functionals (blueprint L2, Lemma L2.8)

Abstract form. `(Ω, P)` is a probability space with a filtration `𝓕` indexed by `ℝ≥0`. A functional `A : Ω → ℝ≥0 → ℝ≥0∞` with
"potential process" `U` satisfies `IsEnergyPair 𝓕 P A U c` if `A_t, U_t` are `𝓕_t`-measurable, almost every path of `A` is
continuous, nondecreasing, starts at `0` and has finite total mass `A_∞`, `U ≤ c`, and the Markov identity
`E[Z (A_∞ − A_t)] = E[Z U_t]` holds for every `𝓕_t`-measurable `Z ≥ 0`. For a killed CAF on `B(0,R)` under `P_x`,
`U_t = u_A(B_t) 1{t < τ_R}` (Lemma L2.8's proof, first display).

* `IsEnergyPair.lintegral_sq_le` (L2.8(a)): `E A_∞² ≤ 2 c E A_∞` and `E A_∞ ≤ c`;
* `IsEnergyPair.lintegral_sq_sub_le` (L2.8(b), terminal form): `E (A_∞ − A'_∞)² ≤ 2 c_D (c + c')` if `|U − U'| ≤ c_D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m0}

/-- The hypotheses of Lemma L2.8 for one functional `A` with potential process `U ≤ c`. -/
structure IsEnergyPair (𝓕 : Filtration ℝ≥0 m0) (P : Measure Ω) (A : Ω → ℝ≥0 → ℝ≥0∞) (U : ℝ≥0 → Ω → ℝ≥0∞)
    (c : ℝ≥0) : Prop where
  meas : ∀ t, Measurable[𝓕 t] fun ω => A ω t
  path : ∀ᵐ ω ∂P, A ω 0 = 0 ∧ Monotone (A ω) ∧ Continuous (A ω) ∧ totalMass (A ω) ≠ ⊤
  measU : ∀ t, Measurable[𝓕 t] (U t)
  le : ∀ t ω, U t ω ≤ c
  markov : ∀ (t : ℝ≥0) (Z : Ω → ℝ≥0∞), Measurable[𝓕 t] Z →
    ∫⁻ ω, Z ω * (totalMass (A ω) - A ω t) ∂P = ∫⁻ ω, Z ω * U t ω ∂P

namespace IsEnergyPair

variable {A : Ω → ℝ≥0 → ℝ≥0∞} {U : ℝ≥0 → Ω → ℝ≥0∞} {c : ℝ≥0}

theorem measurable_apply (hA : IsEnergyPair 𝓕 P A U c) (t : ℝ≥0) : Measurable fun ω => A ω t :=
  (hA.meas t).mono (𝓕.le t) le_rfl

theorem measurable_totalMass (hA : IsEnergyPair 𝓕 P A U c) : Measurable fun ω => totalMass (A ω) :=
  Measurable.iSup fun n => hA.measurable_apply n

theorem measurable_gridInc (hA : IsEnergyPair 𝓕 P A U c) (h : ℝ≥0) (k : ℕ) :
    Measurable[𝓕 (((k + 1 : ℕ) : ℝ≥0) * h)] fun ω => gridInc (A ω) h k := by
  have hle : (k : ℝ≥0) * h ≤ ((k + 1 : ℕ) : ℝ≥0) * h := by gcongr; exact_mod_cast Nat.le_succ k
  exact (hA.meas _).sub ((hA.meas _).mono (𝓕.mono hle) le_rfl)

theorem measurable_gridInc' (hA : IsEnergyPair 𝓕 P A U c) (h : ℝ≥0) (k : ℕ) :
    Measurable fun ω => gridInc (A ω) h k :=
  (hA.measurable_gridInc h k).mono (𝓕.le _) le_rfl

theorem measurable_gridRem (hA : IsEnergyPair 𝓕 P A U c) (h : ℝ≥0) (k : ℕ) :
    Measurable fun ω => gridRem (A ω) h k :=
  hA.measurable_totalMass.sub (hA.measurable_apply _)

/-- The Markov step on a grid cell: `E[Δ_k S_{k+1}] = E[Δ_k U_{t_{k+1}}]`. -/
theorem lintegral_gridInc_mul_gridRem {A' : Ω → ℝ≥0 → ℝ≥0∞} {U' : ℝ≥0 → Ω → ℝ≥0∞} {c' : ℝ≥0}
    (hA : IsEnergyPair 𝓕 P A U c) (hA' : IsEnergyPair 𝓕 P A' U' c') (h : ℝ≥0) (k : ℕ) :
    ∫⁻ ω, gridInc (A' ω) h k * gridRem (A ω) h (k + 1) ∂P =
      ∫⁻ ω, gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P :=
  hA.markov _ _ (hA'.measurable_gridInc h k)

/-- `E A_∞ = E U_0 ≤ c`. -/
theorem lintegral_totalMass_le (hA : IsEnergyPair 𝓕 P A U c) [IsProbabilityMeasure P] :
    ∫⁻ ω, totalMass (A ω) ∂P ≤ c := by
  have h1 := hA.markov 0 (fun _ => 1) measurable_const
  have h2 : ∫⁻ ω, totalMass (A ω) ∂P = ∫⁻ ω, 1 * (totalMass (A ω) - A ω 0) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hA.path] with ω hω
    rw [hω.1, tsub_zero, one_mul]
  rw [h2, h1]
  calc ∫⁻ ω, 1 * U 0 ω ∂P ≤ ∫⁻ _, (c : ℝ≥0∞) ∂P := lintegral_mono fun ω => by rw [one_mul]; exact hA.le 0 ω
    _ = c := by simp

/-- `E[∑_k Δ_k U_{t_{k+1}}] ≤ c E A_∞` for a potential process bounded by `c` (applied to `A'` against `U`). -/
theorem tsum_lintegral_gridInc_mul_le {A' : Ω → ℝ≥0 → ℝ≥0∞} {U' : ℝ≥0 → Ω → ℝ≥0∞} {c' : ℝ≥0}
    (hA : IsEnergyPair 𝓕 P A U c) (hA' : IsEnergyPair 𝓕 P A' U' c') {h : ℝ≥0} (hh : 0 < h) :
    ∑' k, ∫⁻ ω, gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P ≤ c * ∫⁻ ω, totalMass (A' ω) ∂P := by
  calc ∑' k, ∫⁻ ω, gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P
      ≤ ∑' k, ∫⁻ ω, (c : ℝ≥0∞) * gridInc (A' ω) h k ∂P := by
        refine ENNReal.tsum_le_tsum fun k => lintegral_mono fun ω => ?_
        rw [mul_comm]
        gcongr
        exact hA.le _ ω
    _ = c * ∫⁻ ω, ∑' k, gridInc (A' ω) h k ∂P := by
        rw [← lintegral_tsum fun k => ((hA'.measurable_gridInc' h k).const_mul _).aemeasurable,
          ← lintegral_const_mul _ (Measurable.tsum fun k => hA'.measurable_gridInc' h k)]
        simp_rw [ENNReal.tsum_mul_left]
    _ = c * ∫⁻ ω, totalMass (A' ω) ∂P := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hA'.path] with ω hω
        exact tsum_gridInc hω.2.1 hω.1 hω.2.2.2 hh

/-- Pathwise: along the dyadic meshes, `2 ∑_k Δ_k S_{k+1} → A_∞²`. -/
theorem tendsto_two_tsum_grid {a : ℝ≥0 → ℝ≥0∞} (ha0 : a 0 = 0) (ha : Monotone a) (hc : Continuous a)
    (hfa : totalMass a ≠ ⊤) :
    Tendsto (fun m : ℕ => ∑' k, 2 * (gridInc a ((1 / 2 : ℝ≥0) ^ m) k * gridRem a ((1 / 2 : ℝ≥0) ^ m) (k + 1)))
      atTop (𝓝 (totalMass a ^ 2)) := by
  have hT : totalMass a ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hfa
  have hQ := tendsto_tsum_sq_gridInc ha hc ha0 hfa
  have heq : ∀ m : ℕ, ∑' k, 2 * (gridInc a ((1 / 2 : ℝ≥0) ^ m) k * gridRem a ((1 / 2 : ℝ≥0) ^ m) (k + 1)) =
      totalMass a ^ 2 - ∑' k, gridInc a ((1 / 2 : ℝ≥0) ^ m) k ^ 2 := by
    intro m
    have hpos : (0 : ℝ≥0) < (1 / 2) ^ m := by positivity
    have h1 := sq_eq_tsum_grid ha ha0 hfa hpos
    rw [ENNReal.tsum_add] at h1
    refine ENNReal.eq_sub_of_add_eq ?_ h1.symm
    exact ne_top_of_le_ne_top hT (h1 ▸ le_add_self)
  simp_rw [heq]
  have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := totalMass a ^ 2)) hQ (Or.inl hT)
  simpa using this

/-- **Lemma L2.8(a)**: `E A_∞² ≤ 2 c E A_∞`. -/
theorem lintegral_sq_le (hA : IsEnergyPair 𝓕 P A U c) :
    ∫⁻ ω, totalMass (A ω) ^ 2 ∂P ≤ 2 * c * ∫⁻ ω, totalMass (A ω) ∂P := by
  set h : ℕ → ℝ≥0 := fun m => (1 / 2 : ℝ≥0) ^ m with hh
  set X : ℕ → Ω → ℝ≥0∞ := fun m ω => ∑' k, 2 * (gridInc (A ω) (h m) k * gridRem (A ω) (h m) (k + 1)) with hX
  have hXm : ∀ m, Measurable (X m) := fun m =>
    Measurable.tsum fun k => ((hA.measurable_gridInc' _ k).mul (hA.measurable_gridRem _ _)).const_mul _
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m => X m ω) atTop (𝓝 (totalMass (A ω) ^ 2)) := by
    filter_upwards [hA.path] with ω hω
    exact tendsto_two_tsum_grid hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
  have hXint : ∀ m, ∫⁻ ω, X m ω ∂P ≤ 2 * c * ∫⁻ ω, totalMass (A ω) ∂P := by
    intro m
    have hpos : (0 : ℝ≥0) < h m := by positivity
    calc ∫⁻ ω, X m ω ∂P = ∑' k, 2 * ∫⁻ ω, gridInc (A ω) (h m) k * gridRem (A ω) (h m) (k + 1) ∂P := by
          simp only [hX]
          rw [lintegral_tsum]
          · congr 1
            funext k
            exact lintegral_const_mul _ ((hA.measurable_gridInc' (h m) k).mul (hA.measurable_gridRem (h m) (k + 1)))
          · intro k
            exact (((hA.measurable_gridInc' (h m) k).mul (hA.measurable_gridRem (h m) (k + 1))).const_mul 2).aemeasurable
      _ = 2 * ∑' k, ∫⁻ ω, gridInc (A ω) (h m) k * U (((k + 1 : ℕ) : ℝ≥0) * h m) ω ∂P := by
          rw [ENNReal.tsum_mul_left]
          congr 2
          funext k
          exact lintegral_gridInc_mul_gridRem hA hA (h m) k
      _ ≤ 2 * (c * ∫⁻ ω, totalMass (A ω) ∂P) := by
          gcongr
          exact tsum_lintegral_gridInc_mul_le hA hA hpos
      _ = 2 * c * ∫⁻ ω, totalMass (A ω) ∂P := by ring
  calc ∫⁻ ω, totalMass (A ω) ^ 2 ∂P = ∫⁻ ω, liminf (fun m => X m ω) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact hω.liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ ω, X m ω ∂P) atTop := lintegral_liminf_le hXm
    _ ≤ 2 * c * ∫⁻ ω, totalMass (A ω) ∂P := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall hXint)

/-- `E A_∞² ≤ 2 c²` (a finite bound). -/
theorem lintegral_sq_le' (hA : IsEnergyPair 𝓕 P A U c) [IsProbabilityMeasure P] :
    ∫⁻ ω, totalMass (A ω) ^ 2 ∂P ≤ 2 * c * c :=
  hA.lintegral_sq_le.trans (by gcongr; exact hA.lintegral_totalMass_le)

/-- `E ∑_k Δ'_k S_{k+1} = ∑_k E[Δ'_k U_{t_{k+1}}]` (cross terms included). -/
theorem lintegral_tsum_grid {A' : Ω → ℝ≥0 → ℝ≥0∞} {U' : ℝ≥0 → Ω → ℝ≥0∞} {c' : ℝ≥0}
    (hA : IsEnergyPair 𝓕 P A U c) (hA' : IsEnergyPair 𝓕 P A' U' c') (h : ℝ≥0) :
    ∫⁻ ω, ∑' k, gridInc (A' ω) h k * gridRem (A ω) h (k + 1) ∂P =
      ∑' k, ∫⁻ ω, gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P := by
  rw [lintegral_tsum]
  · congr 1
    funext k
    exact lintegral_gridInc_mul_gridRem hA hA' h k
  · intro k
    exact ((hA'.measurable_gridInc' h k).mul (hA.measurable_gridRem h (k + 1))).aemeasurable

end IsEnergyPair

theorem ofReal_sq_toReal_sub_add {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    ENNReal.ofReal ((x.toReal - y.toReal) ^ 2) + 2 * (x * y) = x ^ 2 + y ^ 2 := by
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy]
  have ha := x.toReal_nonneg
  have hb := y.toReal_nonneg
  rw [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

namespace IsEnergyPair

variable {A A' : Ω → ℝ≥0 → ℝ≥0∞} {U U' : ℝ≥0 → Ω → ℝ≥0∞} {c c' : ℝ≥0}

/-- **Lemma L2.8(b), terminal form**: if `|U − U'| ≤ c_D`, then `E (A_∞ − A'_∞)² ≤ 2 c_D (c + c')`. -/
theorem lintegral_sq_sub_le [IsProbabilityMeasure P] (hA : IsEnergyPair 𝓕 P A U c) (hA' : IsEnergyPair 𝓕 P A' U' c')
    {cD : ℝ≥0} (hD : ∀ t ω, U t ω ≤ U' t ω + cD) (hD' : ∀ t ω, U' t ω ≤ U t ω + cD) :
    ∫⁻ ω, ENNReal.ofReal (((totalMass (A ω)).toReal - (totalMass (A' ω)).toReal) ^ 2) ∂P ≤ 2 * cD * (c + c') := by
  set D2 : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (((totalMass (A ω)).toReal - (totalMass (A' ω)).toReal) ^ 2) with hD2
  set Q : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    ∑' k, (gridInc (A ω) ((1 / 2 : ℝ≥0) ^ m) k ^ 2 + gridInc (A' ω) ((1 / 2 : ℝ≥0) ^ m) k ^ 2) with hQ
  have hQm : ∀ m, Measurable (Q m) := fun m => Measurable.tsum fun k =>
    ((hA.measurable_gridInc' _ k).pow_const 2).add ((hA'.measurable_gridInc' _ k).pow_const 2)
  have hEa := hA.lintegral_totalMass_le
  have hEb := hA'.lintegral_totalMass_le
  -- the bound for each mesh
  have hstep : ∀ m : ℕ, ∫⁻ ω, D2 ω ∂P ≤ 2 * cD * (c + c') + ∫⁻ ω, Q m ω ∂P := by
    intro m
    set h : ℝ≥0 := (1 / 2 : ℝ≥0) ^ m with hh
    have hpos : (0 : ℝ≥0) < h := by positivity
    set X1 : Ω → ℝ≥0∞ := fun ω => ∑' k, gridInc (A ω) h k * gridRem (A ω) h (k + 1) with hX1
    set X2 : Ω → ℝ≥0∞ := fun ω => ∑' k, gridInc (A' ω) h k * gridRem (A' ω) h (k + 1) with hX2
    set Y1 : Ω → ℝ≥0∞ := fun ω => ∑' k, gridInc (A ω) h k * gridRem (A' ω) h (k + 1) with hY1
    set Y2 : Ω → ℝ≥0∞ := fun ω => ∑' k, gridInc (A' ω) h k * gridRem (A ω) h (k + 1) with hY2
    have hm1 : Measurable X1 := Measurable.tsum fun k => (hA.measurable_gridInc' h k).mul (hA.measurable_gridRem h _)
    have hm2 : Measurable X2 := Measurable.tsum fun k => (hA'.measurable_gridInc' h k).mul (hA'.measurable_gridRem h _)
    have hm3 : Measurable Y1 := Measurable.tsum fun k => (hA.measurable_gridInc' h k).mul (hA'.measurable_gridRem h _)
    have hm4 : Measurable Y2 := Measurable.tsum fun k => (hA'.measurable_gridInc' h k).mul (hA.measurable_gridRem h _)
    -- pathwise inequality
    have hpath : ∀ᵐ ω ∂P, D2 ω + 2 * (Y1 ω + Y2 ω) ≤ 2 * (X1 ω + X2 ω) + Q m ω := by
      filter_upwards [hA.path, hA'.path] with ω ha hb
      have e1 := sq_eq_tsum_grid ha.2.1 ha.1 ha.2.2.2 hpos
      have e2 := sq_eq_tsum_grid hb.2.1 hb.1 hb.2.2.2 hpos
      have e3 := mul_eq_tsum_grid ha.2.1 hb.2.1 ha.1 hb.1 ha.2.2.2 hb.2.2.2 hpos
      have e4 := ofReal_sq_toReal_sub_add ha.2.2.2 hb.2.2.2
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left] at e1 e2
      rw [ENNReal.tsum_add, ENNReal.tsum_add] at e3
      have hQe : Q m ω = ∑' k, gridInc (A ω) h k ^ 2 + ∑' k, gridInc (A' ω) h k ^ 2 := ENNReal.tsum_add
      calc D2 ω + 2 * (Y1 ω + Y2 ω) ≤ D2 ω + 2 * (Y1 ω + Y2 ω + ∑' k, gridInc (A ω) h k * gridInc (A' ω) h k) := by
            have hle : Y1 ω + Y2 ω ≤ Y1 ω + Y2 ω + ∑' k, gridInc (A ω) h k * gridInc (A' ω) h k := le_self_add
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity))
        _ = 2 * (X1 ω + X2 ω) + Q m ω := by
            simp only [hD2, hY1, hY2, hX1, hX2, hQe]
            rw [← e3, e4, e1, e2]
            ring
    -- expectations
    have hEX1 : ∫⁻ ω, X1 ω ∂P = ∑' k, ∫⁻ ω, gridInc (A ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P :=
      lintegral_tsum_grid hA hA h
    have hEX2 : ∫⁻ ω, X2 ω ∂P = ∑' k, ∫⁻ ω, gridInc (A' ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P :=
      lintegral_tsum_grid hA' hA' h
    have hEY1 : ∫⁻ ω, Y1 ω ∂P = ∑' k, ∫⁻ ω, gridInc (A ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P :=
      lintegral_tsum_grid hA' hA h
    have hEY2 : ∫⁻ ω, Y2 ω ∂P = ∑' k, ∫⁻ ω, gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P :=
      lintegral_tsum_grid hA hA' h
    have hInc : ∀ {B : Ω → ℝ≥0 → ℝ≥0∞} {V : ℝ≥0 → Ω → ℝ≥0∞} {e : ℝ≥0}, IsEnergyPair 𝓕 P B V e →
        ∑' k, ∫⁻ ω, gridInc (B ω) h k ∂P = ∫⁻ ω, totalMass (B ω) ∂P := by
      intro B V e hB
      rw [← lintegral_tsum fun k => (hB.measurable_gridInc' h k).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hB.path] with ω hω
      exact tsum_gridInc hω.2.1 hω.1 hω.2.2.2 hpos
    -- `E X1 + E X2 ≤ E Y1 + E Y2 + c_D (E A_∞ + E A'_∞)`
    have hXY : ∫⁻ ω, X1 ω ∂P + ∫⁻ ω, X2 ω ∂P ≤
        ∫⁻ ω, Y1 ω ∂P + ∫⁻ ω, Y2 ω ∂P + cD * (∫⁻ ω, totalMass (A ω) ∂P + ∫⁻ ω, totalMass (A' ω) ∂P) := by
      rw [hEX1, hEX2, hEY1, hEY2, ← hInc hA, ← hInc hA', mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      have k1 : ∀ k, ∫⁻ ω, gridInc (A ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P ≤
          ∫⁻ ω, gridInc (A ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P + cD * ∫⁻ ω, gridInc (A ω) h k ∂P := by
        intro k
        calc ∫⁻ ω, gridInc (A ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P
            ≤ ∫⁻ ω, (gridInc (A ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω + cD * gridInc (A ω) h k) ∂P :=
              lintegral_mono fun ω => by
                calc _ ≤ gridInc (A ω) h k * (U' (((k + 1 : ℕ) : ℝ≥0) * h) ω + cD) := by gcongr; exact hD _ ω
                  _ = _ := by ring
          _ = _ := by
              rw [lintegral_add_right _ ((hA.measurable_gridInc' h k).const_mul _),
                lintegral_const_mul _ (hA.measurable_gridInc' h k)]
      have k2 : ∀ k, ∫⁻ ω, gridInc (A' ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P ≤
          ∫⁻ ω, gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P + cD * ∫⁻ ω, gridInc (A' ω) h k ∂P := by
        intro k
        calc ∫⁻ ω, gridInc (A' ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P
            ≤ ∫⁻ ω, (gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω + cD * gridInc (A' ω) h k) ∂P :=
              lintegral_mono fun ω => by
                calc _ ≤ gridInc (A' ω) h k * (U (((k + 1 : ℕ) : ℝ≥0) * h) ω + cD) := by gcongr; exact hD' _ ω
                  _ = _ := by ring
          _ = _ := by
              rw [lintegral_add_right _ ((hA'.measurable_gridInc' h k).const_mul _),
                lintegral_const_mul _ (hA'.measurable_gridInc' h k)]
      calc ∑' k, ∫⁻ ω, gridInc (A ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P +
            ∑' k, ∫⁻ ω, gridInc (A' ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P
          ≤ ∑' k, (∫⁻ ω, gridInc (A ω) h k * U' (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P + cD * ∫⁻ ω, gridInc (A ω) h k ∂P) +
            ∑' k, (∫⁻ ω, gridInc (A' ω) h k * U (((k + 1 : ℕ) : ℝ≥0) * h) ω ∂P +
              cD * ∫⁻ ω, gridInc (A' ω) h k ∂P) := by
            gcongr with k k
            · exact k1 k
            · exact k2 k
        _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_add]; ring
    -- finiteness of `E Y`
    have hYfin : 2 * (∫⁻ ω, Y1 ω ∂P + ∫⁻ ω, Y2 ω ∂P) ≠ ⊤ := by
      have b1 : ∫⁻ ω, Y1 ω ∂P ≤ c' * ∫⁻ ω, totalMass (A ω) ∂P := hEY1 ▸ tsum_lintegral_gridInc_mul_le hA' hA hpos
      have b2 : ∫⁻ ω, Y2 ω ∂P ≤ c * ∫⁻ ω, totalMass (A' ω) ∂P := hEY2 ▸ tsum_lintegral_gridInc_mul_le hA hA' hpos
      refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
      · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hEa)) b1
      · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hEb)) b2
    have hD2m : Measurable D2 :=
      ((hA.measurable_totalMass.ennreal_toReal.sub hA'.measurable_totalMass.ennreal_toReal).pow_const 2).ennreal_ofReal
    have hm34 : Measurable fun ω => Y1 ω + Y2 ω := hm3.add hm4
    have hm12 : Measurable fun ω => X1 ω + X2 ω := hm1.add hm2
    have hm12' : Measurable fun ω => 2 * (X1 ω + X2 ω) := hm12.const_mul 2
    have hint : ∫⁻ ω, D2 ω ∂P + 2 * (∫⁻ ω, Y1 ω ∂P + ∫⁻ ω, Y2 ω ∂P) ≤
        2 * (∫⁻ ω, X1 ω ∂P + ∫⁻ ω, X2 ω ∂P) + ∫⁻ ω, Q m ω ∂P := by
      calc ∫⁻ ω, D2 ω ∂P + 2 * (∫⁻ ω, Y1 ω ∂P + ∫⁻ ω, Y2 ω ∂P)
          = ∫⁻ ω, (D2 ω + 2 * (Y1 ω + Y2 ω)) ∂P := by
            rw [lintegral_add_left hD2m, lintegral_const_mul 2 hm34, lintegral_add_left hm3]
        _ ≤ ∫⁻ ω, (2 * (X1 ω + X2 ω) + Q m ω) ∂P := lintegral_mono_ae hpath
        _ = 2 * (∫⁻ ω, X1 ω ∂P + ∫⁻ ω, X2 ω ∂P) + ∫⁻ ω, Q m ω ∂P := by
            rw [lintegral_add_left hm12', lintegral_const_mul 2 hm12, lintegral_add_left hm1]
    refine ENNReal.le_of_add_le_add_right hYfin (hint.trans ?_)
    calc 2 * (∫⁻ ω, X1 ω ∂P + ∫⁻ ω, X2 ω ∂P) + ∫⁻ ω, Q m ω ∂P
        ≤ 2 * (∫⁻ ω, Y1 ω ∂P + ∫⁻ ω, Y2 ω ∂P + cD * (∫⁻ ω, totalMass (A ω) ∂P + ∫⁻ ω, totalMass (A' ω) ∂P)) +
          ∫⁻ ω, Q m ω ∂P := by gcongr
      _ ≤ 2 * (∫⁻ ω, Y1 ω ∂P + ∫⁻ ω, Y2 ω ∂P + cD * (c + c')) + ∫⁻ ω, Q m ω ∂P := by
          gcongr
      _ = 2 * cD * (c + c') + ∫⁻ ω, Q m ω ∂P + 2 * (∫⁻ ω, Y1 ω ∂P + ∫⁻ ω, Y2 ω ∂P) := by ring
  -- `E Q_m → 0`
  have hQlim : Tendsto (fun m => ∫⁻ ω, Q m ω ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (fun ω => totalMass (A ω) ^ 2 + totalMass (A' ω) ^ 2)
      hQm (fun m => ?_) ?_ ?_ (f := fun _ => 0) (μ := P)
    · simpa using this
    · filter_upwards [hA.path, hA'.path] with ω ha hb
      have hpos : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) ^ m := by positivity
      have e1 := sq_eq_tsum_grid ha.2.1 ha.1 ha.2.2.2 hpos
      have e2 := sq_eq_tsum_grid hb.2.1 hb.1 hb.2.2.2 hpos
      simp only [hQ]
      rw [ENNReal.tsum_add, e1, e2]
      exact add_le_add (ENNReal.tsum_le_tsum fun k => le_add_self) (ENNReal.tsum_le_tsum fun k => le_add_self)
    · rw [lintegral_add_left (hA.measurable_totalMass.pow_const 2)]
      have hc2 : ∀ e : ℝ≥0, 2 * (e : ℝ≥0∞) * e ≠ ⊤ := fun e =>
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top) ENNReal.coe_ne_top
      exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (hc2 c) hA.lintegral_sq_le',
        ne_top_of_le_ne_top (hc2 c') hA'.lintegral_sq_le'⟩
    · filter_upwards [hA.path, hA'.path] with ω ha hb
      simp only [hQ]
      have := (tendsto_tsum_sq_gridInc ha.2.1 ha.2.2.1 ha.1 ha.2.2.2).add
        (tendsto_tsum_sq_gridInc hb.2.1 hb.2.2.1 hb.1 hb.2.2.2)
      simp only [add_zero] at this
      refine this.congr fun m => ?_
      rw [ENNReal.tsum_add]
  have := tendsto_const_nhds (x := 2 * (cD : ℝ≥0∞) * (c + c')) |>.add hQlim
  rw [add_zero] at this
  exact ge_of_tendsto this (Eventually.of_forall hstep)

end IsEnergyPair

end LBMHigherDim.PCAF
