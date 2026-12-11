import PositiveQMetric.Interfaces.I04Inputs
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Real-cutoff and moment-root adapters for I04 -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

private theorem sqrt_exponential_bound {a b : ℝ} (hb : 0 < b) (n : ℕ) :
    a * Real.sqrt ((n : ℝ) + 1) ≤ b * n + a ^ 2 / (4 * b) + b := by
  have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have h := sq_nonneg (a - 2 * b * Real.sqrt ((n : ℝ) + 1))
  have hs' := congrArg (fun z : ℝ => 4 * b ^ 2 * z) hs
  have hh : (4 * b) * (a * Real.sqrt ((n : ℝ) + 1)) ≤
      (4 * b) * (b * n + b) + a ^ 2 := by nlinarith only [h, hs']
  have hd : a * Real.sqrt ((n : ℝ) + 1) ≤
      ((4 * b) * (b * n + b) + a ^ 2) / (4 * b) :=
    (le_div_iff₀ (show 0 < 4 * b by positivity)).mpr (by nlinarith only [hh])
  convert hd using 1
  field_simp
  ring

/-- A shifted Gaussian error costs an arbitrarily small exponential in the
integer cutoff. This uses the proved E-21 tail-to-moment theorem. -/
private theorem error_exponential_moment {A V u η : ℝ}
    (hA : 0 < A) (hV : 0 < V) (hu : 0 < u) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (S : Ω → ℝ),
      Measurable S → (∀ ω, 0 ≤ S ω) →
      (∀ s : ℝ, 0 ≤ s → P.real {ω | A * Real.sqrt ((n : ℝ) + 1) + s ≤ S ω} ≤
        2 * Real.exp (-s ^ 2 / (2 * V))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (u * S ω)) ∂P) ≤
        ENNReal.ofReal (B * (2 : ℝ) ^ (η * n)) := by
  let b := η * Real.log 2
  have hb : 0 < b := mul_pos hη (Real.log_pos (by norm_num))
  let B := (1 + 2 * u) * Real.exp ((u * A) ^ 2 / (4 * b) + b + V * (u + 1) ^ 2 / 2)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro Ω _ P _ n S hSm hS0 htail
  obtain ⟨hi, hbound⟩ := exp_moment_of_gaussian_upper_tail hS0 hSm.aemeasurable
    (mul_nonneg hA.le (Real.sqrt_nonneg _)) hV hu htail
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  refine hbound.trans ?_
  have hs := sqrt_exponential_bound (a := u * A) hb n
  calc
    _ ≤ (1 + 2 * u) * Real.exp
        (b * n + (u * A) ^ 2 / (4 * b) + b + V * (u + 1) ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = B * (2 : ℝ) ^ (η * n) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp [B, b]
      rw [mul_assoc (1 + 2 * u), ← Real.exp_add]
      congr 2
      ring

/-- Any joined point problem in an open set has a bounded open constraint
inside that set containing the same joining path. -/
private theorem bounded_joined_constraint {d : ℕ} (U : Opens (Space d))
    {x y : Space d} (hj : HigherDimLFPP.PcwJoined U x y) :
    ∃ V : Opens (Space d), (V : Set (Space d)) ⊆ U ∧
      Bornology.IsBounded (V : Set (Space d)) ∧ HigherDimLFPP.PcwJoined V x y := by
  obtain ⟨γ, hγ, hγU⟩ := hj
  have hc := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : Space d)
  let V : Opens (Space d) := ⟨(U : Set (Space d)) ∩ Metric.ball 0 R,
    U.isOpen.inter Metric.isOpen_ball⟩
  refine ⟨V, inter_subset_left, Metric.isBounded_ball.subset inter_subset_right, γ, hγ, ?_⟩
  intro t ht
  exact ⟨hγU ht, hR (mem_image_of_mem γ ht)⟩

private theorem error_moment_root {A V ξ k η : ℝ}
    (hA : 0 < A) (hV : 0 < V) (hξ : 0 < ξ) (hk : 0 < k) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (S : Ω → ℝ),
      Measurable S → (∀ ω, 0 ≤ S ω) →
      (∀ s : ℝ, 0 ≤ s → P.real {ω | A * Real.sqrt ((n : ℝ) + 1) + s ≤ S ω} ≤
        2 * Real.exp (-s ^ 2 / (2 * V))) →
      (∫⁻ ω, (ENNReal.ofReal (Real.exp (ξ * S ω))) ^ k ∂P) ^ (1 / k) ≤
        ENNReal.ofReal (B * (2 : ℝ) ^ (η * n)) := by
  obtain ⟨B, hB, hbound⟩ := error_exponential_moment hA hV (mul_pos hξ hk) (mul_pos hη hk)
  refine ⟨B ^ (1 / k), Real.rpow_pos_of_pos hB _, ?_⟩
  intro Ω _ P _ n S hSm hS0 htail
  have hp : ∀ ω, (ENNReal.ofReal (Real.exp (ξ * S ω))) ^ k =
      ENNReal.ofReal (Real.exp (ξ * k * S ω)) := by
    intro ω
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2
    ring
  simp_rw [hp]
  have hb := ENNReal.rpow_le_rpow (hbound P n S hSm hS0 htail)
    (one_div_nonneg.mpr hk.le)
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hB.le (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 3
  field_simp

/-- Removing the moment root preserves its exact exponent and replaces the
constant by its `q`th power. This is valid also for `0 < q < 1`. -/
private theorem integral_le_of_root_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ≥0∞) {q C s : ℝ} (hq : 0 < q) (hC : 0 < C)
    (h : (∫⁻ ω, D ω ^ q ∂P) ^ (1 / q) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ s)) :
    (∫⁻ ω, D ω ^ q ∂P) ≤ ENNReal.ofReal (C ^ q * (2 : ℝ) ^ (q * s)) := by
  have hh := ENNReal.rpow_le_rpow h hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  simpa only [mul_comm s q] using hh

/-- Interface I04, conditional only on its named source predecessors.
No point-exponent limit, annular exponent, or normalizer comparison is used. -/
theorem i04_holds (p : Parameters) (hQ : 0 < Q p)
    (hMom : I04SharpPointMomentsInput p)
    (hExp : I04UpperPointExponentInput p)
    (hReg : I04RegularizationInput p) : PointMomentsStatement p := by
  classical
  obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists p.d (by have := p.dimension; omega)).1
  let K : NoiseKernel p.d := ⟨κ, hκ⟩
  obtain ⟨Ω, mΩ, P, W, _, hP, hW, _⟩ :=
    (HigherDimLFPP.field_exists p.d (by have := p.dimension; omega)).2 κ hκ
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hP
  choose H hH using fun n : ℕ => exists_sharpVersion hW K (n : ℝ≥0)
  have hupper := hExp K P W hW H hH
  obtain ⟨g, hg, herror⟩ := hReg K P W hW H hH
  have hlaw : P.map g = HigherDimLQGMetric.normLGFLaw p.d :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hg
  intro U hUc x y hx hy q hq hqQ δ hδ
  by_cases hxy : x = y
  · subst y
    refine ⟨1, zero_lt_one, fun t => ?_⟩
    have hz : ∀ h : Distribution p.d,
        lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) h U x x = 0 := by
      intro h
      rw [lfppDistanceIn, weightedDistanceIn_eq_ofReal p.ξ.1
        (continuous_mollify p.ρ (dyadicScale t) h) (HigherDimLFPP.PcwJoined.refl hx),
        HigherDimLFPP.lfppDistOn_self, ENNReal.ofReal_zero]
    simp only [hz, ENNReal.zero_rpow_of_pos hq, lintegral_zero, zero_le]
  obtain ⟨V, hVU, hVb, hVj⟩ := bounded_joined_constraint U
    (HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected U.isOpen hUc.isPreconnected hx hy)
  obtain ⟨r, hqr, hrQ⟩ := exists_between hqQ
  have hr : 0 < r := hq.trans hqr
  let k := q * r / (r - q)
  have hk : 0 < k := div_pos (mul_pos hq hr) (sub_pos.mpr hqr)
  have hrecip : 1 / q = 1 / r + 1 / k := by dsimp [k]; field_simp; ring
  obtain ⟨C, hC, hCn⟩ := hMom K P W hW H hH (Q p) hQ hupper V hVb
    x y hVj hxy r hr hrQ (δ / 2) (by positivity)
  obtain ⟨A, V₀, hA, hV₀, herrors⟩ := herror V hVb
  obtain ⟨B, hB, hBn⟩ := error_moment_root hA hV₀ p.ξ.2 hk
    (show 0 < δ / 2 by positivity)
  let L := C * B * (2 : ℝ) ^ |χ p - δ|
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L ^ q, Real.rpow_pos_of_pos hL _, ?_⟩
  intro t
  let n := ⌊(t : ℝ)⌋₊
  obtain ⟨S, hSm, hS0, hSfield, hStail⟩ := herrors t
  let D : Ω → ℝ≥0∞ := fun ω => weightedDistanceIn p.ξ.1 (fun z => H n z ω) V x y
  let E : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (p.ξ.1 * S ω))
  have hDm : Measurable D := by
    have heq : D = fun ω => ENNReal.ofReal
        (HigherDimLFPP.lfppDistOn p.ξ.1 (fun z => H n z ω) V x y) := by
      funext ω
      exact weightedDistanceIn_eq_ofReal p.ξ.1 ((hH n).continuous ω) hVj
    rw [heq]
    exact (HigherDimLFPP.measurable_lfppDistOn (hH n).continuous
      (hH n).measurable V.isOpen p.ξ.1 x y).ennreal_ofReal
  have hEm : Measurable E := (hSm.const_mul p.ξ.1).exp.ennreal_ofReal
  have hdist : ∀ᵐ ω ∂P, lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (g ω) U x y ≤
      D ω * E ω := by
    filter_upwards [hSfield] with ω hω
    have hcomp := HigherDimLFPP.lfppDistOn_le_exp_mul
      (ζ := p.ξ.1) (x := x) (y := y)
      (continuous_mollify p.ρ (dyadicScale t) (g ω)) ((hH n).continuous ω) hω
    rw [abs_of_pos p.ξ.2] at hcomp
    calc
      _ ≤ weightedDistanceIn p.ξ.1 (mollify p.ρ (dyadicScale t) (g ω)) V x y :=
        weightedDistanceIn_anti p.ξ.1 _ hVU x y
      _ ≤ E ω * D ω := by
        dsimp [D, E]
        rw [weightedDistanceIn_eq_ofReal p.ξ.1
          (continuous_mollify p.ρ (dyadicScale t) (g ω)) hVj,
          weightedDistanceIn_eq_ofReal p.ξ.1 ((hH n).continuous ω) hVj,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal hcomp
      _ = _ := mul_comm _ _
  have hholder := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hq hqr hrecip P
    hDm.aemeasurable hEm.aemeasurable
  have hroot : (∫⁻ ω, (lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (g ω) U x y) ^ q
      ∂P) ^ (1 / q) ≤ ENNReal.ofReal (L * (2 : ℝ) ^ (-(χ p - δ) * t)) := by
    calc
      _ ≤ (∫⁻ ω, (D ω * E ω) ^ q ∂P) ^ (1 / q) := by
        apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
        exact lintegral_mono_ae (hdist.mono fun ω hω => ENNReal.rpow_le_rpow hω hq.le)
      _ ≤ (∫⁻ ω, D ω ^ r ∂P) ^ (1 / r) *
          (∫⁻ ω, E ω ^ k ∂P) ^ (1 / k) := hholder
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(χ p - δ / 2) * n)) *
          ENNReal.ofReal (B * (2 : ℝ) ^ ((δ / 2) * n)) :=
        mul_le_mul' (hCn n) (hBn P n S hSm hS0 hStail)
      _ = ENNReal.ofReal ((C * B) * (2 : ℝ) ^ (-(χ p - δ) * n)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        ring
      _ ≤ ENNReal.ofReal (L * (2 : ℝ) ^ (-(χ p - δ) * t)) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [L]
        rw [mul_assoc (C * B), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply mul_le_mul_of_nonneg_left _ (mul_pos hC hB).le
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hn : (n : ℝ) ≤ t := Nat.floor_le t.2
        have htn : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        rcases le_total 0 (χ p - δ) with hs | hs
        · rw [abs_of_nonneg hs]
          nlinarith [mul_nonneg hs (show 0 ≤ (n : ℝ) + 1 - t by linarith)]
        · rw [abs_of_nonpos hs]
          nlinarith [mul_nonneg (neg_nonneg.mpr hs) (sub_nonneg.mpr hn)]
  have hraw := integral_le_of_root_bound P
    (fun ω => lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) (g ω) U x y) hq hL hroot
  have hmeas := (measurable_lfppDistanceIn p.ξ.1 p.ρ (dyadicScale t) U.isOpen x y).pow_const q
  rw [← hlaw, lintegral_map hmeas hg.1.measurable]
  convert hraw using 1
  congr 2
  ring

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i04_holds
