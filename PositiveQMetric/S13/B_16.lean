import PositiveQMetric.S13.B_Inputs
import MinkowskiContent.Moments.PointMoment
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Data.Fintype.Pi

/-!
# SV-13.16: inverse Euclidean Hölder control

Paper Lemma 13.2, text lines 2846–2853 (PDF p. 53). The compact far-pair
argument uses the existing SV-13.6 compact separation theorem. Distances are
kept in `ENNReal`, including at infinity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S13

/-- The finite index grid of mesh `2⁻ⁿ/4` in the closed cube of radius `m`.
The rounding map is the already proved LFPP lattice discretization. -/
def dyadicGrid (d m n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(4 * m * 2 ^ n : ℤ)) (4 * m * 2 ^ n)

theorem dyadicGrid_card (d m n : ℕ) :
    (dyadicGrid d m n).card = (8 * m * 2 ^ n + 1) ^ d := by
  simp only [dyadicGrid, Fintype.card_piFinset, Int.card_Icc]
  have he : 4 * (m : ℤ) * 2 ^ n + 1 + 4 * m * 2 ^ n =
      ((8 * m * 2 ^ n + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [sub_neg_eq_add, he, Int.toNat_natCast, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem dyadicGrid_card_le (d m n : ℕ) :
    ((dyadicGrid d m n).card : ℝ) ≤
      ((8 * (m : ℝ) + 1) * (2 : ℝ) ^ n) ^ d := by
  rw [dyadicGrid_card]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith

theorem dyadicGrid_norm_le {d m n : ℕ} {v : Fin d → ℤ}
    (hv : v ∈ dyadicGrid d m n) :
    ‖HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v‖ ≤ Real.sqrt d * m := by
  rw [← sub_zero (HigherDimLFPP.DGZ.latPt _ _)]
  apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
  intro i
  have hvi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)
  have habs : |(v i : ℝ)| ≤ 4 * m * 2 ^ n := by
    exact_mod_cast abs_le.mpr hvi
  simp only [HigherDimLFPP.DGZ.latPt_apply, PiLp.zero_apply, sub_zero, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ n / 4)]
  have hc : ((2 : ℝ)⁻¹ ^ n / 4) * (4 * m * 2 ^ n) = m := by
    rw [inv_pow]
    field_simp
  exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq hc

theorem exists_dyadicGrid_near {d m n : ℕ} {x : Space d}
    (hx : x ∈ HigherDimLFPP.DGZ.cbox 0 m) :
    ∃ v ∈ dyadicGrid d m n,
      HigherDimLQGMetric.DGZ.linfDist
        (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v) x < (2 : ℝ)⁻¹ ^ n / 4 := by
  let s := (2 : ℝ)⁻¹ ^ n / 4
  have hs : 0 < s := by positivity
  refine ⟨HigherDimLFPP.DGZ.roundLat s x, ?_, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    have hxi : |x i| ≤ m := by simpa only [PiLp.zero_apply, sub_zero] using hx i
    have hv := (HigherDimLFPP.DGZ.abs_latPt_roundLat_le hs x i).trans hxi
    change |s * (HigherDimLFPP.DGZ.roundLat s x i : ℝ)| ≤ m at hv
    have hscale : s * (4 * m * 2 ^ n) = m := by dsimp [s]; rw [inv_pow]; field_simp
    rw [abs_mul, abs_of_pos hs] at hv
    have hi : |(HigherDimLFPP.DGZ.roundLat s x i : ℝ)| ≤ 4 * m * 2 ^ n :=
      (mul_le_mul_iff_right₀ hs).mp (hv.trans_eq hscale.symm)
    exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp hi)
  · apply (HigherDimLQGMetric.DGZ.linfDist_lt_iff hs).mpr
    intro i
    rw [abs_sub_comm]
    exact HigherDimLFPP.DGZ.abs_latPt_roundLat_sub_lt hs x i

/-- The small-separation estimate extends over a compact set using separation
of its remaining endpoint pairs. No upper metric bound is required. -/
theorem compact_inverseHolder_of_local {X : Type*} [MetricSpace X]
    (D : LSCMetric X) {K : Set X} (hK : IsCompact K)
    {α δ C₀ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hlocal : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal C₀ * D (x, y) ^ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal C * D (x, y) ^ α := by
  let B : ℝ≥0∞ := ⨅ p : {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ δ ≤ dist p.1 p.2}, D p.1
  have hB : 0 < B := compactSeparation_pos D hK hδ
  obtain ⟨b, hb0, hbB⟩ : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b ≤ B := by
    by_cases ht : B = ⊤
    · exact ⟨1, one_pos, by simp [ht]⟩
    · exact ⟨B.toReal, ENNReal.toReal_pos hB.ne' ht,
        (ENNReal.ofReal_toReal ht).le⟩
  obtain ⟨R₀, hR⟩ := Metric.isBounded_iff.mp hK.isBounded
  let R := max R₀ 1
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C₀ + R / b ^ α, by positivity, ?_⟩
  intro x hx y hy
  by_cases hsmall : dist x y < δ
  · exact (hlocal x hx y hy hsmall).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) le_rfl)
  have hxyB : B ≤ D (x, y) :=
    iInf_le (fun p : {p : X × X | p.1 ∈ K ∧ p.2 ∈ K ∧ δ ≤ dist p.1 p.2} => D p.1)
      ⟨(x, y), hx, hy, le_of_not_gt hsmall⟩
  have hbpow : ENNReal.ofReal (b ^ α) ≤ D (x, y) ^ α := by
    rw [← ENNReal.ofReal_rpow_of_pos hb0]
    exact ENNReal.rpow_le_rpow (hbB.trans hxyB) hα.le
  have hdist : dist x y ≤ R := (hR hx hy).trans (le_max_left _ _)
  calc
    ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal (R) := ENNReal.ofReal_le_ofReal hdist
    _ = ENNReal.ofReal (R / b ^ α) * ENNReal.ofReal (b ^ α) := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
    _ ≤ ENNReal.ofReal (R / b ^ α) * D (x, y) ^ α := mul_le_mul' le_rfl hbpow
    _ ≤ ENNReal.ofReal (C₀ + R / b ^ α) * D (x, y) ^ α := by
      exact mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hC₀.le)) le_rfl

/-- A second normalized inverse moment and the proved Gaussian normalizer
moment bound give a first unnormalized inverse moment. The two factors may
be dependent. This is the probabilistic estimate used in the dyadic union bound. -/
theorem inverse_crossing_firstMoment {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Distribution d → LSCMetric (Space d)) (h : Ω → Distribution d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (ξ Q a b : ℝ)
    (hm : ∀ (r : Scale) (z : Space d),
      AEMeasurable (fun ω => cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1)) P)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hsecond : ∀ (r : Scale) (z : Space d),
      ∫⁻ ω, (ENNReal.ofReal (crossingUnit ξ Q (h ω) r z) /
        cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1)) ^ (2 : ℝ) ∂P ≤ C)
    (R : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ r : Scale, r.1 ≤ 1 →
      ∀ z : Space d, ‖z‖ ≤ R →
        ∫⁻ ω, (cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1))⁻¹ ∂P ≤
          B * ENNReal.ofReal (r.1 ^ (-(ξ * Q + ξ ^ 2))) := by
  let A := Real.exp (2 * ξ ^ 2 *
    (2 * HigherDimLQGMetric.sphEnergy d + 2 * Real.log (max R 0 + 2)))
  have hA : 0 < A := Real.exp_pos _
  refine ⟨C ^ (1 / 2 : ℝ) * ENNReal.ofReal A ^ (1 / 2 : ℝ),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), ?_⟩
  intro r hr z hz
  let S : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (crossingUnit ξ Q (h ω) r z)
  let X : Ω → ℝ≥0∞ := fun ω => cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1)
  have hS0 (ω) : S ω ≠ 0 := (ENNReal.ofReal_pos.mpr
    (HigherDimLQGMetric.sNorm_pos ξ Q (h ω) r.2 z)).ne'
  have hSt (ω) : S ω ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSm : AEMeasurable S P :=
    (ENNReal.measurable_ofReal.comp
      (MinkowskiContent.Moments.measurable_sNorm hh.1.measurable ξ Q r.1 z)).aemeasurable
  have hprod (ω) : (X ω)⁻¹ = (S ω / X ω) * (S ω)⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((X ω)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (hS0 ω) (hSt ω), one_mul]
  have hG : (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) ≤
      ENNReal.ofReal A * ENNReal.ofReal (r.1 ^ (-2 * (ξ * Q + ξ ^ 2))) := by
    have hsphere := MinkowskiContent.Moments.lintegral_ofReal_sNorm_rpow_le
      hd hh ξ Q r.2 hr z (-2)
    have he : (-2 : ℝ) * ξ * Q - (-2 * ξ) ^ 2 / 2 = -2 * (ξ * Q + ξ ^ 2) := by ring
    have hconst : Real.exp ((-2 * ξ) ^ 2 / 2 * MinkowskiContent.Moments.sphK d z) ≤ A := by
      dsimp [A, MinkowskiContent.Moments.sphK]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (‖z‖ + 2) ≤ Real.log (max R 0 + 2) :=
        Real.log_le_log (by positivity) (by linarith [le_max_left R 0])
      nlinarith [sq_nonneg ξ]
    calc
      (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) = ∫⁻ ω, S ω ^ (-2 : ℝ) ∂P := by
        simp only [ENNReal.inv_rpow, ENNReal.rpow_neg]
      _ ≤ ENNReal.ofReal (Real.exp ((-2 * ξ) ^ 2 / 2 *
          MinkowskiContent.Moments.sphK d z) * r.1 ^ (-2 * (ξ * Q + ξ ^ 2))) := by
        simpa only [S, crossingUnit, HigherDimLQGMetric.sNorm, he] using hsphere
      _ ≤ ENNReal.ofReal (A * r.1 ^ (-2 * (ξ * Q + ξ ^ 2))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst
          (Real.rpow_nonneg r.2.le _))
      _ = _ := ENNReal.ofReal_mul hA.le
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (hSm.div (hm r z)) hSm.inv
  calc
    (∫⁻ ω, (X ω)⁻¹ ∂P) = ∫⁻ ω, (S ω / X ω) * (S ω)⁻¹ ∂P := by
      exact lintegral_congr fun ω => hprod ω
    _ ≤ (∫⁻ ω, (S ω / X ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hHolder
    _ ≤ C ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal A * ENNReal.ofReal (r.1 ^ (-2 * (ξ * Q + ξ ^ 2)))) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul' (ENNReal.rpow_le_rpow (hsecond r z) (by norm_num))
        (ENNReal.rpow_le_rpow hG (by norm_num))
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos r.2 _),
        ← Real.rpow_mul r.2.le]
      have he : -2 * (ξ * Q + ξ ^ 2) * (1 / 2 : ℝ) = -(ξ * Q + ξ ^ 2) := by ring
      rw [he]
      exact (mul_assoc _ _ _).symm

/-- Markov's inequality applied to the reciprocal, allowing zero and infinite
values of the original variable. -/
theorem measure_lt_le_inverseMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    {s : ℝ} (hs : 0 < s) :
    P {ω | X ω < ENNReal.ofReal s} ≤
      ENNReal.ofReal s * ∫⁻ ω, (X ω)⁻¹ ∂P := by
  have h0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have ht : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    P {ω | X ω < ENNReal.ofReal s} ≤
        P {ω | (ENNReal.ofReal s)⁻¹ ≤ (X ω)⁻¹} :=
      measure_mono fun ω hω => ENNReal.inv_le_inv.mpr hω.le
    _ ≤ (∫⁻ ω, (X ω)⁻¹ ∂P) / (ENNReal.ofReal s)⁻¹ :=
      meas_ge_le_lintegral_div hX.inv (ENNReal.inv_ne_zero.mpr ht)
        (ENNReal.inv_ne_top.mpr h0)
    _ = _ := by rw [div_eq_mul_inv, inv_inv, mul_comm]

/-- The dyadic spatial union bound and Borel--Cantelli. The assumed first
moment is the estimate proved above, not a new metric regularity hypothesis. -/
theorem ae_dyadic_crossing_lower {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → ExtMetric (Space d)) (t : ℝ)
    (hm : ∀ (n : ℕ) (v : Fin d → ℤ),
      AEMeasurable (fun ω => cross (M ω)
        (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)) P)
    {B : ℝ≥0∞} (hB : B < ⊤)
    (hfirst : ∀ n : ℕ, ∀ v ∈ dyadicGrid d m n,
      ∫⁻ ω, (cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
        ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))⁻¹ ∂P ≤
        B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-t))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ v ∈ dyadicGrid d m n,
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2)) ≤
        cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) := by
  classical
  let E : ℕ → Set Ω := fun n => ⋃ v ∈ dyadicGrid d m n,
    {ω | cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
      ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) <
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2))}
  have hprob (n) : P (E n) ≤ B * ENNReal.ofReal ((8 * (m : ℝ) + 1) ^ d) *
      ENNReal.ofReal (((1 : ℝ) / 4) ^ n) := by
    have hr : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
    have hsite (v) (hv : v ∈ dyadicGrid d m n) :
        P {ω | cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) <
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2))} ≤
          B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) := by
      calc
        _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2)) *
            ∫⁻ ω, (cross (M ω) (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
              ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n))⁻¹ ∂P :=
          measure_lt_le_inverseMoment P (hm n v) (Real.rpow_pos_of_pos hr _)
        _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2)) *
            (B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-t))) :=
          mul_le_mul' le_rfl (hfirst n v hv)
        _ = _ := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add hr]
          have he : (t + (d : ℝ) + 2) + -t = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [he, Real.rpow_natCast]
    calc
      P (E n) ≤ ∑ v ∈ dyadicGrid d m n, P {ω | cross (M ω)
          (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n) <
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (t + d + 2))} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ dyadicGrid d m n,
          B * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) :=
        Finset.sum_le_sum hsite
      _ = B * ENNReal.ofReal ((dyadicGrid d m n).card *
          ((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
        ring
      _ ≤ B * ENNReal.ofReal ((((8 * (m : ℝ) + 1) * 2 ^ n) ^ d) *
          ((2 : ℝ)⁻¹ ^ n) ^ (d + 2 : ℕ)) := by
        gcongr
        exact dyadicGrid_card_le d m n
      _ = _ := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [mul_pow, pow_add]
        have hcancel : ((2 : ℝ) ^ n) ^ d * (((2 : ℝ)⁻¹ ^ n) ^ d) = 1 := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        have hsquare : (((2 : ℝ)⁻¹ ^ n) ^ 2) = ((1 : ℝ) / 4) ^ n := by
          rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
          norm_num
        calc
          _ = (8 * (m : ℝ) + 1) ^ d *
              (((2 : ℝ) ^ n) ^ d * (((2 : ℝ)⁻¹ ^ n) ^ d)) *
                (((2 : ℝ)⁻¹ ^ n) ^ 2) := by ring
          _ = _ := by rw [hcancel, hsquare, mul_one]
  have hsum : (∑' n, P (E n)) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hprob)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 : ℝ) / 4 < 1)).tsum_ofReal_lt_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  intro v hv
  exact le_of_not_gt fun hlt => hn (mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hlt⟩⟩)

/-- An endpoint pair separated by a cubical shell pays its ambient crossing.
This specializes the already checked radial crossing lemma. -/
theorem cross_le_dist_of_inside_outside {d : ℕ} (D : LSCMetric (Space d))
    (hL : D.toExtMetric.IsLength)
    (hcont : ∀ {P : ℝ → Space d}, D.toExtMetric.IsCurve P 0 1 →
      D.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1))
    (z : Space d) {r : ℝ} (hr : 0 < r) {x y : Space d}
    (hx : HigherDimLQGMetric.DGZ.linfDist z x ≤ r)
    (hy : 2 * r ≤ HigherDimLQGMetric.DGZ.linfDist z y) :
    cross D.toExtMetric z r (2 * r) ≤ D (x, y) := by
  have hrad := radialCross_le_dist D hL hcont
    (HigherDimLQGMetric.DGZ.continuous_linfDist z) (by linarith : r ≤ 2 * r) hx hy
  have heq (s : ℝ) (hs : 0 < s) (u : Space d) :
      HigherDimLQGMetric.DGZ.linfDist z u = s ↔ u ∈ HigherDimLQGMetric.DGZ.lsph z s := by
    change u ∈ {x | HigherDimLQGMetric.DGZ.linfDist z x = s} ↔ _
    rw [level_linfDist_eq_lsph z hs]
  simpa only [iInf_subtype, heq r hr, heq (2 * r) (by positivity), cross, LSCMetric.toExtMetric] using hrad

/-- Grid crossing lower bounds imply the all-pairs inverse Hölder estimate.
The random onset is absorbed using compact separation. -/
theorem compact_inverseHolder_of_dyadic_crossings {d m : ℕ}
    (D : LSCMetric (Space d)) (hL : D.toExtMetric.IsLength)
    (hcont : ∀ {P : ℝ → Space d}, D.toExtMetric.IsCurve P 0 1 →
      D.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1))
    {β : ℝ} (hβ : 0 < β)
    (hgood : ∀ᶠ n in atTop, ∀ v ∈ dyadicGrid d m n,
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β) ≤
        cross D.toExtMetric (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)
          ((2 : ℝ)⁻¹ ^ n) (2 * (2 : ℝ)⁻¹ ^ n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ HigherDimLFPP.DGZ.cbox 0 m,
      ∀ y ∈ HigherDimLFPP.DGZ.cbox 0 m,
        ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * D (x, y) ^ β⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  let C₀ : ℝ := 16 * (Real.sqrt d + 1)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₀1 : 1 ≤ C₀ := by dsimp [C₀]; nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hδ : 0 < min 1 ((2 : ℝ)⁻¹ ^ N) := by positivity
  apply compact_inverseHolder_of_local D
    (HigherDimLQGMetric.DGZ.isCompact_cbox 0 (m : ℝ)) (inv_pos.mpr hβ) hδ hC₀
  intro x hx y hy hsmall
  rw [dist_eq_norm] at hsmall ⊢
  by_cases heq : x = y
  · simp [heq]
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hnorm1 : ‖x - y‖ < 1 := hsmall.trans_le (min_le_left _ _)
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hnorm hC₀) ((div_le_one hC₀).mpr (hnorm1.le.trans hC₀1))
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hr : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlarge : 8 * (Real.sqrt d + 1) * ((2 : ℝ)⁻¹ ^ n) < ‖x - y‖ := by
    rw [pow_succ] at hnlo
    have ht := (lt_div_iff₀ hC₀).mp hnlo
    dsimp [C₀] at ht
    nlinarith
  have hnearScale : ‖x - y‖ ≤ C₀ * ((2 : ℝ)⁻¹ ^ n) := by
    exact (div_le_iff₀ hC₀).mp hnhi |>.trans_eq (mul_comm _ _)
  have hnN : N ≤ n := by
    by_contra hn
    have hpow : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt (lt_of_not_ge hn))
    have hnormN := hsmall.trans_le (min_le_right _ _)
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  obtain ⟨v, hv, hvnear⟩ := exists_dyadicGrid_near hx (n := n)
  let z := HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v
  have hxrad : HigherDimLQGMetric.DGZ.linfDist z x ≤ (2 : ℝ)⁻¹ ^ n := by
    dsimp [z]
    linarith
  have hyrad : 2 * ((2 : ℝ)⁻¹ ^ n) ≤ HigherDimLQGMetric.DGZ.linfDist z y := by
    by_contra hn
    have hybox := (HigherDimLQGMetric.DGZ.linfDist_lt_iff (by positivity :
      0 < 2 * ((2 : ℝ)⁻¹ ^ n))).mp (lt_of_not_ge hn)
    have hxbox := (HigherDimLQGMetric.DGZ.linfDist_lt_iff (by positivity :
      0 < (2 : ℝ)⁻¹ ^ n / 4)).mp hvnear
    have hnormle : ‖x - y‖ ≤ Real.sqrt d * (3 * ((2 : ℝ)⁻¹ ^ n)) := by
      apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
      intro i
      have hxi := hxbox i
      change |x i - z i| < (2 : ℝ)⁻¹ ^ n / 4 at hxi
      have hyi := hybox i
      have htri : |x i - y i| ≤ |x i - z i| + |y i - z i| := by
        simpa only [abs_sub_comm (z i) (y i)] using abs_sub_le (x i) (z i) (y i)
      linarith
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hcost := (hN n hnN v hv).trans (cross_le_dist_of_inside_outside D hL hcont z hr hxrad hyrad)
  have hroot : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ≤ D (x, y) ^ β⁻¹ := by
    have hh := ENNReal.rpow_le_rpow hcost (inv_pos.mpr hβ).le
    rw [← ENNReal.ofReal_rpow_of_pos hr, ENNReal.rpow_rpow_inv hβ.ne'] at hh
    exact hh
  calc
    ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal (C₀ * ((2 : ℝ)⁻¹ ^ n)) :=
      ENNReal.ofReal_le_ofReal hnearScale
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := ENNReal.ofReal_mul hC₀.le
    _ ≤ ENNReal.ofReal C₀ * D (x, y) ^ β⁻¹ := mul_le_mul' le_rfl hroot

/-- SV-13.16 with its explicit deterministic exponent
`α = (ξQ + ξ² + d + 2)⁻¹`, which depends only on `d, ξ, Q` (not on the
assignment, the realization or the compact set). Inputs: the base second
normalized inverse moment of the `(1,2)` template (SV-13.15), the geometry
export of Lemma 13.1 (SV-13.11), the length axiom, the base field law, and
crossing measurability. One event works for every compact set, including
randomly selected ones; infinite distances keep their extended values. -/
theorem inverseHolder_explicit_of_secondMoment {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Distribution d → LSCMetric (Space d)) (h : Ω → Distribution d)
    (ξ Q : ℝ) (hξ : 0 < ξ) (hQ : 0 < Q)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (hL : ∀ᵐ ω ∂P, (D (h ω)).toExtMetric.IsLength)
    (hm : ∀ (r : Scale) (z : Space d),
      AEMeasurable (fun ω => cross (D (h ω)).toExtMetric z r.1 (2 * r.1)) P)
    (h11 : SV13_11Input P (fun ω => D (h ω)) h)
    {C₂ : ℝ≥0∞} (hC₂ : C₂ < ⊤)
    (hsecond : ∀ (r : Scale) (z : Space d),
      ∫⁻ ω, (ENNReal.ofReal (crossingUnit ξ Q (h ω) r z) /
        cross (D (h ω)).toExtMetric z (1 * r.1) (2 * r.1)) ^ (2 : ℝ) ∂P ≤ C₂) :
    ∀ᵐ ω ∂P, ∀ K : Set (Space d), IsCompact K →
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
        ENNReal.ofReal ‖x - y‖ ≤
          ENNReal.ofReal C * D (h ω) (x, y) ^ (ξ * Q + ξ ^ 2 + d + 2)⁻¹ := by
  have hβ : 0 < ξ * Q + ξ ^ 2 + d + 2 := by positivity
  have hm' (r : Scale) (z : Space d) :
      AEMeasurable (fun ω => cross (D (h ω)).toExtMetric z (1 * r.1) (2 * r.1)) P := by
    simpa only [one_mul] using hm r z
  have hcube (m : ℕ) : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ HigherDimLFPP.DGZ.cbox 0 m, ∀ y ∈ HigherDimLFPP.DGZ.cbox 0 m,
        ENNReal.ofReal ‖x - y‖ ≤
          ENNReal.ofReal C * D (h ω) (x, y) ^ (ξ * Q + ξ ^ 2 + d + 2)⁻¹ := by
    obtain ⟨B, hB, hfirst⟩ := inverse_crossing_firstMoment (by omega : 2 ≤ d)
      P D h hh ξ Q 1 2 hm' hC₂ hsecond (Real.sqrt d * m)
    have hgrid := ae_dyadic_crossing_lower (m := m) P
      (fun ω => (D (h ω)).toExtMetric) (ξ * Q + ξ ^ 2)
      (fun n v => hm ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩
        (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)) hB
      (fun n v hv => by
        simpa only [one_mul] using hfirst ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩
          (pow_le_one₀ (by norm_num) (by norm_num)) _ (dyadicGrid_norm_le hv))
    filter_upwards [hgrid, hL, h11.1] with ω hgood hlength hgeometry
    exact compact_inverseHolder_of_dyadic_crossings (D (h ω)) hlength
      (fun hP hfinite => (hgeometry.1 _ _ _ hP hfinite).2) hβ hgood
  filter_upwards [ae_all_iff.mpr hcube] with ω hω
  intro K hK
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Space d) |>.mp hK.isBounded
  obtain ⟨m, hmR⟩ := exists_nat_gt R
  obtain ⟨C, hC, hbound⟩ := hω m
  have hsub : K ⊆ HigherDimLFPP.DGZ.cbox 0 m := by
    intro x hx i
    have hnorm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
    simpa only [PiLp.zero_apply, sub_zero] using
      ((HigherDimLFPP.DGZ.abs_apply_le_norm x i).trans (hnorm.trans hmR.le))
  exact ⟨C, hC, fun x hx y hy => hbound x (hsub hx) y (hsub hy)⟩

/-- SV-13.16, conditional only on its earlier geometry/moment producers,
the length axiom, the base field law, and crossing measurability. The exponent
is explicitly deterministic and depends on `d, ξ, Q`, not on the assignment
(see `inverseHolder_explicit_of_secondMoment` for its value).
One event works for every compact set, including randomly selected ones. -/
theorem inverseHolder_of_moment_and_geometry_inputs {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Distribution d → LSCMetric (Space d)) (h : Ω → Distribution d)
    (fine : Scale → Ω → Distribution d) (ξ Q : ℝ) (hξ : 0 < ξ) (hQ : 0 < Q)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (hL : ∀ᵐ ω ∂P, (D (h ω)).toExtMetric.IsLength)
    (hm : ∀ (r : Scale) (z : Space d),
      AEMeasurable (fun ω => cross (D (h ω)).toExtMetric z r.1 (2 * r.1)) P)
    (h11 : SV13_11Input P (fun ω => D (h ω)) h)
    (h15 : SV13_15Input P D h fine ξ Q 1 2) :
    SV13_16Input P (fun ω => D (h ω)) := by
  obtain ⟨C₂, hC₂, hsecond⟩ := h15.1 2 (by norm_num)
  exact ⟨_, inv_pos.mpr (by positivity), inverseHolder_explicit_of_secondMoment hd P D h ξ Q
    hξ hQ hh hL hm h11 hC₂ hsecond⟩

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.compact_inverseHolder_of_local
#print axioms PositiveQMetric.S13.inverse_crossing_firstMoment
#print axioms PositiveQMetric.S13.ae_dyadic_crossing_lower
#print axioms PositiveQMetric.S13.compact_inverseHolder_of_dyadic_crossings
#print axioms PositiveQMetric.S13.inverseHolder_explicit_of_secondMoment
#print axioms PositiveQMetric.S13.inverseHolder_of_moment_and_geometry_inputs
