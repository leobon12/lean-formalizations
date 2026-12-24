import ThickPoints.StatementCheckKernel
import ThickPoints.StatementCheckBall
import ThickPoints.StatementBDefs
import HigherDimLFPP.Field.OscBlock
import Mathlib

/-!
# Step D13a, first part: the oscillation of a band at its own scale

For a kernel with `‖K(· + z) - K‖₂² ≤ C |z|` (the ball kernel, `ν = 1/2`) the band `H_{a,b}` satisfies `E (H(z) - H(w))² ≤ C |z - w| / a` (`norm_sub_sq_le`), so the chaining lemma of the library bounds its oscillation on a ball of radius `r a`
by a constant, with a Gaussian tail (`block_tail`). This is `HigherDimLFPP.Osc.block_tail` with linear instead of quadratic increments; in every universe.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open PositiveQMetric
open HigherDimLFPP (bandVec IsBandVersion)
open HigherDimLFPP.Osc
open scoped RealInnerProductSpace

namespace ThickPoints.Op

variable {d : ℕ}

/-- Linear modulus: (2.1) with `ν = 1/2`. -/
def LinearModulus (K : Space d → ℝ) (C : ℝ) : Prop := ∀ z : Space d, ∫ x, (K (x + z) - K x) ^ 2 ≤ C * ‖z‖

theorem ballKernel_linear : LinearModulus (ballKernel d) (d * 2 ^ d + 2 ^ d) := fun z => by
  refine (ST.ballKernel_modulus z).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans_eq ?_) (by positivity))
  norm_num

theorem integral_inv_sq_le {a : ℝ} (ha : 0 < a) (b : ℝ) : IntegrableOn (fun t : ℝ => t⁻¹ * t⁻¹) (Ioo a b) ∧ ∫ t in Ioo a b, t⁻¹ * t⁻¹ ≤ a⁻¹ := by
  have e : EqOn (fun t : ℝ => t ^ (-2 : ℝ)) (fun t : ℝ => t⁻¹ * t⁻¹) (Ioi a) := fun t ht => by
    have ht0 : 0 < t := ha.trans ht
    simp only
    rw [Real.rpow_neg ht0.le, Real.rpow_two, sq, mul_inv]
  have h1 : IntegrableOn (fun t : ℝ => t⁻¹ * t⁻¹) (Ioi a) := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).congr_fun e measurableSet_Ioi
  refine ⟨h1.mono_set Ioo_subset_Ioi_self, ?_⟩
  calc ∫ t in Ioo a b, t⁻¹ * t⁻¹ ≤ ∫ t in Ioi a, t⁻¹ * t⁻¹ :=
        setIntegral_mono_set h1 (Eventually.of_forall fun t => mul_self_nonneg _) (Eventually.of_forall Ioo_subset_Ioi_self)
    _ = a⁻¹ := by
        rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by norm_num) ha]
        norm_num [Real.rpow_neg ha.le]

/-- **The increments of a band** for a linear modulus. -/
theorem norm_sub_sq_le {K : Space d → ℝ} (hK : IsBandKernel K) {C : ℝ} (hC : LinearModulus K C) {a : ℝ} (ha : 0 < a) (b : ℝ) (z w : Space d) :
    ‖bandVec K a b z - bandVec K a b w‖ ^ 2 ≤ C * ‖z - w‖ / a := by
  have e : ∀ t : ℝ, 2 * (1 - overlap K (t⁻¹ • (z - w))) / t = 2 * t⁻¹ - 2 * (overlap K (t⁻¹ • (z - w)) / t) := fun t => by ring
  have hi : IntegrableOn (fun t => 2 * (1 - overlap K (t⁻¹ • (z - w))) / t) (Ioo a b) := by
    simp only [e]
    exact ((HigherDimLFPP.integrableOn_inv_Ioo ha b).const_mul 2).sub ((ST.integrableOn_overlap hK ha b z w).const_mul 2)
  have h1 : ‖bandVec K a b z - bandVec K a b w‖ ^ 2 = ∫ t in Ioo a b, 2 * (1 - overlap K (t⁻¹ • (z - w))) / t := by
    simp only [e]
    rw [integral_sub ((HigherDimLFPP.integrableOn_inv_Ioo ha b).const_mul 2) ((ST.integrableOn_overlap hK ha b z w).const_mul 2), integral_const_mul, integral_const_mul, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ST.inner_bandVec hK ha, ST.inner_bandVec hK ha, ST.inner_bandVec hK ha]
    simp only [sub_self, smul_zero, ST.overlap_zero hK, one_div]
    ring
  have hz : 0 ≤ C * ‖z - w‖ := (integral_nonneg fun _ => sq_nonneg _).trans (hC (z - w))
  obtain ⟨h2, h3⟩ := integral_inv_sq_le ha b
  rw [h1]
  calc ∫ t in Ioo a b, 2 * (1 - overlap K (t⁻¹ • (z - w))) / t ≤ ∫ t in Ioo a b, C * ‖z - w‖ * (t⁻¹ * t⁻¹) := by
        refine setIntegral_mono_on hi (h2.const_mul _) measurableSet_Ioo fun t ht => ?_
        have ht0 : 0 < t := ha.trans ht.1
        rw [ST.two_mul_one_sub_overlap hK, div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_right (hC _) (inv_nonneg.2 ht0.le)).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]; ring
    _ = C * ‖z - w‖ * ∫ t in Ioo a b, t⁻¹ * t⁻¹ := integral_const_mul _ _
    _ ≤ C * ‖z - w‖ * a⁻¹ := mul_le_mul_of_nonneg_left h3 hz
    _ = C * ‖z - w‖ / a := by rw [div_eq_mul_inv]

/-- The chaining constant of a ball of radius `r a`. -/
def chainC (d : ℕ) (L r : ℝ) : ℝ := 20 * √5 * √(L * √(d : ℝ) * ((d + 1) * (2 * r)))

/-- **Oscillation on a ball of radius `r a`** of a continuous version of `H_{a,b}` with increments `≤ L |z - w| / a`. -/
theorem block_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {κ : Space d → ℝ} (hW : IsWhiteNoise P W) {a b : ℝ} (ha : 0 < a) {H : Space d → Ω → ℝ}
    (hH : IsBandVersion P W κ a b H) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ z w : Space d, ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 ≤ L * ‖z - w‖ / a)
    (g : Space d) {r : ℝ} (hr : 0 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ z ∈ closedBall g (r * a), chainC d L r + u < |H z ω - H g ω|} ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (r * L)))) := by
  have := hW.isProbabilityMeasure
  set K : Set (Space d) := closedBall g (r * a) with hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall g _)
  have : Nonempty K := ⟨⟨g, mem_closedBall_self (by positivity)⟩⟩
  set X : K → Ω → ℝ := fun z ω => H z ω - H g ω with hXdef
  have hX : IsGaussianProcess X P := isGaussianProcess_sub hH hW (fun z : K => (z : Space d)) g
  have h0 : ∀ z, ∫ ω, X z ω ∂P = 0 := fun z => integral_sub_eq_zero hH hW z g
  have hc : ∀ ω, Continuous fun z => X z ω := fun ω => ((hH.continuous ω).comp continuous_subtype_val).sub continuous_const
  have hnorm : ∀ z : K, ‖(z : Space d) - g‖ ≤ r * a := fun z => by
    have h : (z : Space d) ∈ closedBall g (r * a) := z.2
    rwa [mem_closedBall, dist_eq_norm] at h
  have hid : 20 * √5 * √(L * √(d : ℝ) / a) * √(((d : ℝ) + 1) * (2 * r * a)) = chainC d L r := by
    unfold chainC
    rw [mul_assoc (20 * √5), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  have hchain : ∀ Y : K → Ω → ℝ, IsGaussianProcess Y P → (∀ z, ∫ ω, Y z ω ∂P = 0) →
      (∀ z w : K, ∫ ω, (Y z ω - Y w ω) ^ 2 ∂P = ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2) → ∀ (n : ℕ) (t : Fin (n + 1) → K), ∫ ω, ⨆ i, Y (t i) ω ∂P ≤ chainC d L r := by
    intro Y hY hY0 hYinc n t
    have hdiam : ∀ z w : K, ‖(z : Space d) - w‖ ≤ 2 * r * a := fun z w => by
      calc ‖(z : Space d) - w‖ = ‖((z : Space d) - g) - ((w : Space d) - g)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖(z : Space d) - g‖ + ‖(w : Space d) - g‖ := norm_sub_le _ _
        _ ≤ 2 * r * a := by linarith [hnorm z, hnorm w]
    have h := LQGMetric.SupTail.integral_iSup_family_le hY hY0 (n := n + 1) (d := d) (Nat.succ_pos n) t (fun z => WithLp.ofLp (z : Space d))
      (L := √(L * √(d : ℝ) / a)) (a := 2 * r * a) (Real.sqrt_nonneg _) (fun i j => (norm_ofLp_sub_le _ _).trans (hdiam _ _)) (fun i j => ?_)
    · rwa [hid] at h
    · rw [hYinc, Real.sq_sqrt (by positivity)]
      calc _ ≤ L * ‖((t i : K) : Space d) - (t j : K)‖ / a := hL _ _
        _ ≤ L * (√(d : ℝ) * ‖WithLp.ofLp ((t i : K) : Space d) - WithLp.ofLp ((t j : K) : Space d)‖) / a := by gcongr; exact norm_sub_le_sqrt_mul _ _
        _ = _ := by ring
  have hXinc : ∀ z w : K, ∫ ω, (X z ω - X w ω) ^ 2 ∂P = ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 := fun z w => by
    simp only [hXdef, sub_sub_sub_cancel_right]
    exact integral_sub_sq hH hW z w
  have hnX : IsGaussianProcess (fun z ω => -X z ω) P := LQGMetric.SupTail.isGaussianProcess_neg hX
  have hnX0 : ∀ z, ∫ ω, -X z ω ∂P = 0 := fun z => by rw [integral_neg, h0, neg_zero]
  have hnXinc : ∀ z w : K, ∫ ω, (-X z ω - -X w ω) ^ 2 ∂P = ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 := fun z w => by
    have e : ∀ ω, (-X z ω - -X w ω) ^ 2 = (X z ω - X w ω) ^ 2 := fun ω => by ring
    simp_rw [e]
    exact hXinc z w
  obtain ⟨hint, hM⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hX hc (hchain X hX h0 hXinc)
  obtain ⟨hint', hM'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hnX (fun ω => (hc ω).neg) (hchain _ hnX hnX0 hnXinc)
  have hvar : ∀ z : K, Var[X z; P] ≤ √(r * L) ^ 2 := fun z => by
    rw [show X z = fun ω => H z ω - H g ω from rfl, variance_sub_eq hH hW, Real.sq_sqrt (by positivity)]
    refine (hL z g).trans ?_
    calc L * ‖(z : Space d) - g‖ / a ≤ L * (r * a) / a := by gcongr; exact hnorm z
      _ = r * L := by field_simp
  have htail := LQGMetric.SupTail.tail_iSup_abs_le hX h0 hc hint hint' hM hM' hvar hu
  have hsub : {ω | ∃ z ∈ K, chainC d L r + u < |H z ω - H g ω|} ⊆ {ω | chainC d L r + u ≤ ⨆ z, |X z ω|} := by
    rintro ω ⟨z, hz, hlt⟩
    have hb : BddAbove (range fun z : K => |X z ω|) := (isCompact_range (continuous_abs.comp (hc ω))).bddAbove
    exact hlt.le.trans (le_ciSup (f := fun z : K => |X z ω|) hb ⟨z, hz⟩)
  calc P {ω | ∃ z ∈ K, chainC d L r + u < |H z ω - H g ω|} ≤ P {ω | chainC d L r + u ≤ ⨆ z, |X z ω|} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | chainC d L r + u ≤ ⨆ z, |X z ω|}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (r * L)))) := by
        refine ENNReal.ofReal_le_ofReal (htail.trans_eq ?_)
        rw [Real.sq_sqrt (by positivity)]

end ThickPoints.Op
