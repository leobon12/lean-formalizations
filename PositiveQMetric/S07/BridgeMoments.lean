import PositiveQMetric.S07.BridgeGeometry
import PositiveQMetric.S07.IndependentMoments
import PositiveQMetric.S07.BridgeArithmetic
import PositiveQMetric.S07.Inputs
import HigherDimLFPP.Paths.Measurable
import HigherDimLFPP.Exist.Scaling
import HigherDimLQGMetric.DGZ.FunctionalsLaw
import LQGMetric.Papers.DDDF.FieldOscExp

/-!
# Actual coarse/fine moments for deterministic short bridges

SV-07.14, Lemma 7.5 and equation (7.7), paper text lines 1626–1638.
The local fine field is pulled back by the actual similarity `z ↦ x+2⁻ᵏz`.
Its law and independence are obtained from the exact earlier field split.
The normalized point moment premise in the internal assembly lemma is
precisely the conclusion supplied by SV-07.7 for the fixed radial family.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace PositiveQMetric

/-- The coarse supremum on the actual closed local cube. -/
def bridgeLocalSup {d : ℕ} (x : Space d) (A : ℝ) (k : ℕ)
    (g : C(Space d, ℝ)) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box x (A*rscale k), g z

theorem measurable_bridgeLocalSup {d : ℕ} (x : Space d) {A : ℝ} (hA : 0 < A)
    (k : ℕ) : Measurable (bridgeLocalSup x A k : C(Space d, ℝ) → ℝ) := by
  letI : CompactSpace (HigherDimLFPP.Osc.box x (A*rscale k)) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x _)
  letI : Nonempty (HigherDimLFPP.Osc.box x (A*rscale k)) :=
    ⟨⟨x, fun i => by simpa only [sub_self, abs_zero] using (mul_pos hA (rscale_pos k)).le⟩⟩
  exact LQGMetric.DDDF.measurable_iSup_of_continuous
    (fun f => f.continuous.comp continuous_subtype_val)
    (fun z => (continuous_eval_const z.1).measurable)

theorem le_bridgeLocalSup {d : ℕ} {x z : Space d} {A : ℝ} (k : ℕ)
    (g : C(Space d, ℝ)) (hz : z ∈ HigherDimLFPP.Osc.box x (A*rscale k)) :
    g z ≤ bridgeLocalSup x A k g := by
  letI : CompactSpace (HigherDimLFPP.Osc.box x (A*rscale k)) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x _)
  have hbound : BddAbove (range fun z : HigherDimLFPP.Osc.box x (A*rscale k) => g z) :=
    (isCompact_range (g.continuous.comp continuous_subtype_val)).bddAbove
  exact le_ciSup hbound ⟨z, hz⟩

/-- Similarity images of the fixed local open cube lie in the closed
cube on which the coarse Gaussian supremum is estimated. -/
theorem bridge_local_image_subset {d : ℕ} (x : Space d) {L : ℝ} (k : ℕ) :
    (fun z => x+rscale k • z) '' HigherDimLFPP.DGZ.obox (0 : Space d) L ⊆
      HigherDimLFPP.Osc.box x (L*rscale k) := by
  rintro z ⟨w, hw, rfl⟩ i
  simp only [HigherDimLFPP.Osc.box, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_pos (rscale_pos k)]
  have hwi := hw i
  simp only [PiLp.zero_apply, sub_zero] at hwi
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hwi.le (rscale_pos k).le

/-- The local image really contains a piecewise smooth path between the
requested endpoints, before comparison of the ordinary real infima. -/
theorem bridge_local_joined {d : ℕ} (x : Space d) {L : ℝ} (hL : 0 < L)
    (k : ℕ) {v : Space d} (hv : v ∈ HigherDimLFPP.DGZ.obox 0 L) :
    HigherDimLFPP.PcwJoined
      ((fun z => x+rscale k • z) '' HigherDimLFPP.DGZ.obox (0 : Space d) L)
      x (x+rscale k • v) := by
  apply HigherDimLFPP.PcwJoined.of_convex
    ((HigherDimLFPP.DGZ.convex_obox (0 : Space d) L).affine_image
      (AffineMap.const ℝ (Space d) x+rscale k • AffineMap.id ℝ (Space d)))
  · exact ⟨0, fun i => by simpa using hL, by simp⟩
  · exact ⟨v, hv, rfl⟩

/-- The actual fine path distance, with its full local image domain,
scales to the fixed reference geometry. -/
theorem bridge_fine_distance_scaling {d : ℕ} (ξ : ℝ) (x v : Space d)
    (k : ℕ) (L : ℝ) (f : Space d → ℝ) :
    HigherDimLFPP.lfppDistOn ξ f
      ((fun z => x+rscale k • z) '' HigherDimLFPP.DGZ.obox (0 : Space d) L)
      x (x+rscale k • v) = rscale k *
        HigherDimLFPP.lfppDistOn ξ (fun z => f (x+rscale k • z))
          (HigherDimLFPP.DGZ.obox 0 L) 0 v := by
  simpa only [LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero] using
    HigherDimLFPP.lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Space d))
      x (rscale_pos k) ξ f (HigherDimLFPP.DGZ.obox 0 L) 0 v

/-- Pathwise local comparison in SV-07.14, retaining the local internal
fine domain and the exact coarse supremum. -/
theorem bridge_distance_le_actual_product {d : ℕ} {ξ L : ℝ} (hξ : 0 ≤ ξ)
    (hL : 0 < L) (x : Space d) (k : ℕ) {v : Space d}
    (hv : v ∈ HigherDimLFPP.DGZ.obox 0 L)
    {U : Set (Space d)}
    (hVU : (fun z => x+rscale k • z) '' HigherDimLFPP.DGZ.obox (0 : Space d) L ⊆ U)
    (g f : C(Space d, ℝ)) :
    HigherDimLFPP.lfppDistOn ξ (g+f) U x (x+rscale k • v) ≤
      Real.exp (ξ*bridgeLocalSup x L k g) * (rscale k *
        HigherDimLFPP.lfppDistOn ξ (fun z => f (x+rscale k • z))
          (HigherDimLFPP.DGZ.obox 0 L) 0 v) := by
  have h := internal_distance_le_coarse_times_fine hξ g.continuous f.continuous
    hVU (bridge_local_joined x hL k hv)
    (fun z hz => le_bridgeLocalSup k g (bridge_local_image_subset x k hz))
  rw [bridge_fine_distance_scaling] at h
  exact h

/-- The fine normalized distance has the exact retained-cutoff law,
including the translated whole-process scaling in the split input. -/
theorem bridge_normalized_fine_law
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Space d → Ω → ℝ) (hX : ∀ n ω, Continuous (fun z => X n z ω))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P X hX G F)
    (ξ L p b : ℝ) (j k : ℕ) (x v : Space d) :
    IdentDistrib
      (fun ω => (HigherDimLFPP.lfppDistOn ξ
        (fun z => F j k ω (x+rscale k • z))
          (HigherDimLFPP.DGZ.obox 0 L) 0 v / b)^p)
      (fun ω => (HigherDimLFPP.lfppDistOn ξ (fun z => X j z ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v / b)^p) P P := by
  have h := (hSplit.2.2.2 j k x).comp
    (((HigherDimLFPP.measurable_lfppDistOn_continuousMap
      (HigherDimLFPP.DGZ.isOpen_obox (0 : Space d) L) ξ 0 v).div_const b).pow_const p)
  simpa only [rscale, inv_pow, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.coe_comp, Function.comp_def] using h

/-- SV-07.14 internal moment assembly before the deterministic envelope
ratio is inserted. Finiteness of the total-distance moment is proved
from the independent coarse/fine majorant. -/
theorem bridge_normalized_moment_product
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X : ℕ → Space d → Ω → ℝ) (hX : ∀ n ω, Continuous (fun z => X n z ω))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P X hX G F)
    {ξ p L : ℝ} (hξ : 0 ≤ ξ) (hp : 0 < p) (hL : 0 < L)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) (j k : ℕ) (x : Space d)
    {v : Space d} (hv : v ∈ HigherDimLFPP.DGZ.obox 0 L)
    {U : Set (Space d)} (hU : IsOpen U)
    (hVU : (fun z => x+rscale k • z) '' HigherDimLFPP.DGZ.obox (0 : Space d) L ⊆ U)
    (hCoarse : Integrable (fun ω => Real.exp (p*ξ*bridgeLocalSup x L k (G j k ω))) P)
    (hPoint : Integrable (fun ω =>
      (HigherDimLFPP.lfppDistOn ξ (fun z => X j z ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p) P) :
    Integrable (fun ω =>
      (HigherDimLFPP.lfppDistOn ξ (fun z => X (j+k) z ω)
        U x (x+rscale k • v) / B (j+k))^p) P ∧
    (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X (j+k) z ω)
      U x (x+rscale k • v) / B (j+k))^p ∂P) ≤
      (∫ ω, Real.exp (p*ξ*bridgeLocalSup x L k (G j k ω)) ∂P) *
      (rscale k * B j / B (j+k))^p *
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X j z ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p ∂P) := by
  let a : ℝ := rscale k * B j / B (j+k)
  have ha : 0 < a := div_pos (mul_pos (rscale_pos k) (hB j)) (hB (j+k))
  let N : C(Space d, ℝ) → ℝ := fun f =>
    HigherDimLFPP.lfppDistOn ξ (fun z => f (x+rscale k • z))
      (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j
  have hN : Measurable N :=
    (HigherDimLFPP.measurable_lfppDistOn
      (fun f => f.continuous.comp (by fun_prop))
      (fun z => (continuous_eval_const _).measurable)
      (HigherDimLFPP.DGZ.isOpen_obox (0 : Space d) L) ξ 0 v).div_const _
  have hN0 : ∀ f, 0 ≤ N f := fun f =>
    div_nonneg (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) (hB j).le
  let Y : Ω → ℝ := fun ω => Real.exp (ξ*bridgeLocalSup x L k (G j k ω))
  let Z : Ω → ℝ := fun ω => a*N (F j k ω)
  let D : Ω → ℝ := fun ω => HigherDimLFPP.lfppDistOn ξ
    (fun z => X (j+k) z ω) U x (x+rscale k • v) / B (j+k)
  have hYM : Measurable (fun g : C(Space d, ℝ) =>
      Real.exp (ξ*bridgeLocalSup x L k g)) :=
    ((measurable_bridgeLocalSup x hL k).const_mul ξ).exp
  have hYZ : IndepFun Y Z P := (hSplit.2.2.1 j k).comp hYM (hN.const_mul a)
  have hYpow : (fun ω => (Y ω)^p) =
      (fun ω => Real.exp (p*ξ*bridgeLocalSup x L k (G j k ω))) := by
    funext ω
    dsimp [Y]
    rw [← Real.exp_mul]
    congr 1
    ring
  have hLaw := bridge_normalized_fine_law X hX G F hSplit ξ L p (B j) j k x v
  have hNint : Integrable (fun ω => (N (F j k ω))^p) P := hLaw.integrable_iff.mpr hPoint
  have hZpow : (fun ω => (Z ω)^p) =
      (fun ω => a^p * (N (F j k ω))^p) := by
    funext ω
    exact Real.mul_rpow ha.le (hN0 _)
  have hZint : Integrable (fun ω => (Z ω)^p) P := by
    rw [hZpow]
    exact hNint.const_mul _
  have hDmeas : AEMeasurable D P := by
    have hsum : Measurable (fun ω => HigherDimLFPP.lfppDistOn ξ
        (G j k ω+F j k ω) U x (x+rscale k • v) / B (j+k)) :=
      (HigherDimLFPP.measurable_lfppDistOn
        (fun ω => (G j k ω).continuous.add (F j k ω).continuous)
        (fun z => ((continuous_eval_const z).measurable.comp (hSplit.1 j k).1).add
          ((continuous_eval_const z).measurable.comp (hSplit.1 j k).2))
        hU ξ x (x+rscale k • v)).div_const _
    apply hsum.aemeasurable.congr
    filter_upwards [hSplit.2.1 j k] with ω hω
    congr 2
    exact funext fun z => (hω z).symm
  have hbound : ∀ᵐ ω ∂P, D ω ≤ Y ω*Z ω := by
    filter_upwards [hSplit.2.1 j k] with ω hω
    have h := bridge_distance_le_actual_product hξ hL x k hv hVU (G j k ω) (F j k ω)
    have heq : (fun z => X (j+k) z ω) = (G j k ω+F j k ω : C(Space d, ℝ)) :=
      funext hω
    dsimp [D, Y, Z, N, a]
    rw [heq]
    exact (div_le_div_of_nonneg_right h (hB (j+k)).le).trans_eq (by
      field_simp [(hB j).ne', (hB (j+k)).ne'])
  have hprod := independent_product_moment_bound hp hDmeas
    (Filter.Eventually.of_forall fun ω =>
      div_nonneg (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) (hB (j+k)).le)
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun ω => mul_nonneg ha.le (hN0 _)) hYZ
    (by rw [hYpow]; exact hCoarse) hZint hbound
  refine ⟨hprod.1, hprod.2.trans_eq ?_⟩
  rw [hYpow, hZpow, integral_const_mul]
  rw [hLaw.integral_eq]
  ring

/-- Scalar identity preserving the Gaussian coefficient in (7.7). -/
theorem bridge_scaled_product_identity {ξ p Q δ C H K : ℝ}
    (hK : 0 ≤ K) (k : ℕ) :
    (C*pow2 ((p*ξ)^2*k/2)) *
      (K*pow2 (-(ξ*Q-δ)*k))^p * H =
        (C*H*K^p)*pow2 (-(p*(ξ*Q-δ)-p^2*ξ^2/2)*k) := by
  rw [Real.mul_rpow hK (pow2_pos _).le, pow2_rpow]
  have he : pow2 ((p*ξ)^2*k/2)*pow2 (-(ξ*Q-δ)*k*p) =
      pow2 (-(p*(ξ*Q-δ)-p^2*ξ^2/2)*k) := by
    rw [← pow2_add]
    congr 1
    ring
  calc
    _ = C*H*K^p*(pow2 ((p*ξ)^2*k/2)*pow2 (-(ξ*Q-δ)*k*p)) := by ring
    _ = _ := by rw [he]

/-- SV-07.14, the full local scale estimate in (7.7), after the actual
independent fine-field law and the exact Gaussian supremum estimate.
The point-moment premise is internal: the source wrapper supplies it
from SV-07.7 for its fixed radial buffered family. -/
theorem short_bridge_scale_moment
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X : ℕ → Space d → Ω → ℝ) (hX : ∀ n ω, Continuous (fun z => X n z ω))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P X hX G F)
    (hLocal : S02FixedCutoffLocalMomentInput P X G)
    {ξ p Q δ L K H : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hL : 4 < L)
    (hK : 1 ≤ K) (hH : 0 < H)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hratio : ∀ j k : ℕ, B j/B (j+k) ≤ K*pow2 ((1-ξ*Q+δ)*k))
    (hPoint : ∀ j : ℕ, ∀ v : Space d, 1 ≤ ‖v‖ → ‖v‖ ≤ 2 →
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (fun z => X j z ω)
          (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X j z ω)
        (HigherDimLFPP.DGZ.obox 0 L) 0 v / B j)^p ∂P) ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ j k : ℕ, ∀ x v : Space d, 1 ≤ ‖v‖ → ‖v‖ ≤ 2 →
      ∀ U : Set (Space d), IsOpen U →
      ((fun z => x+rscale k • z) '' HigherDimLFPP.DGZ.obox (0 : Space d) L ⊆ U) →
      Integrable (fun ω => (HigherDimLFPP.lfppDistOn ξ (fun z => X (j+k) z ω)
        U x (x+rscale k • v) / B (j+k))^p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => X (j+k) z ω)
        U x (x+rscale k • v) / B (j+k))^p ∂P) ≤
          C*pow2 (-(p*(ξ*Q-δ)-p^2*ξ^2/2)*k) := by
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨Cg, hCg, hCoarse, _⟩ := hLocal (p*ξ) L (mul_pos hp hξ) hL0
  refine ⟨Cg*H*K^p, by positivity, ?_⟩
  intro j k x v hv1 hv2 U hU hVU
  have hv : v ∈ HigherDimLFPP.DGZ.obox 0 L := by
    intro i
    have hi := (PiLp.norm_apply_le v i).trans hv2
    simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using hi.trans_lt (by linarith : (2:ℝ)<L)
  have hpoint := hPoint j v hv1 hv2
  have hc := hCoarse j k x
  have hprod := bridge_normalized_moment_product X hX G F hSplit hξ.le hp hL0
    B hB j k x hv hU hVU (by simpa only [bridgeLocalSup, mul_assoc] using hc.1) hpoint.1
  refine ⟨hprod.1, hprod.2.trans ?_⟩
  have hcoef : rscale k*B j/B (j+k) ≤ K*pow2 (-(ξ*Q-δ)*k) := by
    have h := mul_le_mul_of_nonneg_left (hratio j k) (rscale_pos k).le
    have hr : rscale k = pow2 (-(k:ℝ)) := (pow2_neg_nat k).symm
    calc
      _ ≤ rscale k*(K*pow2 ((1-ξ*Q+δ)*k)) := by simpa only [mul_div_assoc] using h
      _ = _ := by
        rw [hr, mul_left_comm, ← pow2_add]
        congr 2
        ring
  have hcBound : (∫ ω, Real.exp (p*ξ*bridgeLocalSup x L k (G j k ω)) ∂P) ≤
      Cg*pow2 ((p*ξ)^2*k/2) := by simpa only [bridgeLocalSup, pow2, mul_assoc] using hc.2
  have hcoefPow := Real.rpow_le_rpow
    (div_nonneg (mul_nonneg (rscale_pos k).le (hB j).le) (hB (j+k)).le) hcoef hp.le
  have hprodBound := mul_le_mul
    (mul_le_mul hcBound hcoefPow (Real.rpow_nonneg
      (div_nonneg (mul_nonneg (rscale_pos k).le (hB j).le) (hB (j+k)).le) _)
      (by positivity)) hpoint.2
    (integral_nonneg fun ω => Real.rpow_nonneg
      (div_nonneg (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) (hB j).le) _)
    (by positivity)
  exact hprodBound.trans_eq (bridge_scaled_product_identity hK0.le k)

end PositiveQMetric

#print axioms PositiveQMetric.bridge_normalized_moment_product
#print axioms PositiveQMetric.short_bridge_scale_moment
