import SmallParameterAllDim.Frozen.F.Defs.QFace
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import HigherDimLQGMetric.CM.Holder
import HigherDimLQGMetric.CM.Norm
import HigherDimLQGMetric.LogEnergy.CM
import HigherDimLQGMetric.Field.SphereAvgBasic
import HigherDimLQGMetric.LGF.Normalized
import HigherDimLQGMetric.Limits.Median
import LQGMetric.Prob.Median


/-!
# The face minimum of Corollary 8.2: unique median and `q_d < 0` (packet PF-MED)

F = `source/first-order-every-dimension-2026-10-26.pdf`, Corollary 8.2 (p. 20). SV-F's GAP FL1: the
corollary cites [2, Cor 7.1] and needs that the face minimum
`M_d(h) = inf_{x ∈ {x₁ = 0}} ⟨h, μ_[x, x + e₁]⟩` (`FaceMedian.faceMin`; `qFace d` is its lower median
under `normLGFLaw d`) has a unique median, and that `q_d < 0`. This file proves both in every `d ≥ 2`,
porting GaussianLQG's planar `lawM` (`GaussianLQG/Medians/LawM.lean`: `measure_M_mem_Ioo_pos`,
`isMedian_q_and_unique`, `half_lt_measure_M_neg`, `q_neg`) to the cube, with the frame shifts of the
planar proof replaced by HigherDimLQGMetric's Cameron–Martin quasi-invariance
(`HigherDimLQGMetric.map_shiftNorm_ac`, `CM/Holder.lean`) for smooth compactly supported shifts
(`HigherDimLQGMetric.exists_isCMBounded`, `LogEnergy/CM.lean`).

Main results (namespace `SmallParameterAllDim`):
* `faceMin_median_unique`: `M_d` is a.e.-measurable, `P[a < M_d < b] > 0` for all `a < b`,
  `P[M_d = c] = 0` for all `c` (continuous, strictly increasing distribution function), and `q_d` is
  the unique median of its law;
* `faceMedian_neg`: `q_d < 0`;
* `faceMin_law`: the law of `M_d(h)` is the same on every probability space carrying a pinned LGF.
The continuity of the pairing (F's companion target `segPairing_spec`, packet PG-SP) is the named
hypothesis `hspec : FaceMedian.SegPairingSpec`, whose statement is the frozen anchor's word for word,
so `faceMedian_neg segPairing_spec d hd` closes the `qFace d < 0` conjunct of `corollary82_as`.

Route (every `d ≥ 2`):
* Shift direction `F0` (a bump at `-e₁` of radius `1/2`): it vanishes near the cube, so after the
  unit-sphere renormalization (`shiftNorm`) it moves **every** face pairing by the same constant
  `-t m₀`, `m₀ = ∫ F0 dσ > 0`. Quasi-invariance along the countable grid `t ∈ (w/m₀) ℤ` gives
  `P[a < M_d < b] > 0`; along all real `t` it gives no atoms (uncountably many disjoint level sets
  would have positive mass).
* Symmetry `h ↦ -h` (`map_neg_normLGFLaw`, from the uniqueness of the pinned law) with no atom gives
  `P[H(0, e₁) < 0] = 1/2` (here only `≥ 1/2` is used).
* Shift direction `G1` (a bump at `e₁/2` of radius `1/4`): it raises `H(0, e₁)` and leaves
  `H(e₂, e₂ + e₁)` and the sphere average unchanged, so `P[H(0, e₁) > 0 > H(e₂, e₂ + e₁)] > 0`.
  As `M_d ≤ min(H(0, e₁), H(e₂, e₂ + e₁))`, `P[M_d < 0] > 1/2`, hence `q_d < 0`.
* Measurability: `M_d` equals, on the event of `segPairing_spec`, the infimum `faceMinQ` over a
  countable dense subset of the face (continuity of `x ↦ ⟨h, μ_[x, x + e₁]⟩`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Upper (segMeasure)

noncomputable section
namespace SmallParameterAllDim.FaceMedian
variable {d : ℕ}

def segSeq (g : DistRd d) (x y : Rd d) (n : ℕ) : ℝ := ∫ z, g (bumpTest n z) ∂(segMeasure x y)

theorem integrable_bump (g : DistRd d) (n : ℕ) (x y : Rd d) :
    Integrable (fun z => g (bumpTest n z)) (segMeasure x y) :=
  HigherDimLFPP.Upper.integrable_segMeasure (continuous_apply_bumpTest g n) x y

theorem segSeq_add (g k : DistRd d) (x y : Rd d) (n : ℕ) :
    segSeq (g + k) x y n = segSeq g x y n + segSeq k x y n := by
  simp only [segSeq, add_apply]
  exact integral_add (integrable_bump g n x y) (integrable_bump k n x y)

theorem segSeq_neg (g : DistRd d) (x y : Rd d) (n : ℕ) :
    segSeq (-g) x y n = -segSeq g x y n := by
  simp only [segSeq, neg_apply]
  exact integral_neg _

theorem segSeq_addConst (g : DistRd d) (c : ℝ) (x y : Rd d) (n : ℕ) :
    segSeq (addConst g c) x y n = segSeq g x y n + c := by
  simp only [segSeq, addConst_apply, integral_bumpTest, mul_one]
  rw [integral_add (integrable_bump g n x y) (integrable_const c)]
  simp


theorem measurable_segSeq (x y : Rd d) (n : ℕ) :
    Measurable fun g : DistRd d => segSeq g x y n := by
  have hm : Measurable fun q : DistRd d × Rd d => q.1 (bumpTest n q.2) := measurable_apply_bumpTest n
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := segMeasure x y)).measurable

theorem measurable_segPairing (x y : Rd d) : Measurable fun g : DistRd d => segPairing g x y :=
  (StronglyMeasurable.limUnder (l := atTop) fun n =>
    (measurable_segSeq (d := d) x y n).stronglyMeasurable).measurable

theorem segPairing_eq_of_tendsto {g : DistRd d} {x y : Rd d} {a : ℝ}
    (h : Tendsto (segSeq g x y) atTop (𝓝 a)) : segPairing g x y = a :=
  h.limUnder_eq

theorem segSeq_shiftNorm (g : DistRd d) (F : C(Rd d, ℝ)) (x y : Rd d) (n : ℕ) :
    segSeq (shiftNorm g F) x y n =
      segSeq g x y n + segSeq (ofCont F) x y n - ∫ u, F u ∂(unitSphereProb d) := by
  rw [shiftNorm, segSeq_addConst, addFun_def, segSeq_add]
  ring

/-- Mollified pairings of a continuous function vanish when the function vanishes near the
segment. -/
theorem segSeq_ofCont_eq_zero {F : C(Rd d, ℝ)} {x y : Rd d} {n : ℕ}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : Rd d, dist w (x + s • (y - x)) < ((2 : ℝ) ^ n)⁻¹ → F w = 0) :
    segSeq (ofCont F) x y n = 0 := by
  unfold segSeq
  rw [HigherDimLFPP.Upper.segMeasure, integral_map (φ := fun s : ℝ => x + s • (y - x))
    (by fun_prop) (continuous_apply_bumpTest (ofCont F) n).aestronglyMeasurable]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [ofCont_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : dist w (x + s • (y - x)) < ((2 : ℝ) ^ n)⁻¹
  · simp [hF s hs w hw]
  · show bumpTest n (x + s • (y - x)) w * F w = 0
    rw [bumpTest_eq_zero (by rw [← dist_eq_norm]; exact not_lt.1 hw)]
    simp

theorem tendsto_segSeq_ofCont (F : C(Rd d, ℝ)) {M : ℝ} (hM : ∀ y, |F y| ≤ M) (x y : Rd d) :
    Tendsto (segSeq (ofCont F) x y) atTop (𝓝 (∫ z, F z ∂(segMeasure x y))) :=
  tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (integrable_bump _ n x y).aestronglyMeasurable) (integrable_const M)
    (fun n => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_ofCont_bumpTest_le F n (fun y _ => hM y))
    (Eventually.of_forall fun z => tendsto_ofCont_bumpTest F z)

theorem norm_e₁ (hd : 1 ≤ d) : ‖e₁ d‖ = 1 := by
  have : ‖e₁ d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [e₁]
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [e₁, this]
    · simp
  nlinarith [norm_nonneg (e₁ d)]

theorem e₁_apply (i : Fin d) : e₁ d i = if (i : ℕ) = 0 then 1 else 0 := rfl

/-- `e₂ = (0, 1, 0, …, 0)`. -/
def e₂ (d : ℕ) : Rd d := WithLp.toLp 2 (fun i : Fin d => if (i : ℕ) = 1 then (1 : ℝ) else 0)

theorem e₂_apply (i : Fin d) : e₂ d i = if (i : ℕ) = 1 then 1 else 0 := rfl

theorem abs_apply_le_dist (x y : Rd d) (i : Fin d) : |x i - y i| ≤ dist x y := by
  have := PiLp.norm_apply_le (p := 2) (x - y) i
  simpa [dist_eq_norm, Real.norm_eq_abs] using this

/-! ### The face -/

theorem isCompact_cubeFace (a : ℝ) : IsCompact (cubeFace d a) := by
  have hK : IsCompact (WithLp.toLp 2 '' (Set.pi univ fun _ : Fin d => Icc (0 : ℝ) 1) : Set (Rd d)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine hK.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : Rd d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
    have h2 : IsClosed {x : Rd d | ∀ i : Fin d, (i : ℕ) = 0 → x i = a} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const
    exact h1.inter h2
  · intro x hx
    exact ⟨WithLp.ofLp x, fun i _ => hx.1 i, rfl⟩

theorem zero_mem_face : (0 : Rd d) ∈ cubeFace d 0 := by
  refine ⟨fun i => ?_, fun i _ => ?_⟩ <;> simp

theorem e₂_mem_face : e₂ d ∈ cubeFace d 0 := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases h : (i : ℕ) = 1 <;> simp [e₂_apply, h]
  · simp [e₂_apply, hi]

theorem face_coord_zero (hd : 1 ≤ d) {x : Rd d} (hx : x ∈ cubeFace d 0) : x ⟨0, hd⟩ = 0 :=
  hx.2 ⟨0, hd⟩ rfl

theorem face_add_e₁_ne (hd : 1 ≤ d) (x : Rd d) : x ≠ x + e₁ d := by
  intro h
  have := congrArg (fun v : Rd d => v ⟨0, hd⟩) h
  simp [e₁_apply] at this


/-! ### Cameron–Martin directions -/

theorem isCMBounded_smul {F : Rd d → ℝ} {C : ℝ} (hF : IsCMBounded F C) (t : ℝ) :
    IsCMBounded (t • F) (|t| * C) := by
  intro φ
  have e : ∫ x, (t • F) x * φ.1 x = t * ∫ x, F x * φ.1 x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF φ) (abs_nonneg t)

/-- The bump of radius `1/2` at `-e₁`: it vanishes near the cube and charges the unit sphere. -/
def bumpF0 (d : ℕ) : ContDiffBump (-(e₁ d)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def F0 (d : ℕ) : C(Rd d, ℝ) := ⟨bumpF0 d, (bumpF0 d).continuous⟩

theorem F0_apply (w : Rd d) : F0 d w = bumpF0 d w := rfl

theorem F0_eq_zero {w : Rd d} (hw : 1 / 2 ≤ dist w (-(e₁ d))) : F0 d w = 0 := by
  rw [F0_apply]
  have : w ∉ Function.support (bumpF0 d) := by
    rw [(bumpF0 d).support_eq, Metric.mem_ball, not_lt]
    exact hw
  simpa using this

theorem exists_isCMBounded_F0 (hd : 1 ≤ d) : ∃ C : ℝ, IsCMBounded (F0 d) C := by
  obtain ⟨C, -, hC⟩ := exists_isCMBounded hd (F := F0 d) (bumpF0 d).contDiff
    (bumpF0 d).hasCompactSupport
  exact ⟨C, hC⟩

theorem exists_isCMBounded_smul_F0 (hd : 1 ≤ d) (t : ℝ) :
    ∃ C : ℝ, IsCMBounded (⇑(t • F0 d)) C := by
  obtain ⟨C, hC⟩ := exists_isCMBounded_F0 hd
  exact ⟨|t| * C, by simpa [ContinuousMap.coe_smul] using isCMBounded_smul hC t⟩

/-- `F0` vanishes within distance `1/2` of every point with nonnegative first coordinate. -/
theorem F0_eq_zero_near (hd : 1 ≤ d) {z w : Rd d} (hz : 0 ≤ z ⟨0, hd⟩)
    (hw : dist w z < 1 / 2) : F0 d w = 0 := by
  apply F0_eq_zero
  have h1 : 1 ≤ dist z (-(e₁ d)) := by
    have := abs_apply_le_dist z (-(e₁ d)) ⟨0, hd⟩
    have e : z ⟨0, hd⟩ - (-(e₁ d)) ⟨0, hd⟩ = z ⟨0, hd⟩ + 1 := by
      simp [e₁_apply]
    rw [e, abs_of_nonneg (by linarith)] at this
    linarith
  have := dist_triangle z w (-(e₁ d))
  rw [dist_comm z w] at this
  linarith

theorem two_pow_inv_le_half {n : ℕ} (hn : 1 ≤ n) : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)

theorem segSeq_smul_F0_eq_zero (hd : 1 ≤ d) (t : ℝ) {x : Rd d} (hx : x ∈ cubeFace d 0)
    {n : ℕ} (hn : 1 ≤ n) : segSeq (ofCont (t • F0 d)) x (x + e₁ d) n = 0 := by
  refine segSeq_ofCont_eq_zero fun s hs w hw => ?_
  have hz : 0 ≤ (x + s • (x + e₁ d - x)) ⟨0, hd⟩ := by
    have : (x + s • (x + e₁ d - x)) ⟨0, hd⟩ = s := by
      simp [e₁_apply, face_coord_zero hd hx]
    rw [this]; exact hs.1
  have := F0_eq_zero_near hd hz (lt_of_lt_of_le hw (two_pow_inv_le_half hn))
  simp [this]

theorem integral_F0_pos (hd : 1 ≤ d) : 0 < ∫ u, F0 d u ∂(unitSphereProb d) := by
  have := isProbabilityMeasure_unitSphereProb hd
  have hnn : 0 ≤ (⇑(F0 d) : Rd d → ℝ) := fun u => (bumpF0 d).nonneg
  rw [integral_pos_iff_support_of_nonneg hnn
    (integrable_unitSphereProb_of_continuous (F0 d).continuous)]
  have hsupp : Function.support (F0 d) = Metric.ball (-(e₁ d)) (1 / 2) :=
    (bumpF0 d).support_eq
  rw [hsupp]
  unfold unitSphereProb
  rw [Measure.smul_apply, Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet,
    smul_eq_mul]
  refine ENNReal.mul_pos ?_ ?_
  · exact ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  · have hU : IsOpen ((Subtype.val : Metric.sphere (0 : Rd d) 1 → Rd d) ⁻¹'
        Metric.ball (-(e₁ d)) (1 / 2)) := Metric.isOpen_ball.preimage continuous_subtype_val
    have hne : ((Subtype.val : Metric.sphere (0 : Rd d) 1 → Rd d) ⁻¹'
        Metric.ball (-(e₁ d)) (1 / 2)).Nonempty :=
      ⟨⟨-(e₁ d), by simp [norm_e₁ hd]⟩, by simp⟩
    exact (hU.measure_pos ((volume : Measure (Rd d)).toSphere) hne).ne'

/-- The bump of radius `1/4` at `e₁/2`: it charges the segment `[0, e₁]` only. -/
def bumpG1 (d : ℕ) : ContDiffBump ((1 / 2 : ℝ) • e₁ d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

def G1 (d : ℕ) : C(Rd d, ℝ) := ⟨bumpG1 d, (bumpG1 d).continuous⟩

theorem G1_apply (w : Rd d) : G1 d w = bumpG1 d w := rfl

theorem G1_eq_zero {w : Rd d} (hw : 1 / 4 ≤ dist w ((1 / 2 : ℝ) • e₁ d)) : G1 d w = 0 := by
  rw [G1_apply]
  have : w ∉ Function.support (bumpG1 d) := by
    rw [(bumpG1 d).support_eq, Metric.mem_ball, not_lt]
    exact hw
  simpa using this

theorem exists_isCMBounded_smul_G1 (hd : 1 ≤ d) (t : ℝ) :
    ∃ C : ℝ, IsCMBounded (⇑(t • G1 d)) C := by
  obtain ⟨C, -, hC⟩ := exists_isCMBounded hd (F := G1 d) (bumpG1 d).contDiff
    (bumpG1 d).hasCompactSupport
  exact ⟨|t| * C, by simpa [ContinuousMap.coe_smul] using isCMBounded_smul hC t⟩

theorem integral_G1_sphere (hd : 1 ≤ d) : ∫ u, G1 d u ∂(unitSphereProb d) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
  apply G1_eq_zero
  have h1 : ‖(1 / 2 : ℝ) • e₁ d‖ = 1 / 2 := by rw [norm_smul, norm_e₁ hd]; norm_num
  have := norm_sub_norm_le u ((1 / 2 : ℝ) • e₁ d)
  rw [dist_eq_norm]
  linarith

theorem segSeq_smul_G1_eq_zero (hd : 2 ≤ d) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    segSeq (ofCont (t • G1 d)) (e₂ d) (e₂ d + e₁ d) n = 0 := by
  refine segSeq_ofCont_eq_zero fun s hs w hw => ?_
  set z := e₂ d + s • (e₂ d + e₁ d - e₂ d)
  have h1 : 1 ≤ dist z ((1 / 2 : ℝ) • e₁ d) := by
    have := abs_apply_le_dist z ((1 / 2 : ℝ) • e₁ d) ⟨1, hd⟩
    have e : z ⟨1, hd⟩ - ((1 / 2 : ℝ) • e₁ d) ⟨1, hd⟩ = 1 := by
      simp [z, e₁_apply, e₂_apply]
    rw [e, abs_one] at this
    exact this
  have hG : G1 d w = 0 := by
    apply G1_eq_zero
    have := dist_triangle z w ((1 / 2 : ℝ) • e₁ d)
    rw [dist_comm z w] at this
    have := two_pow_inv_le_half hn
    linarith
  simp [hG]

theorem integral_G1_seg_pos (hd : 1 ≤ d) : 0 < ∫ z, G1 d z ∂(segMeasure 0 (e₁ d)) := by
  rw [HigherDimLFPP.Upper.segMeasure, integral_map (φ := fun s : ℝ => (0 : Rd d) + s • (e₁ d - 0))
    (by fun_prop) (G1 d).continuous.aestronglyMeasurable]
  have hnn : ∀ s : ℝ, 0 ≤ G1 d ((0 : Rd d) + s • (e₁ d - 0)) := fun s => (bumpG1 d).nonneg
  have hint : IntegrableOn (fun s : ℝ => G1 d ((0 : Rd d) + s • (e₁ d - 0))) (Icc 0 1) :=
    ((G1 d).continuous.comp (by fun_prop)).integrableOn_Icc
  calc (0 : ℝ) < 1 / 4 := by norm_num
    _ = ∫ s in Icc (3 / 8 : ℝ) (5 / 8), (1 : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc]
        norm_num
    _ = ∫ s in Icc (3 / 8 : ℝ) (5 / 8), G1 d ((0 : Rd d) + s • (e₁ d - 0)) := by
        refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        symm
        rw [G1_apply]
        apply (bumpG1 d).one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_eq_norm]
        have e : (0 : Rd d) + s • (e₁ d - 0) - (1 / 2 : ℝ) • e₁ d = (s - 1 / 2) • e₁ d := by
          simp [sub_smul]
        rw [e, norm_smul, norm_e₁ hd, mul_one, Real.norm_eq_abs, abs_le]
        show -(1 / 8) ≤ s - 1 / 2 ∧ s - 1 / 2 ≤ 1 / 8
        constructor <;> linarith [hs.1, hs.2]
    _ ≤ ∫ s in Icc (0 : ℝ) 1, G1 d ((0 : Rd d) + s • (e₁ d - 0)) :=
        setIntegral_mono_set hint (Eventually.of_forall hnn)
          (Icc_subset_Icc (by norm_num) (by norm_num)).eventuallyLE


/-! ### The face minimum and its countable version -/

/-- `M_d(h) = inf_{x ∈ {x₁ = 0}} ⟨h, μ_[x, x + e₁]⟩`, the random variable whose lower median is
`qFace d`. -/
def faceMin (d : ℕ) (g : DistRd d) : ℝ :=
  ⨅ x : cubeFace d 0, segPairing g (x : Rd d) ((x : Rd d) + e₁ d)

theorem qFace_eq_lowerMedian_faceMin (d : ℕ) :
    qFace d = LQGMetric.lowerMedian (normLGFLaw d) (faceMin d) := rfl

theorem exists_faceDense (d : ℕ) : ∃ s : Set (cubeFace d 0), s.Countable ∧ Dense s :=
  TopologicalSpace.exists_countable_dense (cubeFace d 0)

/-- A countable dense subset of the face. -/
def faceDense (d : ℕ) : Set (cubeFace d 0) := (exists_faceDense d).choose

theorem faceDense_countable (d : ℕ) : (faceDense d).Countable := (exists_faceDense d).choose_spec.1

theorem faceDense_dense (d : ℕ) : Dense (faceDense d) := (exists_faceDense d).choose_spec.2

instance (d : ℕ) : Countable (faceDense d) := (faceDense_countable d).to_subtype

instance (d : ℕ) : Nonempty (cubeFace d 0) := ⟨⟨0, zero_mem_face⟩⟩

instance (d : ℕ) : Nonempty (faceDense d) := (faceDense_dense d).nonempty.to_subtype

/-- The infimum over the countable dense subset (a measurable function). -/
def faceMinQ (d : ℕ) (g : DistRd d) : ℝ :=
  ⨅ x : faceDense d, segPairing g (x.1 : Rd d) ((x.1 : Rd d) + e₁ d)

theorem measurable_faceMinQ (d : ℕ) : Measurable (faceMinQ d) := by
  have h : ∀ x : faceDense d,
      Measurable fun g : DistRd d => segPairing g (x.1 : Rd d) ((x.1 : Rd d) + e₁ d) :=
    fun x => measurable_segPairing _ _
  exact Measurable.iInf h

/-- The good event of `segPairing_spec`. -/
def Good (d : ℕ) (g : DistRd d) : Prop :=
  Continuous (fun p : Rd d × Rd d => segLenPairing g p.1 p.2) ∧
    ∀ x y : Rd d, x ≠ y → Tendsto (segSeq g x y) atTop (𝓝 (segPairing g x y))

theorem continuous_facePairing (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) :
    Continuous fun x : Rd d => segPairing g x (x + e₁ d) := by
  have e : (fun x : Rd d => segPairing g x (x + e₁ d)) =
      fun x => segLenPairing g x (x + e₁ d) := by
    funext x
    rw [segLenPairing, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_e₁ hd, one_mul]
  rw [e]
  have hc : Continuous fun x : Rd d => (x, x + e₁ d) := by fun_prop
  have h1 : Continuous (fun p : Rd d × Rd d => segLenPairing g p.1 p.2) := hg.1
  have h2 := h1.comp hc
  exact h2

theorem bddBelow_face (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) :
    BddBelow (range fun x : cubeFace d 0 => segPairing g (x : Rd d) ((x : Rd d) + e₁ d)) := by
  have h := ((isCompact_cubeFace (d := d) 0).image (continuous_facePairing hd hg)).bddBelow
  rw [image_eq_range] at h
  beta_reduce at h
  exact h

theorem bddBelow_faceDense (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) :
    BddBelow (range fun x : faceDense d => segPairing g (x.1 : Rd d) ((x.1 : Rd d) + e₁ d)) := by
  refine (bddBelow_face hd hg).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, rfl⟩

theorem faceMin_le (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) {x : Rd d}
    (hx : x ∈ cubeFace d 0) : faceMin d g ≤ segPairing g x (x + e₁ d) :=
  ciInf_le (bddBelow_face hd hg) ⟨x, hx⟩

theorem faceMin_eq_faceMinQ (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) :
    faceMin d g = faceMinQ d g := by
  apply le_antisymm
  · exact le_ciInf fun x => ciInf_le (bddBelow_face hd hg) x.1
  · refine le_ciInf fun x => ?_
    by_contra hlt
    push Not at hlt
    set f : cubeFace d 0 → ℝ := fun y => segPairing g (y : Rd d) ((y : Rd d) + e₁ d)
    have hf : Continuous f := (continuous_facePairing hd hg).comp continuous_subtype_val
    have hU : IsOpen {y : cubeFace d 0 | f y < faceMinQ d g} :=
      isOpen_lt hf continuous_const
    obtain ⟨y, hyD, hyU⟩ := (faceDense_dense d).exists_mem_open hU ⟨x, hlt⟩
    have := ciInf_le (bddBelow_faceDense hd hg) ⟨y, hyD⟩
    exact absurd hyU (not_lt.2 this)

theorem ciInf_sub_const {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hf : BddBelow (range f)) (c : ℝ) :
    ⨅ i, (f i - c) = (⨅ i, f i) - c := by
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    refine le_ciInf fun i => ?_
    have hb : BddBelow (range fun i => f i - c) := by
      obtain ⟨m, hm⟩ := hf
      exact ⟨m - c, by rintro _ ⟨i, rfl⟩; exact sub_le_sub_right (hm ⟨i, rfl⟩) c⟩
    linarith [ciInf_le hb i]
  · exact le_ciInf fun i => sub_le_sub_right (ciInf_le hf i) c

/-! ### Shifts along the two directions -/

/-- Shifting by `t F0` moves every face pairing by `-t m₀`. -/
theorem segPairing_shift_F0 (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) (t : ℝ) {x : Rd d}
    (hx : x ∈ cubeFace d 0) :
    segPairing (shiftNorm g (t • F0 d)) x (x + e₁ d) =
      segPairing g x (x + e₁ d) - t * ∫ u, F0 d u ∂(unitSphereProb d) := by
  apply segPairing_eq_of_tendsto
  have hlim := hg.2 x (x + e₁ d) (face_add_e₁_ne hd x)
  have hI : ∫ u, (t • F0 d) u ∂(unitSphereProb d) = t * ∫ u, F0 d u ∂(unitSphereProb d) := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact integral_const_mul _ _
  refine (hlim.sub_const (t * ∫ u, F0 d u ∂(unitSphereProb d))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [segSeq_shiftNorm, segSeq_smul_F0_eq_zero hd t hx hn, hI, add_zero]

theorem faceMinQ_shift_F0 (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) (t : ℝ) :
    faceMinQ d (shiftNorm g (t • F0 d)) =
      faceMinQ d g - t * ∫ u, F0 d u ∂(unitSphereProb d) := by
  unfold faceMinQ
  rw [← ciInf_sub_const (bddBelow_faceDense hd hg)]
  congr 1
  funext x
  exact segPairing_shift_F0 hd hg t x.1.2

/-- Shifting by `t G1` moves `H(0, e₁)` by `t A` and leaves `H(e₂, e₂ + e₁)` unchanged. -/
theorem segPairing_shift_G1_zero (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) (t : ℝ) :
    segPairing (shiftNorm g (t • G1 d)) 0 (e₁ d) =
      segPairing g 0 (e₁ d) + t * ∫ z, G1 d z ∂(segMeasure 0 (e₁ d)) := by
  apply segPairing_eq_of_tendsto
  have hlim := hg.2 0 (e₁ d) (by simpa using face_add_e₁_ne hd (0 : Rd d))
  have hI : ∫ u, (t • G1 d) u ∂(unitSphereProb d) = 0 := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_G1_sphere hd, mul_zero]
  have hM : ∀ y, |(t • G1 d) y| ≤ |t| := by
    intro y
    simp only [ContinuousMap.smul_apply, smul_eq_mul, abs_mul]
    have h0 := (bumpG1 d).nonneg (x := y)
    have h1 := (bumpG1 d).le_one (x := y)
    rw [G1_apply, abs_of_nonneg h0]
    nlinarith [abs_nonneg t]
  have hS := tendsto_segSeq_ofCont (t • G1 d) hM 0 (e₁ d)
  have hS' : ∫ z, (t • G1 d) z ∂(segMeasure 0 (e₁ d)) = t * ∫ z, G1 d z ∂(segMeasure 0 (e₁ d)) := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact integral_const_mul _ _
  rw [hS'] at hS
  refine (hlim.add hS).congr' (Eventually.of_forall fun n => ?_)
  rw [segSeq_shiftNorm, hI, sub_zero]

theorem segPairing_shift_G1_e₂ (hd : 2 ≤ d) {g : DistRd d} (hg : Good d g) (t : ℝ) :
    segPairing (shiftNorm g (t • G1 d)) (e₂ d) (e₂ d + e₁ d) = segPairing g (e₂ d) (e₂ d + e₁ d) := by
  apply segPairing_eq_of_tendsto
  have hlim := hg.2 (e₂ d) (e₂ d + e₁ d) (face_add_e₁_ne (by omega) (e₂ d))
  have hI : ∫ u, (t • G1 d) u ∂(unitSphereProb d) = 0 := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_G1_sphere (by omega), mul_zero]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [segSeq_shiftNorm, segSeq_smul_G1_eq_zero hd t hn, hI]
  ring


/-! ### Quasi-invariance on the canonical space -/

/-- The statement of F's companion target `segPairing_spec` (frozen anchor
`SmallParameterAllDim/Frozen/F/SegPairingSpec.lean`), used here as a named hypothesis. -/
def SegPairingSpec : Prop :=
    ∀ d : ℕ, 2 ≤ d →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P →
      (∀ᵐ ω ∂P, Continuous (fun p : Rd d × Rd d => segLenPairing (h ω) p.1 p.2) ∧
        ∀ x y : Rd d, x ≠ y →
          Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure x y)) atTop
            (𝓝 (segPairing (h ω) x y))) ∧
      ∀ x y : Rd d, x ≠ y →
        Tendsto (fun n : ℕ => eLpNorm (fun ω => (∫ z, h ω (bumpTest n z)
            ∂(HigherDimLFPP.Upper.segMeasure x y)) - segPairing (h ω) x y) 2 P) atTop (𝓝 0)

theorem prob_normLGFLaw (hd : 2 ≤ d) : IsProbabilityMeasure (normLGFLaw d) :=
  (normLGFLaw_spec d hd).1

theorem isNormalized_id (hd : 2 ≤ d) : IsNormalizedLGF id (normLGFLaw d) :=
  (normLGFLaw_spec d hd).2.1

theorem ae_good (hspec : SegPairingSpec) (hd : 2 ≤ d) : ∀ᵐ g ∂(normLGFLaw d), Good d g := by
  have := prob_normLGFLaw hd
  filter_upwards [(hspec d hd (normLGFLaw d) id (isNormalized_id hd)).1] with g hg
  exact hg

theorem measurable_shiftNorm (F : C(Rd d, ℝ)) : Measurable fun g : DistRd d => shiftNorm g F :=
  (measurable_addConst_left _).comp (measurable_addFun_left F)

theorem pos_of_shift (hd : 2 ≤ d) (F : C(Rd d, ℝ)) {C : ℝ} (hF : IsCMBounded F C)
    {S : Set (DistRd d)} (hS : MeasurableSet S)
    (h : 0 < normLGFLaw d ((fun g => shiftNorm g F) ⁻¹' S)) : 0 < normLGFLaw d S := by
  have := prob_normLGFLaw hd
  have hac := (map_shiftNorm_ac hd (isNormalized_id hd) F hF).1
  simp only [id] at hac
  rw [Measure.map_id] at hac
  rw [pos_iff_ne_zero] at h ⊢
  intro h0
  apply h
  have := hac h0
  rwa [Measure.map_apply (measurable_shiftNorm F) hS] at this

theorem shift_pos_of_pos (hd : 2 ≤ d) (F : C(Rd d, ℝ)) {C : ℝ} (hF : IsCMBounded F C)
    {S : Set (DistRd d)} (hS : MeasurableSet S) (h : 0 < normLGFLaw d S) :
    0 < normLGFLaw d ((fun g => shiftNorm g F) ⁻¹' S) := by
  have := prob_normLGFLaw hd
  have hac := (map_shiftNorm_ac hd (isNormalized_id hd) F hF).2
  simp only [id] at hac
  rw [Measure.map_id] at hac
  rw [pos_iff_ne_zero] at h ⊢
  intro h0
  apply h
  apply hac
  rwa [Measure.map_apply (measurable_shiftNorm F) hS]

theorem pos_of_shift_iUnion (hd : 2 ≤ d) (F : C(Rd d, ℝ))
    (hF : ∀ t : ℝ, ∃ C : ℝ, IsCMBounded (⇑(t • F)) C) {ι : Type*} [Countable ι] (ts : ι → ℝ)
    {S : Set (DistRd d)} (hS : MeasurableSet S)
    (h : 0 < normLGFLaw d (⋃ k, (fun g => shiftNorm g (ts k • F)) ⁻¹' S)) :
    0 < normLGFLaw d S := by
  by_contra h0
  push Not at h0
  have hz : ∀ k, normLGFLaw d ((fun g => shiftNorm g (ts k • F)) ⁻¹' S) = 0 := by
    intro k
    by_contra hk
    obtain ⟨C, hC⟩ := hF (ts k)
    exact absurd (pos_of_shift hd (ts k • F) hC hS (pos_iff_ne_zero.2 hk)) (not_lt.2 h0)
  rw [measure_iUnion_null hz] at h
  exact lt_irrefl _ h

theorem pos_of_ae_mem (hd : 2 ≤ d) {T : Set (DistRd d)} (hT : ∀ᵐ g ∂(normLGFLaw d), g ∈ T) :
    0 < normLGFLaw d T := by
  have := prob_normLGFLaw hd
  calc (0 : ENNReal) < normLGFLaw d univ := by rw [measure_univ]; exact zero_lt_one
    _ ≤ normLGFLaw d T := measure_mono_ae (hT.mono fun g hg _ => hg)

/-! ### Positivity on intervals and absence of atoms -/

/-- `m₀ = ∫ F0 dσ > 0`. -/
def m0 (d : ℕ) : ℝ := ∫ u, F0 d u ∂(unitSphereProb d)

theorem m0_pos (hd : 1 ≤ d) : 0 < m0 d := integral_F0_pos hd

theorem faceMinQ_Ioo_pos (hspec : SegPairingSpec) (hd : 2 ≤ d) {a b : ℝ} (hab : a < b) :
    0 < normLGFLaw d {g | a < faceMinQ d g ∧ faceMinQ d g < b} := by
  have hd1 : 1 ≤ d := by omega
  have hm := m0_pos hd1
  set w : ℝ := (b - a) / 2 with hw_def
  have hw : 0 < w := by rw [hw_def]; linarith
  have hS : MeasurableSet {g : DistRd d | a < faceMinQ d g ∧ faceMinQ d g < b} :=
    (measurableSet_lt measurable_const (measurable_faceMinQ d)).inter
      (measurableSet_lt (measurable_faceMinQ d) measurable_const)
  refine pos_of_shift_iUnion hd (F0 d) (exists_isCMBounded_smul_F0 hd1)
    (fun k : ℤ => (k : ℝ) * (w / m0 d)) hS (pos_of_ae_mem hd ?_)
  filter_upwards [ae_good hspec hd] with g hg
  rw [mem_iUnion]
  set s := faceMinQ d g
  set u := (s - a) / w
  refine ⟨⌈u⌉ - 1, ?_⟩
  simp only [mem_preimage, mem_ofPred_eq]
  rw [faceMinQ_shift_F0 hd1 hg, show (∫ u, F0 d u ∂(unitSphereProb d)) = m0 d from rfl]
  have e : ((⌈u⌉ - 1 : ℤ) : ℝ) * (w / m0 d) * m0 d = ((⌈u⌉ : ℝ) - 1) * w := by
    push_cast
    field_simp
  change a < s - _ ∧ s - _ < b
  rw [e]
  have h1 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
  have h2 : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
  have hu : u * w = s - a := div_mul_cancel₀ _ hw.ne'
  constructor
  · nlinarith
  · nlinarith

/-- No atoms for any functional that the `F0`-shift moves at unit speed. -/
theorem noAtom_of_shift (hspec : SegPairingSpec) (hd : 2 ≤ d) {X : DistRd d → ℝ}
    (hX : Measurable X)
    (hshift : ∀ g, Good d g → ∀ t : ℝ, X (shiftNorm g (t • F0 d)) = X g - t * m0 d) (c : ℝ) :
    normLGFLaw d {g | X g = c} = 0 := by
  have hd1 : 1 ≤ d := by omega
  have := prob_normLGFLaw hd
  have hm := m0_pos hd1
  by_contra hc
  have hpos := pos_iff_ne_zero.2 hc
  have hall : ∀ v : ℝ, 0 < normLGFLaw d {g | X g = v} := by
    intro v
    obtain ⟨C, hC⟩ := exists_isCMBounded_smul_F0 hd1 ((v - c) / m0 d)
    have h1 := shift_pos_of_pos hd _ hC (measurableSet_eq_fun hX measurable_const) hpos
    refine lt_of_lt_of_le h1 (measure_mono_ae ?_)
    filter_upwards [ae_good hspec hd] with g hg hmem
    simp only [mem_preimage, mem_ofPred_eq] at hmem ⊢
    rw [hshift g hg] at hmem
    have : (v - c) / m0 d * m0 d = v - c := div_mul_cancel₀ _ hm.ne'
    linarith
  have hcount := Measure.countable_meas_level_set_pos (μ := normLGFLaw d) hX
  have hU : {t : ℝ | 0 < normLGFLaw d {a | X a = t}} = univ := eq_univ_of_forall hall
  rw [hU] at hcount
  exact Set.not_countable_univ hcount

theorem faceMinQ_noAtom (hspec : SegPairingSpec) (hd : 2 ≤ d) (c : ℝ) :
    normLGFLaw d {g | faceMinQ d g = c} = 0 :=
  noAtom_of_shift hspec hd (measurable_faceMinQ d)
    (fun g hg t => faceMinQ_shift_F0 (by omega) hg t) c


/-! ### The symmetry `h ↦ -h` -/

theorem measurable_neg_dist : Measurable fun g : DistRd d => -g :=
  measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).neg

theorem isNormalizedLGF_neg (hd : 2 ≤ d) :
    IsNormalizedLGF (fun g : DistRd d => -g) (normLGFLaw d) := by
  have := prob_normLGFLaw hd
  have hh := isNormalized_id (d := d) hd
  refine ⟨⟨measurable_neg_dist, ?_, fun φ => ?_, fun φ ψ => ?_⟩, ?_⟩
  · have hG := hh.1.gaussian.smul (fun _ => (-1 : ℝ))
    refine hG.congr fun φ => Eventually.of_forall fun g => ?_
    simp [neg_apply]
  · have := hh.1.centered φ
    simp only [neg_apply, integral_neg, id] at this ⊢
    rw [this, neg_zero]
  · have := hh.1.covariance_eq φ ψ
    simp only [id] at this
    simp only [neg_apply]
    rw [ProbabilityTheory.covariance_fun_neg_left, ProbabilityTheory.covariance_fun_neg_right, neg_neg]
    exact this
  · have hconv : ∀ᵐ g ∂(normLGFLaw d), (id g : DistRd d) ∈ convSet d :=
      hh.1.ae_exists_tendsto_sphereAvgSeq hd (by norm_num) 0
    filter_upwards [hconv, hh.2] with g hc h0
    simp only [id] at hc h0
    have ht := (tendsto_sphereAvgSeq_sphereAvg hc).neg
    have e : sphereAvgSeq (-g) 1 0 = fun n => -sphereAvgSeq g 1 0 n :=
      funext fun n => sphereAvgSeq_neg g 1 0 n
    rw [← e] at ht
    rw [sphereAvg_eq_of_tendsto ht, h0, neg_zero]

theorem map_neg_normLGFLaw (hd : 2 ≤ d) :
    (normLGFLaw d).map (fun g : DistRd d => -g) = normLGFLaw d := by
  have := prob_normLGFLaw hd
  exact (normLGFLaw_spec d hd).2.2 _ inferInstance (isNormalizedLGF_neg hd).map_id

/-! ### The two pairings `H(0, e₁)` and `H(e₂, e₂ + e₁)` -/

/-- `H_d = ⟨h, μ_[0, e₁]⟩`. -/
def H0 (d : ℕ) (g : DistRd d) : ℝ := segPairing g 0 (e₁ d)

/-- `⟨h, μ_[e₂, e₂ + e₁]⟩`. -/
def H2 (d : ℕ) (g : DistRd d) : ℝ := segPairing g (e₂ d) (e₂ d + e₁ d)

theorem measurable_H0 : Measurable (H0 d) := measurable_segPairing _ _

theorem measurable_H2 : Measurable (H2 d) := measurable_segPairing _ _

theorem zero_ne_e₁ (hd : 1 ≤ d) : (0 : Rd d) ≠ e₁ d := by
  simpa using face_add_e₁_ne hd (0 : Rd d)

theorem H0_shift_F0 (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) (t : ℝ) :
    H0 d (shiftNorm g (t • F0 d)) = H0 d g - t * m0 d := by
  have := segPairing_shift_F0 hd hg t (zero_mem_face (d := d))
  simpa [H0, m0] using this

theorem H2_shift_F0 (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) (t : ℝ) :
    H2 d (shiftNorm g (t • F0 d)) = H2 d g - t * m0 d :=
  segPairing_shift_F0 hd hg t (e₂_mem_face (d := d))

theorem H0_neg (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) : H0 d (-g) = -H0 d g := by
  apply segPairing_eq_of_tendsto
  have := (hg.2 0 (e₁ d) (zero_ne_e₁ hd)).neg
  rw [← funext fun n => segSeq_neg g 0 (e₁ d) n] at this
  exact this

theorem H0_noAtom (hspec : SegPairingSpec) (hd : 2 ≤ d) (c : ℝ) :
    normLGFLaw d {g | H0 d g = c} = 0 :=
  noAtom_of_shift hspec hd measurable_H0 (fun g hg t => H0_shift_F0 (by omega) hg t) c

theorem measure_H0_pos_eq (hspec : SegPairingSpec) (hd : 2 ≤ d) :
    normLGFLaw d {g | 0 < H0 d g} = normLGFLaw d {g | H0 d g < 0} := by
  have hd1 : 1 ≤ d := by omega
  calc normLGFLaw d {g | 0 < H0 d g}
      = ((normLGFLaw d).map fun g : DistRd d => -g) {g | 0 < H0 d g} := by
        rw [map_neg_normLGFLaw hd]
    _ = normLGFLaw d ((fun g : DistRd d => -g) ⁻¹' {g | 0 < H0 d g}) :=
        Measure.map_apply measurable_neg_dist (measurableSet_lt measurable_const measurable_H0)
    _ = normLGFLaw d {g | H0 d g < 0} := by
        refine measure_congr ?_
        filter_upwards [ae_good hspec hd] with g hg
        apply propext
        simp only [mem_preimage, mem_ofPred_eq]
        rw [H0_neg hd1 hg, neg_pos]

theorem half_le_measure_H0_neg (hspec : SegPairingSpec) (hd : 2 ≤ d) :
    (2 : ENNReal)⁻¹ ≤ normLGFLaw d {g | H0 d g < 0} := by
  have := prob_normLGFLaw hd
  set a := normLGFLaw d {g | H0 d g < 0}
  have hle : normLGFLaw d {g | H0 d g < 0}ᶜ ≤ a := by
    calc normLGFLaw d {g | H0 d g < 0}ᶜ ≤ normLGFLaw d ({g | H0 d g = 0} ∪ {g | 0 < H0 d g}) := by
          refine measure_mono fun g hg => ?_
          simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hg
          rcases hg.eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
      _ ≤ normLGFLaw d {g | H0 d g = 0} + normLGFLaw d {g | 0 < H0 d g} := measure_union_le _ _
      _ = a := by rw [H0_noAtom hspec hd 0, zero_add, measure_H0_pos_eq hspec hd]
  have hsum : a + normLGFLaw d {g | H0 d g < 0}ᶜ = 1 := by
    rw [measure_add_measure_compl (measurableSet_lt measurable_H0 measurable_const), measure_univ]
  by_contra hlt
  push Not at hlt
  have h2 : a + normLGFLaw d {g | H0 d g < 0}ᶜ < 2⁻¹ + 2⁻¹ :=
    ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt (hle.trans hlt.le)
  rw [hsum, ENNReal.inv_two_add_inv_two] at h2
  exact lt_irrefl _ h2

/-- `P[H(e₂, e₂ + e₁) < 0] > 0` (an `F0`-shift pushes it below zero). -/
theorem measure_H2_neg_pos (hspec : SegPairingSpec) (hd : 2 ≤ d) :
    0 < normLGFLaw d {g | H2 d g < 0} := by
  have hd1 : 1 ≤ d := by omega
  have hm := m0_pos hd1
  refine pos_of_shift_iUnion hd (F0 d) (exists_isCMBounded_smul_F0 hd1) (fun k : ℕ => (k : ℝ))
    (measurableSet_lt measurable_H2 measurable_const) (pos_of_ae_mem hd ?_)
  filter_upwards [ae_good hspec hd] with g hg
  rw [mem_iUnion]
  obtain ⟨k, hk⟩ := exists_nat_gt (H2 d g / m0 d)
  refine ⟨k, ?_⟩
  simp only [mem_preimage, mem_ofPred_eq]
  rw [H2_shift_F0 hd1 hg]
  have := (div_lt_iff₀ hm).1 hk
  linarith

/-- `P[H(0, e₁) > 0 > H(e₂, e₂ + e₁)] > 0` (a `G1`-shift raises only the first pairing). -/
theorem measure_B_pos (hspec : SegPairingSpec) (hd : 2 ≤ d) :
    0 < normLGFLaw d {g | 0 < H0 d g ∧ H2 d g < 0} := by
  have hd1 : 1 ≤ d := by omega
  have hA := integral_G1_seg_pos hd1
  refine pos_of_shift_iUnion hd (G1 d) (exists_isCMBounded_smul_G1 hd1) (fun k : ℕ => (k : ℝ))
    ((measurableSet_lt measurable_const measurable_H0).inter
      (measurableSet_lt measurable_H2 measurable_const)) ?_
  refine lt_of_lt_of_le (measure_H2_neg_pos hspec hd) (measure_mono_ae ?_)
  filter_upwards [ae_good hspec hd] with g hg hneg
  have hneg' : segPairing g (e₂ d) (e₂ d + e₁ d) < 0 := hneg
  rw [mem_iUnion]
  obtain ⟨k, hk⟩ := exists_nat_gt (-H0 d g / ∫ z, G1 d z ∂(segMeasure 0 (e₁ d)))
  refine ⟨k, ?_⟩
  have e0 := segPairing_shift_G1_zero hd1 hg (k : ℝ)
  have e2 := segPairing_shift_G1_e₂ hd hg (k : ℝ)
  show 0 < segPairing (shiftNorm g ((k : ℝ) • G1 d)) 0 (e₁ d) ∧
    segPairing (shiftNorm g ((k : ℝ) • G1 d)) (e₂ d) (e₂ d + e₁ d) < 0
  rw [e0, e2]
  refine ⟨?_, hneg'⟩
  change -segPairing g 0 (e₁ d) / _ < _ at hk
  have := (div_lt_iff₀ hA).1 hk
  linarith

/-! ### `P[M_d < 0] > 1/2` -/

theorem faceMinQ_le_H0 (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) : faceMinQ d g ≤ H0 d g := by
  rw [← faceMin_eq_faceMinQ hd hg]
  simpa [H0] using faceMin_le hd hg (zero_mem_face (d := d))

theorem faceMinQ_le_H2 (hd : 1 ≤ d) {g : DistRd d} (hg : Good d g) : faceMinQ d g ≤ H2 d g := by
  rw [← faceMin_eq_faceMinQ hd hg]
  exact faceMin_le hd hg (e₂_mem_face (d := d))

theorem half_lt_measure_faceMinQ_neg (hspec : SegPairingSpec) (hd : 2 ≤ d) :
    (2 : ENNReal)⁻¹ < normLGFLaw d {g | faceMinQ d g < 0} := by
  have hd1 : 1 ≤ d := by omega
  set B := {g : DistRd d | 0 < H0 d g ∧ H2 d g < 0}
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_H0).inter
      (measurableSet_lt measurable_H2 measurable_const)
  have hdisj : Disjoint {g : DistRd d | H0 d g < 0} B := by
    rw [Set.disjoint_left]
    intro g h1 h2
    exact absurd h2.1 (not_lt.2 h1.le)
  have hsub : {g : DistRd d | H0 d g < 0} ∪ B ≤ᵐ[normLGFLaw d] {g | faceMinQ d g < 0} := by
    filter_upwards [ae_good hspec hd] with g hg hmem
    rcases hmem with h | h
    · exact lt_of_le_of_lt (faceMinQ_le_H0 hd1 hg) h
    · exact lt_of_le_of_lt (faceMinQ_le_H2 hd1 hg) h.2
  calc (2 : ENNReal)⁻¹ < 2⁻¹ + normLGFLaw d B :=
        ENNReal.lt_add_right (ENNReal.inv_ne_top.2 two_ne_zero) (measure_B_pos hspec hd).ne'
    _ ≤ normLGFLaw d {g | H0 d g < 0} + normLGFLaw d B := by
        gcongr
        exact half_le_measure_H0_neg hspec hd
    _ = normLGFLaw d ({g | H0 d g < 0} ∪ B) := (measure_union hdisj hBm).symm
    _ ≤ normLGFLaw d {g | faceMinQ d g < 0} := measure_mono_ae hsub


theorem faceMin_ae_eq (hspec : SegPairingSpec) (hd : 2 ≤ d) :
    faceMin d =ᵐ[normLGFLaw d] faceMinQ d := by
  filter_upwards [ae_good hspec hd] with g hg using faceMin_eq_faceMinQ (by omega) hg

theorem lowerMedian_congr_ae {μ : Measure (DistRd d)} {X Y : DistRd d → ℝ} (h : X =ᵐ[μ] Y) :
    LQGMetric.lowerMedian μ X = LQGMetric.lowerMedian μ Y := by
  unfold LQGMetric.lowerMedian
  congr 1
  ext m
  simp only [mem_ofPred_eq]
  have hs : {x | X x ≤ m} =ᵐ[μ] {x | Y x ≤ m} := by
    filter_upwards [h] with x hx
    rw [hx]
  rw [measure_congr hs]

end SmallParameterAllDim.FaceMedian

namespace SmallParameterAllDim

open FaceMedian

variable {d : ℕ}

/-- **The face minimum has a unique median** (repair of F's GAP FL1 in Corollary 8.2, first half).
For `d ≥ 2`, `M_d(h) = inf_{x ∈ {x₁ = 0}} ⟨h, μ_[x, x + e₁]⟩` under the pinned law
`normLGFLaw d` is a.e.-measurable, charges every nonempty open interval, has no atoms (its
distribution function is continuous and strictly increasing), and `q_d = qFace d` is a median of
its law and the only one. The continuity of the pairing (F's companion target `segPairing_spec`)
enters as the named hypothesis `hspec`. -/
theorem faceMin_median_unique (hspec : FaceMedian.SegPairingSpec) (d : ℕ) (hd : 2 ≤ d) :
    AEMeasurable (faceMin d) (normLGFLaw d) ∧
    (∀ a b : ℝ, a < b → 0 < normLGFLaw d {g | a < faceMin d g ∧ faceMin d g < b}) ∧
    (∀ c : ℝ, normLGFLaw d {g | faceMin d g = c} = 0) ∧
    LQGMetric.IsMedian ((normLGFLaw d).map (faceMin d)) (qFace d) ∧
    ∀ m : ℝ, LQGMetric.IsMedian ((normLGFLaw d).map (faceMin d)) m → m = qFace d := by
  have := prob_normLGFLaw hd
  have hae := faceMin_ae_eq hspec hd
  have hmeas : AEMeasurable (faceMin d) (normLGFLaw d) :=
    (measurable_faceMinQ d).aemeasurable.congr hae.symm
  have hIoo : ∀ a b : ℝ, a < b → 0 < normLGFLaw d {g | a < faceMin d g ∧ faceMin d g < b} := by
    intro a b hab
    have hs : {g | a < faceMin d g ∧ faceMin d g < b} =ᵐ[normLGFLaw d]
        {g | a < faceMinQ d g ∧ faceMinQ d g < b} := by
      filter_upwards [hae] with g hg
      rw [hg]
    rw [measure_congr hs]
    exact faceMinQ_Ioo_pos hspec hd hab
  have hatom : ∀ c : ℝ, normLGFLaw d {g | faceMin d g = c} = 0 := by
    intro c
    have hs : {g | faceMin d g = c} =ᵐ[normLGFLaw d] {g | faceMinQ d g = c} := by
      filter_upwards [hae] with g hg
      rw [hg]
    rw [measure_congr hs]
    exact faceMinQ_noAtom hspec hd c
  have hq : qFace d = LQGMetric.lowerMedianLaw ((normLGFLaw d).map (faceMin d)) :=
    LQGMetric.lowerMedian_eq_lowerMedianLaw hmeas
  have hU : LQGMetric.lowerMedianLaw ((normLGFLaw d).map (faceMin d)) =
      LQGMetric.upperMedianLaw ((normLGFLaw d).map (faceMin d)) :=
    LQGMetric.lowerMedianLaw_eq_upperMedianLaw_of_noGap fun a b hab _ => by
      rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Ioo]
      exact hIoo a b hab
  refine ⟨hmeas, hIoo, hatom, ?_, fun m hm => ?_⟩
  · rw [hq]
    exact LQGMetric.isMedian_lowerMedianLaw
  · rw [hq]
    exact LQGMetric.IsMedian.eq_of_unique hU hm LQGMetric.isMedian_lowerMedianLaw

/-- **`q_d < 0`** (repair of F's GAP FL1 in Corollary 8.2, second half). For `d ≥ 2` the lower
median `q_d = qFace d` of the face minimum is negative: `P[M_d < 0] > 1/2`, since
`M_d ≤ H(0, e₁)`, `P[H(0, e₁) < 0] = 1/2` (symmetry `h ↦ -h` and no atom), and
`P[H(0, e₁) > 0 > H(e₂, e₂ + e₁)] > 0` (Cameron–Martin shift). -/
theorem faceMedian_neg (hspec : FaceMedian.SegPairingSpec) (d : ℕ) (hd : 2 ≤ d) :
    qFace d < 0 := by
  have := prob_normLGFLaw hd
  rw [qFace_eq_lowerMedian_faceMin, lowerMedian_congr_ae (faceMin_ae_eq hspec hd)]
  set s : ℕ → Set (DistRd d) := fun n => {g | faceMinQ d g ≤ -1 / ((n : ℝ) + 1)}
  have hmono : Monotone s := by
    intro m n hmn g hg
    simp only [s, mem_ofPred_eq] at hg ⊢
    have : -1 / ((m : ℝ) + 1) ≤ -1 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    linarith
  have hU : ⋃ n, s n = {g | faceMinQ d g < 0} := by
    ext g
    simp only [s, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith
    · intro hg
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hg)
      refine ⟨n, ?_⟩
      have : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := by ring
      rw [this]
      linarith
  have ht := tendsto_measure_iUnion_atTop (μ := normLGFLaw d) hmono
  rw [hU] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (half_lt_measure_faceMinQ_neg hspec hd))).exists
  have hle := (l6c_half_le_measure_iff_lowerMedian_le (measurable_faceMinQ d).aemeasurable).1 hn.le
  have hneg : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact lt_of_le_of_lt hle hneg

/-- **The law of the face minimum on any probability space**: for every pinned LGF `h` on any
probability space, `M_d(h)` has the law `(normLGFLaw d).map (faceMin d)`; so the conclusions of
`faceMin_median_unique` hold for `M_d(h)` on every such space. -/
theorem faceMin_law (hspec : FaceMedian.SegPairingSpec) (d : ℕ) (hd : 2 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (hh : IsNormalizedLGF h P) :
    P.map (fun ω => faceMin d (h ω)) = (normLGFLaw d).map (faceMin d) := by
  have hlaw : P.map h = normLGFLaw d := (normLGFLaw_spec d hd).2.2 _ inferInstance hh.map_id
  have hae := faceMin_ae_eq hspec hd
  have haeP : (fun ω => faceMin d (h ω)) =ᵐ[P] fun ω => faceMinQ d (h ω) := by
    rw [← hlaw] at hae
    exact ae_of_ae_map hh.1.measurable.aemeasurable hae
  rw [Measure.map_congr haeP, Measure.map_congr hae]
  rw [← hlaw, Measure.map_map (measurable_faceMinQ d) hh.1.measurable]
  rfl

end SmallParameterAllDim
end
