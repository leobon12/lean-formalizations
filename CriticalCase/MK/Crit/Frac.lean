import CriticalCase.MK.Crit.Trimmed
import CriticalCase.MK.Params.Boundary
import MinkowskiContent.Chaos.Barrier
import MinkowskiContent.Field.MetricScaling
import MinkowskiContent.Coarse.ScalingTilt
import MinkowskiContent.Coarse.Joint
import MinkowskiContent.Filtration.Independence
import MinkowskiContent.Scale.FieldMoments
import MinkowskiContent.Cube.Scaling
import MinkowskiContent.Toll.CubeGeom
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# TT-2, part 1: (7.1)–(7.3), (7.5), (7.6) for the unit cube at criticality (packet TT-2)

Source: MK §7, l. 846–965 (`source/minkowski-content-2026-11-24.txt`); blueprint `blueprint/MK-B.md` §3.6, §3.8;
plan `planning/PACKETS-MK.md` packet TT-2; graph nodes `MK:eq7.1` … `MK:eq7.6#barrier-shells`.

Everything is in Y-units (`height P W γ b t x = b + γ t − X_t(x)`, barrier `b = a/γ`), with `Δ = γ/ξ`, `Q = γ`,
`d = γ²/2`. The unit cube is `C = cube 0 1`; `H = chainHtInf D_X 0 0 0` is the unrestricted skeleton height and
`Z = skelLen D_X 0 0 0` the root skeleton diameter.

Early start (plan rule D-6, ruling CR16): the predecessor headlines KTH-1 (`lintegral_treeHtInfM_rpow_le`),
BAR (`prob_barrier_compl_le`) and GS (`tsum_lintegral_killed_le`) enter as hypotheses (instantiated); TT-1
(`cubeExcess_le_trimmed`, PROVED) and PAR (`one_lt_gamma_div_xi_crit`, PROVED) are used directly.

Main results (namespace `CriticalCase.MK.Crit.TT2`):
* `lintegral_barrier_chainHt_rpow_le` ((7.1)), `measure_le_chainHt_le` ((7.2)),
  `lintegral_skelLen_chainHt_le` ((7.3));
* `ae_chainHtInf_le_transfer` (conditional Weyl scaling, `#conditional-weyl-scaling`);
* `lintegral_vertex_le` (`#conditional-summand-bound`, `#tilt-and-profile`);
* `profile_integral_le_one`, `profile_integral_le_two` (`#profile-integrals`);
* `lintegral_cubeExcess_barrier_le` ((7.5)); `lintegral_cubeExcess_unit_rpow_le` ((7.6)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit.TT2

open MinkowskiContent HigherDimLQGMetric CriticalCase.MK.Crit
open MinkowskiContent.Endgame (cube tripleCube openCube internalCoverNum)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Field (fieldX fineShift coarseC filt)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## Abstract measure-theoretic lemmas -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hölder with an indicator: `∫ 1_A f^a ≤ (∫ f)^a P(A)^{1−a}` (`0 < a < 1`). -/
theorem lintegral_indicator_rpow_le {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {A : Set Ω} (hA : MeasurableSet A)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫⁻ ω, A.indicator (fun ω => f ω ^ a) ω ∂P ≤ (∫⁻ ω, f ω ∂P) ^ a * P A ^ (1 - a) := by
  have hpq := Real.HolderConjugate.inv_one_sub_inv ha0 ha1
  have h1a : 0 < 1 - a := by linarith
  have e : (fun ω => A.indicator (fun ω => f ω ^ a) ω) =
      (fun ω => f ω ^ a) * fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [e]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq (hf.pow_const a)
    ((measurable_const.indicator hA).aemeasurable)).trans (le_of_eq ?_)
  have e1 : ∀ ω, (f ω ^ a) ^ a⁻¹ = f ω := fun ω => by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ha0.ne', ENNReal.rpow_one]
  have e2 : ∀ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ^ (1 - a)⁻¹ = A.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω, ENNReal.zero_rpow_of_pos (inv_pos.2 h1a)]
  have i1 : ∫⁻ ω, ((fun ω => f ω ^ a) ω) ^ a⁻¹ ∂P = ∫⁻ ω, f ω ∂P := lintegral_congr fun ω => e1 ω
  have i2 : ∫⁻ ω, ((fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ω) ^ (1 - a)⁻¹ ∂P = P A := by
    rw [← lintegral_indicator_one hA]
    exact lintegral_congr fun ω => (e2 ω).trans rfl
  rw [i1, i2, one_div, one_div, inv_inv, inv_inv]

/-- A measurable subset of `B` with the same complement measure. -/
theorem exists_measurable_subset_measure_compl (B : Set Ω) :
    ∃ B' : Set Ω, MeasurableSet B' ∧ B' ⊆ B ∧ P B'ᶜ = P Bᶜ := by
  refine ⟨(toMeasurable P Bᶜ)ᶜ, (measurableSet_toMeasurable P _).compl, ?_, ?_⟩
  · intro ω hω
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  · rw [compl_compl, measure_toMeasurable]

/-- Subadditivity of `x ↦ x^p` (`0 ≤ p ≤ 1`) over finite sums in `[0, ∞]`. -/
theorem finset_sum_rpow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)

/-- **Barrier shells** (`#barrier-shells`, abstract form): for increasing measurable events `B j` that exhaust `Ω` up to a
null set and `0 < p < 1`, `∫ X^p ≤ (∫_{B 0} X)^p + Σ_j (∫_{B (j+1)} X)^p P(B j ᶜ)^{1−p}`. -/
theorem lintegral_rpow_le_shells [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    {B : ℕ → Set Ω} (hB : ∀ j, MeasurableSet (B j)) (hcov : P (⋃ j, B j)ᶜ = 0)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫⁻ ω, X ω ^ p ∂P ≤ (∫⁻ ω, (B 0).indicator X ω ∂P) ^ p +
      ∑' j : ℕ, (∫⁻ ω, (B (j + 1)).indicator X ω ∂P) ^ p * P (B j)ᶜ ^ (1 - p) := by
  classical
  -- pointwise decomposition on `⋃ B j`
  have hpt : ∀ᵐ ω ∂P, X ω ^ p ≤ (B 0).indicator (fun ω => X ω ^ p) ω +
      ∑' j : ℕ, (B j)ᶜ.indicator (fun ω => (B (j + 1)).indicator X ω ^ p) ω := by
    have hmem : ∀ᵐ ω ∂P, ω ∈ ⋃ j, B j := by
      rw [ae_iff]; simpa [compl_def] using hcov
    filter_upwards [hmem] with ω hω
    have hex : ∃ j, ω ∈ B j := mem_iUnion.1 hω
    let j₀ := Nat.find hex
    have hj₀ : ω ∈ B j₀ := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
    · rw [indicator_of_mem (h0 ▸ hj₀)]
      exact le_self_add
    · obtain ⟨i, hi⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
      have hnot : ω ∉ B i := Nat.find_min hex (by omega)
      have hin : ω ∈ B (i + 1) := hi ▸ hj₀
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (ENNReal.le_tsum i)
      rw [indicator_of_mem (show ω ∈ (B i)ᶜ from hnot), indicator_of_mem hin]
  calc ∫⁻ ω, X ω ^ p ∂P
      ≤ ∫⁻ ω, ((B 0).indicator (fun ω => X ω ^ p) ω +
          ∑' j : ℕ, (B j)ᶜ.indicator (fun ω => (B (j + 1)).indicator X ω ^ p) ω) ∂P := lintegral_mono_ae hpt
    _ = ∫⁻ ω, (B 0).indicator (fun ω => X ω ^ p) ω ∂P +
          ∑' j : ℕ, ∫⁻ ω, (B j)ᶜ.indicator (fun ω => (B (j + 1)).indicator X ω ^ p) ω ∂P := by
        rw [lintegral_add_left' ((hX.pow_const p).indicator (hB 0)),
          lintegral_tsum fun j => (((hX.indicator (hB (j + 1))).pow_const p).indicator (hB j).compl)]
    _ ≤ (∫⁻ ω, (B 0).indicator X ω ∂P) ^ p +
          ∑' j : ℕ, (∫⁻ ω, (B (j + 1)).indicator X ω ∂P) ^ p * P (B j)ᶜ ^ (1 - p) := by
        gcongr with j
        · -- the shell containing `0`
          have h := lintegral_indicator_rpow_le (hX.indicator (hB 0)) (hB 0) hp0 hp1
          have e : (fun ω => (B 0).indicator (fun ω => (B 0).indicator X ω ^ p) ω) =
              (B 0).indicator (fun ω => X ω ^ p) := by
            funext ω; by_cases hω : ω ∈ B 0 <;> simp [hω]
          rw [e] at h
          refine h.trans ?_
          calc (∫⁻ ω, (B 0).indicator X ω ∂P) ^ p * P (B 0) ^ (1 - p)
              ≤ (∫⁻ ω, (B 0).indicator X ω ∂P) ^ p * 1 := by
                gcongr
                exact ENNReal.rpow_le_one prob_le_one (by linarith)
            _ = _ := mul_one _
        · exact lintegral_indicator_rpow_le (hX.indicator (hB (j + 1))) (hB j).compl hp0 hp1

end Abstract

/-! ## Barrier and goodness (`#unkilled-on-Ea`) -/

section Good

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem div_pow_mem_gen {n j : ℕ} (hjn : j ≤ n) {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 n) :
    (fun i => k i / 2 ^ (n - j)) ∈ Scale.gen d 2 j := by
  rw [Scale.mem_gen] at hk ⊢
  intro i
  refine (Nat.div_lt_iff_lt_mul (by positivity)).2 ?_
  rw [← pow_add, Nat.add_sub_cancel' hjn]
  exact hk i

theorem child_mem_gen {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 n) (e : Fin d → Fin 2) :
    (fun i => 2 * k i + (e i : ℕ)) ∈ Scale.gen d 2 (n + 1) := by
  rw [Scale.mem_gen] at hk ⊢
  intro i
  have h1 := hk i
  have h2 := (e i).isLt
  rw [pow_succ]
  omega

/-- On the barrier event of `cube a 1` every dyadic vertex is good. -/
theorem mem_goodM_of_mem_barrier {γ b : ℝ} {a : Fin d → ℝ} {ω : Ω} (hω : ω ∈ barrier P W γ b (cube a 1))
    {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 n) : ω ∈ goodM P W γ b 2 a n k := by
  intro j hj1 hjn z hz t ht
  have hsub := Scale.subcube_subset (a := a) (s := 1) zero_le_one (div_pow_mem_gen hjn hk)
  have hlog : (0 : ℝ) ≤ ((j : ℝ) - 1) * Real.log 2 :=
    mul_nonneg (by have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
                   linarith) (Real.log_nonneg one_le_two)
  exact hω z (hsub hz) t (hlog.trans ht.1)

theorem skelLenM_two (D : ContMetric d) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) :
    skelLenM D 2 a n k = skelLen D a n k := by
  simp only [skelLenM, skelLen, Nat.cast_ofNat]

/-- `#unkilled-on-Ea`: on the barrier event, the killed tree height is the unrestricted chain height. -/
theorem treeHtM_two_eq_chainHt [NeZero d] {γ b : ℝ} {D : DistRd d → ContMetric d} {a : Fin d → ℝ} {ω : Ω}
    (hω : ω ∈ barrier P W γ b (cube a 1)) :
    ∀ (N n : ℕ) (k : Fin d → ℕ), k ∈ Scale.gen d 2 n →
      treeHtM P W γ b D 2 a N n k ω = chainHt (D (fieldX P W ω)) a N n k
  | 0, n, k, hk => by
    rw [treeHtM, chainHt, indicator_of_mem (mem_goodM_of_mem_barrier hω hk), skelLenM_two]
  | N + 1, n, k, hk => by
    rw [treeHtM, chainHt, indicator_of_mem (mem_goodM_of_mem_barrier hω hk), skelLenM_two]
    congr 1
    exact iSup_congr fun e => treeHtM_two_eq_chainHt hω N (n + 1) _ (child_mem_gen hk e)

theorem treeHtInfM_two_eq_chainHtInf [NeZero d] {γ b : ℝ} {D : DistRd d → ContMetric d} {a : Fin d → ℝ}
    {ω : Ω} (hω : ω ∈ barrier P W γ b (cube a 1)) :
    treeHtInfM P W γ b D 2 a 0 0 ω = chainHtInf (D (fieldX P W ω)) a 0 0 := by
  refine iSup_congr fun N => treeHtM_two_eq_chainHt hω N 0 0 ?_
  rw [Scale.gen_zero]; exact Finset.mem_singleton_self _

/-- The root is always good, so `Z ≤` the killed tree height. -/
theorem skelLen_le_treeHtInfM [NeZero d] {γ b : ℝ} {D : DistRd d → ContMetric d} {a : Fin d → ℝ} (ω : Ω) :
    skelLen (D (fieldX P W ω)) a 0 0 ≤ treeHtInfM P W γ b D 2 a 0 0 ω := by
  have hg : ω ∈ goodM P W γ b 2 a 0 0 := fun j hj1 hjn => absurd (hj1.trans hjn) (by omega)
  refine le_trans (le_of_eq ?_) (le_iSup _ 0)
  rw [treeHtM, indicator_of_mem hg, skelLenM_two]

end Good

/-! ## Borel versions of the tree functionals -/

section Borel

/-- The square `tripleCube` of the dyadic vertex `(n, k)` of the unit cube at `0`. -/
abbrev vTriple (n : ℕ) (k : Fin d → ℕ) : Set (Rd d) :=
  tripleCube (Scale.subCorner 0 1 2 n k) (1 / (2 : ℝ) ^ n)

/-- The skeleton of the dyadic vertex `(n, k)` of the unit cube at `0`. -/
abbrev vSkel (n : ℕ) (k : Fin d → ℕ) : Set (Rd d) :=
  Scale.skeleton 2 (Scale.subCorner 0 1 2 n k) (1 / (2 : ℝ) ^ n)

theorem vSkel_subset_vTriple (n : ℕ) (k : Fin d → ℕ) : vSkel (d := d) n k ⊆ vTriple n k :=
  (Scale.skeleton_subset_cube (by positivity)).trans (Scale.cube_subset_tripleCube (by positivity))

theorem vSkel_nonempty [NeZero d] (n : ℕ) (k : Fin d → ℕ) : (vSkel (d := d) n k).Nonempty := by
  have h0 : (0 : Fin d → ℕ) ∈ Scale.gen d 2 1 := by
    rw [Scale.mem_gen]; intro i; simp
  obtain ⟨x, -, hx⟩ := MinkowskiContent.Toll.child_inter_skeleton_nonempty
    (a := Scale.subCorner 0 1 2 n k) (s := 1 / (2 : ℝ) ^ n) (by positivity) h0
  exact ⟨x, hx⟩

/-- Borel version of `skelLen · 0 n k`. -/
def skelLenB (n : ℕ) (k : Fin d → ℕ) (D₀ : ContMetric d) : ℝ≥0∞ :=
  Coarse.diamInAffB (vTriple n k) (vSkel n k) (D₀, 0, 1)

theorem measurable_skelLenB (n : ℕ) (k : Fin d → ℕ) : Measurable (skelLenB (d := d) n k) :=
  (Coarse.measurable_diamInAffB _ _).comp (measurable_id.prodMk measurable_const)

theorem skelLen_eq_B [NeZero d] {D₀ : ContMetric d} (hD₀ : D₀.IsLength) (n : ℕ) (k : Fin d → ℕ) :
    skelLen D₀ 0 n k = skelLenB n k D₀ := by
  have h := Coarse.diamIn_affine_eq_B hD₀ (Scale.isOpen_tripleCube _ _) (vSkel_subset_vTriple n k)
    (vSkel_nonempty n k) 0 one_ne_zero
  simp only [one_smul, add_zero, image_id'] at h
  exact h

/-- Borel version of `chainHt · 0`. -/
def chainHtB : ℕ → ℕ → (Fin d → ℕ) → ContMetric d → ℝ≥0∞
  | 0, n, k, D₀ => skelLenB n k D₀
  | N + 1, n, k, D₀ => skelLenB n k D₀ + ⨆ e : Fin d → Fin 2, chainHtB N (n + 1) (fun i => 2 * k i + e i) D₀

theorem measurable_chainHtB : ∀ (N n : ℕ) (k : Fin d → ℕ), Measurable (chainHtB (d := d) N n k)
  | 0, n, k => measurable_skelLenB n k
  | N + 1, n, k => (measurable_skelLenB n k).add (Measurable.iSup fun _ => measurable_chainHtB N (n + 1) _)

theorem chainHt_eq_B [NeZero d] {D₀ : ContMetric d} (hD₀ : D₀.IsLength) :
    ∀ (N n : ℕ) (k : Fin d → ℕ), chainHt D₀ 0 N n k = chainHtB N n k D₀
  | 0, n, k => by rw [chainHt, chainHtB, skelLen_eq_B hD₀]
  | N + 1, n, k => by
    rw [chainHt, chainHtB, skelLen_eq_B hD₀]
    congr 1
    exact iSup_congr fun e => chainHt_eq_B hD₀ N (n + 1) _

/-- Borel version of `chainHtInf · 0`. -/
def chainHtInfB (n : ℕ) (k : Fin d → ℕ) (D₀ : ContMetric d) : ℝ≥0∞ := ⨆ N : ℕ, chainHtB N n k D₀

theorem measurable_chainHtInfB (n : ℕ) (k : Fin d → ℕ) : Measurable (chainHtInfB (d := d) n k) :=
  Measurable.iSup fun N => measurable_chainHtB N n k

theorem chainHtInf_eq_B [NeZero d] {D₀ : ContMetric d} (hD₀ : D₀.IsLength) (n : ℕ) (k : Fin d → ℕ) :
    chainHtInf D₀ 0 n k = chainHtInfB n k D₀ :=
  iSup_congr fun N => chainHt_eq_B hD₀ N n k

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem aemeasurable_skelLen (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (n : ℕ)
    (k : Fin d → ℕ) : AEMeasurable (fun ω => skelLen (D (fieldX P W ω)) 0 n k) P :=
  ((measurable_skelLenB n k).comp (hD.measurable.comp (Field.measurable_fieldX hW))).aemeasurable.congr
    ((Field.ae_isLength_fieldX hD hW).mono fun _ hω => (skelLen_eq_B hω n k).symm)

theorem aemeasurable_chainHtInf (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (n : ℕ)
    (k : Fin d → ℕ) : AEMeasurable (fun ω => chainHtInf (D (fieldX P W ω)) 0 n k) P :=
  ((measurable_chainHtInfB n k).comp (hD.measurable.comp (Field.measurable_fieldX hW))).aemeasurable.congr
    ((Field.ae_isLength_fieldX hD hW).mono fun _ hω => (chainHtInf_eq_B hω n k).symm)

end Borel

/-! ## Conditional Weyl scaling (`#conditional-weyl-scaling`) -/

section Transfer

theorem exp_neg_nat_mul_log_two (n : ℕ) : Real.exp (-((n : ℝ) * Real.log 2)) = 1 / (2 : ℝ) ^ n := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]

/-- The affine homeomorphism `u ↦ r u + z`. -/
def affHomeo {r : ℝ} (hr : r ≠ 0) (z : Rd d) : Rd d ≃ₜ Rd d :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addRight z)

theorem coe_affHomeo {r : ℝ} (hr : r ≠ 0) (z : Rd d) : ⇑(affHomeo hr z) = fun u => r • u + z := rfl

theorem toLp_apply' (c : Fin d → ℝ) (i : Fin d) : (WithLp.toLp 2 c : Rd d) i = c i := rfl

/-- Affine images of skeletons. -/
theorem image_affine_skeleton {r : ℝ} (hr : 0 < r) (z : Rd d) (m : ℕ) (a : Fin d → ℝ) (s : ℝ) :
    (fun u : Rd d => r • u + z) '' Scale.skeleton m a s =
      Scale.skeleton m (fun i => r * a i + z i) (r * s) := by
  rw [Scale.skeleton, Scale.skeleton, image_iUnion₂]
  refine iUnion₂_congr fun i _ => ?_
  rw [← coe_affHomeo hr.ne' z, Homeomorph.image_frontier, coe_affHomeo, Cube.image_affine_cube hr]
  congr 2
  · funext l; simp only [Scale.subCorner]; ring
  · ring

/-- The point `c_{n,k}` (lower corner of the dyadic vertex `(n, k)` of the unit cube at `0`). -/
abbrev vPt (n : ℕ) (k : Fin d → ℕ) : Rd d := WithLp.toLp 2 (Scale.subCorner 0 1 2 n k)

/-- The time `t_n = n log 2` of level `n`. -/
abbrev vTime (n : ℕ) : ℝ := (n : ℝ) * Real.log 2

theorem vTime_nonneg (n : ℕ) : 0 ≤ vTime n := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two)

/-- The affine chart `u ↦ 2^{-n} u + c_{n,k}` of the vertex `(n, k)`. -/
abbrev vMap (n : ℕ) (k : Fin d → ℕ) : Rd d → Rd d := fun u => Real.exp (-vTime n) • u + vPt n k

theorem subCorner_vMap (n j : ℕ) (k e : Fin d → ℕ) :
    (fun i => Real.exp (-vTime n) * Scale.subCorner 0 1 2 j e i + (vPt n k : Rd d) i) =
      Scale.subCorner 0 1 2 (n + j) (fun i => 2 ^ j * k i + e i) := by
  funext i
  rw [vTime, exp_neg_nat_mul_log_two, toLp_apply']
  simp only [Scale.subCorner, Pi.zero_apply, zero_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, pow_add]
  field_simp
  ring

theorem side_vMap (n j : ℕ) : Real.exp (-vTime n) * (1 / (2 : ℝ) ^ j) = 1 / (2 : ℝ) ^ (n + j) := by
  rw [vTime, exp_neg_nat_mul_log_two, pow_add]
  field_simp

theorem image_vMap_vTriple (n j : ℕ) (k e : Fin d → ℕ) :
    vMap n k '' vTriple j e = vTriple (n + j) (fun i => 2 ^ j * k i + e i) := by
  rw [vTriple, Cube.image_affine_tripleCube (Real.exp_pos _), subCorner_vMap, side_vMap]

theorem image_vMap_vSkel (n j : ℕ) (k e : Fin d → ℕ) :
    vMap n k '' vSkel j e = vSkel (n + j) (fun i => 2 ^ j * k i + e i) := by
  rw [vSkel, image_affine_skeleton (Real.exp_pos _), subCorner_vMap, side_vMap]

theorem vTriple_subset {j : ℕ} {e : Fin d → ℕ} (he : e ∈ Scale.gen d 2 j) :
    vTriple j e ⊆ tripleCube (0 : Fin d → ℝ) 1 := by
  have h := Scale.tripleCube_subcube_subset (a := (0 : Fin d → ℝ)) (s := 1) zero_le_one (m := 2) two_pos he
  simpa only [Nat.cast_ofNat] using h

/-- The window `[−1, 2]^d ⊇ 3C` of the coarse oscillation. -/
abbrev oscBox (d : ℕ) : Set (Rd d) := cube (fun _ => (-1 : ℝ)) 3

theorem isCompact_oscBox : IsCompact (oscBox d) := Scale.isCompact_cube _ _

theorem tripleCube_subset_oscBox : tripleCube (0 : Fin d → ℝ) 1 ⊆ oscBox d := by
  intro x hx i
  obtain ⟨h1, h2⟩ := hx i
  simp only [Pi.zero_apply, zero_sub] at h1 h2
  constructor <;> linarith

/-- Diameters under a pointwise comparison through a map. -/
theorem diamIn_image_le {D₁ D₂ : ContMetric d} {φ : Rd d → Rd d} {V K : Set (Rd d)} {c : ℝ≥0∞}
    (h : ∀ u ∈ K, ∀ v ∈ K, D₁.internal (φ '' V) (φ u) (φ v) ≤ c * D₂.internal V u v) :
    diamIn D₁ (φ '' V) (φ '' K) ≤ c * diamIn D₂ V K := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact (h u hu v hv).trans (by gcongr; exact Scale.internal_le_diamIn D₂ V hu hv)

/-- **Deterministic transfer** of skeleton diameters and chain heights along the chart of `(n, k)`. -/
theorem chainHt_transfer {D₁ D₂ : ContMetric d} {n : ℕ} {k : Fin d → ℕ} {c : ℝ≥0∞}
    (h : ∀ V ⊆ tripleCube (0 : Fin d → ℝ) 1, IsOpen V → ∀ u v : Rd d,
      D₁.internal (vMap n k '' V) (vMap n k u) (vMap n k v) ≤ c * D₂.internal V u v) :
    ∀ (N j : ℕ) (e : Fin d → ℕ), e ∈ Scale.gen d 2 j →
      chainHt D₁ 0 N (n + j) (fun i => 2 ^ j * k i + e i) ≤ c * chainHt D₂ 0 N j e := by
  have hskel : ∀ (j : ℕ) (e : Fin d → ℕ), e ∈ Scale.gen d 2 j →
      skelLen D₁ 0 (n + j) (fun i => 2 ^ j * k i + e i) ≤ c * skelLen D₂ 0 j e := by
    intro j e he
    have e1 : skelLen D₁ 0 (n + j) (fun i => 2 ^ j * k i + e i) =
        diamIn D₁ (vMap n k '' vTriple j e) (vMap n k '' vSkel j e) := by
      rw [image_vMap_vTriple, image_vMap_vSkel]; rfl
    rw [e1]
    exact diamIn_image_le fun u _ v _ =>
      h _ (vTriple_subset he) (Scale.isOpen_tripleCube _ _) u v
  intro N
  induction N with
  | zero => intro j e he; exact hskel j e he
  | succ N ih =>
    intro j e he
    rw [chainHt, chainHt, mul_add, ENNReal.mul_iSup]
    refine add_le_add (hskel j e he) (iSup_le fun e' => le_iSup_of_le e' ?_)
    have hc : (fun i => 2 * (2 ^ j * k i + e i) + (e' i : ℕ)) =
        fun i => 2 ^ (j + 1) * k i + (2 * e i + (e' i : ℕ)) := by
      funext i; ring
    have := ih (j + 1) _ (child_mem_gen he e')
    rw [hc]
    exact this

theorem chainHtInf_transfer {D₁ D₂ : ContMetric d} {n : ℕ} {k : Fin d → ℕ} {c : ℝ≥0∞}
    (h : ∀ V ⊆ tripleCube (0 : Fin d → ℝ) 1, IsOpen V → ∀ u v : Rd d,
      D₁.internal (vMap n k '' V) (vMap n k u) (vMap n k v) ≤ c * D₂.internal V u v) :
    skelLen D₁ 0 n k ≤ c * skelLen D₂ 0 0 0 ∧ chainHtInf D₁ 0 n k ≤ c * chainHtInf D₂ 0 0 0 := by
  have h0 : (0 : Fin d → ℕ) ∈ Scale.gen d 2 0 := by rw [Scale.gen_zero]; exact Finset.mem_singleton_self _
  have hk : (fun i => 2 ^ 0 * k i + (0 : Fin d → ℕ) i) = k := by funext i; simp
  constructor
  · have := chainHt_transfer h 0 0 0 h0
    rw [hk, add_zero] at this
    simpa only [chainHt] using this
  · rw [chainHtInf, chainHtInf, ENNReal.mul_iSup]
    refine iSup_mono fun N => ?_
    have := chainHt_transfer h N 0 0 h0
    rwa [hk, add_zero] at this

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The conditional Weyl factor `e^{ξ sup_{c + s·[−1,2]^d} X_{t_n}} e^{−ξγ t_n}` of the vertex `(n, k)`. -/
def vLam (P : Measure Ω) (W : WN d → Ω → ℝ) (ξ γ : ℝ) (n : ℕ) (k : Fin d → ℕ) (ω : Ω) : ℝ :=
  Real.exp (ξ * Coarse.winSup (oscBox d) (vPt n k) (Real.exp (-vTime n)) (coarseC P W (vTime n) ω)) *
    Real.exp (-(ξ * γ * vTime n))

omit [NeZero d] in
theorem vLam_pos (n : ℕ) (k : Fin d → ℕ) (ω : Ω) : 0 < vLam P W ξ γ n k ω := by
  unfold vLam; positivity

omit [NeZero d] in
theorem measurable_vLam_filt (hW : IsWhiteNoise P W) (n : ℕ) (k : Fin d → ℕ) :
    Measurable[filt P W (vTime n)] (vLam P W ξ γ n k) := by
  have h := (Coarse.measurable_winSup (isCompact_oscBox (d := d)) (vPt n k) (Real.exp (-vTime n))).comp
    (Field.measurable_coarseC_filt hW (le_refl (vTime n)))
  exact (Real.measurable_exp.comp (measurable_const.mul h)).mul measurable_const

/-- **Conditional Weyl scaling** (`#conditional-weyl-scaling`, MK l. 905–914): a.s., for the vertex `(n, k)`,
`L_v ≤ λ_v Z'` and `H_v ≤ λ_v H'`, with `(Z', H')` the root functionals of the rescaled fine field
`X' = fineShift P W t_n c_{n,k}` and `λ_v = vLam`. -/
theorem ae_transfer (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 ≤ ξ) (hW : IsWhiteNoise P W) (n : ℕ)
    (k : Fin d → ℕ) :
    ∀ᵐ ω ∂P, skelLen (D (fieldX P W ω)) 0 n k ≤
        ENNReal.ofReal (vLam P W ξ γ n k ω) * skelLen (D (fineShift P W (vTime n) (vPt n k) ω)) 0 0 0 ∧
      chainHtInf (D (fieldX P W ω)) 0 n k ≤
        ENNReal.ofReal (vLam P W ξ γ n k ω) * chainHtInf (D (fineShift P W (vTime n) (vPt n k) ω)) 0 0 0 := by
  filter_upwards [Field.ae_internal_scale_recursion hD hW (vTime n) (vPt n k)] with ω hω
  refine chainHtInf_transfer fun V hV hVo u v => ?_
  set f := coarseC P W (vTime n) ω with hf
  have hwin : ∀ y ∈ (fun u => Real.exp (-vTime n) • u + vPt n k) '' V,
      Coarse.winInf (oscBox d) (vPt n k) (Real.exp (-vTime n)) f ≤ bandField P W (vTime n) y ω ∧
        bandField P W (vTime n) y ω ≤ Coarse.winSup (oscBox d) (vPt n k) (Real.exp (-vTime n)) f := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ oscBox d := tripleCube_subset_oscBox (hV hw)
    have e : bandField P W (vTime n) (Real.exp (-vTime n) • w + vPt n k) ω =
        f (vPt n k + Real.exp (-vTime n) • w) := by rw [hf, Field.coarseC_apply, add_comm]
    rw [e]
    exact ⟨Coarse.winInf_le isCompact_oscBox _ _ f hw', Coarse.le_winSup isCompact_oscBox _ _ f hw'⟩
  have h := (hω 0 V hVo (ξ * Coarse.winInf (oscBox d) (vPt n k) (Real.exp (-vTime n)) f)
    (ξ * Coarse.winSup (oscBox d) (vPt n k) (Real.exp (-vTime n)) f)
    (fun y hy => by
      simp only [ContinuousMap.zero_apply, add_zero]
      exact mul_le_mul_of_nonneg_left (hwin y hy).1 hξ)
    (fun y hy => by
      simp only [ContinuousMap.zero_apply, add_zero]
      exact mul_le_mul_of_nonneg_left (hwin y hy).2 hξ) u v).2
  rw [HigherDimLQGMetric.addFun_zero, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  exact h

end Transfer

/-! ## (7.1)–(7.3) -/

section Tails

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(7.1)** (MK l. 847–855): `E[H^q 1_{E_b}] ≤ K e^{(ξq − γ) b}`, from KTH-1's (6.6) at `m = 2`
(`hKT`, one white-noise space) and `#unkilled-on-Ea`. -/
theorem lintegral_barrier_chainHt_rpow_le {q K : ℝ} (hq : 0 ≤ q)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b)))) {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ ω, (barrier P W γ b (cube 0 1)).indicator (fun ω => chainHtInf (D (fieldX P W ω)) 0 0 0 ^ q) ω ∂P ≤
      ENNReal.ofReal (K * Real.exp ((ξ * q - γ) * b)) := by
  have hpt : ∀ ω, (barrier P W γ b (cube 0 1)).indicator (fun ω => chainHtInf (D (fieldX P W ω)) 0 0 0 ^ q) ω ≤
      ENNReal.ofReal (Real.exp (ξ * b * q)) *
        (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q := by
    intro ω
    by_cases hω : ω ∈ barrier P W γ b (cube 0 1)
    · rw [indicator_of_mem hω, treeHtInfM_two_eq_chainHtInf hω, ENNReal.mul_rpow_of_nonneg _ _ hq,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_add]
      have : ξ * b * q + -(ξ * b) * q = 0 := by ring
      rw [this, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem hω]; exact zero_le
  calc ∫⁻ ω, (barrier P W γ b (cube 0 1)).indicator (fun ω => chainHtInf (D (fieldX P W ω)) 0 0 0 ^ q) ω ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * b * q)) *
          (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (ξ * b * q)) *
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (ξ * b * q)) * ENNReal.ofReal (K * Real.exp (-(γ * b))) := by
        gcongr; exact hKT b hb
    _ = ENNReal.ofReal (K * Real.exp ((ξ * q - γ) * b)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- **(7.2)** (MK l. 856–857): `P(H ≥ R) ≤ (C₀ + K) R^{−Δ}` for `R ≥ 1`. -/
theorem measure_le_chainHt_le (hξ : 0 < ξ) {q K C₀ : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    (hHm : AEMeasurable (fun ω => chainHtInf (D (fieldX P W ω)) 0 0 0) P) {R : ℝ} (hR : 1 ≤ R) :
    P {ω | ENNReal.ofReal R ≤ chainHtInf (D (fieldX P W ω)) 0 0 0} ≤
      ENNReal.ofReal ((C₀ + K) * R ^ (-(γ / ξ))) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set b := Real.log R / ξ with hbdef
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg hR) hξ.le
  have hξb : ξ * b = Real.log R := by rw [hbdef]; field_simp
  set H := fun ω => chainHtInf (D (fieldX P W ω)) 0 0 0 with hH
  obtain ⟨B', hB'm, hB'B, hB'P⟩ := exists_measurable_subset_measure_compl (P := P) (barrier P W γ b (cube 0 1))
  have hsub : {ω | ENNReal.ofReal R ≤ H ω} ⊆
      B'ᶜ ∪ {ω | ENNReal.ofReal (R ^ q) ≤ B'.indicator (fun ω => H ω ^ q) ω} := by
    intro ω hω
    by_cases hωB : ω ∈ B'
    · right
      simp only [mem_ofPred_eq, indicator_of_mem hωB]
      rw [← ENNReal.ofReal_rpow_of_nonneg hR0.le hq.le]
      exact ENNReal.rpow_le_rpow hω hq.le
    · exact Or.inl hωB
  have hRq : 0 < R ^ q := Real.rpow_pos_of_pos hR0 q
  have hmark : P {ω | ENNReal.ofReal (R ^ q) ≤ B'.indicator (fun ω => H ω ^ q) ω} ≤
      ENNReal.ofReal (K * Real.exp ((ξ * q - γ) * b)) / ENNReal.ofReal (R ^ q) := by
    refine (meas_ge_le_lintegral_div ((hHm.pow_const q).indicator hB'm)
      (ENNReal.ofReal_pos.2 hRq).ne' ENNReal.ofReal_ne_top).trans ?_
    gcongr
    refine le_trans (lintegral_mono fun ω => ?_) (lintegral_barrier_chainHt_rpow_le hq.le hKT hb)
    by_cases hωB : ω ∈ B'
    · rw [indicator_of_mem hωB, indicator_of_mem (hB'B hωB)]
    · rw [indicator_of_notMem hωB]; exact zero_le
  have e1 : Real.exp (-(γ * b)) = R ^ (-(γ / ξ)) := by
    rw [Real.rpow_def_of_pos hR0, ← hξb]
    congr 1
    field_simp
  have e2 : ENNReal.ofReal (K * Real.exp ((ξ * q - γ) * b)) / ENNReal.ofReal (R ^ q) =
      ENNReal.ofReal (K * R ^ (-(γ / ξ))) := by
    rw [← ENNReal.ofReal_div_of_pos hRq]
    congr 1
    have : Real.exp ((ξ * q - γ) * b) = R ^ q * Real.exp (-(γ * b)) := by
      rw [Real.rpow_def_of_pos hR0, ← hξb, ← Real.exp_add]
      congr 1; ring
    rw [this, e1]
    field_simp
  calc P {ω | ENNReal.ofReal R ≤ H ω}
      ≤ P B'ᶜ + P {ω | ENNReal.ofReal (R ^ q) ≤ B'.indicator (fun ω => H ω ^ q) ω} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C₀ * R ^ (-(γ / ξ))) + ENNReal.ofReal (K * R ^ (-(γ / ξ))) := by
        rw [hB'P]
        exact add_le_add ((hBa b hb).trans_eq (by rw [e1])) (hmark.trans_eq e2)
    _ = ENNReal.ofReal ((C₀ + K) * R ^ (-(γ / ξ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- `E[Z^q] ≤ K` (the root is always good). -/
theorem lintegral_skelLen_rpow_le {q K : ℝ} (hq : 0 ≤ q)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b)))) :
    ∫⁻ ω, skelLen (D (fieldX P W ω)) 0 0 0 ^ q ∂P ≤ ENNReal.ofReal K := by
  have h := hKT 0 le_rfl
  simp only [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, mul_one] at h
  exact le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow (skelLen_le_treeHtInfM (b := 0) ω) hq) h

/-- `min{1, u^{−θ'}} ≤ min{1, u^{−θ}}` for `0 ≤ θ ≤ θ'`, `u > 0`. -/
theorem min_one_rpow_neg_mono {u θ θ' : ℝ} (hu : 0 < u) (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ') :
    min 1 (u ^ (-θ')) ≤ min 1 (u ^ (-θ)) := by
  rcases le_total (1 : ℝ) u with h1 | h1
  · exact min_le_min le_rfl (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  · exact (min_le_left _ _).trans
      (le_min le_rfl (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h1 (by linarith : -θ ≤ 0)))

/-- **(7.3)** (MK l. 858–862): `E[Z 1{H ≥ u}] ≤ C min{1, u^{−θ_q}}`, `θ_q = Δ(1 − 1/q)`, by Hölder with exponents
`q`, `q/(q − 1)` and (7.2); no independence of `Z` and `H`. -/
theorem lintegral_skelLen_chainHt_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 < γ)
    (hξ : 0 < ξ) {q K C₀ : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    {u : ℝ} (hu : 0 < u) :
    ∫⁻ ω, {ω | ENNReal.ofReal u ≤ chainHtInf (D (fieldX P W ω)) 0 0 0}.indicator
        (fun ω => skelLen (D (fieldX P W ω)) 0 0 0) ω ∂P ≤
      ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K) * min 1 (u ^ (-((γ / ξ) * (1 - 1 / q))))) := by
  have hP := hW.isProbabilityMeasure
  have hq0 : 0 < q := zero_lt_one.trans hq
  set Hb : Ω → ℝ≥0∞ := fun ω => chainHtInfB 0 0 (D (fieldX P W ω)) with hHb
  set Zb : Ω → ℝ≥0∞ := fun ω => skelLenB 0 0 (D (fieldX P W ω)) with hZb
  have hmD := hD.measurable.comp (Field.measurable_fieldX hW)
  have hHbm : Measurable Hb := (measurable_chainHtInfB 0 0).comp hmD
  have hZbm : Measurable Zb := (measurable_skelLenB 0 0).comp hmD
  have hL := Field.ae_isLength_fieldX hD hW
  set A := {ω | ENNReal.ofReal u ≤ Hb ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hHbm
  -- replace by the Borel versions
  have e0 : ∫⁻ ω, {ω | ENNReal.ofReal u ≤ chainHtInf (D (fieldX P W ω)) 0 0 0}.indicator
      (fun ω => skelLen (D (fieldX P W ω)) 0 0 0) ω ∂P = ∫⁻ ω, A.indicator (fun ω => (Zb ω ^ q) ^ (1 / q)) ω ∂P := by
    refine lintegral_congr_ae (hL.mono fun ω hω => ?_)
    simp only [indicator, mem_ofPred_eq, hA, hHb, hZb, chainHtInf_eq_B hω, skelLen_eq_B hω]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hPA : P A ≤ ENNReal.ofReal ((C₀ + K) * u ^ (-(γ / ξ))) ∨ u < 1 := by
    rcases le_or_gt 1 u with h1 | h1
    · left
      have hAe : A =ᵐ[P] {ω | ENNReal.ofReal u ≤ chainHtInf (D (fieldX P W ω)) 0 0 0} :=
        hL.mono fun ω hω => by
          simp only [hA, hHb, eq_iff_iff, mem_ofPred_eq]
          rw [chainHtInf_eq_B hω]
      rw [measure_congr hAe]
      exact measure_le_chainHt_le hξ hq0 hK hC₀ hKT hBa (aemeasurable_chainHtInf hD hW 0 0) h1
    · exact Or.inr h1
  have hZq : ∫⁻ ω, Zb ω ^ q ∂P ≤ ENNReal.ofReal K := by
    refine le_trans (le_of_eq (lintegral_congr_ae (hL.mono fun ω hω => ?_))) (lintegral_skelLen_rpow_le hq0.le hKT)
    simp only [hZb, skelLen_eq_B hω]
  have h1q : 0 < 1 / q := one_div_pos.2 hq0
  have h1q' : 1 / q < 1 := (div_lt_one hq0).2 hq
  rw [e0]
  refine (lintegral_indicator_rpow_le (hZbm.pow_const q).aemeasurable hAm h1q h1q').trans ?_
  have he0 : 0 < 1 - 1 / q := by linarith
  have he1 : 1 - 1 / q ≤ 1 := by linarith
  have hθ : 0 ≤ (γ / ξ) * (1 - 1 / q) := mul_nonneg (div_nonneg hγ.le hξ.le) he0.le
  have hZ' : (∫⁻ ω, Zb ω ^ q ∂P) ^ (1 / q) ≤ ENNReal.ofReal (K ^ (1 / q)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hK h1q.le]
    exact ENNReal.rpow_le_rpow hZq h1q.le
  have hA' : P A ^ (1 - 1 / q) ≤ ENNReal.ofReal ((1 + C₀ + K) * min 1 (u ^ (-((γ / ξ) * (1 - 1 / q))))) := by
    rcases le_or_gt 1 u with hu1 | hu1
    · rcases hPA with hPA | hPA
      swap
      · exact absurd hPA (not_lt.2 hu1)
      have hθ1 : u ^ (-((γ / ξ) * (1 - 1 / q))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
      rw [min_eq_right hθ1]
      have hc : 0 ≤ (C₀ + K) * u ^ (-(γ / ξ)) := mul_nonneg (by linarith) (Real.rpow_nonneg hu.le _)
      calc P A ^ (1 - 1 / q) ≤ ENNReal.ofReal ((C₀ + K) * u ^ (-(γ / ξ))) ^ (1 - 1 / q) :=
            ENNReal.rpow_le_rpow hPA he0.le
        _ = ENNReal.ofReal ((C₀ + K) ^ (1 - 1 / q) * u ^ (-((γ / ξ) * (1 - 1 / q)))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hc he0.le, Real.mul_rpow (by linarith) (Real.rpow_nonneg hu.le _),
              ← Real.rpow_mul hu.le, neg_mul]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _))
            rcases le_total (C₀ + K) 1 with h | h
            · exact (Real.rpow_le_one (by linarith) h he0.le).trans (by linarith)
            · exact (Real.rpow_le_rpow_of_exponent_le h he1).trans (by rw [Real.rpow_one]; linarith)
    · rw [min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1.le (by linarith)), mul_one]
      refine (ENNReal.rpow_le_one prob_le_one he0.le).trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  calc (∫⁻ ω, Zb ω ^ q ∂P) ^ (1 / q) * P A ^ (1 - 1 / q)
      ≤ ENNReal.ofReal (K ^ (1 / q)) * ENNReal.ofReal ((1 + C₀ + K) * min 1 (u ^ (-((γ / ξ) * (1 - 1 / q))))) :=
        mul_le_mul' hZ' hA'
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK _)]
        congr 1; ring

end Tails


/-! ## Profile integrals (`#profile-integrals`) -/

section Profile

/-- The tilted profile `f(z) = e^{κ z} min{1, e^{μ (z₀ − z)}}` (MK l. 921–930, Y-units; `κ = γ − ξ`, `μ = θ ξ`,
`z₀ = b − log ε / ξ`). -/
def prof (κ μ z₀ : ℝ) (z : ℝ) : ℝ := Real.exp (κ * z + min 0 (μ * (z₀ - z)))

theorem prof_pos (κ μ z₀ z : ℝ) : 0 < prof κ μ z₀ z := Real.exp_pos _

theorem continuous_prof (κ μ z₀ : ℝ) : Continuous (prof κ μ z₀) := by
  unfold prof; fun_prop

theorem measurable_prof (κ μ z₀ : ℝ) : Measurable (prof κ μ z₀) := (continuous_prof κ μ z₀).measurable

theorem log_prof_lipschitz {κ μ : ℝ} (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) (z₀ y z : ℝ) :
    |Real.log (prof κ μ z₀ y) - Real.log (prof κ μ z₀ z)| ≤ (κ + μ) * |y - z| := by
  unfold prof
  rw [Real.log_exp, Real.log_exp]
  have h1 := abs_min_sub_min_le_max (0 : ℝ) (μ * (z₀ - y)) 0 (μ * (z₀ - z))
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h1
  have h2 : |μ * (z₀ - y) - μ * (z₀ - z)| = μ * |y - z| := by
    rw [show μ * (z₀ - y) - μ * (z₀ - z) = μ * (z - y) by ring, abs_mul, abs_of_nonneg hμ, abs_sub_comm]
  have h3 : |κ * y - κ * z| = κ * |y - z| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
  calc |κ * y + min 0 (μ * (z₀ - y)) - (κ * z + min 0 (μ * (z₀ - z)))|
      = |(κ * y - κ * z) + (min 0 (μ * (z₀ - y)) - min 0 (μ * (z₀ - z)))| := by ring_nf
    _ ≤ |κ * y - κ * z| + |min 0 (μ * (z₀ - y)) - min 0 (μ * (z₀ - z))| := abs_add_le _ _
    _ ≤ κ * |y - z| + μ * |y - z| := by rw [h3]; linarith
    _ = (κ + μ) * |y - z| := by ring

theorem lintegral_exp_Iic {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫⁻ z in Iic c, ENNReal.ofReal (Real.exp (a * z)) = ENNReal.ofReal (Real.exp (a * c) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha c)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Iic ha]

theorem lintegral_exp_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫⁻ z in Ioi c, ENNReal.ofReal (Real.exp (-a * z)) = ENNReal.ofReal (Real.exp (-a * c) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith : -a < 0) c)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith : -a < 0), neg_div,
    div_neg, neg_neg]

/-- `∫_ℝ f ≤ e^{κ z₀} (1/κ + 1/(μ − κ))` (split at `z₀`). -/
theorem lintegral_prof_le {κ μ : ℝ} (hκ : 0 < κ) (hμκ : κ < μ) (z₀ : ℝ) :
    ∫⁻ z, ENNReal.ofReal (prof κ μ z₀ z) ≤ ENNReal.ofReal (Real.exp (κ * z₀) * (1 / κ + 1 / (μ - κ))) := by
  rw [← lintegral_add_compl _ (measurableSet_Iic : MeasurableSet (Iic z₀)), compl_Iic]
  have hκμ : 0 < μ - κ := by linarith
  have h1 : ∫⁻ z in Iic z₀, ENNReal.ofReal (prof κ μ z₀ z) ≤ ENNReal.ofReal (Real.exp (κ * z₀) / κ) := by
    rw [← lintegral_exp_Iic hκ z₀]
    refine setLIntegral_mono (by fun_prop) fun z _ => ENNReal.ofReal_le_ofReal ?_
    unfold prof
    exact Real.exp_le_exp.2 (by linarith [min_le_left (0 : ℝ) (μ * (z₀ - z))])
  have h2 : ∫⁻ z in Ioi z₀, ENNReal.ofReal (prof κ μ z₀ z) ≤
      ENNReal.ofReal (Real.exp (μ * z₀)) * ENNReal.ofReal (Real.exp (-(μ - κ) * z₀) / (μ - κ)) := by
    rw [← lintegral_exp_Ioi hκμ z₀, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun z _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    unfold prof
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [min_le_right (0 : ℝ) (μ * (z₀ - z))]))
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (Real.exp_pos _).le (div_pos (Real.exp_pos _) hκμ).le)]
  congr 1
  rw [mul_div_assoc', ← Real.exp_add, show μ * z₀ + -(μ - κ) * z₀ = κ * z₀ by ring]
  ring

/-- **Profile integral, first bound**: `∫_{−A}^∞ min{b + A, z + A} f(z) dz ≤ (b + A) e^{κ z₀} (1/κ + 1/(μ − κ))`. -/
theorem profile_integral_le_one {κ μ : ℝ} (hκ : 0 < κ) (hμκ : κ < μ) (z₀ : ℝ) {B : ℝ} (hB : 0 ≤ B) (A : ℝ) :
    ∫⁻ z in Ioi (-A), ENNReal.ofReal (min B (z + A) * prof κ μ z₀ z) ≤
      ENNReal.ofReal (B * (Real.exp (κ * z₀) * (1 / κ + 1 / (μ - κ)))) := by
  calc ∫⁻ z in Ioi (-A), ENNReal.ofReal (min B (z + A) * prof κ μ z₀ z)
      ≤ ∫⁻ z, ENNReal.ofReal B * ENNReal.ofReal (prof κ μ z₀ z) := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
        rw [← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (prof_pos _ _ _ _).le)
    _ = ENNReal.ofReal B * ∫⁻ z, ENNReal.ofReal (prof κ μ z₀ z) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_prof κ μ z₀))
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (Real.exp (κ * z₀) * (1 / κ + 1 / (μ - κ))) := by
        gcongr; exact lintegral_prof_le hκ hμκ z₀
    _ = _ := (ENNReal.ofReal_mul hB).symm

/-- **Profile integral, second bound**: `∫_{−A}^∞ min{b + A, z + A} f(z) dz ≤ 4/(μ − κ)² e^{(μ − κ) A + μ z₀}`. -/
theorem profile_integral_le_two {κ μ : ℝ} (hμκ : κ < μ) (z₀ B A : ℝ) :
    ∫⁻ z in Ioi (-A), ENNReal.ofReal (min B (z + A) * prof κ μ z₀ z) ≤
      ENNReal.ofReal (4 / (μ - κ) ^ 2 * Real.exp ((μ - κ) * A + μ * z₀)) := by
  set κ₂ := μ - κ with hκ₂
  have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; linarith
  have hpt : ∀ z ∈ Ioi (-A), ENNReal.ofReal (min B (z + A) * prof κ μ z₀ z) ≤
      ENNReal.ofReal (2 / κ₂ * Real.exp (κ₂ * A / 2 + μ * z₀)) * ENNReal.ofReal (Real.exp (-(κ₂ / 2) * z)) := by
    intro z hz
    have hzA : 0 < z + A := by have := mem_Ioi.1 hz; linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw : z + A ≤ 2 / κ₂ * Real.exp (κ₂ * (z + A) / 2) := by
      have := Real.add_one_le_exp (κ₂ * (z + A) / 2)
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ₂0]
      nlinarith
    have hf : prof κ μ z₀ z ≤ Real.exp (μ * z₀ + (κ - μ) * z) := by
      unfold prof
      exact Real.exp_le_exp.2 (by linarith [min_le_right (0 : ℝ) (μ * (z₀ - z))])
    calc min B (z + A) * prof κ μ z₀ z ≤ (z + A) * Real.exp (μ * z₀ + (κ - μ) * z) :=
          mul_le_mul (min_le_right _ _) hf (prof_pos _ _ _ _).le hzA.le
      _ ≤ 2 / κ₂ * Real.exp (κ₂ * (z + A) / 2) * Real.exp (μ * z₀ + (κ - μ) * z) :=
          mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
      _ = 2 / κ₂ * Real.exp (κ₂ * A / 2 + μ * z₀) * Real.exp (-(κ₂ / 2) * z) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, hκ₂]
          congr 2; ring
  calc ∫⁻ z in Ioi (-A), ENNReal.ofReal (min B (z + A) * prof κ μ z₀ z)
      ≤ ∫⁻ z in Ioi (-A), ENNReal.ofReal (2 / κ₂ * Real.exp (κ₂ * A / 2 + μ * z₀)) *
          ENNReal.ofReal (Real.exp (-(κ₂ / 2) * z)) := setLIntegral_mono (by fun_prop) hpt
    _ = ENNReal.ofReal (2 / κ₂ * Real.exp (κ₂ * A / 2 + μ * z₀)) *
          ENNReal.ofReal (Real.exp (-(κ₂ / 2) * -A) / (κ₂ / 2)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_Ioi (by positivity)]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e : Real.exp (κ₂ * A + μ * z₀) = Real.exp (-(κ₂ / 2) * -A) * Real.exp (κ₂ * A / 2 + μ * z₀) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]
        field_simp
        ring

end Profile


/-! ## (7.5): the conditional summand bound -/

section Vertex

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The (7.3) functional `φ(u) = E[Z 1{H ≥ u}]` of the unit cube at `0`. -/
def phiT (P : Measure Ω) (W : WN d → Ω → ℝ) (D : DistRd d → ContMetric d) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | ENNReal.ofReal u ≤ chainHtInf (D (fieldX P W ω)) 0 0 0}.indicator
    (fun ω => skelLen (D (fieldX P W ω)) 0 0 0) ω ∂P

/-- The summand `L_v 1{H_v ≥ ε}` of the trimmed sum (TT-1) at the vertex `(n, k)`. -/
def vTerm (D₀ : ContMetric d) (ε : ℝ) (n : ℕ) (k : Fin d → ℕ) : ℝ≥0∞ :=
  if ENNReal.ofReal ε ≤ chainHtInf D₀ 0 n k then skelLen D₀ 0 n k else 0

omit [NeZero d] in
/-- The frozen integrand `Φ((λ, a), x) = a λ 1{H'(x) ≥ ε/λ} Z'(x)` (Borel versions). -/
def vPhi (D : DistRd d → ContMetric d) (ε : ℝ) (p : (ℝ × ℝ≥0∞) × DistRd d) : ℝ≥0∞ :=
  p.1.2 * (ENNReal.ofReal p.1.1 *
    if ENNReal.ofReal (ε / p.1.1) ≤ chainHtInfB 0 0 (D p.2) then skelLenB 0 0 (D p.2) else 0)

omit [NeZero d] in
theorem measurable_vPhi (hDm : Measurable D) (ε : ℝ) : Measurable (vPhi D ε) := by
  unfold vPhi
  refine (measurable_snd.comp measurable_fst).mul
    ((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul ?_)
  refine Measurable.ite ?_ ((measurable_skelLenB 0 0).comp (hDm.comp measurable_snd)) measurable_const
  exact measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_fst.comp measurable_fst)))
    ((measurable_chainHtInfB 0 0).comp (hDm.comp measurable_snd))

/-- **Conditional summand bound, freezing step** (`#conditional-summand-bound`, MK l. 905–918): on the survival event
`{t_n < τ_b(c_{n,k})}` (`𝓕_{t_n}`-measurable), `E[1_{alive} L_v 1{H_v ≥ ε}] ≤ E[1_{alive} λ_v φ(ε/λ_v)]`. -/
theorem lintegral_vertex_freeze (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hξ : 0 ≤ ξ)
    (b ε : ℝ) (n : ℕ) (k : Fin d → ℕ) :
    ∫⁻ ω, (alive P W γ b (vTime n) (vPt n k)).indicator (fun ω => vTerm (D (fieldX P W ω)) ε n k) ω ∂P ≤
      ∫⁻ ω, (alive P W γ b (vTime n) (vPt n k)).indicator
        (fun ω => ENNReal.ofReal (vLam P W ξ γ n k ω) * phiT P W D (ε / vLam P W ξ γ n k ω)) ω ∂P := by
  have hP := hW.isProbabilityMeasure
  set Al := alive P W γ b (vTime n) (vPt n k) with hAl
  have hAlf : MeasurableSet[filt P W (vTime n)] Al :=
    Filtration.measurableSet_alive_filt hW γ b (vTime_nonneg n) le_rfl (vPt n k)
  set V : Ω → ℝ × ℝ≥0∞ := fun ω => (vLam P W ξ γ n k ω, Al.indicator 1 ω) with hV
  have hInd : Measurable[filt P W (vTime n)] (Al.indicator (1 : Ω → ℝ≥0∞)) := by
    exact Measurable.indicator measurable_const hAlf
  have hVf : Measurable[filt P W (vTime n)] V := (measurable_vLam_filt hW n k).prodMk hInd
  have hVm : Measurable V := hVf.mono (Field.filt_le _) le_rfl
  have hUm : Measurable (fineShift P W (vTime n) (vPt n k)) := Field.measurable_fineShift hW _ _
  have hVU : IndepFun V (fineShift P W (vTime n) (vPt n k)) P :=
    (Field.indepFun_fineShift_filt hW (vTime_nonneg n) (vPt n k) hVf).symm
  have hΦ := measurable_vPhi hD.measurable ε
  have h1 : ∫⁻ ω, Al.indicator (fun ω => vTerm (D (fieldX P W ω)) ε n k) ω ∂P ≤
      ∫⁻ ω, vPhi D ε (V ω, fineShift P W (vTime n) (vPt n k) ω) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_transfer hD hξ hW n k, Scale.ae_isLength_fineShift hD hW (vTime n) (vPt n k)]
      with ω hLH hlen
    obtain ⟨hL, hH⟩ := hLH
    by_cases hω : ω ∈ Al
    · simp only [indicator_of_mem hω, vPhi, hV, Pi.one_apply, one_mul, vTerm]
      rw [← skelLen_eq_B hlen, ← chainHtInf_eq_B hlen]
      split_ifs with h h'
      · exact hL
      · exfalso; apply h'
        rw [ENNReal.ofReal_div_of_pos (vLam_pos n k ω)]
        exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact h.trans hH)
      · exact zero_le
      · exact zero_le
    · simp [indicator_of_notMem hω]
  refine h1.trans (le_of_eq ?_)
  rw [Filtration.lintegral_freeze hVm hUm hVU hΦ, Field.map_fineShift hW (vTime_nonneg n)]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_map (f := fun u => vPhi D ε (V ω, u)) (hΦ.comp measurable_prodMk_left)
    (Field.measurable_fieldX hW)]
  simp only [vPhi, hV]
  rw [lintegral_const_mul' _ _ (by by_cases h : ω ∈ Al <;> simp [h]),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have e : ∫⁻ ω', (if ENNReal.ofReal (ε / vLam P W ξ γ n k ω) ≤ chainHtInfB 0 0 (D (fieldX P W ω')) then
      skelLenB 0 0 (D (fieldX P W ω')) else 0) ∂P = phiT P W D (ε / vLam P W ξ γ n k ω) := by
    refine lintegral_congr_ae ((Field.ae_isLength_fieldX hD hW).mono fun ω' hω' => ?_)
    simp only [indicator, mem_ofPred_eq, chainHtInf_eq_B hω', skelLen_eq_B hω']
  rw [e]
  by_cases hω : ω ∈ Al
  · simp [indicator_of_mem hω]
  · simp [indicator_of_notMem hω]

/-- The real tilt inequality behind `#tilt-and-profile`. -/
theorem tilt_real {ℓ y b θ ε δ : ℝ} (γ : ℝ) (hξ : 0 < ξ) (hθ : 0 ≤ θ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hℓ : ℓ ≤ ξ * (b - y) + ξ * δ) :
    Real.exp ℓ * min 1 ((ε / Real.exp ℓ) ^ (-θ)) ≤
      Real.exp (ξ * b) * (Real.exp (-(γ * y)) * prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) y) *
        Real.exp ((1 + θ) * ξ * δ) := by
  have e1 : (ε / Real.exp ℓ) ^ (-θ) = Real.exp (θ * (ℓ - Real.log ε)) := by
    rw [Real.rpow_def_of_pos (div_pos hε (Real.exp_pos _)), Real.log_div hε.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring_nf
  have e2 : ∀ x : ℝ, min 1 (Real.exp x) = Real.exp (min 0 x) := fun x => by
    rw [Real.exp_monotone.map_min, Real.exp_zero]
  have e3 : θ * ξ * (b - Real.log ε / ξ - y) = θ * (ξ * (b - y) - Real.log ε) := by
    field_simp
    ring
  unfold prof
  rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set s := ξ * (b - y)
  set c := Real.log ε
  set e := ξ * δ with he
  have he0 : 0 ≤ e := mul_nonneg hξ.le hδ
  have hθe : 0 ≤ θ * e := mul_nonneg hθ he0
  have hm1 : θ * (ℓ - c) ≤ θ * (s - c) + θ * e := by
    have := mul_le_mul_of_nonneg_left (by linarith : ℓ - c ≤ s + e - c) hθ
    linarith [show θ * (s + e - c) = θ * (s - c) + θ * e by ring]
  have hs : ξ * b + (-(γ * y) + ((γ - ξ) * y + min 0 (θ * (s - c)))) + (1 + θ) * ξ * δ =
      s + min 0 (θ * (s - c)) + e + θ * e := by
    simp only [s, he]; ring
  rw [hs]
  rcases min_cases (0 : ℝ) (θ * (s - c)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    linarith [min_le_left (0 : ℝ) (θ * (ℓ - c)), min_le_right (0 : ℝ) (θ * (ℓ - c))]

omit [NeZero d] in
theorem oscBox_nonempty : (oscBox d).Nonempty :=
  ⟨0, fun i => by simp⟩

omit [NeZero d] in
/-- **Tilt and profile** (`#tilt-and-profile`, MK l. 918–930): `λ_v min{1, (ε/λ_v)^{−θ}} ≤
e^{ξ b} e^{−γ Y} f(Y) E^{1+θ}` pointwise, `Y = Y^b_{t_n}(c_{n,k})`, `E^{1+θ} ≤ oscExp` with `l = (1 + θ) ξ`. -/
theorem vertex_tilt (hξ : 0 < ξ) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) (b : ℝ) (n : ℕ) (k : Fin d → ℕ) (ω : Ω) :
    ENNReal.ofReal (vLam P W ξ γ n k ω) * ENNReal.ofReal (min 1 ((ε / vLam P W ξ γ n k ω) ^ (-θ))) ≤
      ENNReal.ofReal (Real.exp (ξ * b)) *
        (ENNReal.ofReal (Real.exp (-(γ * height P W γ b (vTime n) (vPt n k) ω)) *
            prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b (vTime n) (vPt n k) ω)) *
          oscExp P W ((1 + θ) * ξ) (oscBox d) (vTime n) (vPt n k) ω) := by
  obtain ⟨v, hv, hveq⟩ := Coarse.exists_eq_winSup isCompact_oscBox oscBox_nonempty (vPt n k)
    (Real.exp (-vTime n)) (coarseC P W (vTime n) ω)
  have hlam : vLam P W ξ γ n k ω =
      Real.exp (ξ * bandField P W (vTime n) (vPt n k + Real.exp (-vTime n) • v) ω - ξ * γ * vTime n) := by
    unfold vLam
    rw [← hveq, Field.coarseC_apply, ← Real.exp_add]
    congr 1
  set t := vTime n
  set z := vPt n k
  set δ := |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω| with hδ
  have hosc : ENNReal.ofReal (Real.exp ((1 + θ) * ξ * δ)) ≤ oscExp P W ((1 + θ) * ξ) (oscBox d) t z ω :=
    le_iSup₂ (f := fun v (_ : v ∈ oscBox d) => ENNReal.ofReal (Real.exp ((1 + θ) * ξ *
      |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω|))) v hv
  have hℓ : ξ * bandField P W t (z + Real.exp (-t) • v) ω - ξ * γ * t ≤
      ξ * (b - height P W γ b t z ω) + ξ * δ := by
    have := le_abs_self (bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω)
    simp only [Filtration.height]
    nlinarith
  have hr := tilt_real γ hξ hθ hε (abs_nonneg _) hℓ
  rw [← hlam] at hr
  rw [← ENNReal.ofReal_mul (vLam_pos n k ω).le]
  calc ENNReal.ofReal (vLam P W ξ γ n k ω * min 1 ((ε / vLam P W ξ γ n k ω) ^ (-θ)))
      ≤ ENNReal.ofReal (Real.exp (ξ * b) * (Real.exp (-(γ * height P W γ b t z ω)) *
          prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b t z ω)) * Real.exp ((1 + θ) * ξ * δ)) :=
        ENNReal.ofReal_le_ofReal hr
    _ = ENNReal.ofReal (Real.exp (ξ * b)) * (ENNReal.ofReal (Real.exp (-(γ * height P W γ b t z ω)) *
          prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b t z ω)) *
          ENNReal.ofReal (Real.exp ((1 + θ) * ξ * δ))) := by
        have hp := prof_pos (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b t z ω)
        rw [ENNReal.ofReal_mul (mul_pos (Real.exp_pos (ξ * b)) (mul_pos (Real.exp_pos _) hp)).le,
          ENNReal.ofReal_mul (Real.exp_pos (ξ * b)).le, mul_assoc]
    _ ≤ _ := by gcongr


/-- **Conditional summand bound** (`#conditional-summand-bound` + `#tilt-and-profile`, MK l. 905–930): for every
vertex `(n, k)` and `Δ − 1 ≤ θ ≤ θ_q`,
`E[1_{alive} L_v 1{H_v ≥ ε}] ≤ C₃ e^{ξ b} E[1_{alive} e^{−γ Y} f(Y) oscExp]`, `C₃ = K^{1/q}(1 + C₀ + K)`. -/
theorem lintegral_vertex_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hξ : 0 < ξ)
    {q K C₀ : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ (γ / ξ) * (1 - 1 / q)) (b : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (k : Fin d → ℕ) :
    ∫⁻ ω, (alive P W γ b (vTime n) (vPt n k)).indicator (fun ω => vTerm (D (fieldX P W ω)) ε n k) ω ∂P ≤
      ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K)) * (ENNReal.ofReal (Real.exp (ξ * b)) *
        ∫⁻ ω in alive P W γ b (vTime n) (vPt n k),
          ENNReal.ofReal (Real.exp (-(γ * height P W γ b (vTime n) (vPt n k) ω)) *
            prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b (vTime n) (vPt n k) ω)) *
          oscExp P W ((1 + θ) * ξ) (oscBox d) (vTime n) (vPt n k) ω ∂P) := by
  refine (lintegral_vertex_freeze hD hW hξ.le b ε n k).trans ?_
  set Al := alive P W γ b (vTime n) (vPt n k) with hAl
  have hAlm : MeasurableSet Al := Filtration.measurableSet_alive γ b (vTime_nonneg n) (vPt n k)
  set C₃ := K ^ (1 / q) * (1 + C₀ + K) with hC₃
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hAlm]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ Al
  · simp only [indicator_of_mem hω]
    have hl := vLam_pos (P := P) (W := W) (ξ := ξ) (γ := γ) n k ω
    have hu : 0 < ε / vLam P W ξ γ n k ω := div_pos hε hl
    have h73 := lintegral_skelLen_chainHt_le hD hW hγ hξ hq hK hC₀ hKT hBa hu
    have hmono := min_one_rpow_neg_mono hu hθ0 hθ
    calc ENNReal.ofReal (vLam P W ξ γ n k ω) * phiT P W D (ε / vLam P W ξ γ n k ω)
        ≤ ENNReal.ofReal (vLam P W ξ γ n k ω) * ENNReal.ofReal (C₃ * min 1 ((ε / vLam P W ξ γ n k ω) ^ (-θ))) := by
          gcongr
          refine h73.trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ENNReal.ofReal C₃ * (ENNReal.ofReal (vLam P W ξ γ n k ω) *
            ENNReal.ofReal (min 1 ((ε / vLam P W ξ γ n k ω) ^ (-θ)))) := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (vertex_tilt hξ hθ0 hε b n k ω) zero_le
  · simp [indicator_of_notMem hω]

end Vertex


/-! ## (7.5): assembly (`#expected-tree-sum`, `#apply-6.2`) -/

section Assembly

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

omit [NeZero d] in
theorem card_gen_eq (m : ℕ) :
    ((Scale.gen d 2 m).card : ℝ≥0∞) = ENNReal.ofReal (Real.exp (d * (m * Real.log 2))) := by
  have h1 : (Scale.gen d 2 m).card = (2 ^ m) ^ d := by
    rw [Scale.gen, Fintype.card_piFinset_const, Finset.card_range]
  have h2 : Real.exp (d * (m * Real.log 2)) = (((2 ^ m) ^ d : ℕ) : ℝ) := by
    rw [show (d : ℝ) * (m * Real.log 2) = ((m * d : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log two_pos]
    push_cast; rw [pow_mul]
  rw [h1, h2, ENNReal.ofReal_natCast]

omit [NeZero d] in
theorem vPt_mem_cube {m : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 m) : vPt m k ∈ cube (0 : Fin d → ℝ) 1 := by
  intro i
  have hki := Scale.mem_gen.1 hk i
  simp only [Scale.subCorner, Pi.zero_apply, zero_add]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  exact_mod_cast hki.le

omit [NeZero d] in
theorem eq_zero_of_mem_gen_zero {k : Fin d → ℕ} (hk : k ∈ Scale.gen d 2 0) : k = 0 := by
  funext i
  have := Scale.mem_gen.1 hk i
  simp only [pow_zero, Nat.lt_one_iff] at this
  exact this

/-- **Root term** of (7.5): `E[1_S Z 1{H ≥ ε}] ≤ C₃ min{1, ε^{−θ}}` ((7.3)). -/
theorem root_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hξ : 0 < ξ)
    {q K C₀ : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ (γ / ξ) * (1 - 1 / q)) (S : Set Ω) {ε : ℝ} (hε : 0 < ε) :
    ∑' k : Fin d → ℕ, ∫⁻ ω, S.indicator (fun ω => if k ∈ Scale.gen d 2 0 ∧
        ENNReal.ofReal ε ≤ chainHtInf (D (fieldX P W ω)) 0 0 k then skelLen (D (fieldX P W ω)) 0 0 k else 0) ω ∂P ≤
      ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K) * min 1 (ε ^ (-θ))) := by
  rw [tsum_eq_single 0 fun k hk => by
    have hk' : k ∉ Scale.gen d 2 0 := fun h => hk (eq_zero_of_mem_gen_zero h)
    simp [hk']]
  have h0 : (0 : Fin d → ℕ) ∈ Scale.gen d 2 0 := by rw [Scale.mem_gen]; intro i; simp
  calc ∫⁻ ω, S.indicator (fun ω => if (0 : Fin d → ℕ) ∈ Scale.gen d 2 0 ∧
        ENNReal.ofReal ε ≤ chainHtInf (D (fieldX P W ω)) 0 0 0 then skelLen (D (fieldX P W ω)) 0 0 0 else 0) ω ∂P
      ≤ phiT P W D ε := by
        refine lintegral_mono fun ω => ?_
        refine (indicator_le_self _ _ ω).trans (le_of_eq ?_)
        simp only [h0, true_and, indicator, mem_ofPred_eq]
    _ ≤ _ := (lintegral_skelLen_chainHt_le hD hW hγ hξ hq hK hC₀ hKT hBa hε).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_one_rpow_neg_mono hε hθ0 hθ) (by positivity)))

/-- **Level `n + 1`** of (7.5) (`#expected-tree-sum`): the sum over the `2^{d(n+1)}` vertices is at most
`C₃ e^{ξ b}` times the `(n + 1)`-st summand of (6.2) at the worst vertex. -/
theorem level_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 < γ) (hξ : 0 < ξ)
    {q K C₀ : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ (γ / ξ) * (1 - 1 / q)) {b : ℝ} {S : Set Ω}
    (hSb : S ⊆ barrier P W γ b (cube 0 1)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ z : Rd d, ∑' k : Fin d → ℕ, ∫⁻ ω, S.indicator (fun ω => if k ∈ Scale.gen d 2 (n + 1) ∧
        ENNReal.ofReal ε ≤ chainHtInf (D (fieldX P W ω)) 0 (n + 1) k then skelLen (D (fieldX P W ω)) 0 (n + 1) k
        else 0) ω ∂P ≤
      ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K)) * (ENNReal.ofReal (Real.exp (ξ * b)) *
        ∫⁻ ω in alive P W γ b ((n + 1) * Real.log 2) z,
          ENNReal.ofReal (Real.exp (d * ((n + 1) * Real.log 2)) *
            Real.exp (-(γ * height P W γ b ((n + 1) * Real.log 2) z ω)) *
            prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b ((n + 1) * Real.log 2) z ω)) *
          oscExp P W ((1 + θ) * ξ) (oscBox d) ((n + 1) * Real.log 2) z ω ∂P) := by
  have ht : vTime (n + 1) = ((n : ℝ) + 1) * Real.log 2 := by simp [vTime]
  set g : Rd d → ℝ≥0∞ := fun z => ∫⁻ ω in alive P W γ b ((n + 1) * Real.log 2) z,
    ENNReal.ofReal (Real.exp (-(γ * height P W γ b ((n + 1) * Real.log 2) z ω)) *
      prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b ((n + 1) * Real.log 2) z ω)) *
    oscExp P W ((1 + θ) * ξ) (oscBox d) ((n + 1) * Real.log 2) z ω ∂P with hg
  have hne : (Scale.gen d 2 (n + 1)).Nonempty := ⟨0, by rw [Scale.mem_gen]; intro i; simp⟩
  obtain ⟨k₀, -, hmax⟩ := Finset.exists_max_image (Scale.gen d 2 (n + 1)) (fun k => g (vPt (n + 1) k)) hne
  refine ⟨vPt (n + 1) k₀, ?_⟩
  set C₃ := K ^ (1 / q) * (1 + C₀ + K)
  rw [tsum_eq_sum (s := Scale.gen d 2 (n + 1)) fun k hk => by simp [hk]]
  have hk : ∀ k ∈ Scale.gen d 2 (n + 1), ∫⁻ ω, S.indicator (fun ω => if k ∈ Scale.gen d 2 (n + 1) ∧
        ENNReal.ofReal ε ≤ chainHtInf (D (fieldX P W ω)) 0 (n + 1) k then skelLen (D (fieldX P W ω)) 0 (n + 1) k
        else 0) ω ∂P ≤ ENNReal.ofReal C₃ * (ENNReal.ofReal (Real.exp (ξ * b)) * g (vPt (n + 1) k₀)) := by
    intro k hkg
    have hv := lintegral_vertex_le hD hW hγ hξ hq hK hC₀ hKT hBa hθ0 hθ b hε (n + 1) k
    rw [ht] at hv
    refine le_trans ?_ (hv.trans ?_)
    · refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ S
      · have hal : ω ∈ alive P W γ b (((n : ℝ) + 1) * Real.log 2) (vPt (n + 1) k) :=
          Chaos.mem_alive_of_mem_barrier (hSb hω) (vPt_mem_cube hkg) _
        simp only [indicator_of_mem hω, indicator_of_mem hal, hkg, true_and, vTerm]
        exact le_rfl
      · simp [indicator_of_notMem hω]
    · gcongr
      exact hmax k hkg
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_gen_eq]
  have e : ∫⁻ ω in alive P W γ b ((n + 1) * Real.log 2) (vPt (n + 1) k₀),
      ENNReal.ofReal (Real.exp (d * ((n + 1) * Real.log 2)) *
        Real.exp (-(γ * height P W γ b ((n + 1) * Real.log 2) (vPt (n + 1) k₀) ω)) *
        prof (γ - ξ) (θ * ξ) (b - Real.log ε / ξ) (height P W γ b ((n + 1) * Real.log 2) (vPt (n + 1) k₀) ω)) *
      oscExp P W ((1 + θ) * ξ) (oscBox d) ((n + 1) * Real.log 2) (vPt (n + 1) k₀) ω ∂P =
      ENNReal.ofReal (Real.exp (d * ((n + 1) * Real.log 2))) * g (vPt (n + 1) k₀) := by
    rw [hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [mul_assoc (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  rw [e]
  push_cast
  ring


/-- The summand of the trimmed sum (TT-1) at `p = (n, k)` for the unit cube at `0`. -/
def tTerm (D₀ : ContMetric d) (ε : ℝ) (p : ℕ × (Fin d → ℕ)) : ℝ≥0∞ :=
  if p.2 ∈ Scale.gen d 2 p.1 ∧ ENNReal.ofReal ε ≤ chainHtInf D₀ 0 p.1 p.2 then skelLen D₀ 0 p.1 p.2 else 0

theorem aemeasurable_tTerm (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (ε : ℝ)
    (p : ℕ × (Fin d → ℕ)) : AEMeasurable (fun ω => tTerm (D (fieldX P W ω)) ε p) P := by
  have hmD := hD.measurable.comp (Field.measurable_fieldX hW)
  by_cases hk : p.2 ∈ Scale.gen d 2 p.1
  · simp only [tTerm, hk, true_and]
    have hB : Measurable fun ω => if ENNReal.ofReal ε ≤ chainHtInfB p.1 p.2 (D (fieldX P W ω)) then
        skelLenB p.1 p.2 (D (fieldX P W ω)) else 0 :=
      Measurable.ite (measurableSet_le measurable_const ((measurable_chainHtInfB p.1 p.2).comp hmD))
        ((measurable_skelLenB p.1 p.2).comp hmD) measurable_const
    refine hB.aemeasurable.congr ((Field.ae_isLength_fieldX hD hW).mono fun ω hω => ?_)
    simp only [chainHtInf_eq_B hω, skelLen_eq_B hω]
  · simp only [tTerm, hk, false_and, ite_false]
    exact aemeasurable_const

/-- **(7.5), sum form** (MK l. 863–935): for measurable `S ⊆ E_b` (barrier on the unit cube), `θ = r − 1`,
`E[1_S N*(2ε)] ≤ 2^{d+1}/ε (C₃ min{1, ε^{−θ}} + C₃ e^{ξ b} C_G e^{−γ b} ∫ min{b + A, z + A} f(z) dz)`
(TT-1, (7.3), the conditional summand bound and (6.2) = GS with `h = log 2`, `V₀ = [−1, 2]^d`). -/
theorem lintegral_cubeExcess_barrier_le_aux (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hΔ : 1 < γ / ξ) {q K C₀ : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    {r : ℝ} (hr : γ / ξ < r) (hrq : r ≤ 1 + (γ / ξ) * (1 - 1 / q)) {A C_G : ℝ}
    (hGS : ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
      (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ ((γ - ξ) + (r - 1) * ξ) * |y - z|) →
      ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * Real.log 2) (x n),
        ENNReal.ofReal (Real.exp (d * ((n + 1) * Real.log 2)) *
          Real.exp (-(γ * height P W γ b ((n + 1) * Real.log 2) (x n) ω)) *
          f (height P W γ b ((n + 1) * Real.log 2) (x n) ω)) *
        oscExp P W ((1 + (r - 1)) * ξ) (oscBox d) ((n + 1) * Real.log 2) (x n) ω ∂P ≤
      ENNReal.ofReal (C_G * Real.exp (-(γ * b))) * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    {b : ℝ} (hb : 0 ≤ b) {S : Set Ω} (hS : MeasurableSet S) (hSb : S ⊆ barrier P W γ b (cube 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, S.indicator (fun ω => Scale.cubeExcess (D (fieldX P W ω)) (2 * ε) 0 1) ω ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
        (ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K) * min 1 (ε ^ (-(r - 1)))) +
          ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K)) * (ENNReal.ofReal (Real.exp (ξ * b)) *
            (ENNReal.ofReal (C_G * Real.exp (-(γ * b))) *
              ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) *
                prof (γ - ξ) ((r - 1) * ξ) (b - Real.log ε / ξ) z)))) := by
  have hξΔ : ξ < γ := by rwa [one_lt_div hξ] at hΔ
  have hθ0 : 0 ≤ r - 1 := by linarith
  have hθ : r - 1 ≤ (γ / ξ) * (1 - 1 / q) := by linarith
  have hL := Field.ae_isLength_fieldX hD hW
  have hTm : ∀ p, AEMeasurable (fun ω => S.indicator (fun ω => tTerm (D (fieldX P W ω)) ε p) ω) P :=
    fun p => (aemeasurable_tTerm hD hW ε p).indicator hS
  choose x hx using level_le hD hW hγ hξ hq hK hC₀ hKT hBa hθ0 hθ hSb hε
  have hroot := root_le hD hW hγ hξ hq hK hC₀ hKT hBa hθ0 hθ S hε
  have hG := hGS b x (prof (γ - ξ) ((r - 1) * ξ) (b - Real.log ε / ξ)) hb (measurable_prof _ _ _)
    (prof_pos _ _ _) (log_prof_lipschitz (by linarith) (mul_nonneg hθ0 hξ.le) _)
  calc ∫⁻ ω, S.indicator (fun ω => Scale.cubeExcess (D (fieldX P W ω)) (2 * ε) 0 1) ω ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
          ∑' p, S.indicator (fun ω => tTerm (D (fieldX P W ω)) ε p) ω ∂P := by
        refine lintegral_mono_ae (hL.mono fun ω hω => ?_)
        by_cases hωS : ω ∈ S
        · simp only [indicator_of_mem hωS]
          exact cubeExcess_le_trimmed _ hω 0 hε
        · simp [indicator_of_notMem hωS]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
          ∑' p, ∫⁻ ω, S.indicator (fun ω => tTerm (D (fieldX P W ω)) ε p) ω ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hTm]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / ε) *
          (∑' k, ∫⁻ ω, S.indicator (fun ω => tTerm (D (fieldX P W ω)) ε (0, k)) ω ∂P +
            ∑' n : ℕ, ∑' k, ∫⁻ ω, S.indicator (fun ω => tTerm (D (fieldX P W ω)) ε (n + 1, k)) ω ∂P) := by
        rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
    _ ≤ _ := by
        gcongr
        · exact hroot
        · refine (ENNReal.tsum_le_tsum fun n => hx n).trans ?_
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          gcongr

end Assembly


/-! ## (7.5): the closed form -/

section Closed

theorem half_rpow_neg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : (ε / 2) ^ (-s) = 2 ^ s * ε ^ (-s) := by
  rw [Real.div_rpow hε.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

theorem min_one_div_le {u θ Δ : ℝ} (hu : 0 < u) (hθ : 0 ≤ θ) (hΔ1 : 1 ≤ Δ) (hΔ : Δ ≤ 1 + θ) :
    min 1 (u ^ (-θ)) / u ≤ min (u ^ (-Δ)) (u ^ (-(1 + θ))) := by
  have e : ∀ s : ℝ, u ^ s = Real.exp (Real.log u * s) := fun s => Real.rpow_def_of_pos hu s
  have eu : u = Real.exp (Real.log u) := (Real.exp_log hu).symm
  set L := Real.log u
  rw [e, e, e]
  have hdiv : ∀ x : ℝ, x / u = x * Real.exp (-L) := fun x => by
    rw [Real.exp_neg, ← eu, div_eq_mul_inv]
  rw [hdiv]
  rcases le_total L 0 with hL | hL
  · refine le_min ?_ ?_
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans ?_
      rw [one_mul]; exact Real.exp_le_exp.2 (by nlinarith)
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans ?_
      rw [one_mul]; exact Real.exp_le_exp.2 (by nlinarith)
  · refine le_min ?_ ?_
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

/-- The constant of (7.5). -/
def c75 (d : ℕ) (γ ξ q K C₀ r A C_G : ℝ) : ℝ :=
  2 ^ (d + 1) * 2 ^ r * (K ^ (1 / q) * (1 + C₀ + K)) *
    (1 + C_G * max ((1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ))) * (1 + A))
      (4 / ((r - 1) * ξ - (γ - ξ)) ^ 2 * Real.exp (((r - 1) * ξ - (γ - ξ)) * A)))

theorem c75_nonneg {d : ℕ} {γ ξ q K C₀ r A C_G : ℝ} (hξγ : ξ < γ) (hrξ : γ < r * ξ) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hA : 0 ≤ A) (hCG : 0 ≤ C_G) : 0 ≤ c75 d γ ξ q K C₀ r A C_G := by
  have h1 : 0 < γ - ξ := by linarith
  have h2 : 0 < (r - 1) * ξ - (γ - ξ) := by nlinarith
  unfold c75
  have : 0 ≤ (1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ))) * (1 + A) := by positivity
  have : 0 ≤ C_G * max ((1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ))) * (1 + A))
      (4 / ((r - 1) * ξ - (γ - ξ)) ^ 2 * Real.exp (((r - 1) * ξ - (γ - ξ)) * A)) :=
    mul_nonneg hCG (this.trans (le_max_left _ _))
  positivity

/-- The real-variable closing estimate of (7.5). -/
theorem real75 {d : ℕ} {γ ξ q K C₀ r A C_G b ε : ℝ} (hξ : 0 < ξ) (hξγ : ξ < γ) (hrξ : γ < r * ξ)
    (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hCG : 0 ≤ C_G) (hb : 0 ≤ b) (hε : 0 < ε) :
    (2 : ℝ) ^ (d + 1) / (ε / 2) * (K ^ (1 / q) * (1 + C₀ + K) * min 1 ((ε / 2) ^ (-(r - 1))) +
      K ^ (1 / q) * (1 + C₀ + K) * (Real.exp (ξ * b) * (C_G * Real.exp (-(γ * b)) *
        min ((b + A) * (Real.exp ((γ - ξ) * (b - Real.log (ε / 2) / ξ)) *
            (1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ)))))
          (4 / ((r - 1) * ξ - (γ - ξ)) ^ 2 *
            Real.exp (((r - 1) * ξ - (γ - ξ)) * A + (r - 1) * ξ * (b - Real.log (ε / 2) / ξ)))))) ≤
      c75 d γ ξ q K C₀ r A C_G * min ((b + 1) * ε ^ (-(γ / ξ))) (ε ^ (-r) * Real.exp ((r * ξ - γ) * b)) := by
  set u := ε / 2 with hu_def
  have hu : 0 < u := by positivity
  set Δ := γ / ξ with hΔ
  have hΔ1 : 1 ≤ Δ := by rw [hΔ, le_div_iff₀ hξ]; linarith
  have hΔr : Δ ≤ r := by rw [hΔ, div_le_iff₀ hξ]; linarith
  set C₃ := K ^ (1 / q) * (1 + C₀ + K) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set c₁ := 1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ)) with hc₁
  set κ₂ := (r - 1) * ξ - (γ - ξ) with hκ₂
  have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; nlinarith
  have hc₁0 : 0 ≤ c₁ := by have : 0 < γ - ξ := by linarith
                           positivity
  set c₂ := 4 / κ₂ ^ 2 * Real.exp (κ₂ * A) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set M := min ((b + 1) * ε ^ (-Δ)) (ε ^ (-r) * Real.exp ((r * ξ - γ) * b)) with hM
  have hEb : 1 ≤ Real.exp ((r * ξ - γ) * b) := Real.one_le_exp (mul_nonneg (by linarith) hb)
  have e : ∀ s : ℝ, u ^ s = Real.exp (Real.log u * s) := fun s => Real.rpow_def_of_pos hu s
  have hdiv : ∀ x : ℝ, x / u = x * Real.exp (-Real.log u) := fun x => by
    rw [Real.exp_neg, Real.exp_log hu, div_eq_mul_inv]
  -- u-powers versus ε-powers
  have hconvΔ : u ^ (-Δ) ≤ 2 ^ r * ε ^ (-Δ) := by
    rw [hu_def, half_rpow_neg hε]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hΔr) (by positivity)
  have hconvr : u ^ (-r) = 2 ^ r * ε ^ (-r) := by rw [hu_def, half_rpow_neg hε]
  -- root term
  have hR1 : min 1 (u ^ (-(r - 1))) / u ≤ 2 ^ r * M := by
    have h := min_one_div_le hu (by linarith : 0 ≤ r - 1) hΔ1 (by linarith : Δ ≤ 1 + (r - 1))
    rw [show 1 + (r - 1) = r by ring] at h
    refine h.trans ?_
    rw [hM, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ r)]
    refine min_le_min ?_ ?_
    · calc u ^ (-Δ) ≤ 2 ^ r * ε ^ (-Δ) := hconvΔ
        _ ≤ 2 ^ r * ((b + 1) * ε ^ (-Δ)) := by
          gcongr; nlinarith [Real.rpow_nonneg hε.le (-Δ)]
    · rw [hconvr]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hEb) (by positivity)
  -- level terms
  have hY1 : Real.exp (ξ * b) * (C_G * Real.exp (-(γ * b)) *
      ((b + A) * (Real.exp ((γ - ξ) * (b - Real.log u / ξ)) * c₁))) / u = C_G * c₁ * (b + A) * u ^ (-Δ) := by
    rw [hdiv, e]
    have : Real.exp (ξ * b) * Real.exp (-(γ * b)) * Real.exp ((γ - ξ) * (b - Real.log u / ξ)) *
        Real.exp (-Real.log u) = Real.exp (Real.log u * -Δ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hΔ]
      congr 1; field_simp; ring
    rw [← this]; ring
  have hY2 : Real.exp (ξ * b) * (C_G * Real.exp (-(γ * b)) *
      (4 / κ₂ ^ 2 * Real.exp (κ₂ * A + (r - 1) * ξ * (b - Real.log u / ξ)))) / u =
      C_G * c₂ * (u ^ (-r) * Real.exp ((r * ξ - γ) * b)) := by
    rw [hdiv, e, hc₂]
    have : Real.exp (ξ * b) * Real.exp (-(γ * b)) * Real.exp (κ₂ * A + (r - 1) * ξ * (b - Real.log u / ξ)) *
        Real.exp (-Real.log u) = Real.exp (κ₂ * A) * (Real.exp (Real.log u * -r) * Real.exp ((r * ξ - γ) * b)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp; ring
    calc _ = 4 / κ₂ ^ 2 * C_G * (Real.exp (ξ * b) * Real.exp (-(γ * b)) *
          Real.exp (κ₂ * A + (r - 1) * ξ * (b - Real.log u / ξ)) * Real.exp (-Real.log u)) := by ring
      _ = _ := by rw [this]; ring
  set mx := max (c₁ * (1 + A)) c₂ with hmx
  have hR2 : Real.exp (ξ * b) * (C_G * Real.exp (-(γ * b)) *
      min ((b + A) * (Real.exp ((γ - ξ) * (b - Real.log u / ξ)) * c₁))
        (4 / κ₂ ^ 2 * Real.exp (κ₂ * A + (r - 1) * ξ * (b - Real.log u / ξ)))) / u ≤ C_G * mx * (2 ^ r * M) := by
    have hmono : Monotone fun t : ℝ => Real.exp (ξ * b) * (C_G * Real.exp (-(γ * b)) * t) / u := by
      intro x y hxy
      dsimp only
      gcongr
    rw [hmono.map_min, hY1, hY2, hM, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ r),
      mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ C_G * mx)]
    refine min_le_min ?_ ?_
    · calc C_G * c₁ * (b + A) * u ^ (-Δ) ≤ C_G * c₁ * ((1 + A) * (b + 1)) * (2 ^ r * ε ^ (-Δ)) := by
            gcongr
            nlinarith
        _ = C_G * (c₁ * (1 + A)) * (2 ^ r * ((b + 1) * ε ^ (-Δ))) := by ring
        _ ≤ C_G * mx * (2 ^ r * ((b + 1) * ε ^ (-Δ))) := by
            gcongr; exact le_max_left _ _
    · rw [hconvr]
      calc C_G * c₂ * (2 ^ r * ε ^ (-r) * Real.exp ((r * ξ - γ) * b))
          = C_G * c₂ * (2 ^ r * (ε ^ (-r) * Real.exp ((r * ξ - γ) * b))) := by ring
        _ ≤ C_G * mx * (2 ^ r * (ε ^ (-r) * Real.exp ((r * ξ - γ) * b))) := by
            gcongr; exact le_max_right _ _
  have hM0 : 0 ≤ M := le_min (by positivity) (by positivity)
  have hc75 : c75 d γ ξ q K C₀ r A C_G = 2 ^ (d + 1) * C₃ * (2 ^ r + C_G * mx * 2 ^ r) := by
    simp only [c75, hC₃, hmx, hc₁, hc₂, hκ₂]; ring
  rw [hc75]
  calc (2 : ℝ) ^ (d + 1) / u * (C₃ * min 1 (u ^ (-(r - 1))) +
        C₃ * (Real.exp (ξ * b) * (C_G * Real.exp (-(γ * b)) *
          min ((b + A) * (Real.exp ((γ - ξ) * (b - Real.log u / ξ)) * c₁))
            (4 / κ₂ ^ 2 * Real.exp (κ₂ * A + (r - 1) * ξ * (b - Real.log u / ξ))))))
      = 2 ^ (d + 1) * C₃ * (min 1 (u ^ (-(r - 1))) / u + Real.exp (ξ * b) * (C_G * Real.exp (-(γ * b)) *
          min ((b + A) * (Real.exp ((γ - ξ) * (b - Real.log u / ξ)) * c₁))
            (4 / κ₂ ^ 2 * Real.exp (κ₂ * A + (r - 1) * ξ * (b - Real.log u / ξ)))) / u) := by
        field_simp
    _ ≤ 2 ^ (d + 1) * C₃ * (2 ^ r * M + C_G * mx * (2 ^ r * M)) := by gcongr
    _ = 2 ^ (d + 1) * C₃ * (2 ^ r + C_G * mx * 2 ^ r) * M := by ring

end Closed


section Final

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(7.5)** (MK l. 863–935, `#apply-6.2`): for measurable `S ⊆ E_b` and every `ε > 0`,
`E[1_S N*(ε)] ≤ C min{(b + 1) ε^{−Δ}, ε^{−r} e^{(rξ − γ) b}}`, `C = c75 …` (independent of `Ω`, `b`, `S`, `ε`). -/
theorem lintegral_cubeExcess_barrier_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hΔ : 1 < γ / ξ) {q K C₀ : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    {r : ℝ} (hr : γ / ξ < r) (hrq : r ≤ 1 + (γ / ξ) * (1 - 1 / q)) {A C_G : ℝ} (hA : 0 ≤ A) (hCG : 0 ≤ C_G)
    (hGS : ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
      (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ ((γ - ξ) + (r - 1) * ξ) * |y - z|) →
      ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * Real.log 2) (x n),
        ENNReal.ofReal (Real.exp (d * ((n + 1) * Real.log 2)) *
          Real.exp (-(γ * height P W γ b ((n + 1) * Real.log 2) (x n) ω)) *
          f (height P W γ b ((n + 1) * Real.log 2) (x n) ω)) *
        oscExp P W ((1 + (r - 1)) * ξ) (oscBox d) ((n + 1) * Real.log 2) (x n) ω ∂P ≤
      ENNReal.ofReal (C_G * Real.exp (-(γ * b))) * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    {b : ℝ} (hb : 0 ≤ b) {S : Set Ω} (hS : MeasurableSet S) (hSb : S ⊆ barrier P W γ b (cube 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, S.indicator (fun ω => Scale.cubeExcess (D (fieldX P W ω)) ε 0 1) ω ∂P ≤
      ENNReal.ofReal (c75 d γ ξ q K C₀ r A C_G *
        min ((b + 1) * ε ^ (-(γ / ξ))) (ε ^ (-r) * Real.exp ((r * ξ - γ) * b))) := by
  have hu : 0 < ε / 2 := by positivity
  have h := lintegral_cubeExcess_barrier_le_aux hD hW hγ hξ hΔ hq hK hC₀ hKT hBa hr hrq hGS hb hS hSb hu
  rw [show 2 * (ε / 2) = ε by ring] at h
  refine h.trans ?_
  have hξγ : ξ < γ := by rwa [one_lt_div hξ] at hΔ
  have hrξ : γ < r * ξ := by rwa [div_lt_iff₀ hξ] at hr
  have hκ : 0 < γ - ξ := by linarith
  have hμκ : γ - ξ < (r - 1) * ξ := by nlinarith
  set z₀ := b - Real.log (ε / 2) / ξ with hz₀
  have hI : ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * prof (γ - ξ) ((r - 1) * ξ) z₀ z) ≤
      ENNReal.ofReal (min ((b + A) * (Real.exp ((γ - ξ) * z₀) * (1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ)))))
        (4 / ((r - 1) * ξ - (γ - ξ)) ^ 2 * Real.exp (((r - 1) * ξ - (γ - ξ)) * A + (r - 1) * ξ * z₀))) := by
    rcases le_total ((b + A) * (Real.exp ((γ - ξ) * z₀) * (1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ)))))
      (4 / ((r - 1) * ξ - (γ - ξ)) ^ 2 * Real.exp (((r - 1) * ξ - (γ - ξ)) * A + (r - 1) * ξ * z₀)) with hle | hle
    · rw [min_eq_left hle]; exact profile_integral_le_one hκ hμκ z₀ (by linarith) A
    · rw [min_eq_right hle]; exact profile_integral_le_two hμκ z₀ (b + A) A
  have hC₃ : 0 ≤ K ^ (1 / q) * (1 + C₀ + K) := by positivity
  have hm : 0 ≤ min ((b + A) * (Real.exp ((γ - ξ) * z₀) * (1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ)))))
      (4 / ((r - 1) * ξ - (γ - ξ)) ^ 2 * Real.exp (((r - 1) * ξ - (γ - ξ)) * A + (r - 1) * ξ * z₀)) := by
    have h1 : 0 < (r - 1) * ξ - (γ - ξ) := by linarith
    refine le_min ?_ ?_ <;> positivity
  calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) / (ε / 2)) *
        (ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K) * min 1 ((ε / 2) ^ (-(r - 1)))) +
          ENNReal.ofReal (K ^ (1 / q) * (1 + C₀ + K)) * (ENNReal.ofReal (Real.exp (ξ * b)) *
            (ENNReal.ofReal (C_G * Real.exp (-(γ * b))) * ENNReal.ofReal
              (min ((b + A) * (Real.exp ((γ - ξ) * z₀) * (1 / (γ - ξ) + 1 / ((r - 1) * ξ - (γ - ξ)))))
                (4 / ((r - 1) * ξ - (γ - ξ)) ^ 2 *
                  Real.exp (((r - 1) * ξ - (γ - ξ)) * A + (r - 1) * ξ * z₀)))))) := by
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul hC₃, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (real75 hξ hξγ hrξ hK hC₀ hA hCG hb hε)

end Final


/-! ## (7.6): the unit cube (`#barrier-shells`) -/

section Shells

/-- One barrier shell, real form: the `j`-th summand of `#barrier-shells` is bounded by both
`c^p C₀^{1−p} ε^{−pΔ} (j + 2)^p e^{−γ(1−p) j}` and `c^p C₀^{1−p} e^{pκ} ε^{−pr} e^{−(γ(1−p) − pκ) j}`. -/
theorem shell_term_le {c C₀ ε p Δ r κ γ : ℝ} (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (j : ℕ) :
    (c * min ((((j + 1 : ℕ) : ℝ) + 1) * ε ^ (-Δ)) (ε ^ (-r) * Real.exp (κ * ((j + 1 : ℕ) : ℝ)))) ^ p *
        (C₀ * Real.exp (-(γ * j))) ^ (1 - p) ≤
      c ^ p * C₀ ^ (1 - p) * ε ^ (-(p * Δ)) * (((j : ℝ) + 2) ^ p * Real.exp (j * (-(γ * (1 - p))))) ∧
    (c * min ((((j + 1 : ℕ) : ℝ) + 1) * ε ^ (-Δ)) (ε ^ (-r) * Real.exp (κ * ((j + 1 : ℕ) : ℝ)))) ^ p *
        (C₀ * Real.exp (-(γ * j))) ^ (1 - p) ≤
      c ^ p * C₀ ^ (1 - p) * Real.exp (p * κ) * ε ^ (-(p * r)) * Real.exp (j * (-(γ * (1 - p) - p * κ))) := by
  have hb : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by positivity
  have hm0 : 0 ≤ min ((((j + 1 : ℕ) : ℝ) + 1) * ε ^ (-Δ)) (ε ^ (-r) * Real.exp (κ * ((j + 1 : ℕ) : ℝ))) :=
    le_min (by positivity) (by positivity)
  have hC : (C₀ * Real.exp (-(γ * j))) ^ (1 - p) = C₀ ^ (1 - p) * Real.exp (j * (-(γ * (1 - p)))) := by
    rw [Real.mul_rpow hC₀ (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  rw [Real.mul_rpow hc hm0, hC]
  have hp1' : 0 ≤ 1 - p := by linarith
  constructor
  · calc c ^ p * min ((((j + 1 : ℕ) : ℝ) + 1) * ε ^ (-Δ)) (ε ^ (-r) * Real.exp (κ * ((j + 1 : ℕ) : ℝ)))
          ^ p * (C₀ ^ (1 - p) * Real.exp (j * (-(γ * (1 - p)))))
        ≤ c ^ p * ((((j + 1 : ℕ) : ℝ) + 1) * ε ^ (-Δ)) ^ p *
            (C₀ ^ (1 - p) * Real.exp (j * (-(γ * (1 - p))))) := by
          gcongr; exact min_le_left _ _
      _ = _ := by
          rw [Real.mul_rpow hb (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le]
          push_cast
          rw [show (j : ℝ) + 1 + 1 = j + 2 by ring, show -Δ * p = -(p * Δ) by ring]
          ring
  · calc c ^ p * min ((((j + 1 : ℕ) : ℝ) + 1) * ε ^ (-Δ)) (ε ^ (-r) * Real.exp (κ * ((j + 1 : ℕ) : ℝ)))
          ^ p * (C₀ ^ (1 - p) * Real.exp (j * (-(γ * (1 - p)))))
        ≤ c ^ p * (ε ^ (-r) * Real.exp (κ * ((j + 1 : ℕ) : ℝ))) ^ p *
            (C₀ ^ (1 - p) * Real.exp (j * (-(γ * (1 - p))))) := by
          gcongr; exact min_le_right _ _
      _ = _ := by
          rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le, ← Real.rpow_mul hε.le,
            ← Real.exp_mul, show -r * p = -(p * r) by ring]
          have : Real.exp (p * κ) * Real.exp (j * (-(γ * (1 - p) - p * κ))) =
              Real.exp (κ * ((j + 1 : ℕ) : ℝ) * p) * Real.exp (j * (-(γ * (1 - p)))) := by
            rw [← Real.exp_add, ← Real.exp_add]; push_cast; ring_nf
          calc _ = c ^ p * C₀ ^ (1 - p) * ε ^ (-(p * r)) *
                (Real.exp (κ * ((j + 1 : ℕ) : ℝ) * p) * Real.exp (j * (-(γ * (1 - p))))) := by ring
            _ = _ := by rw [← this]; ring

theorem summable_shell_one {p a : ℝ} (hp1 : p ≤ 1) (ha : 0 < a) :
    Summable fun j : ℕ => ((j : ℝ) + 2) ^ p * Real.exp (j * (-a)) := by
  have h1 : Summable fun j : ℕ => (j : ℝ) ^ 1 * Real.exp (-a * j) := Real.summable_pow_mul_exp_neg_nat_mul 1 ha
  have h2 : Summable fun j : ℕ => Real.exp (j * (-a)) := Real.summable_exp_nat_mul_iff.2 (by linarith)
  refine ((h1.add (h2.mul_left 2))).of_nonneg_of_le (fun j => by positivity) fun j => ?_
  have hj : 1 ≤ (j : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  calc ((j : ℝ) + 2) ^ p * Real.exp (j * (-a)) ≤ ((j : ℝ) + 2) ^ (1 : ℝ) * Real.exp (j * (-a)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hj hp1) (Real.exp_pos _).le
    _ = (j : ℝ) ^ 1 * Real.exp (-a * j) + 2 * Real.exp (j * (-a)) := by
        rw [Real.rpow_one, pow_one, mul_comm (-a)]; ring

end Shells

section Unit

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(7.6) for the unit cube at `0`** (MK l. 936–965, `#barrier-shells`): for `0 < p < Δ/r`,
`E[N*(ε)^p] ≤ C min{ε^{−pΔ}, ε^{−pr}}` for every `ε > 0` (barrier shells on `E_j`, (7.5) on each shell, BAR). -/
theorem lintegral_cubeExcess_unit_rpow_le (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hΔ : 1 < γ / ξ) {q K C₀ : ℝ} (hq : 1 < q) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hKT : ∀ b : ℝ, 0 ≤ b → ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D 2 0 0 0 ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBa : ∀ b : ℝ, 0 ≤ b → P (barrier P W γ b (cube 0 1))ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * b))))
    {r : ℝ} (hr : γ / ξ < r) (hrq : r ≤ 1 + (γ / ξ) * (1 - 1 / q)) {A C_G : ℝ} (hA : 0 ≤ A) (hCG : 0 ≤ C_G)
    (hGS : ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
      (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ ((γ - ξ) + (r - 1) * ξ) * |y - z|) →
      ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * Real.log 2) (x n),
        ENNReal.ofReal (Real.exp (d * ((n + 1) * Real.log 2)) *
          Real.exp (-(γ * height P W γ b ((n + 1) * Real.log 2) (x n) ω)) *
          f (height P W γ b ((n + 1) * Real.log 2) (x n) ω)) *
        oscExp P W ((1 + (r - 1)) * ξ) (oscBox d) ((n + 1) * Real.log 2) (x n) ω ∂P ≤
      ENNReal.ofReal (C_G * Real.exp (-(γ * b))) * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    {p : ℝ} (hp0 : 0 < p) (hpr : p < (γ / ξ) / r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε 0 1 ^ p ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) := by
  have hP := hW.isProbabilityMeasure
  have hξγ : ξ < γ := by rwa [one_lt_div hξ] at hΔ
  have hrξ : γ < r * ξ := by rwa [div_lt_iff₀ hξ] at hr
  have hr0 : 0 < r := by nlinarith
  have hp1 : p < 1 := by
    have : (γ / ξ) / r < 1 := (div_lt_one hr0).2 hr
    linarith
  set κ := r * ξ - γ with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set a₁ := γ * (1 - p) with ha₁
  have ha₁0 : 0 < a₁ := mul_pos hγ (by linarith)
  set a₂ := γ * (1 - p) - p * κ with ha₂
  have ha₂0 : 0 < a₂ := by
    have h1 : p * r < γ / ξ := by rwa [lt_div_iff₀ hr0] at hpr
    have h2 : p * r * ξ < γ := by rwa [lt_div_iff₀ hξ] at h1
    rw [ha₂, hκ]; nlinarith
  set S₁ := ∑' j : ℕ, ((j : ℝ) + 2) ^ p * Real.exp (j * (-a₁)) with hS₁
  set S₂ := ∑' j : ℕ, Real.exp (j * (-a₂)) with hS₂
  have hsum₁ := summable_shell_one hp1.le ha₁0
  have hsum₂ : Summable fun j : ℕ => Real.exp (j * (-a₂)) := Real.summable_exp_nat_mul_iff.2 (by linarith)
  have hS₁0 : 0 ≤ S₁ := tsum_nonneg fun j => by positivity
  have hS₂0 : 0 ≤ S₂ := tsum_nonneg fun j => by positivity
  set c := c75 d γ ξ q K C₀ r A C_G with hc
  have hc0 : 0 ≤ c := c75_nonneg hξγ hrξ hK hC₀ hA hCG
  set Kc := c ^ p * C₀ ^ (1 - p) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set mx := max S₁ (Real.exp (p * κ) * S₂) with hmx
  refine ⟨c ^ p + Kc * mx, by positivity, fun ε hε => ?_⟩
  -- the shells
  choose B hBm hBsub hBc using fun j : ℕ =>
    exists_measurable_subset_measure_compl (P := P) (barrier P W γ (j : ℝ) (cube 0 1))
  have hBj : ∀ j : ℕ, P (B j)ᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-(γ * j))) := fun j => by
    rw [hBc j]; exact hBa j (Nat.cast_nonneg j)
  have hcov : P (⋃ j, B j)ᶜ = 0 := by
    have h : Filter.Tendsto (fun j : ℕ => C₀ * Real.exp (-(γ * j))) atTop (𝓝 (C₀ * 0)) := by
      refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
      exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
    rw [mul_zero] at h
    have h' : Filter.Tendsto (fun j : ℕ => ENNReal.ofReal (C₀ * Real.exp (-(γ * j)))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h
    exact le_antisymm (ge_of_tendsto' h' fun j => (measure_mono (compl_subset_compl.2
      (subset_iUnion B j))).trans (hBj j)) zero_le
  have hX : AEMeasurable (fun ω => Scale.cubeExcess (D (fieldX P W ω)) ε 0 1) P :=
    Scale.aemeasurable_cubeExcess (hD.measurable.comp (Field.measurable_fieldX hW)).aemeasurable
      (Field.ae_isLength_fieldX hD hW) ε 0 one_pos
  have h75 : ∀ j : ℕ, ∫⁻ ω, (B j).indicator (fun ω => Scale.cubeExcess (D (fieldX P W ω)) ε 0 1) ω ∂P ≤
      ENNReal.ofReal (c * min (((j : ℝ) + 1) * ε ^ (-(γ / ξ))) (ε ^ (-r) * Real.exp (κ * j))) := fun j => by
    have h := lintegral_cubeExcess_barrier_le hD hW hγ hξ hΔ hq hK hC₀ hKT hBa hr hrq hA hCG hGS
      (Nat.cast_nonneg j) (hBm j) (hBsub j) hε
    refine h.trans (le_of_eq ?_)
    rw [hκ, mul_comm (r * ξ - γ)]
  have hsh := lintegral_rpow_le_shells hX hBm hcov hp0 hp1
  refine hsh.trans ?_
  set m := min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r))) with hm
  -- the first shell
  have h0 : (∫⁻ ω, (B 0).indicator (fun ω => Scale.cubeExcess (D (fieldX P W ω)) ε 0 1) ω ∂P) ^ p ≤
      ENNReal.ofReal (c ^ p * m) := by
    refine (ENNReal.rpow_le_rpow (h75 0) hp0.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Nat.cast_zero, zero_add, one_mul, mul_zero, Real.exp_zero, mul_one]
    rw [Real.mul_rpow hc0 (le_min (by positivity) (by positivity))]
    gcongr
    rw [hm]
    refine le_min ((Real.rpow_le_rpow (le_min (by positivity) (by positivity)) (min_le_left _ _) hp0.le).trans
      (le_of_eq ?_)) ((Real.rpow_le_rpow (le_min (by positivity) (by positivity)) (min_le_right _ _)
        hp0.le).trans (le_of_eq ?_))
    · rw [← Real.rpow_mul hε.le]; ring_nf
    · rw [← Real.rpow_mul hε.le]; ring_nf
  -- the later shells
  have hterm : ∀ j : ℕ, (∫⁻ ω, (B (j + 1)).indicator (fun ω => Scale.cubeExcess (D (fieldX P W ω)) ε 0 1) ω ∂P) ^ p *
      P (B j)ᶜ ^ (1 - p) ≤ ENNReal.ofReal ((c * min ((((j + 1 : ℕ) : ℝ) + 1) * ε ^ (-(γ / ξ)))
        (ε ^ (-r) * Real.exp (κ * ((j + 1 : ℕ) : ℝ)))) ^ p * (C₀ * Real.exp (-(γ * j))) ^ (1 - p)) := by
    intro j
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    gcongr
    · exact h75 (j + 1)
    · exact hBj j
  have hfin : ∑' j : ℕ, (∫⁻ ω, (B (j + 1)).indicator (fun ω => Scale.cubeExcess (D (fieldX P W ω)) ε 0 1) ω ∂P) ^ p *
      P (B j)ᶜ ^ (1 - p) ≤ ENNReal.ofReal (Kc * mx * m) := by
    rcases le_total (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r))) with hle | hle
    · calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (Kc * ε ^ (-(p * (γ / ξ))) *
              (((j : ℝ) + 2) ^ p * Real.exp (j * (-a₁)))) :=
            ENNReal.tsum_le_tsum fun j => (hterm j).trans (ENNReal.ofReal_le_ofReal
              (shell_term_le hc0 hC₀ hε hp0 hp1 j).1)
        _ = ENNReal.ofReal (Kc * ε ^ (-(p * (γ / ξ))) * S₁) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum₁.mul_left _), tsum_mul_left]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hm, min_eq_left hle]
            have : S₁ ≤ mx := le_max_left _ _
            calc Kc * ε ^ (-(p * (γ / ξ))) * S₁ = Kc * S₁ * ε ^ (-(p * (γ / ξ))) := by ring
              _ ≤ Kc * mx * ε ^ (-(p * (γ / ξ))) := by gcongr
    · calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (Kc * Real.exp (p * κ) * ε ^ (-(p * r)) * Real.exp (j * (-a₂))) :=
            ENNReal.tsum_le_tsum fun j => (hterm j).trans (ENNReal.ofReal_le_ofReal
              (shell_term_le hc0 hC₀ hε hp0 hp1 j).2)
        _ = ENNReal.ofReal (Kc * Real.exp (p * κ) * ε ^ (-(p * r)) * S₂) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum₂.mul_left _), tsum_mul_left]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hm, min_eq_right hle]
            have : Real.exp (p * κ) * S₂ ≤ mx := le_max_right _ _
            calc Kc * Real.exp (p * κ) * ε ^ (-(p * r)) * S₂ = Kc * (Real.exp (p * κ) * S₂) * ε ^ (-(p * r)) := by
                  ring
              _ ≤ Kc * mx * ε ^ (-(p * r)) := by gcongr
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have hmx0 : 0 ≤ mx := le_max_of_le_left hS₁0
  calc _ ≤ ENNReal.ofReal (c ^ p * m) + ENNReal.ofReal (Kc * mx * m) := add_le_add h0 hfin
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end Unit

end CriticalCase.MK.Crit.TT2
