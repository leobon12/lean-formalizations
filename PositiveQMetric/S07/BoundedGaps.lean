import PositiveQMetric.Field.LFPP
import PositiveQMetric.S07.Inputs
import PositiveQMetric.S04.PointMoments
import HigherDimLFPP.Paths.Compare
import HigherDimLFPP.Exist.Scaling
import LQGMetric.Papers.DDDF.FieldOscExp
import Mathlib.Probability.Independence.Integration

/-!
# Bounded cutoff gaps in the reference point moment

SV-07.12, Lemma 7.3, paper §7, text lines 1606–1612 (PDF p. 30).
The reference moment is the literal moment of the smooth internal LFPP
path infimum on `B₂`; the following deterministic helper concatenates
the rescaled reference cubes inside that same domain.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace PositiveQMetric

/-- The reference moment `Aₙ` in (7.1), paper lines 1498–1503. -/
def referencePointMoment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ p : ℝ) (X : ℕ → Space d → Ω → ℝ) (n : ℕ) : ℝ :=
  (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X n x ω)) ^ p ∂P) ^ (1 / p)

def s07_chainVertex (d N i : ℕ) : Space d :=
  ((i : ℝ) / (N : ℝ)) • HigherDimLFPP.e₁ d

private def chainCube (d N i : ℕ) : Set (Space d) :=
  (fun z : Space d => s07_chainVertex d N i + (N : ℝ)⁻¹ • z) '' HigherDimLFPP.cube d

private theorem chainCube_subset {d N i : ℕ} (hN : 2 ≤ N) (hi : i < N) :
    chainCube d N i ⊆ HigherDimLFPP.cube d := by
  rintro z ⟨w, hw, rfl⟩ k
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hir : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hwk := hw k
  simp only [s07_chainVertex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [HigherDimLFPP.e₁_ofLp]
  split_ifs with hk
  · rw [mul_one, div_eq_mul_inv]
    rw [abs_lt]
    have hscale : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
    have hw1 := (abs_lt.mp hwk).1
    have hw2 := (abs_lt.mp hwk).2
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hw1 (inv_pos.mpr hN0),
      mul_lt_mul_of_pos_left hw2 (inv_pos.mpr hN0),
      mul_le_mul_of_nonneg_left hir (inv_pos.mpr hN0).le,
      mul_le_mul_of_nonneg_left hNr (inv_pos.mpr hN0).le]
  · simp only [mul_zero, zero_add]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
    have hiN : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (mul_le_mul_of_nonneg_right hiN (abs_nonneg (w k))).trans_lt (by simpa using hwk)

private theorem chainCube_joined {d N i : ℕ} (hN : 0 < N) :
    HigherDimLFPP.PcwJoined (chainCube d N i)
      (s07_chainVertex d N i) (s07_chainVertex d N (i + 1)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply HigherDimLFPP.PcwJoined.of_convex
    ((HigherDimLFPP.convex_cube d).affine_image
      (AffineMap.const ℝ (Space d) (s07_chainVertex d N i) + (N : ℝ)⁻¹ • AffineMap.id ℝ (Space d)))
  · exact ⟨0, HigherDimLFPP.zero_mem_cube d, by simp⟩
  · refine ⟨HigherDimLFPP.e₁ d, HigherDimLFPP.e₁_mem_cube d, ?_⟩
    dsimp [s07_chainVertex]
    rw [← add_smul]
    congr 1
    push_cast
    field_simp

/-- Deterministic local helper for SV-07.12: `N` copies of the reference
cube, at scale `1/N`, form a path chain from `0` to `e₁` inside `B₂`.
The endpoints are joined in every small cube before any real infimum is
used. -/
theorem reference_distance_le_rescaled_chain {d N : ℕ} (hN : 2 ≤ N)
    {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ) :
    HigherDimLFPP.lfppDistance d ξ φ ≤
      ∑ i ∈ Finset.range N, (N : ℝ)⁻¹ *
        HigherDimLFPP.lfppDistance d ξ
          (fun z => φ (s07_chainVertex d N i + (N : ℝ)⁻¹ • z)) := by
  let Wi : ℕ → Set (Space d) := fun i =>
    if i < N then chainCube d N i else HigherDimLFPP.cube d
  have hW : ∀ i, Wi i ⊆ HigherDimLFPP.cube d := by
    intro i
    dsimp [Wi]
    split_ifs with hi
    · exact chainCube_subset hN hi
    · exact Subset.rfl
  have hj : ∀ i < N, HigherDimLFPP.PcwJoined (Wi i)
      (s07_chainVertex d N i) (s07_chainVertex d N (i+1)) := by
    intro i hi
    simpa only [Wi, if_pos hi] using chainCube_joined (d := d) (i := i) (by omega : 0 < N)
  have h := HigherDimLFPP.lfppDistOn_le_sum (ζ := ξ) hφ (s07_chainVertex d N) Wi hW N hj
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [s07_chainVertex, Nat.cast_zero, zero_div, zero_smul, div_self hN0, one_smul,
    ← HigherDimLFPP.lfppDistance_eq_lfppDistOn] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hiN : i < N := Finset.mem_range.mp hi
  dsimp [Wi]
  rw [if_pos hiN]
  have hs := HigherDimLFPP.lfppDistOn_sim_image
    (LinearIsometryEquiv.refl ℝ (Space d)) (s07_chainVertex d N i)
    (show (0 : ℝ) < (N : ℝ)⁻¹ by positivity) ξ φ (HigherDimLFPP.cube d)
    0 (HigherDimLFPP.e₁ d)
  simp only [LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero,
    ← HigherDimLFPP.lfppDistance_eq_lfppDistOn] at hs
  convert hs using 1
  dsimp [s07_chainVertex]
  rw [← add_smul]
  congr 1
  push_cast
  field_simp

def s07_coarseSup {d : ℕ} (f : C(Space d, ℝ)) : ℝ :=
  ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2, f z

theorem measurable_s07_coarseSup {d : ℕ} :
    Measurable (s07_coarseSup : C(Space d, ℝ) → ℝ) := by
  letI : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) 2) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box (d := d) 0 2)
  letI : Nonempty (HigherDimLFPP.Osc.box (0 : Space d) 2) :=
    ⟨⟨0, by intro i; norm_num [HigherDimLFPP.Osc.box]⟩⟩
  exact LQGMetric.DDDF.measurable_iSup_of_continuous
    (fun f => f.continuous.comp continuous_subtype_val)
    (fun z => (continuous_eval_const z.1).measurable)

theorem le_s07_coarseSup {d : ℕ} (f : C(Space d, ℝ))
    {x : Space d} (hx : x ∈ HigherDimLFPP.cube d) : f x ≤ s07_coarseSup f := by
  letI : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) 2) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box (d := d) 0 2)
  have hbound : BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) 2 => f z) :=
    (isCompact_range (f.continuous.comp continuous_subtype_val)).bddAbove
  exact le_ciSup hbound ⟨x, fun i => by simpa using (hx i).le⟩

theorem s07_real_finsetSum_rpow_le {ι : Type*} (s : Finset ι)
    {z : ι → ℝ} (hz : ∀ i ∈ s, 0 ≤ z i) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, z i) ^ p ≤ ∑ i ∈ s, (z i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hz i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun j hj => hz j (Finset.mem_insert_of_mem hj)) hp.le hp1).trans
        (add_le_add le_rfl (ih fun j hj => hz j (Finset.mem_insert_of_mem hj)))

/-- The pathwise comparison behind the bounded-gap argument. The coarse
field is bounded only on the fixed reference cube; the fine field is
transported by the actual similarities used by the path chain. -/
theorem reference_distance_split_power_le {d N : ℕ} (hN : 2 ≤ N)
    {ξ p : ℝ} (hξ : 0 ≤ ξ) (hp : 0 < p) (hp1 : p ≤ 1)
    {φ : Space d → ℝ} (hφ : Continuous φ) (g f : C(Space d, ℝ))
    (hφsplit : ∀ x, φ x = g x + f x) :
    (HigherDimLFPP.lfppDistance d ξ φ) ^ p ≤
      ∑ i ∈ Finset.range N, Real.exp (p * ξ * s07_coarseSup g) *
        (HigherDimLFPP.lfppDistance d ξ
          (fun z => f (s07_chainVertex d N i + (N : ℝ)⁻¹ • z))) ^ p := by
  have hcompare : HigherDimLFPP.lfppDistance d ξ φ ≤
      Real.exp (ξ * s07_coarseSup g) * HigherDimLFPP.lfppDistance d ξ f := by
    simp only [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    apply HigherDimLFPP.lfppDistOn_le_mul_of_exp_le hφ f.continuous
      (Real.exp_pos _).le
    intro z hz
    rw [hφsplit z, mul_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_s07_coarseSup g hz) hξ))
      (Real.exp_pos _).le
  have hchain := reference_distance_le_rescaled_chain (ξ := ξ) hN f.continuous
  have hr1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hchain' : HigherDimLFPP.lfppDistance d ξ f ≤
      ∑ i ∈ Finset.range N, HigherDimLFPP.lfppDistance d ξ
        (fun z => f (s07_chainVertex d N i + (N : ℝ)⁻¹ • z)) := by
    refine hchain.trans (Finset.sum_le_sum fun i hi => ?_)
    exact mul_le_of_le_one_left (by
      rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
      exact HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) hr1
  have hd0 : 0 ≤ HigherDimLFPP.lfppDistance d ξ φ := by
    rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    exact HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _
  have hsum0 : ∀ i ∈ Finset.range N, 0 ≤ HigherDimLFPP.lfppDistance d ξ
      (fun z => f (s07_chainVertex d N i + (N : ℝ)⁻¹ • z)) := by
    intro i hi
    rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    exact HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _
  calc
    _ ≤ (Real.exp (ξ * s07_coarseSup g) * ∑ i ∈ Finset.range N,
        HigherDimLFPP.lfppDistance d ξ
          (fun z => f (s07_chainVertex d N i + (N : ℝ)⁻¹ • z))) ^ p :=
      Real.rpow_le_rpow hd0 (hcompare.trans
        (mul_le_mul_of_nonneg_left hchain' (Real.exp_pos _).le)) hp.le
    _ = Real.exp (p * ξ * s07_coarseSup g) * (∑ i ∈ Finset.range N,
        HigherDimLFPP.lfppDistance d ξ
          (fun z => f (s07_chainVertex d N i + (N : ℝ)⁻¹ • z))) ^ p := by
      rw [Real.mul_rpow (Real.exp_pos _).le (Finset.sum_nonneg hsum0),
        ← Real.exp_mul]
      congr 2
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (s07_real_finsetSum_rpow_le _ hsum0 hp hp1) (Real.exp_pos _).le

/-- SV-07.12, the bounded-gap assertion of Lemma 7.3 (paper lines
1606–1612). The hypotheses are exactly the earlier independent split,
Lemma 2.5 coarse supremum estimate, and Corollary 6.3 finite moments.
No independence among the successive fine reference cubes is used. -/
theorem pointMoment_bounded_gap
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ p Q : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hp1 : p ≤ 1)
    (X : ℕ → Space d → Ω → ℝ)
    (hX : ∀ j ω, Continuous (fun x => X j x ω))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P X hX G F)
    (hCoarse : S02BoundedCoarseSupInput P G)
    (hMoment : S06ReferenceMomentInput P X ξ p Q) (M : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ j m : ℕ, m ≤ M →
      referencePointMoment P ξ p X (j+m) ≤ H * referencePointMoment P ξ p X j := by
  obtain ⟨C, hC, hCbound⟩ := hCoarse (p*ξ) (mul_pos hp hξ) M
  let K : ℝ := C * (2 : ℝ)^M
  have hK : 0 < K := mul_pos hC (by positivity)
  refine ⟨max 1 (K ^ (1/p)), le_max_left _ _, ?_⟩
  intro j m hm
  have hAj : 0 ≤ referencePointMoment P ξ p X j :=
    Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg
      (by rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
          exact HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) _) _
  by_cases hm0 : m = 0
  · subst m
    simpa only [Nat.add_zero] using
      (le_mul_of_one_le_left hAj (le_max_left 1 (K ^ (1/p))))
  let N : ℕ := 2^m
  have hN : 2 ≤ N := by
    dsimp [N]
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m)
    simpa using hpow
  let Wc : Ω → ℝ := fun ω => Real.exp (p*ξ*s07_coarseSup (G j m ω))
  let E : ℕ → Ω → ℝ := fun i ω =>
    (HigherDimLFPP.lfppDistance d ξ
      (fun z => F j m ω (s07_chainVertex d N i + (N : ℝ)⁻¹ • z))) ^ p
  have hWcM : Measurable (fun g : C(Space d, ℝ) => Real.exp (p*ξ*s07_coarseSup g)) :=
    (measurable_s07_coarseSup.const_mul _).exp
  have hEM : ∀ i : ℕ, Measurable (fun f : C(Space d, ℝ) =>
      (HigherDimLFPP.lfppDistance d ξ
        (fun z => f (s07_chainVertex d N i + (N : ℝ)⁻¹ • z))) ^ p) := by
    intro i
    exact (HigherDimLFPP.measurable_lfppDistance
      (fun f => f.continuous.comp (by fun_prop))
      (fun z => (continuous_eval_const _).measurable) ξ).pow_const p
  have hED : ∀ i : ℕ, IdentDistrib (E i)
      (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ p) P P := by
    intro i
    have h := (hSplit.2.2.2 j m (s07_chainVertex d N i)).comp
      ((HigherDimLFPP.measurable_lfppDistance_continuousMap (d := d) ξ).pow_const p)
    simpa only [E, N, Nat.cast_pow, Nat.cast_ofNat, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.coe_comp, Function.comp_def] using h
  have hEint : ∀ i : ℕ, Integrable (E i) P :=
    fun i => (hED i).integrable_iff.mpr (hMoment.1 j)
  have hWint : Integrable Wc P := (hCbound j m hm).1
  have hWE : ∀ i : ℕ, IndepFun Wc (E i) P := fun i =>
    (hSplit.2.2.1 j m).comp hWcM (hEM i)
  have hProdInt : ∀ i : ℕ, Integrable (fun ω => Wc ω * E i ω) P :=
    fun i => (hWE i).integrable_mul hWint (hEint i)
  have hProdEq : ∀ i : ℕ,
      (∫ ω, Wc ω * E i ω ∂P) = (∫ ω, Wc ω ∂P) *
        (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ p ∂P) := by
    intro i
    rw [(hWE i).integral_fun_mul_eq_mul_integral hWint.aestronglyMeasurable
      (hEint i).aestronglyMeasurable, (hED i).integral_eq]
  have hfull : ∀ᵐ ω ∂P,
      (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ p ≤
        ∑ i ∈ Finset.range N, Wc ω * E i ω := by
    filter_upwards [hSplit.2.1 j m] with ω hω
    exact reference_distance_split_power_le hN hξ.le hp hp1
      (hX (j+m) ω) (G j m ω) (F j m ω) hω
  have hMom0 : 0 ≤ ∫ ω,
      (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ p ∂P := by
    apply integral_nonneg
    intro ω
    exact Real.rpow_nonneg (by
      rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
      exact HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) _
  have hNM : (N : ℝ) ≤ (2 : ℝ)^M := by
    dsimp [N]
    push_cast
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  have hMom : (∫ ω,
      (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ p ∂P) ≤
        K * (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ p ∂P) := by
    calc
      _ ≤ ∫ ω, ∑ i ∈ Finset.range N, Wc ω * E i ω ∂P :=
        integral_mono_ae (hMoment.1 (j+m))
          (integrable_finset_sum _ fun i _ => hProdInt i) hfull
      _ = (N : ℝ) * ((∫ ω, Wc ω ∂P) *
          (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ p ∂P)) := by
        rw [integral_finset_sum _ fun i _ => hProdInt i]
        simp only [hProdEq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C *
          (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ p ∂P)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hCbound j m hm).2 hMom0) (Nat.cast_nonneg N)
      _ ≤ K * (∫ ω,
          (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ p ∂P) := by
        dsimp [K]
        nlinarith [mul_le_mul_of_nonneg_right hNM (mul_nonneg hC.le hMom0)]
  have hroot := Real.rpow_le_rpow
    (integral_nonneg fun ω => Real.rpow_nonneg (by
      rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
      exact HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) _) hMom
    (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow hK.le hMom0] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hAj)

/-- The rescaled-chain moment bound behind SV-07.12 at an arbitrary order
`0 < u ≤ 1` and depth `m ≥ 1`, with the coarse exponential moment kept
explicit: `E[D_{j+m}^u] ≤ 2^m E[e^{uξ sup_{B₂} G_{j,m}}] E[D_j^u]`. Used for the
failure term of SV-07.11. No independence between fine pieces is used. -/
theorem chain_moment_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ u : ℝ} (hξ : 0 < ξ) (hu : 0 < u) (hu1 : u ≤ 1)
    (X : ℕ → Space d → Ω → ℝ) (hX : ∀ j ω, Continuous (fun x => X j x ω))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P X hX G F)
    (j m : ℕ) (hm : 1 ≤ m)
    (hW : Integrable (fun ω => Real.exp (u*ξ*s07_coarseSup (G j m ω))) P)
    (hDj : Integrable (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ u) P) :
    Integrable (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ u) P ∧
    (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ u ∂P) ≤
      (2 : ℝ) ^ m * (∫ ω, Real.exp (u*ξ*s07_coarseSup (G j m ω)) ∂P) *
        (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ u ∂P) := by
  let N : ℕ := 2^m
  have hN : 2 ≤ N := by
    dsimp [N]
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m)
    simpa using hpow
  let Wc : Ω → ℝ := fun ω => Real.exp (u*ξ*s07_coarseSup (G j m ω))
  let E : ℕ → Ω → ℝ := fun i ω =>
    (HigherDimLFPP.lfppDistance d ξ
      (fun z => F j m ω (s07_chainVertex d N i + (N : ℝ)⁻¹ • z))) ^ u
  have hWcM : Measurable (fun g : C(Space d, ℝ) => Real.exp (u*ξ*s07_coarseSup g)) :=
    (measurable_s07_coarseSup.const_mul _).exp
  have hEM : ∀ i : ℕ, Measurable (fun f : C(Space d, ℝ) =>
      (HigherDimLFPP.lfppDistance d ξ
        (fun z => f (s07_chainVertex d N i + (N : ℝ)⁻¹ • z))) ^ u) := by
    intro i
    exact (HigherDimLFPP.measurable_lfppDistance
      (fun f => f.continuous.comp (by fun_prop))
      (fun z => (continuous_eval_const _).measurable) ξ).pow_const u
  have hED : ∀ i : ℕ, IdentDistrib (E i)
      (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ u) P P := by
    intro i
    have h := (hSplit.2.2.2 j m (s07_chainVertex d N i)).comp
      ((HigherDimLFPP.measurable_lfppDistance_continuousMap (d := d) ξ).pow_const u)
    simpa only [E, N, Nat.cast_pow, Nat.cast_ofNat, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.coe_comp, Function.comp_def] using h
  have hEint : ∀ i : ℕ, Integrable (E i) P :=
    fun i => (hED i).integrable_iff.mpr hDj
  have hWE : ∀ i : ℕ, IndepFun Wc (E i) P := fun i =>
    (hSplit.2.2.1 j m).comp hWcM (hEM i)
  have hProdInt : ∀ i : ℕ, Integrable (fun ω => Wc ω * E i ω) P :=
    fun i => (hWE i).integrable_mul hW (hEint i)
  have hProdEq : ∀ i : ℕ,
      (∫ ω, Wc ω * E i ω ∂P) = (∫ ω, Wc ω ∂P) *
        (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ u ∂P) := by
    intro i
    rw [(hWE i).integral_fun_mul_eq_mul_integral hW.aestronglyMeasurable
      (hEint i).aestronglyMeasurable, (hED i).integral_eq]
  have hfull : ∀ᵐ ω ∂P,
      (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ u ≤
        ∑ i ∈ Finset.range N, Wc ω * E i ω := by
    filter_upwards [hSplit.2.1 j m] with ω hω
    exact reference_distance_split_power_le hN hξ.le hu hu1
      (hX (j+m) ω) (G j m ω) (F j m ω) hω
  have hmeas : AEStronglyMeasurable
      (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ u) P := by
    have hsum : Measurable (fun ω => (HigherDimLFPP.lfppDistance d ξ
        (fun x => G j m ω x + F j m ω x)) ^ u) :=
      (HigherDimLFPP.measurable_lfppDistance
        (fun ω => (G j m ω).continuous.add (F j m ω).continuous)
        (fun z => ((continuous_eval_const z).measurable.comp (hSplit.1 j m).1).add
          ((continuous_eval_const z).measurable.comp (hSplit.1 j m).2)) ξ).pow_const u
    refine hsum.aestronglyMeasurable.congr ?_
    filter_upwards [hSplit.2.1 j m] with ω hω
    show (HigherDimLFPP.lfppDistance d ξ (fun x => G j m ω x + F j m ω x)) ^ u =
      (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ u
    congr 2
    exact funext fun z => (hω z).symm
  have hsumInt : Integrable (fun ω => ∑ i ∈ Finset.range N, Wc ω * E i ω) P :=
    integrable_finset_sum _ fun i _ => hProdInt i
  have hD0 : ∀ ω, 0 ≤ (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ u :=
    fun ω => Real.rpow_nonneg (by
      rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
      exact HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _) _
  have hint : Integrable
      (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) x ω)) ^ u) P :=
    hsumInt.mono' hmeas (by
      filter_upwards [hfull] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hD0 ω)]
      exact hω)
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ ω, ∑ i ∈ Finset.range N, Wc ω * E i ω ∂P := integral_mono_ae hint hsumInt hfull
    _ = (N : ℝ) * ((∫ ω, Wc ω ∂P) *
        (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j x ω)) ^ u ∂P)) := by
      rw [integral_finset_sum _ fun i _ => hProdInt i]
      simp only [hProdEq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = _ := by dsimp [N]; push_cast; ring

end PositiveQMetric

#print axioms PositiveQMetric.pointMoment_bounded_gap
#print axioms PositiveQMetric.chain_moment_le
