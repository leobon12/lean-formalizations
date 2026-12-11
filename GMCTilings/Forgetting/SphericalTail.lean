import GMCTilings.Forgetting.GaussTail
import GMCTilings.Forgetting.Decor
import GMCTilings.Field.Split
import GMCTilings.Interfaces.Model

/-!
# Lemma 2.O: the spherical exterior tail

The spherical part `g` of the normalized field is the limit of pairings `f(χ)` with mass-zero test functions `χ = τ - ∑ w_j sphBump_N(r_j)`, whose supports stay in the annular hull of
the support of `τ`. So `abs_logCovF_le` decorrelates `g(ψ)` from `g(φ)`, for `φ` supported outside a large ball, and `zero_one_gauss` applies. This replaces T2's isonormal process, density
of compactly supported functions and Gram–Schmidt basis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace GMCTilings.Forgetting

variable {d : ℕ}

lemma coe_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → TestRd d) (x : Rd d) :
    (∑ j ∈ s, c j • φ j : TestRd d) x = ∑ j ∈ s, c j * φ j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => simp [Finset.sum_insert hj, ih]

/-- The mass-zero approximation of the spherical part. -/
noncomputable def spChi (τ : TestRd d) (m N : ℕ) : TestRd d :=
  τ - ∑ j ∈ Finset.range ((m + 1) ^ 2), spWeight τ m j • sphBump N 0 (gridPt m j)

lemma spChi_apply (τ : TestRd d) (m N : ℕ) (x : Rd d) :
    spChi τ m N x = τ x - ∑ j ∈ Finset.range ((m + 1) ^ 2), spWeight τ m j * sphBump N 0 (gridPt m j) x := by
  rw [spChi, ← coe_sum_smul]
  simp

lemma spChi_pair (τ : TestRd d) (m N : ℕ) (f : DistRd d) :
    f (spChi τ m N) = f τ - ∑ j ∈ Finset.range ((m + 1) ^ 2), spWeight τ m j * f (sphBump N 0 (gridPt m j)) := by
  rw [spChi, map_sub, map_sum]
  simp

/-- The shells. -/
def shell (m j : ℕ) : Set (Rd d) := (fun x : Rd d => ‖x‖) ⁻¹' gridCell m j

lemma measurableSet_shell (m j : ℕ) : MeasurableSet (shell m j : Set (Rd d)) :=
  continuous_norm.measurable measurableSet_Ioc

lemma pairwise_shell (m : ℕ) : Pairwise (Function.onFun Disjoint (shell m : ℕ → Set (Rd d))) := fun _ _ hij =>
  (gridCell_disjoint m hij).preimage _

lemma integrable_test (τ : TestRd d) : Integrable (τ : Rd d → ℝ) := τ.continuous.integrable_of_hasCompactSupport τ.hasCompactSupport

lemma exists_shell {m : ℕ} {x : Rd d} (hx : x ≠ 0) (hxm : ‖x‖ ≤ m + 1) :
    ∃ j ∈ Finset.range ((m + 1) ^ 2), x ∈ (shell m j : Set (Rd d)) := by
  obtain ⟨j, hj, h1, -, -⟩ := exists_gridCell (norm_pos_iff.2 hx) hxm
  exact ⟨j, hj, h1⟩

/-- The weights of the shells sum to the mass, when the support is inside the grid. -/
lemma sum_spWeight (hd : 1 ≤ d) (τ : TestRd d) {m : ℕ} (hs : ∀ x, τ x ≠ 0 → ‖x‖ ≤ m + 1) :
    ∑ j ∈ Finset.range ((m + 1) ^ 2), spWeight τ m j = ∫ x, τ x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := integral_biUnion_finset (t := Finset.range ((m + 1) ^ 2)) (s := (shell m : ℕ → Set (Rd d))) (f := fun x => τ x)
    (fun j _ => measurableSet_shell m j) (fun i _ j _ hij => pairwise_shell m hij) (fun j _ => (integrable_test τ).integrableOn)
  have h2 : ∫ x in ⋃ j ∈ Finset.range ((m + 1) ^ 2), (shell m j : Set (Rd d)), τ x = ∫ x, τ x := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx0 hx
    by_contra hne
    obtain ⟨j, hj, hjx⟩ := exists_shell hx0 (hs x hne)
    exact hx (mem_biUnion hj hjx)
  rw [← h2, h1]
  rfl

lemma sum_abs_spWeight_le (τ : TestRd d) (m : ℕ) :
    ∑ j ∈ Finset.range ((m + 1) ^ 2), |spWeight τ m j| ≤ ∫ x, |τ x| := by
  have hI : Integrable fun x : Rd d => |τ x| := (integrable_test τ).abs
  have h1 := integral_biUnion_finset (t := Finset.range ((m + 1) ^ 2)) (s := (shell m : ℕ → Set (Rd d))) (f := fun x => |τ x|)
    (fun j _ => measurableSet_shell m j) (fun i _ j _ hij => pairwise_shell m hij) (fun j _ => hI.integrableOn)
  calc ∑ j ∈ Finset.range ((m + 1) ^ 2), |spWeight τ m j| ≤ ∑ j ∈ Finset.range ((m + 1) ^ 2), ∫ x in (shell m j : Set (Rd d)), |τ x| :=
        Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs
    _ = ∫ x in ⋃ j ∈ Finset.range ((m + 1) ^ 2), (shell m j : Set (Rd d)), |τ x| := h1.symm
    _ ≤ ∫ x, |τ x| := setIntegral_le_integral hI (ae_of_all _ fun x => abs_nonneg _)

lemma integral_spChi (hd : 1 ≤ d) (τ : TestRd d) (m N : ℕ) (hs : ∀ x, τ x ≠ 0 → ‖x‖ ≤ m + 1) : ∫ x, spChi τ m N x = 0 := by
  have hI : ∀ j, Integrable fun x : Rd d => spWeight τ m j * sphBump N 0 (gridPt m j) x := fun j => (integrable_test _).const_mul _
  simp_rw [spChi_apply]
  rw [integral_sub (integrable_test τ) (integrable_finsetSum _ fun j _ => hI j), integral_finsetSum _ fun j _ => hI j]
  simp_rw [integral_const_mul, integral_sphBump hd, mul_one]
  rw [sum_spWeight hd τ hs, sub_self]

lemma integral_abs_spChi_le (hd : 1 ≤ d) (τ : TestRd d) (m N : ℕ) : ∫ x, |spChi τ m N x| ≤ 2 * ∫ x, |τ x| := by
  have hI : ∀ j, Integrable fun x : Rd d => |spWeight τ m j| * sphBump N 0 (gridPt m j) x := fun j => (integrable_test _).const_mul _
  have hdom : Integrable fun x : Rd d => |τ x| + ∑ j ∈ Finset.range ((m + 1) ^ 2), |spWeight τ m j| * sphBump N 0 (gridPt m j) x :=
    (integrable_test τ).abs.add (integrable_finsetSum _ fun j _ => hI j)
  have hle : ∀ x, |spChi τ m N x| ≤ |τ x| + ∑ j ∈ Finset.range ((m + 1) ^ 2), |spWeight τ m j| * sphBump N 0 (gridPt m j) x := fun x => by
    rw [spChi_apply]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (sphBump_nonneg _ _ _ _)]
  have h1 : ∫ x, |spChi τ m N x| ≤ ∫ x, |τ x| + ∑ j ∈ Finset.range ((m + 1) ^ 2), |spWeight τ m j| * sphBump N 0 (gridPt m j) x :=
    integral_mono (integrable_test (spChi τ m N)).abs hdom hle
  rw [integral_add (integrable_test τ).abs (integrable_finsetSum _ fun j _ => hI j), integral_finsetSum _ fun j _ => hI j] at h1
  simp_rw [integral_const_mul, integral_sphBump hd, mul_one] at h1
  have h2 := sum_abs_spWeight_le τ m
  linarith

/-- The support of the approximation. -/
lemma spChi_ne_zero {τ : TestRd d} {m N : ℕ} {x : Rd d} (hx : spChi τ m N x ≠ 0) :
    ∃ y : Rd d, τ y ≠ 0 ∧ ‖y‖ - ((2 : ℝ) ^ N)⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖y‖ + 1 / ((m : ℝ) + 1) + ((2 : ℝ) ^ N)⁻¹ := by
  rw [spChi_apply] at hx
  by_cases h0 : τ x = 0
  · have hsum : ∑ j ∈ Finset.range ((m + 1) ^ 2), spWeight τ m j * sphBump N 0 (gridPt m j) x ≠ 0 := by
      intro h
      rw [h, h0, sub_zero] at hx
      exact hx rfl
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hw : spWeight τ m j ≠ 0 := fun h => hj (by simp [h])
    have hb : sphBump N 0 (gridPt m j) x ≠ 0 := fun h => hj (by simp [h])
    have hy : ∃ y ∈ (shell m j : Set (Rd d)), τ y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw (setIntegral_eq_zero_of_forall_eq_zero hcon)
    obtain ⟨y, hyc, hyτ⟩ := hy
    have hpos : (0 : ℝ) < gridPt m j := gridPt_pos m j
    have hxsup : x ∈ tsupport (sphBump N 0 (gridPt m j) : Rd d → ℝ) := subset_tsupport _ hb
    have hxth := tsupport_sphBump_subset_cthickening N (0 : Rd d) (gridPt m j) hxsup
    have hsc : IsCompact (sphere (0 : Rd d) |gridPt m j|) := isCompact_sphere _ _
    rw [hsc.cthickening_eq_biUnion_closedBall (by positivity)] at hxth
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxth
    have hzn : ‖z‖ = gridPt m j := by
      rw [mem_sphere, dist_zero_right, abs_of_pos hpos] at hz
      exact hz
    rw [mem_closedBall, dist_eq_norm] at hxz
    have h1 := abs_norm_sub_norm_le x z
    rw [abs_le, hzn] at h1
    have hcell : ‖y‖ ∈ gridCell m j := hyc
    have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : gridPt m j ≤ ‖y‖ + 1 / ((m : ℝ) + 1) := by
      have := hcell.1
      unfold gridPt
      rw [show ((j : ℝ) + 1) / ((m : ℝ) + 1) = (j : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) by ring]
      linarith
    have h3 : ‖y‖ ≤ gridPt m j := hcell.2
    refine ⟨y, hyτ, ?_, ?_⟩ <;> linarith [h1.1, h1.2, hxz]
  · refine ⟨x, h0, ?_, ?_⟩
    · have : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
      linarith
    · have h1 : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
      have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith

/-! ### The covariances -/

section Field

variable (hd : 3 ≤ d)
include hd

lemma isGaussian_pair : IsGaussianProcess (fun (χ : TestRd d) (f : DistRd d) => f χ) (normLGFLaw d) :=
  (isGaussianProcess_baseProc (d := d) (by omega)).comp_right Sum.inr

lemma integral_pair (χ : TestRd d) : ∫ f, (f : DistRd d) χ ∂(normLGFLaw d) = 0 := integral_baseProc (d := d) (by omega) (Sum.inr χ)

lemma cov_pair {χ χ' : TestRd d} (h0 : ∫ x, χ x = 0) (h0' : ∫ x, χ' x = 0) :
    cov[fun f : DistRd d => f χ, fun f : DistRd d => f χ'; normLGFLaw d] = logCovF χ χ' := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨M, D, hb⟩ := exists_isBddSupp_testOn χ
  obtain ⟨M', D', hb'⟩ := exists_isBddSupp_testOn χ'
  have := (lgf_id (d := d) (by omega)).covariance_eq ⟨χ, h0⟩ ⟨χ', h0'⟩
  rw [← logCovRd_eq_logCovF hb hb']
  exact this

lemma ae_tendsto_spChi (τ : TestRd d) (m : ℕ) :
    ∀ᵐ f ∂(normLGFLaw d), Tendsto (fun N => (f : DistRd d) (spChi τ m N)) atTop (𝓝 (sphApprox m (Sum.inr τ) f)) := by
  filter_upwards [ae_good hd] with f hgood
  obtain ⟨hreg, h1, -⟩ := hgood
  simp_rw [spChi_pair]
  refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_)
  have hr : radV (gridTime m j) f = sphereAvg f (gridPt m j) 0 := by
    rw [radV, exp_neg_gridTime, h1, sub_zero]
  rw [hr]
  have := hreg.tendsto _ (gridPt_pos m j)
  refine this.congr fun N => ?_
  exact sphereAvgSeq_eq_apply_sphBump f _ _ N

omit hd in
lemma measurable_sphApprox_inr (τ : TestRd d) (m : ℕ) : Measurable (sphApprox m (Sum.inr τ) : DistRd d → ℝ) := by
  show Measurable fun f : DistRd d => f τ - ∑ j ∈ Finset.range ((m + 1) ^ 2), spWeight τ m j * radV (gridTime m j) f
  exact (measurable_distOn_apply τ).sub (Finset.measurable_sum _ fun j _ => (measurable_radV _).const_mul _)

/-- The bound passes from the test functions to `sphApprox`. -/
theorem cov_sphApprox_le (ψ φ : TestRd d) (m : ℕ) (h1 : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ m + 1) (h2 : ∀ x, φ x ≠ 0 → ‖x‖ ≤ m + 1) {ε : ℝ}
    (hb : ∀ᶠ N in atTop, |logCovF (spChi ψ m N) (spChi φ m N)| ≤ ε * Real.sqrt (logCovF (spChi φ m N) (spChi φ m N))) :
    |cov[sphApprox m (Sum.inr ψ), sphApprox m (Sum.inr φ); normLGFLaw d]| ≤
      ε * Real.sqrt cov[sphApprox m (Sum.inr φ), sphApprox m (Sum.inr φ); normLGFLaw d] := by
  have hd1 : 1 ≤ d := by omega
  have := (normLGFLaw_spec d (by omega)).1
  let τ : Bool → TestRd d := fun b => if b then ψ else φ
  have hsupp : ∀ b x, τ b x ≠ 0 → ‖x‖ ≤ m + 1 := fun b x => by
    cases b
    · exact h2 x
    · exact h1 x
  have hG : ∀ N, IsGaussianProcess (fun (b : Bool) (f : DistRd d) => f (spChi (τ b) m N)) (normLGFLaw d) := fun N =>
    (isGaussian_pair hd).comp_right fun b => spChi (τ b) m N
  have hlim := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto (P := normLGFLaw d)
    (Yn := fun N (b : Bool) (f : DistRd d) => f (spChi (τ b) m N))
    (Y := fun (b : Bool) => sphApprox m (Sum.inr (τ b))) hG (fun N b => integral_pair hd _)
    (fun b => measurable_sphApprox_inr _ m) (fun b => ae_tendsto_spChi hd (τ b) m)
  have hL1 := hlim true false
  have hL2 := hlim false false
  have hval : ∀ N b b', cov[fun f : DistRd d => f (spChi (τ b) m N), fun f : DistRd d => f (spChi (τ b') m N); normLGFLaw d] =
      logCovF (spChi (τ b) m N) (spChi (τ b') m N) := fun N b b' =>
    cov_pair hd (integral_spChi hd1 _ m N (hsupp b)) (integral_spChi hd1 _ m N (hsupp b'))
  simp only [hval] at hL1 hL2
  have hcont := (hL1.abs)
  have hcont2 := (Real.continuous_sqrt.tendsto _).comp hL2 |>.const_mul ε
  exact le_of_tendsto_of_tendsto hcont hcont2 hb

end Field

/-! ### The exterior test functions -/

/-- The test functions supported in `U_R = ℝ^d \ B̄_R`. -/
def extSub (d : ℕ) (R : ℕ) : Submodule ℝ (TestRd d) where
  carrier := {φ | tsupport (φ : Rd d → ℝ) ⊆ (closedBall (0 : Rd d) R)ᶜ}
  add_mem' {a b} ha hb := by
    have : tsupport ((a + b : TestRd d) : Rd d → ℝ) ⊆ tsupport (a : Rd d → ℝ) ∪ tsupport (b : Rd d → ℝ) := by
      have e : ((a + b : TestRd d) : Rd d → ℝ) = (a : Rd d → ℝ) + (b : Rd d → ℝ) := by
        funext x; simp
      rw [e]
      exact tsupport_add _ _
    exact this.trans (union_subset ha hb)
  zero_mem' := by
    show tsupport ((0 : TestRd d) : Rd d → ℝ) ⊆ _
    have e : ((0 : TestRd d) : Rd d → ℝ) = 0 := by
      funext x; simp
    rw [e, tsupport_zero]
    exact empty_subset _
  smul_mem' c a ha := by
    have e : ((c • a : TestRd d) : Rd d → ℝ) = fun x => c • (a : Rd d → ℝ) x := by
      funext x; simp
    show tsupport ((c • a : TestRd d) : Rd d → ℝ) ⊆ _
    rw [e]
    exact (tsupport_smul_subset_right _ _).trans ha

lemma exists_gap {R : ℕ} {φ : TestRd d} (hφ : φ ∈ extSub d R) : ∃ η : ℝ, 0 < η ∧ ∀ y, φ y ≠ 0 → (R : ℝ) + η ≤ ‖y‖ := by
  have hK : IsCompact (tsupport (φ : Rd d → ℝ)) := φ.hasCompactSupport.isCompact
  rcases (tsupport (φ : Rd d → ℝ)).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun y hy => ?_⟩
    have := subset_tsupport _ hy
    rw [he] at this
    exact this.elim
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    have h1 : (R : ℝ) < ‖y₀‖ := by
      have := hφ hy₀
      simpa [mem_closedBall, dist_zero_right] using this
    refine ⟨‖y₀‖ - R, by linarith, fun y hy => ?_⟩
    have := hmin (subset_tsupport _ hy)
    simp only [Set.mem_ofPred_eq] at this
    linarith

lemma exists_bound_test (φ : TestRd d) : ∃ D : ℝ, 0 ≤ D ∧ ∀ y, φ y ≠ 0 → ‖y‖ ≤ D := by
  obtain ⟨D, hD⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Rd d)
  refine ⟨max D 0, le_max_right _ _, fun y hy => ?_⟩
  have := hD (subset_tsupport _ hy)
  rw [mem_closedBall, dist_zero_right] at this
  exact this.trans (le_max_left _ _)

section Spherical

variable (hd : 3 ≤ d)
include hd

/-- The spherical part as a linear Gaussian process. -/
theorem isLinGauss_spherical : IsLinGauss (fun (φ : TestRd d) (f : DistRd d) => sphericalPart f φ) (normLGFLaw d) where
  gaussian := isGaussianProcess_sphericalPart hd
  measurable φ := (measurable_distOn_apply φ).comp Cone.measurable_sphericalPart
  centered φ := integral_sphericalPart hd φ
  add φ ψ f := by simp
  smul c φ f := by simp

/-- The decorrelation at scale `n`. -/
theorem cov_spherical_le {ψ φ : TestRd d} {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ y, ψ y ≠ 0 → ‖y‖ ≤ D) {n : ℕ} (hn : D + 2 < n) (hφ : φ ∈ extSub d n) :
    |cov[fun f : DistRd d => sphericalPart f ψ, fun f : DistRd d => sphericalPart f φ; normLGFLaw d]| ≤
      Real.sqrt ((2 * ∫ x, |ψ x|) * (2 * ∫ x, |ψ x|) * (cL d * (2 * (D + 2) / (((n : ℝ) - (D + 2)) / 2)))) *
        Real.sqrt Var[fun f : DistRd d => sphericalPart f φ; normLGFLaw d] := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := (normLGFLaw_spec d hd2).1
  set ρ := D + 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set L := ((n : ℝ) - ρ) / 2 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set ε := Real.sqrt ((2 * ∫ x, |ψ x|) * (2 * ∫ x, |ψ x|) * (cL d * (2 * ρ / L))) with hε
  obtain ⟨η, hη, hgap⟩ := exists_gap hφ
  obtain ⟨Dφ, hDφ0, hDφ⟩ := exists_bound_test φ
  have hA0 : 0 ≤ ∫ x, |ψ x| := integral_nonneg fun x => abs_nonneg _
  -- the inequality at finite `m`
  have hm : ∀ m : ℕ, max D Dφ ≤ (m : ℝ) + 1 → |cov[sphApprox m (Sum.inr ψ), sphApprox m (Sum.inr φ); normLGFLaw d]| ≤
      ε * Real.sqrt cov[sphApprox m (Sum.inr φ), sphApprox m (Sum.inr φ); normLGFLaw d] := fun m hmD => by
    have h1 : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ m + 1 := fun x hx => (hD x hx).trans ((le_max_left _ _).trans hmD)
    have h2 : ∀ x, φ x ≠ 0 → ‖x‖ ≤ m + 1 := fun x hx => (hDφ x hx).trans ((le_max_right _ _).trans hmD)
    refine cov_sphApprox_le hd ψ φ m h1 h2 ?_
    have hN : ∀ᶠ N : ℕ in atTop, ((2 : ℝ) ^ N)⁻¹ ≤ η := by
      have ht : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop
      exact (ht.eventually (gt_mem_nhds hη)).mono fun _ h => h.le
    filter_upwards [hN] with N hNη
    have h3 : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
    have h4 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one h3]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h5 : ((2 : ℝ) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hf : ∀ x, spChi ψ m N x ≠ 0 → ‖x‖ ≤ ρ := fun x hx => by
      obtain ⟨y, hy, -, hy2⟩ := spChi_ne_zero hx
      have := hD y hy
      rw [hρ]
      linarith
    have hg : ∀ y, spChi φ m N y ≠ 0 → (n : ℝ) ≤ ‖y‖ := fun x hx => by
      obtain ⟨y, hy, hy2, -⟩ := spChi_ne_zero hx
      have := hgap y hy
      linarith
    have hmain := abs_logCovF_le hd1 (spChi ψ m N).continuous (spChi ψ m N).hasCompactSupport
      (spChi φ m N).continuous (spChi φ m N).hasCompactSupport (integral_spChi hd1 _ m N h1) (integral_spChi hd1 _ m N h2)
      hL0 hρ0 hf hg (by rw [hL]; linarith)
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine Real.sqrt_le_sqrt ?_
    have hA := integral_abs_spChi_le hd1 ψ m N
    have hA1 : 0 ≤ ∫ x, |spChi ψ m N x| := integral_nonneg fun x => abs_nonneg _
    have hc : 0 ≤ cL d * (2 * ρ / L) := mul_nonneg (cL_nonneg d) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hA hA hA1 (by positivity)) hc
  -- the limit `m → ∞`
  have hlim := LQGMetric.CircleAvgIndep.tendsto_covariance_of_ae_tendsto (Yn := sphApprox) (Y := sphProc)
    (isGaussianProcess_sphApprox hd2) (integral_sphApprox hd2) measurable_sphProc (ae_tendsto_sphApprox hd)
  have hL1 := hlim (Sum.inr ψ) (Sum.inr φ)
  have hL2 := hlim (Sum.inr φ) (Sum.inr φ)
  have hmev : ∀ᶠ m : ℕ in atTop, max D Dφ ≤ (m : ℝ) + 1 := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max D Dφ)
    filter_upwards [eventually_ge_atTop m₀] with m hmm
    have : (m₀ : ℝ) ≤ m := by exact_mod_cast hmm
    linarith
  have hfin := le_of_tendsto_of_tendsto hL1.abs ((Real.continuous_sqrt.tendsto _).comp hL2 |>.const_mul ε) (hmev.mono fun m h => hm m h)
  have e1 : cov[sphProc (Sum.inr ψ), sphProc (Sum.inr φ); normLGFLaw d] =
      cov[fun f : DistRd d => sphericalPart f ψ, fun f : DistRd d => sphericalPart f φ; normLGFLaw d] := rfl
  have e2 : cov[sphProc (Sum.inr φ), sphProc (Sum.inr φ); normLGFLaw d] =
      Var[fun f : DistRd d => sphericalPart f φ; normLGFLaw d] :=
    covariance_self ((measurable_sphProc (Sum.inr φ)).aemeasurable)
  rw [e1, e2] at hfin
  exact hfin

/-- The hypothesis of `zero_one_gauss`. -/
theorem decor_spherical (ψ : TestRd d) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, ∀ φ ∈ extSub d n,
    |cov[fun f : DistRd d => sphericalPart f ψ, fun f : DistRd d => sphericalPart f φ; normLGFLaw d]| ≤
      ε n * Real.sqrt Var[fun f : DistRd d => sphericalPart f φ; normLGFLaw d] := by
  have := (normLGFLaw_spec d (by omega)).1
  have hX := isLinGauss_spherical hd
  obtain ⟨D, hD0, hD⟩ := exists_bound_test ψ
  set c := (2 * ∫ x, |ψ x|) * (2 * ∫ x, |ψ x|) * cL d with hc
  refine ⟨fun n => if D + 2 < (n : ℝ) then Real.sqrt (c * (2 * (D + 2) / (((n : ℝ) - (D + 2)) / 2))) else ‖toL2 hX ψ‖, ?_, fun n φ hφ => ?_⟩
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - (D + 2)) / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => c * (2 * (D + 2) / (((n : ℝ) - (D + 2)) / 2))) atTop (𝓝 (c * 0)) :=
      (tendsto_const_nhds.div_atTop h1).const_mul c
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    rw [mul_zero, Real.sqrt_zero] at h3
    refine h3.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (D + 2)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have hlt : D + 2 < (n : ℝ) := hn₀.trans_le this
    simp only [hlt, ↓reduceIte, Function.comp]
  · by_cases hn : D + 2 < (n : ℝ)
    · simp only [hn, ↓reduceIte]
      have := cov_spherical_le hd hD0 hD hn hφ
      rwa [show (2 * ∫ x, |ψ x|) * (2 * ∫ x, |ψ x|) * (cL d * (2 * (D + 2) / (((n : ℝ) - (D + 2)) / 2))) =
        c * (2 * (D + 2) / (((n : ℝ) - (D + 2)) / 2)) by rw [hc]; ring] at this
    · simp only [hn, ↓reduceIte]
      have h1 := abs_real_inner_le_norm (toL2 hX ψ) (toL2 hX φ)
      rw [inner_toL2, norm_toL2 hX φ] at h1
      exact h1

/-- **Lemma 2.O.** -/
theorem zero_one_spherical {C : Set (DistRd d)}
    (hC : ∀ R : ℕ, ∃ B : Set (extSub d R → ℝ), MeasurableSet B ∧ C = (fun (g : DistRd d) (φ : extSub d R) => g φ.1) ⁻¹' B) :
    sphericalLaw d C = 0 ∨ sphericalLaw d C = 1 := by
  have := (normLGFLaw_spec d (by omega)).1
  have hX := isLinGauss_spherical hd
  have hCm : MeasurableSet C := by
    obtain ⟨B, hB, rfl⟩ := hC 0
    exact (measurable_pi_iff.2 fun φ => measurable_distOn_apply φ.1) hB
  have e : sphericalLaw d C = normLGFLaw d (sphericalPart ⁻¹' C) := Measure.map_apply Cone.measurable_sphericalPart hCm
  rw [e]
  refine zero_one_gauss hX (extSub d) (decor_spherical hd) fun n => ?_
  obtain ⟨B, hB, hCB⟩ := hC n
  refine ⟨B, hB, ?_⟩
  rw [hCB]
  rfl

end Spherical

end GMCTilings.Forgetting
