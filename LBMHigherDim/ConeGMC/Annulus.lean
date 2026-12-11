import LBMHigherDim.Prototype.GMC

/-!
# Logarithmic annuli and their cut-offs (blueprint L5, proof of Lemma L5.19 (a); Lemma L5.20a)

A partition of `ℝ^d ∖ {0}` into the Borel annuli `A_j = {x ≠ 0 : ⌈log |x|⌉ = j} = {e^{j−1} < |x| ≤ e^j}` (`j ∈ ℤ`), and
continuous cut-offs `c_j ∈ C_c(ℝ^d ∖ {0})`, `0 ≤ c_j ≤ 1`, `c_j = 1` on `A_j` (trapezoids in `|x|` with knots
`e^{j−2} < e^{j−1} < e^j < e^{j+1}`). A compact subset of `ℝ^d ∖ {0}` meets only finitely many `A_j`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

/-! ### Trapezoids -/

/-- The trapezoid `r ↦ max(0, min(1, (r − a)/(b − a), (e − r)/(e − c)))`: `1` on `[b, c]`, `0` off `(a, e)`. -/
noncomputable def trapCut (a b c e : ℝ) (r : ℝ) : ℝ := max 0 (min 1 (min ((r - a) / (b - a)) ((e - r) / (e - c))))

theorem continuous_trapCut (a b c e : ℝ) : Continuous (trapCut a b c e) := by
  unfold trapCut
  fun_prop

theorem trapCut_nonneg (a b c e r : ℝ) : 0 ≤ trapCut a b c e r := le_max_left _ _

theorem trapCut_le_one (a b c e r : ℝ) : trapCut a b c e r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem trapCut_eq_one {a b c e r : ℝ} (hab : a < b) (hce : c < e) (h1 : b ≤ r) (h2 : r ≤ c) : trapCut a b c e r = 1 := by
  have e1 : 1 ≤ (r - a) / (b - a) := by rw [one_le_div (by linarith)]; linarith
  have e2 : 1 ≤ (e - r) / (e - c) := by rw [one_le_div (by linarith)]; linarith
  rw [trapCut, min_eq_left (le_min e1 e2), max_eq_right zero_le_one]

theorem trapCut_eq_zero_of_le {a b c e r : ℝ} (hab : a < b) (h : r ≤ a) : trapCut a b c e r = 0 := by
  have e1 : (r - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans e1))

theorem trapCut_eq_zero_of_ge {a b c e r : ℝ} (hce : c < e) (h : e ≤ r) : trapCut a b c e r = 0 := by
  have e1 : (e - r) / (e - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans e1))

variable {d : ℕ}

/-! ### The annuli -/

/-- The annulus `A_j = {x ≠ 0 : ⌈log |x|⌉ = j}`, i.e. `e^{j−1} < |x| ≤ e^j`. -/
def logAnnulus (d : ℕ) (j : ℤ) : Set (Rd d) := {x | x ≠ 0 ∧ ⌈Real.log ‖x‖⌉ = j}

theorem measurableSet_logAnnulus (j : ℤ) : MeasurableSet (logAnnulus d j) := by
  have h1 : MeasurableSet {x : Rd d | x ≠ 0} := (measurableSet_singleton (0 : Rd d)).compl
  have h2 : MeasurableSet {x : Rd d | ⌈Real.log ‖x‖⌉ = j} :=
    (Int.measurable_ceil.comp (Real.measurable_log.comp measurable_norm)) (measurableSet_singleton j)
  exact h1.inter h2

theorem norm_mem_of_mem_logAnnulus {j : ℤ} {x : Rd d} (hx : x ∈ logAnnulus d j) :
    Real.exp (j - 1) < ‖x‖ ∧ ‖x‖ ≤ Real.exp j := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx.1
  have h := Int.ceil_eq_iff.1 hx.2
  exact ⟨(Real.lt_log_iff_exp_lt hpos).1 h.1, (Real.log_le_iff_le_exp hpos).1 h.2⟩

theorem pairwise_disjoint_logAnnulus : Pairwise (Function.onFun Disjoint (logAnnulus d)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  rw [← hi.2, ← hj.2]

theorem iUnion_logAnnulus : ⋃ j, logAnnulus d j = {0}ᶜ := by
  ext x
  simp only [mem_iUnion, logAnnulus, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem zero_notMem_logAnnulus (j : ℤ) : (0 : Rd d) ∉ logAnnulus d j := fun h => h.1 rfl

/-- A compact subset of `ℝ^d ∖ {0}` meets only finitely many annuli. -/
theorem exists_finset_logAnnulus {K : Set (Rd d)} (hK : IsCompact K) (hK0 : K ⊆ {0}ᶜ) :
    ∃ s : Finset ℤ, ∀ j ∉ s, K ∩ logAnnulus d j = ∅ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, fun j _ => empty_inter _⟩
  obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hr : 0 < ‖x₀‖ := norm_pos_iff.2 (hK0 hx₀K)
  refine ⟨Finset.Icc ⌈Real.log ‖x₀‖⌉ ⌈Real.log R⌉, fun j hj => ?_⟩
  refine eq_empty_iff_forall_notMem.2 fun x ⟨hxK, hxA⟩ => hj ?_
  have hx : 0 < ‖x‖ := norm_pos_iff.2 hxA.1
  have h1 : ‖x₀‖ ≤ ‖x‖ := hx₀ hxK
  have h2 : ‖x‖ ≤ R := hR x hxK
  rw [Finset.mem_Icc, ← hxA.2]
  exact ⟨Int.ceil_mono (Real.log_le_log hr h1), Int.ceil_mono (Real.log_le_log hx h2)⟩

/-! ### The cut-offs -/

/-- The cut-off `c_j(x) = trapCut (e^{j−2}) (e^{j−1}) (e^j) (e^{j+1}) |x|`. -/
noncomputable def annulusCut (d : ℕ) (j : ℤ) (x : Rd d) : ℝ :=
  trapCut (Real.exp (j - 2)) (Real.exp (j - 1)) (Real.exp j) (Real.exp (j + 1)) ‖x‖

theorem continuous_annulusCut (j : ℤ) : Continuous (annulusCut d j) :=
  (continuous_trapCut _ _ _ _).comp continuous_norm

theorem annulusCut_nonneg (j : ℤ) (x : Rd d) : 0 ≤ annulusCut d j x := trapCut_nonneg _ _ _ _ _

theorem annulusCut_le_one (j : ℤ) (x : Rd d) : annulusCut d j x ≤ 1 := trapCut_le_one _ _ _ _ _

theorem annulusCut_eq_one {j : ℤ} {x : Rd d} (hx : x ∈ logAnnulus d j) : annulusCut d j x = 1 := by
  have h := norm_mem_of_mem_logAnnulus hx
  exact trapCut_eq_one (Real.exp_lt_exp.2 (by linarith)) (Real.exp_lt_exp.2 (by linarith)) h.1.le h.2

theorem annulusCut_eq_zero {j : ℤ} {x : Rd d} (hx : ‖x‖ ≤ Real.exp (j - 2) ∨ Real.exp (j + 1) ≤ ‖x‖) :
    annulusCut d j x = 0 := by
  rcases hx with hx | hx
  · exact trapCut_eq_zero_of_le (Real.exp_lt_exp.2 (by linarith)) hx
  · exact trapCut_eq_zero_of_ge (Real.exp_lt_exp.2 (by linarith)) hx

theorem tsupport_annulusCut_subset (j : ℤ) :
    tsupport (annulusCut d j) ⊆ {x | Real.exp (j - 2) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp (j + 1)} := by
  refine closure_minimal (fun x hx => ?_) ?_
  · by_contra h
    simp only [mem_ofPred_eq, not_and_or, not_le] at h
    exact hx (annulusCut_eq_zero (h.imp le_of_lt le_of_lt))
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem tsupport_annulusCut_subset_compl (j : ℤ) : tsupport (annulusCut d j) ⊆ {0}ᶜ := by
  intro x hx h
  have := (tsupport_annulusCut_subset j hx).1
  rw [mem_singleton_iff.1 h, norm_zero] at this
  exact (Real.exp_pos _).not_ge this

theorem hasCompactSupport_annulusCut (j : ℤ) : HasCompactSupport (annulusCut d j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) (Real.exp (j + 1))) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact annulusCut_eq_zero (Or.inr hx.le)

end LBMHigherDim
