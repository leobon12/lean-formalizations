import ThickPoints.StatementBDefs
import ThickPoints.StatementCheckHeight
import PositiveQMetric.S04.PathApproximation
import NonposCharge.Defs.ABPath

/-!
# Checks of the first passage words of `StatementBDefs.lean`

* `passageLength_ne_top_iff`: the length `L_ξ(f,P)` is finite exactly for rectifiable `P`; `passageDist_eq_rectifiable`: "restricting to rectifiable paths".
* `passageDist_eq_weightedDistanceIn`: for an open `U`, and `..._of_convex` for a compact convex one (the cube `Q_2`), the distance is the one of the libraries, the infimum of `∫_0^1 e^{-ξ f(P)} |P'| dt` over the piecewise `C¹` paths, "polygonal paths suffice".
* `passageDist_pos_lt_top` (points in an open connected set), `passageDist_sets_pos_lt_top` (disjoint compact sets), `passageDist_crossings_pos_lt_top` (`𝒜`): these distances are in `(0,∞)`, so `toReal` and `log` have no default values in Theorem 10.1.
* `isLUB_passageHeight`: `J_n(f, Γ)` is the supremum over `P ∈ Γ` of `J_n(f,P) = -ξ^{-1} log(2^n L_ξ(f,P))`.
* `isMedian_passageHeight`: a median of the distance and a median of `J_n` are the same thing: `m ↦ -ξ^{-1} log(2^n m)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped unitInterval ENNReal

namespace ThickPoints.ST2

variable {d : ℕ}

/-! ### Rectifiable paths -/

theorem curveLength_extend (P : Curve d) : curveLength (IccExtend zero_le_one P) 0 1 = eVariationOn P univ := by
  unfold curveLength IccExtend
  rw [eVariationOn.comp_eq_of_monotoneOn (P : I → Space d) (projIcc (0 : ℝ) 1 zero_le_one) ((monotone_projIcc zero_le_one).monotoneOn _)]
  congr 1
  exact eq_univ_of_forall fun t => ⟨t, t.2, projIcc_val zero_le_one t⟩

theorem exists_weight_bounds {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) (P : Curve d) :
    ∃ m M : ℝ, 0 < m ∧ ∀ s ∈ Icc (0 : ℝ) 1, m ≤ Real.exp (-ξ * f (IccExtend zero_le_one P s)) ∧ Real.exp (-ξ * f (IccExtend zero_le_one P s)) ≤ M := by
  have hc : Continuous fun s => Real.exp (-ξ * f (IccExtend zero_le_one P s)) := by
    have := P.continuous.Icc_extend' (h := zero_le_one (α := ℝ)); fun_prop
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ))) hc.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ))) hc.continuousOn
  exact ⟨_, _, Real.exp_pos _, fun s hs => ⟨ha hs, hb hs⟩⟩

/-- `L_ξ(f,P) < ∞` if and only if `P` is rectifiable. -/
theorem passageLength_ne_top_iff {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) (P : Curve d) : passageLength ξ f P ≠ ∞ ↔ eVariationOn P univ ≠ ∞ := by
  obtain ⟨m, M, hm, h⟩ := exists_weight_bounds hf ξ P
  rw [← curveLength_extend]
  exact ⟨fun h1 h2 => h1 (weightedLength_eq_top hm zero_le_one (fun s hs => (h s hs).1) h2), fun h1 => weightedLength_ne_top (fun s hs => (h s hs).2) h1⟩

theorem passageDist_eq_rectifiable {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) (Γ : Set (Curve d)) :
    passageDist ξ f Γ = passageDist ξ f {P ∈ Γ | eVariationOn P univ ≠ ∞} := by
  refine le_antisymm (iInf_le_iInf_of_subset fun P hP => hP.1) (le_iInf₂ fun P hP => ?_)
  by_cases h : passageLength ξ f P = ∞
  · rw [h]; exact le_top
  · exact iInf₂_le P ⟨hP, (passageLength_ne_top_iff hf ξ P).1 h⟩

/-! ### The distance of the libraries -/

theorem passageDist_eq_weyl (ξ : ℝ) (f : Space d → ℝ) (U : Set (Space d)) (x y : Space d) :
    passageDist ξ f (pathsBetween {x} {y} U) = weylDistOn (fun z => Real.exp (-ξ * f z)) U x y := by
  apply le_antisymm
  · refine le_weylDistOn fun P hc h0 h1 hU => ?_
    refine (iInf₂_le (⟨fun t : I => P t, continuousOn_iff_continuous_domRestrict.1 hc⟩ : Curve d) ⟨h0, h1, fun t => hU t.2⟩).trans (le_of_eq ?_)
    exact weightedLength_congr fun s hs => IccExtend_of_mem zero_le_one _ hs
  · refine le_iInf₂ fun P hP => ?_
    have h := P.continuous.Icc_extend' (h := zero_le_one (α := ℝ))
    refine weylDistOn_le h.continuousOn ?_ ?_ fun s hs => ?_
    · rw [IccExtend_of_mem zero_le_one _ (left_mem_Icc.2 zero_le_one)]; exact hP.1
    · rw [IccExtend_of_mem zero_le_one _ (right_mem_Icc.2 zero_le_one)]; exact hP.2.1
    · rw [IccExtend_of_mem zero_le_one _ hs]; exact hP.2.2 _

theorem passageDist_eq_weightedDistanceIn {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {U : Set (Space d)} (hU : IsOpen U) (x y : Space d) :
    passageDist ξ f (pathsBetween {x} {y} U) = weightedDistanceIn (-ξ) f U x y := by
  rw [passageDist_eq_weyl, ← S04.euclidean_weightedDistOn]
  exact (S04.weightedDistanceIn_eq_euclidean_weightedDistOn (-ξ) ⟨f, hf⟩ hU x y).symm

theorem passageDist_eq_weightedDistanceIn_of_convex {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {U : Set (Space d)} (hU : IsCompact U) (hc : Convex ℝ U) (x y : Space d) :
    passageDist ξ f (pathsBetween {x} {y} U) = weightedDistanceIn (-ξ) f U x y := by
  rw [passageDist_eq_weyl, ← S04.euclidean_weightedDistOn]
  exact (S04.weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex (-ξ) ⟨f, hf⟩ hU hc x y).symm

theorem passageDist_sets (ξ : ℝ) (f : Space d → ℝ) (A B U : Set (Space d)) :
    passageDist ξ f (pathsBetween A B U) = ⨅ x ∈ A, ⨅ y ∈ B, passageDist ξ f (pathsBetween {x} {y} U) := by
  apply le_antisymm
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => iInf_le_iInf_of_subset ?_
    rintro P ⟨h0, h1, h2⟩
    exact ⟨h0 ▸ hx, h1 ▸ hy, h2⟩
  · exact le_iInf₂ fun P hP => iInf₂_le_of_le (P 0) hP.1 (iInf₂_le_of_le (P 1) hP.2.1 (iInf₂_le P ⟨rfl, rfl, hP.2.2⟩))

theorem passageDist_sets_eq_setDist {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) (A B : Set (Space d)) :
    passageDist ξ f (pathsBetween A B univ) = NonposCharge.setDist (fun p => NonposCharge.plDist (-ξ) f p.1 p.2) A B := by
  rw [passageDist_sets]
  simp only [passageDist_eq_weightedDistanceIn hf ξ isOpen_univ, NonposCharge.setDist, NonposCharge.plDist_eq (-ξ) hf]

/-! ### No default values -/

theorem passageDist_pos_lt_top {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    0 < passageDist ξ f (pathsBetween {x} {y} U) ∧ passageDist ξ f (pathsBetween {x} {y} U) < ∞ := by
  have hj := HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected hU hUc.isPreconnected hx hy
  rw [passageDist_eq_weightedDistanceIn hf ξ hU, weightedDistanceIn_eq_ofReal (-ξ) hf hj]
  exact ⟨ENNReal.ofReal_pos.2 (HigherDimLFPP.lfppDistOn_pos hf hxy hj), ENNReal.ofReal_lt_top⟩

theorem passageDist_sets_pos_lt_top {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hA' : A.Nonempty) (hB' : B.Nonempty) :
    0 < passageDist ξ f (pathsBetween A B univ) ∧ passageDist ξ f (pathsBetween A B univ) < ∞ := by
  rw [passageDist_sets_eq_setDist hf]
  obtain ⟨x, hx, y, hy, h⟩ := NonposCharge.exists_setDist_eq (NonposCharge.continuous_plDist (-ξ) hf).lowerSemicontinuous hA hB hA' hB'
  rw [h]
  exact ⟨NonposCharge.plDist_pos (-ξ) hf fun hxy : x = y => Set.disjoint_left.1 hAB hx (hxy ▸ hy), NonposCharge.plDist_lt_top (-ξ) hf x y⟩

theorem crossings_eq : crossings d = pathsBetween (cube 1) (frontier (cube 2)) (cube 2) := by
  ext P; simp only [crossings, pathsBetween, mem_ofPred_eq]; tauto

theorem convex_cube (s : ℝ) : Convex ℝ (cube s : Set (Space d)) := by
  intro x hx y hy a b ha hb hab i
  have h1 : |a * x i + b * y i| ≤ a * s + b * s := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb))
  rw [← add_mul, hab, one_mul] at h1
  simpa using h1

theorem passageDist_crossings_pos_lt_top (hd : 0 < d) {f : Space d → ℝ} (hf : Continuous f) (ξ : ℝ) :
    0 < passageDist ξ f (crossings d) ∧ passageDist ξ f (crossings d) < ∞ := by
  rw [crossings_eq]
  obtain ⟨P, hP⟩ := ST.crossings_nonempty hd
  have hdis : Disjoint (cube 1) (frontier (cube 2) : Set (Space d)) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, hi⟩ := ((ST.mem_frontier_cube two_pos).1 hx').2
    have := hx i
    rw [hi] at this; norm_num at this
  constructor
  · refine (passageDist_sets_pos_lt_top hf ξ (ST.isCompact_cube 1) ((ST.isCompact_cube 2).of_isClosed_subset isClosed_frontier (ST.isCompact_cube 2).isClosed.frontier_subset) hdis ⟨_, hP.2.1⟩ ⟨_, hP.2.2⟩).1.trans_le ?_
    exact iInf_le_iInf_of_subset fun Q hQ => ⟨hQ.1, hQ.2.1, fun _ => mem_univ _⟩
  · rw [passageDist_sets]
    have hx : P 0 ∈ (cube 2 : Set (Space d)) := hP.1 0
    have hy : P 1 ∈ (cube 2 : Set (Space d)) := hP.1 1
    refine (iInf₂_le_of_le (P 0) hP.2.1 (iInf₂_le (P 1) hP.2.2)).trans_lt ?_
    rw [passageDist_eq_weightedDistanceIn_of_convex hf ξ (ST.isCompact_cube 2) (convex_cube 2), weightedDistanceIn_eq_ofReal (-ξ) hf (HigherDimLFPP.PcwJoined.of_convex (convex_cube 2) hx hy)]
    exact ENNReal.ofReal_lt_top

/-! ### `J_n` -/

theorem height_antitone {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : -ξ⁻¹ * Real.log (2 ^ n * t) ≤ -ξ⁻¹ * Real.log (2 ^ n * s) :=
  mul_le_mul_of_nonpos_left (Real.log_le_log (by positivity) (by gcongr)) (by simpa using hξ.le)

/-- `J_n(f, Γ)` is the least upper bound of the numbers `J_n(f,P) = -ξ^{-1} log(2^n L_ξ(f,P))` over the rectifiable `P ∈ Γ`. -/
theorem isLUB_passageHeight {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) (f : Space d → ℝ) (Γ : Set (Curve d)) (h0 : 0 < passageDist ξ f Γ) (h1 : passageDist ξ f Γ < ∞) :
    IsLUB ((fun P => -ξ⁻¹ * Real.log (2 ^ n * (passageLength ξ f P).toReal)) '' {P ∈ Γ | passageLength ξ f P ≠ ∞}) (passageHeight ξ n f Γ) := by
  have hr := ENNReal.toReal_pos h0.ne' h1.ne
  constructor
  · rintro _ ⟨P, ⟨hP, hP'⟩, rfl⟩
    exact height_antitone hξ n hr (ENNReal.toReal_mono hP' (iInf₂_le P hP))
  · intro u hu
    refine le_of_forall_gt fun c hc => ?_
    let g : ℝ → ℝ := fun s => -ξ⁻¹ * Real.log (2 ^ n * s)
    have hg : ContinuousAt g (passageDist ξ f Γ).toReal := by
      have : 2 ^ n * (passageDist ξ f Γ).toReal ≠ 0 := by positivity
      exact continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).log this)
    by_contra hcon
    have hc' : c ≤ passageHeight ξ n f Γ := not_lt.1 hcon
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg (c - u) (sub_pos.2 hc)
    have hlt : passageDist ξ f Γ < passageDist ξ f Γ + ENNReal.ofReal δ := ENNReal.lt_add_right h1.ne (by simpa using hδ)
    obtain ⟨P, hP, hPlt⟩ : ∃ P ∈ Γ, passageLength ξ f P < passageDist ξ f Γ + ENNReal.ofReal δ := by
      by_contra h
      push Not at h
      exact absurd (le_iInf₂ h) (not_le.2 hlt)
    have hPt : passageLength ξ f P ≠ ∞ := (hPlt.trans_le le_top).ne
    have h2 : (passageDist ξ f Γ).toReal ≤ (passageLength ξ f P).toReal := ENNReal.toReal_mono hPt (iInf₂_le P hP)
    have h3 : (passageLength ξ f P).toReal < (passageDist ξ f Γ).toReal + δ := by
      have := (ENNReal.toReal_lt_toReal hPt (ENNReal.add_ne_top.2 ⟨h1.ne, ENNReal.ofReal_ne_top⟩)).2 hPlt
      rwa [ENNReal.toReal_add h1.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at this
    have h4 := hball (x := (passageLength ξ f P).toReal) (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h2)]; linarith)
    have h5 : g (passageLength ξ f P).toReal ≤ u := hu ⟨P, ⟨hP, hPt⟩, rfl⟩
    have h6 := (abs_lt.1 (Real.dist_eq _ _ ▸ h4)).1
    change c ≤ g _ at hc'
    linarith

/-- The two forms of the median convention: `m` is a median of the distance `X > 0` if and only if `-ξ^{-1} log(2^n m)` is a median of `-ξ^{-1} log(2^n X)`. -/
theorem isMedian_passageHeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) {X : Ω → ℝ} (hX : ∀ ω, 0 < X ω) {m : ℝ} (hm : 0 < m) :
    IsMedian P (fun ω => -ξ⁻¹ * Real.log (2 ^ n * X ω)) (-ξ⁻¹ * Real.log (2 ^ n * m)) ↔ IsMedian P X m := by
  have key : ∀ s t : ℝ, 0 < s → 0 < t → (-ξ⁻¹ * Real.log (2 ^ n * t) ≤ -ξ⁻¹ * Real.log (2 ^ n * s) ↔ s ≤ t) := fun s t hs ht => by
    rw [neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ (inv_pos.2 hξ), Real.log_le_log_iff (by positivity) (by positivity), mul_le_mul_iff_right₀ (by positivity)]
  unfold IsMedian
  simp only [key _ _ (hX _) hm, key _ _ hm (hX _)]
  exact and_comm

end ThickPoints.ST2
