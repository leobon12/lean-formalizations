import StrongConfluence.RfpDet
import StrongConfluence.ResCube
import StrongConfluence.CptUse

/-!
# The reference path, part 2: no ties implies uniqueness, one realization

| notion | Lean |
|---|---|
| the paths which avoid the open support `obox (ctr c) (κ side c)`, in the box `cbox 0 n` (the sets `A`, `B` are added) | `far κ A B c n` |
| there is no finite tie `F_hit = F_out`, for all dyadic cubes `c` with `σ side c ≤ 1` whose support is off `A ∪ B` | `NoTie κ σ E A B` |
| `K : [0,L] → ℝ^d` is **the** reference path from `A` to `B` | `IsRef E A B K L` |

The basic fact is about points, not paths: for `t ∈ [0,L]` the point `K(t)` is the only `x` with `E(A,x) ≤ t` and `E(x,B) ≤ L - t` (`IsRef.point`).
From it: uniqueness of the minimizer (`IsRef.unique`) and of the geodesic between any two points of `K` (`IsRef.subarc`), and measurability (part 3). `isRef_of_noTie` is the main result.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open StrongConfluence.Tkt StrongConfluence.Res
open scoped ENNReal

namespace StrongConfluence.Rfp
variable {d : ℕ} {E : ExtMetric (Space d)} {A B : Set (Space d)} {K Q : ℝ → Space d} {L M κ σ : ℝ}

/-- the constraint for `F_out`: off the open support, in a large box; `A` and `B` are added -/
def far (κ : ℝ) (A B : Set (Space d)) (c : Cube d) (n : ℕ) : Set (Space d) := (cbox 0 n \ obox (ctr c) (κ * side c)) ∪ (A ∪ B)

/-- no finite tie -/
def NoTie (κ σ : ℝ) (E : ExtMetric (Space d)) (A B : Set (Space d)) : Prop :=
  ∀ c : Cube d, σ * side c ≤ 1 → Disjoint (A ∪ B) (obox (ctr c) (κ * side c)) → ∀ n : ℕ, ¬(hit E A (cub c) B = intSetDist E (far κ A B c n) A B ∧ hit E A (cub c) B < ∞)

/-- **The reference path**: a minimizer from `A` to `B` of positive length, such that `K(t)` is the only point `x` with `E(A,x) ≤ t` and `E(x,B) ≤ L - t`. -/
structure IsRef (E : ExtMetric (Space d)) (A B : Set (Space d)) (K : ℝ → Space d) (L : ℝ) : Prop extends IsMinimizer E univ A B K L where
  pos : 0 < L
  point : ∀ t ∈ Icc 0 L, ∀ x, intSetDist E univ A {x} ≤ ENNReal.ofReal t → intSetDist E univ {x} B ≤ ENNReal.ofReal (L - t) → x = K t

/-! ### Consequences -/

/-- **Uniqueness of the minimizing curve by length.** -/
theorem IsRef.unique (h : IsRef E A B K L) (hQ : IsMinimizer E univ A B Q M) : M = L ∧ EqOn Q K (Icc 0 L) := by
  have h1 : M = L := (ENNReal.ofReal_eq_ofReal_iff hQ.nonneg h.nonneg).1 (hQ.length.trans h.length.symm)
  subst h1
  exact ⟨rfl, fun t ht => h.point t ht _ (hQ.dist_left ht).le (hQ.dist_right ht).le⟩

/-- **Every subarc of `K` is the unique geodesic between its ends.** -/
theorem IsRef.subarc (hE : E.IsLength) (h : IsRef E A B K L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    IsGeo E (fun u => K (s + u)) (t - s) ∧ ∀ (Q : ℝ → Space d) (M : ℝ), IsGeo E Q M → Q 0 = K s → Q M = K t → M = t - s ∧ EqOn Q (fun u => K (s + u)) (Icc 0 (t - s)) := by
  have hK := h.isGeo_univ hE
  refine ⟨hK.sub hs hst ht, fun Q M hQ h0 hM => ?_⟩
  have h1 := hQ.2 0 ⟨le_rfl, hQ.1⟩ M ⟨hQ.1, le_rfl⟩
  rw [h0, hM, hK.2 s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩, zero_sub, abs_neg, abs_of_nonneg hQ.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)] at h1
  have h2 : M = t - s := ((ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 hst) hQ.1).1 h1).symm
  subst h2
  refine ⟨rfl, fun u hu => h.point (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ?_ ?_⟩
  · refine (intSetDist_triangle_right A (K s) (Q u)).trans ?_
    rw [h.dist_left ⟨hs, hst.trans ht⟩, ← h0, intDist_univ hE, hQ.2 0 ⟨le_rfl, hQ.1⟩ u hu, zero_sub, abs_neg, abs_of_nonneg hu.1, ENNReal.ofReal_add hs hu.1]
  · rw [intSetDist_comm]
    refine (intSetDist_triangle_right B (K t) (Q u)).trans ?_
    rw [intSetDist_comm, h.dist_right ⟨hs.trans hst, ht⟩, ← hM, intDist_univ hE, hQ.2 _ ⟨hQ.1, le_rfl⟩ u hu, abs_of_nonneg (sub_nonneg.2 hu.2), ← ENNReal.ofReal_add (sub_nonneg.2 ht) (sub_nonneg.2 hu.2)]
    refine ENNReal.ofReal_le_ofReal (by linarith)

theorem IsRef.congr {K' : ℝ → Space d} (h : IsRef E A B K L) (hK : IsMinimizer E univ A B K' L) : IsRef E A B K' L :=
  ⟨hK, h.pos, fun t ht x h1 h2 => (h.point t ht x h1 h2).trans ((h.unique hK).2 ht).symm⟩

/-- the reference path from `B` to `A` is `K` run backwards -/
theorem IsRef.reverse (h : IsRef E A B K L) : IsRef E B A (fun u => K (L - u)) L :=
  ⟨h.toIsMinimizer.reverse, h.pos, fun t ht x h1 h2 => h.point (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x (by rwa [intSetDist_comm]) (by rwa [sub_sub_cancel, intSetDist_comm])⟩

/-! ### Small dyadic cubes -/

/-- a small dyadic cube around `x` whose support lies in a given neighbourhood -/
theorem exists_cube (κ σ : ℝ) {x : Space d} {U : Set (Space d)} (hU : U ∈ 𝓝 x) : ∃ c : Cube d, x ∈ cub c ∧ σ * side c ≤ 1 ∧ obox (ctr c) (κ * side c) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < min (ε / (√d * (|κ| + 1) + 1)) (1 / (|σ| + 1)) by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let s : ℝ := (2 : ℝ)⁻¹ ^ N
  have hs : 0 < s := by positivity
  let c : Cube d := (N, fun i => ⌊x i / s⌋)
  have hc : side c = s := rfl
  have hx : x ∈ cub c := mem_cub.2 fun i => by
    rw [hc]
    have h1 := Int.floor_le (x i / s)
    have h2 := (Int.lt_floor_add_one (x i / s)).le
    rw [le_div_iff₀ hs] at h1
    rw [div_le_iff₀ hs] at h2
    exact ⟨by simpa only [c, mul_comm s] using h1, by simpa only [c, mul_comm s] using h2⟩
  refine ⟨c, hx, ?_, fun y hy => hεU ?_⟩
  · rw [hc]
    have h1 := (lt_div_iff₀ (by positivity)).1 (hN.trans_le (min_le_right _ _))
    change s * _ < 1 at h1
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self σ) hs.le]
  · have h1 := (lt_div_iff₀ (by positivity)).1 (hN.trans_le (min_le_left _ _))
    have h2 : y ∈ cbox x ((|κ| + 1) * s) := fun i => by
      have a1 := (hy i).le
      have a2 := hx i
      rw [hc] at a1 a2
      have a3 : κ * s ≤ |κ| * s := mul_le_mul_of_nonneg_right (le_abs_self κ) hs.le
      calc |y i - x i| = |(y i - ctr c i) - (x i - ctr c i)| := by congr 1; ring
        _ ≤ |y i - ctr c i| + |x i - ctr c i| := abs_sub _ _
        _ ≤ _ := by linarith
    have h3 := Nrm.cbox_subset_closedBall x (by positivity) h2
    rw [Metric.mem_closedBall] at h3
    rw [Metric.mem_ball]
    refine h3.trans_lt (lt_of_le_of_lt ?_ h1)
    change _ ≤ s * _
    nlinarith

/-! ### The main step -/

theorem isCompact_far (hA : IsCompact A) (hB : IsCompact B) (c : Cube d) (n : ℕ) : IsCompact (far κ A B c n) := ((Nrm.isCompact_cbox 0 _).diff (Nrm.isOpen_obox _ _)).union (hA.union hB)

/-- the case of a point off `A ∪ B` -/
theorem point_of_noTie (hE : Reg E) (hA : IsCompact A) (hB : IsCompact B) (hT : NoTie κ σ E A B) (hK : IsMinimizer E univ A B K L) {t : ℝ} (ht : t ∈ Icc 0 L) {x : Space d} (hxA : x ∉ A) (hxB : x ∉ B)
    (h1 : intSetDist E univ A {x} ≤ ENNReal.ofReal t) (h2 : intSetDist E univ {x} B ≤ ENNReal.ofReal (L - t)) : x = K t := by
  by_contra hne
  have hKc : IsCompact (K '' Icc 0 L) := isCompact_Icc.image_of_continuousOn (hK.toIsArc.continuousOn hE)
  -- `x` is off the image of `K`
  have hxK : x ∉ K '' Icc 0 L := by
    rintro ⟨s, hs, rfl⟩
    rw [hK.dist_left hs, ENNReal.ofReal_le_ofReal_iff ht.1] at h1
    rw [hK.dist_right hs, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 ht.2)] at h2
    exact hne (congrArg K (le_antisymm h1 (by linarith)))
  obtain ⟨c, hxc, hσ, hc⟩ := exists_cube κ σ (((hA.union hB).union hKc).isClosed.isOpen_compl.mem_nhds (show x ∈ ((A ∪ B) ∪ K '' Icc 0 L)ᶜ from fun h => h.elim (fun h => h.elim hxA hxB) hxK))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K '' Icc 0 L ⊆ cbox 0 n := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ⟨n, hR.trans ((Metric.closedBall_subset_closedBall hn).trans (Nrm.closedBall_subset_cbox 0 _))⟩
  have hhit : hit E A (cub c) B ≤ ENNReal.ofReal L := by
    refine (hit_le_dist hE.isLength hxc).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2)]; congr 1; ring
  have hout : intSetDist E (far κ A B c n) A B ≤ ENNReal.ofReal L := intSetDist_le_len (hK.toIsArc.of_mapsTo fun s hs => Or.inl ⟨hn (mem_image_of_mem K hs), fun h => hc h (Or.inr (mem_image_of_mem K hs))⟩) hK.left hK.right
  refine hT c hσ (disjoint_left.2 fun y hy h => hc h (Or.inl hy)) n ⟨le_antisymm (hhit.trans (hK.length.le.trans (intSetDist_anti (subset_univ _) _ _))) (hout.trans (hK.length.le.trans (dist_le_hit hE.isLength))), hhit.trans_lt ENNReal.ofReal_lt_top⟩

/-- **How the preliminary estimate enters the section**: `K` a minimizer which stays in `S`, `P` an arc from `A` to `B` of length `≤ L + η` which meets `C`: then `F_out = L ≤ F_hit ≤ L + η`. -/
theorem gap_of_paths {S C : Set (Space d)} {P : ℝ → Space d} {η t : ℝ} (hE : E.IsLength) (hK : IsMinimizer E univ A B K L) (hKS : MapsTo K (Icc 0 L) S) (hP : IsArc E univ P M) (h0 : P 0 ∈ A) (h1 : P M ∈ B) (hM : M ≤ L + η) (ht : t ∈ Icc 0 M) (hC : P t ∈ C) :
    intSetDist E S A B = ENNReal.ofReal L ∧ ENNReal.ofReal L ≤ hit E A C B ∧ hit E A C B ≤ ENNReal.ofReal (L + η) :=
  ⟨(hK.of_mapsTo (subset_univ S) hKS).length.symm, hK.length.le.trans (dist_le_hit hE), (hit_le_len h0 h1 ht hC).trans (hP.len.trans_le (ENNReal.ofReal_le_ofReal hM))⟩

theorem NoTie.symm (h : NoTie κ σ E A B) : NoTie κ σ E B A := fun c hc hd n ht => h c hc (by rwa [union_comm]) n (by rwa [hit_symm, intSetDist_comm, far, union_comm A B])

theorem minimizer_one (hE : Reg E) (hC : Cpt.Confined E) (hA : IsCompact A) (hB : IsCompact B) (hfin : intSetDist E univ A B < ∞) : ∃ (K : ℝ → Space d) (L : ℝ), IsMinimizer E univ A B K L := by
  have e : weylMet E (fun _ => ((1 : PosReal) : ℝ)) = E := (NonposCharge.Proofs.Nor.weylMet_const hE 1).trans (NonposCharge.Proofs.Nor.smulMet_one _)
  have := hC.minimizer hE (lo := 1) (Λ := 1) (w := fun _ => ((1 : PosReal) : ℝ)) one_pos continuous_const (fun _ => le_rfl) (fun _ => le_rfl) hA hB (by rwa [e])
  rwa [e] at this

/-- the case of a point of `A` -/
theorem point_of_mem_left (hE : Reg E) (hC : Cpt.Confined E) (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hT : NoTie κ σ E A B) (hK : IsMinimizer E univ A B K L) {t : ℝ} (ht : t ∈ Icc 0 L) {x : Space d} (hxA : x ∈ A)
    (h2 : intSetDist E univ {x} B ≤ ENNReal.ofReal (L - t)) : x = K t := by
  have h3 : intSetDist E univ A B ≤ intSetDist E univ {x} B := intSetDist_mono_sets (singleton_subset_iff.2 hxA) Subset.rfl
  have h4 := (hK.length.le.trans h3).trans h2
  rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 ht.2)] at h4
  obtain rfl : t = 0 := le_antisymm (by linarith) ht.1
  rw [sub_zero] at h2
  have hL := hK.pos hAB
  obtain ⟨Q, M, hQ⟩ := minimizer_one hE hC (isCompact_singleton (x := x)) hB (h2.trans_lt ENNReal.ofReal_lt_top)
  have h5 : intSetDist E univ {x} B = ENNReal.ofReal L := le_antisymm h2 (hK.length.le.trans h3)
  obtain rfl : M = L := (ENNReal.ofReal_eq_ofReal_iff hQ.nonneg hK.nonneg).1 (hQ.length.trans h5)
  have h0 : Q 0 = x := hQ.left
  have hQ' : IsMinimizer E univ A B Q M := ⟨hQ.toIsArc, h0 ▸ hxA, hQ.right, hK.length⟩
  have h6 : EqOn Q K (Ioo 0 M) := fun u hu => point_of_noTie hE hA hB hT hK ⟨hu.1.le, hu.2.le⟩ (hQ'.notMem_left ⟨hu.1, hu.2.le⟩) (hQ'.notMem_right ⟨hu.1.le, hu.2⟩) (hQ'.dist_left ⟨hu.1.le, hu.2.le⟩).le (hQ'.dist_right ⟨hu.1.le, hu.2.le⟩).le
  have h7 : EqOn Q K (Icc 0 M) := h6.of_subset_closure (hQ.toIsArc.continuousOn hE) (hK.toIsArc.continuousOn hE) Ioo_subset_Icc_self (closure_Ioo hL.ne).ge
  exact h0.symm.trans (h7 ⟨le_rfl, hL.le⟩)

/-- **No ties: every minimizer is the reference path.** -/
theorem isRef_of_noTie (hE : Reg E) (hC : Cpt.Confined E) (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hT : NoTie κ σ E A B) (hK : IsMinimizer E univ A B K L) : IsRef E A B K L := by
  refine ⟨hK, hK.pos hAB, fun t ht x h1 h2 => ?_⟩
  by_cases hxA : x ∈ A
  · exact point_of_mem_left hE hC hA hB hAB hT hK ht hxA h2
  by_cases hxB : x ∈ B
  · have h3 := point_of_mem_left (t := L - t) hE hC hB hA hAB.symm hT.symm hK.reverse ⟨by linarith [ht.2], by linarith [ht.1]⟩ hxB (by rwa [intSetDist_comm, sub_sub_cancel])
    rwa [sub_sub_cancel] at h3
  · exact point_of_noTie hE hA hB hT hK ht hxA hxB h1 h2

/-- existence, with `0 < E(A,B) < ∞` -/
theorem exists_isRef (hE : Reg E) (hC : Cpt.Confined E) (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hT : NoTie κ σ E A B) (hfin : intSetDist E univ A B < ∞) : ∃ (K : ℝ → Space d) (L : ℝ), IsRef E A B K L := by
  obtain ⟨K, L, hK⟩ := minimizer_one hE hC hA hB hfin
  exact ⟨K, L, isRef_of_noTie hE hC hA hB hAB hT hK⟩

end StrongConfluence.Rfp
