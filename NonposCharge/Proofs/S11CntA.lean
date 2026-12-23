import NonposCharge.Proofs.S10DenA
import NonposCharge.Proofs.S10LimD
import NonposCharge.Proofs.S11WinA

/-!
# Proposition 11.17 (`prop:count`), part A1: internal metrics of pairs in `𝐀`

`polyA`: the set `𝐀` is a polycube. So the internal metric in `𝐀` is a coordinate of `annPair`, and internal distances of `e^{ξg} · D` in closed subsets of `𝐀` are jointly lsc (`lscA`).
`RP d` is the space of pairs of locally regular metrics with the topology of `annPair`. `um_proj`: projections of Borel sets are universally measurable conditions on `annPair D E`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den

variable {d : ℕ}

/-! ### `𝐀` is a polycube -/

theorem annA_eq_shell : (annA : Set (Space d)) = shell d (1 / 16) 16 := rfl

theorem mem_annA {x : Space d} : x ∈ (annA : Set (Space d)) ↔ 1 / 16 ≤ supD 0 x ∧ supD 0 x ≤ 16 := by
  rw [annA_eq_shell]; exact mem_shell_S11Fin (by norm_num) (by norm_num)

theorem isConnected_interior_annA (hd : 2 ≤ d) : IsConnected (interior (annA : Set (Space d))) := by
  set S : Set (Space d) := {x | 1 / 16 < supD 0 x ∧ supD 0 x < 16} with hS
  have hSo : S = obox 0 16 \ cbox 0 (1 / 16) := by
    ext x
    rw [Set.mem_sdiff, ← supD_lt_iff (by norm_num), ← supD_le_iff (by norm_num), not_le, and_comm]; rfl
  have hop : IsOpen S := by rw [hSo]; exact (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (HigherDimLFPP.DGZ.isClosed_cbox _ _)
  have hSA : S ⊆ annA := fun x hx => mem_annA.2 ⟨hx.1.le, hx.2.le⟩
  have hconn : IsPreconnected S := isPreconnected_of_forall_pair fun x hx y hy => by
    refine ⟨shell d (min (supD 0 x) (supD 0 y)) (max (supD 0 x) (supD 0 y)), fun w hw => ?_, ?_, ?_, ?_⟩
    · have h0 : 0 < min (supD 0 x) (supD 0 y) := lt_min (by linarith [hx.1]) (by linarith [hy.1])
      have := (mem_shell_S11Fin h0 (h0.le.trans min_le_max)).1 hw
      exact ⟨(lt_min hx.1 hy.1).trans_le this.1, this.2.trans_lt (max_lt hx.2 hy.2)⟩
    · have h0 : 0 < min (supD 0 x) (supD 0 y) := lt_min (by linarith [hx.1]) (by linarith [hy.1])
      exact (mem_shell_S11Fin h0 (h0.le.trans min_le_max)).2 ⟨min_le_left _ _, le_max_left _ _⟩
    · have h0 : 0 < min (supD 0 x) (supD 0 y) := lt_min (by linarith [hx.1]) (by linarith [hy.1])
      exact (mem_shell_S11Fin h0 (h0.le.trans min_le_max)).2 ⟨min_le_right _ _, le_max_right _ _⟩
    · have h0 : 0 < min (supD 0 x) (supD 0 y) := lt_min (by linarith [hx.1]) (by linarith [hy.1])
      exact (isConnected_shell_S11Fin hd h0 min_le_max).isPreconnected
  have hcl : (annA : Set (Space d)) ⊆ closure S := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_annA.1 hx
    have hs : 0 < supD 0 x := by linarith
    have hm : (1 : ℝ) ∈ closure (Ioo (1 / 16 / supD 0 x) (16 / supD 0 x)) := by
      rw [closure_Ioo (div_lt_div_of_pos_right (by norm_num) hs).ne]
      exact ⟨(div_le_one hs).2 h1, (one_le_div hs).2 h2⟩
    have h3 := map_mem_closure (f := fun t : ℝ => t • x) (by fun_prop) hm (t := S) fun t ht => by
      have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
      have e : supD 0 (t • x) = t * supD 0 x := by rw [supD_smul, abs_of_pos ht0]
      exact ⟨by rw [e]; exact (div_lt_iff₀ hs).1 ht.1, by rw [e]; exact (lt_div_iff₀ hs).1 ht.2⟩
    simpa using h3
  obtain ⟨x, hx⟩ := (isConnected_shell_S11Fin hd (show (0 : ℝ) < 1 by norm_num) (le_refl (1 : ℝ))).nonempty
  have hxS : x ∈ S := by
    have := (mem_shell_S11Fin (by norm_num) (by norm_num)).1 hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact ⟨⟨x, interior_maximal hSA hop hxS⟩, hconn.subset_closure (interior_maximal hSA hop) (interior_subset.trans hcl)⟩

/-- The index of the cube of side `1/16`. -/
theorem exists_index {t : ℝ} (h : |t| ≤ 16) : ∃ v : ℤ, v ∈ Icc (-256 : ℤ) 255 ∧ (v : ℝ) ≤ 16 * t ∧ 16 * t ≤ v + 1 ∧ (1 / 16 ≤ t → 1 ≤ v) ∧ (t ≤ -(1 / 16) → v ≤ -2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt 0 t with h0 | h0
  · refine ⟨min ⌊16 * t⌋ 255, ⟨le_min ?_ (by norm_num), min_le_right _ _⟩, ?_, ?_, fun h3 => le_min ?_ (by norm_num), fun h3 => absurd h3 (by linarith)⟩
    · exact Int.le_floor.2 (by push_cast; linarith)
    · exact (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
    · rcases min_choice ⌊16 * t⌋ 255 with h3 | h3 <;> rw [h3]
      · exact (Int.lt_floor_add_one _).le
      · push_cast; linarith
    · exact Int.le_floor.2 (by push_cast; linarith)
  · refine ⟨max (⌈16 * t⌉ - 1) (-256), ⟨le_max_right _ _, max_le ?_ (by norm_num)⟩, ?_, ?_, fun h3 => absurd h3 (by linarith), fun h3 => max_le ?_ (by norm_num)⟩
    · have : ⌈16 * t⌉ ≤ 0 := Int.ceil_le.2 (by push_cast; linarith)
      omega
    · rcases max_choice (⌈16 * t⌉ - 1) (-256) with h3 | h3 <;> rw [h3]
      · have := Int.ceil_lt_add_one (16 * t); push_cast; linarith
      · push_cast; linarith
    · have h3 : ((⌈16 * t⌉ - 1 : ℤ) : ℝ) ≤ (max (⌈16 * t⌉ - 1) (-256) : ℤ) := Int.cast_le.2 (le_max_left _ _)
      have := Int.le_ceil (16 * t)
      push_cast at h3 ⊢; linarith
    · have : ⌈16 * t⌉ ≤ -1 := Int.ceil_le.2 (by push_cast; linarith)
      omega

theorem annA_eq_cubeUnion : ∃ T : Finset (ℤ × Zd d), (annA : Set (Space d)) = cubeUnion T := by
  classical
  let I : Finset (Zd d) := (Fintype.piFinset fun _ : Fin d => Finset.Icc (-256 : ℤ) 255).filter fun v => ∃ i, 1 ≤ v i ∨ v i ≤ -2
  have e : (2 : ℝ) ^ (-((4 : ℤ) : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  refine ⟨I.image fun v => ((4 : ℤ), v), ?_⟩
  ext x
  simp only [cubeUnion, Finset.mem_image, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    choose v hv h3 h4 h5 h6 using fun i => exists_index (t := x i) (by simpa using h1 i)
    refine ⟨v, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (hv i), ?_⟩, fun i => ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, 1 / 16 ≤ |x i| := by
        by_contra hcon
        push Not at hcon
        exact h2 fun i => by simpa using hcon i
      refine ⟨i, ?_⟩
      rcases le_abs.1 hi with h | h
      exacts [Or.inl (h5 i h), Or.inr (h6 i (by linarith))]
    · change (2 : ℝ) ^ (-((4 : ℤ) : ℝ)) * _ ≤ _ ∧ _
      rw [e]; constructor <;> linarith [h3 i, h4 i]
  · rintro ⟨v, hv, hx⟩
    obtain ⟨hv1, i, hi⟩ := Finset.mem_filter.1 hv
    have hx' : ∀ i, 1 / 16 * (v i : ℝ) ≤ x i ∧ x i ≤ 1 / 16 * (v i + 1) := fun i => by have := hx i; rwa [e] at this
    refine ⟨fun k => ?_, fun h => ?_⟩
    · have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hv1 k)
      have h2 : (-256 : ℝ) ≤ v k := by exact_mod_cast h1.1
      have h3 : (v k : ℝ) ≤ 255 := by exact_mod_cast h1.2
      rw [PiLp.zero_apply, sub_zero, abs_le]
      constructor <;> linarith [(hx' k).1, (hx' k).2]
    · have h1 := h i
      rw [PiLp.zero_apply, sub_zero, abs_lt] at h1
      rcases hi with h2 | h2
      · have h3 : (1 : ℝ) ≤ v i := by exact_mod_cast h2
        linarith [(hx' i).1, h1.2]
      · have h3 : (v i : ℝ) ≤ -2 := by exact_mod_cast h2
        linarith [(hx' i).2, h1.1]

/-- `𝐀` as a polycube. -/
def polyA (hd : 2 ≤ d) : AIdx d := ⟨⟨⟨annA, Cor.isCompact_annA.isClosed⟩, annA_eq_cubeUnion, isConnected_interior_annA hd⟩, subset_rfl⟩

/-! ### Joint lower semicontinuity -/

/-- The internal metrics of one metric in `𝐀`. -/
def famA (D : ExtMetric (Space d)) : ∀ F : AIdx d, LSCOn F.1.1 := fun F => D.fam F.1

variable {T : Type*} [TopologicalSpace T] {D : T → ExtMetric (Space d)}

theorem lsc_internal (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famA (D t)) :
    LowerSemicontinuous fun p : T × (TA d × TA d) => ((D p.1).internalMetric annA) p.2 := by
  have h2 : LowerSemicontinuous fun p : T × (TA d × TA d) => famA (D p.1) (polyA hd) p.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      (g := fun p : T × (TA d × TA d) => ((famA (D p.1) (polyA hd) : LSCOn (polyA hd).1.1), (p.2 : TA d × TA d)))
      (((continuous_apply (polyA hd)).comp (hDc.comp continuous_fst)).prodMk continuous_snd)
  convert h2 using 2 with p
  exact ((hD p.1).fam_apply (polyA hd).1 p.2).symm

theorem lscA_fixed (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famA (D t)) (ξ : ℝ) (q : C(Space d, ℝ))
    {F : Set (Space d)} (hFc : IsClosed F) (hF : F ⊆ annA) :
    LowerSemicontinuous fun p : T × (TA d × TA d) => intDist (weylMet (D p.1) (wg ξ q)) F p.2.1 p.2.2 := by
  have hK : IsCompact (Subtype.val ⁻¹' F : Set (TA d)) := (hFc.preimage continuous_subtype_val).isCompact
  have h3 := S17.lowerSemicontinuous_weightedDistOn_of_isCompact (fun t => (D t).internalMetric (annA : Set (Space d))) (lsc_internal hd hD hDc)
    (w := wg ξ q ∘ Subtype.val) ((wg_cont ξ q).comp continuous_subtype_val) (fun x => wg_pos ξ q _) hK
  have hKc : IsClosed {p : T × (TA d × TA d) | (p.2.1 : Space d) ∈ F ∧ (p.2.2 : Space d) ∈ F} :=
    (hFc.preimage (by fun_prop)).inter (hFc.preimage (by fun_prop))
  classical
  convert lsc_ite hKc h3 using 2 with p
  have hw := (wg_cont ξ q).comp (hD p.1).continuous_val
  split_ifs with h
  · rw [weighted_internal _ hw (wg_pos ξ q) hF, weylMet_eq hw (wg_pos ξ q)]
    exact (D p.1).internal_weighted _ hw (wg_pos ξ q) F ⟨_, h.1⟩ ⟨_, h.2⟩
  · by_contra h2
    exact h (mem_of_intDist_lt (lt_top_iff_ne_top.2 h2))

theorem lscA' (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famA (D t)) {ξ : ℝ} (hξ : 0 ≤ ξ) {g : T → C(Space d, ℝ)}
    (hg : Continuous g) {F : Set (Space d)} (hFc : IsClosed F) (hF : F ⊆ annA) :
    LowerSemicontinuous fun p : T × (TA d × TA d) => intDist (weylMet (D p.1) (wg ξ (g p.1))) F p.2.1 p.2.2 := by
  have hg' : Continuous fun t => (g t).restrict (annA : Set (Space d)) := (ContinuousMap.continuous_restrict _).comp hg
  have h1 : ∀ q : C(Space d, ℝ), LowerSemicontinuous fun p : T × (TA d × TA d) =>
      ENNReal.ofReal (Real.exp (-(ξ * ‖(g p.1).restrict annA - q.restrict (annA : Set (Space d))‖))) * intDist (weylMet (D p.1) (wg ξ q)) F p.2.1 p.2.2 := fun q =>
    Den.lsc_mul (Real.continuous_exp.comp (continuous_const.mul ((hg'.comp continuous_fst).sub continuous_const).norm).neg) (fun _ => Real.exp_pos _)
      (lscA_fixed hd hD hDc ξ q hFc hF)
  convert lowerSemicontinuous_iSup h1 using 2 with p
  apply le_antisymm
  · refine le_iSup_of_le (g p.1) ?_
    rw [sub_self, norm_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · refine iSup_le fun q => weyl_compare (hD p.1) hξ _ _ (fun x hx => ?_) _ _
    exact ((g p.1).restrict annA - q.restrict (annA : Set (Space d))).norm_coe_le_norm ⟨x, hF hx⟩

/-- **Joint lower semicontinuity** of the internal distances of `e^{ξg} · D` in a closed subset of `𝐀`, for all points of `ℝ^d`. -/
theorem lscA (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famA (D t)) {ξ : ℝ} (hξ : 0 ≤ ξ) {g : T → C(Space d, ℝ)}
    (hg : Continuous g) {F : Set (Space d)} (hFc : IsClosed F) (hF : F ⊆ annA) :
    LowerSemicontinuous fun p : T × (Space d × Space d) => intDist (tiltMet ξ (g p.1) (D p.1)) F p.2.1 p.2.2 := by
  have h := lscA' hd hD hDc hξ hg hFc hF
  have hcl : IsClosed (annA : Set (Space d)) := Cor.isCompact_annA.isClosed
  let j : T × (TA d × TA d) → T × (Space d × Space d) := Prod.map id (Prod.map Subtype.val Subtype.val)
  have hj : IsClosedEmbedding j :=
    IsClosedEmbedding.id.prodMap (hcl.isClosedEmbedding_subtypeVal.prodMap hcl.isClosedEmbedding_subtypeVal)
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  have h1 := hj.isClosedMap _ ((lowerSemicontinuous_iff_isClosed_preimage.1 h) a)
  convert h1 using 1
  ext ⟨t, x, y⟩
  constructor
  · intro hp
    have hp' : intDist (tiltMet ξ (g t) (D t)) F x y ≤ a := hp
    have h2 := mem_of_intDist_lt (hp'.trans_lt (lt_top_iff_ne_top.2 ha))
    exact ⟨(t, ⟨x, hF h2.1⟩, ⟨y, hF h2.2⟩), hp', rfl⟩
  · rintro ⟨⟨t', x', y'⟩, hp, he⟩
    obtain ⟨rfl, rfl, rfl⟩ : t' = t ∧ (x' : Space d) = x ∧ (y' : Space d) = y := by simpa [j] using he
    exact hp

end NonposCharge.Proofs.Cnt
