import SubcriticalLimit.SkelDef
import NonposCharge.Proofs.S14TaiLab
import NonposCharge.Proofs.S02BandCov
import NonposCharge.Proofs.S05MtaMes

/-!
# Locality of the good⁺ vertices (the finite range of dependence in the proof of Proposition 3.2)

For a family `D` of strong metrics the events `¬ Gp l v` are, up to one null set for all `l`, `v`, events `B l v` of the noise in the box
`vertexBox d R l v` = scales `(0, 2^{-l}]`, points within `(3 + R) 2^{-l}` of `2^{-l} v`. So they have the finite range `6 + 2 R` in lattice units, and they are
independent of the noise of the larger scales, in particular of `(H_t)_{0 ≤ t ≤ n}` if `l ≥ λ(n)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open AllChargeCovariance (IsStrongMetric)
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf)
open SubcriticalLimit.Skel
open scoped NNReal ENNReal

namespace SubcriticalLimit.A02

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

section Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the (completed) `σ`-algebra of the noise of the scales `≤ r`, at all points -/
@[instance_reducible] def fineSig (S : Setup K P) (r : ℝ) : MeasurableSpace Ω := noiseBlockSigma P S.W (Ioc 0 r ×ˢ univ)

/-- the (completed) `σ`-algebra of the noise of the scales `> r`, at all points -/
@[instance_reducible] def coarseSig (S : Setup K P) (r : ℝ) : MeasurableSpace Ω := noiseBlockSigma P S.W (Ioi r ×ˢ univ)

theorem fineSig_le (S : Setup K P) (r : ℝ) : fineSig S r ≤ ‹MeasurableSpace Ω› := wnsComplete_le _ P

theorem coarseSig_le (S : Setup K P) (r : ℝ) : coarseSig S r ≤ ‹MeasurableSpace Ω› := wnsComplete_le _ P

theorem fineSig_mono (S : Setup K P) {r r' : ℝ} (h : r ≤ r') : fineSig S r ≤ fineSig S r' :=
  noiseBlockSigma_mono (prod_mono (Ioc_subset_Ioc_right h) subset_rfl)

/-- the noise of the scales `≤ r` is independent of the noise of the scales `> r` -/
theorem indep_fine_coarse (S : Setup K P) (r : ℝ) : Indep (fineSig S r) (coarseSig S r) P := by
  have hdis : Disjoint (Ioc 0 r ×ˢ (univ : Set (Space d))) (Ioi r ×ˢ univ) :=
    disjoint_left.2 fun p h1 h2 => absurd h1.1.2 (not_le.2 h2.1)
  let F : Bool → Set (ℝ × Space d) := fun b => cond b (Ioc 0 r ×ˢ univ) (Ioi r ×ˢ univ)
  have hF : Pairwise fun i j => Disjoint (F i) (F j) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact hdis.symm
    · exact hdis
    · exact absurd rfl h
  exact (iIndep_noiseBlockSigma S.whiteNoise F hF).indep (i := true) (j := false) (by simp)

/-- `H_{s,t}` is a function of the noise of the scales `> r` if `r ≤ 2^{-t}` -/
theorem measurable_H_coarse (S : Setup K P) {r s t : ℝ} (hst : s ≤ t) (hr : r ≤ (2 : ℝ) ^ (-t)) (x : Space d) :
    Measurable[coarseSig S r] (S.H s t x) := by
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  have h := measurable_noiseBlockSigma (S.measurable_H hst x) (bandKer_supported hR (mem_univ x) s t) ((S.band_le hst).ae_eq x)
  exact h.mono (noiseBlockSigma_mono fun p hp => ⟨hr.trans_lt hp.1.1, mem_univ _⟩) le_rfl

/-- `H_{s,t}` is a function of the noise of the scales `≤ r` if `2^{-s} ≤ r` -/
theorem measurable_H_fine (S : Setup K P) {r s t : ℝ} (hst : s ≤ t) (hr : (2 : ℝ) ^ (-s) ≤ r) (x : Space d) :
    Measurable[fineSig S r] (S.H s t x) := by
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  have h := measurable_noiseBlockSigma (S.measurable_H hst x) (bandKer_supported hR (mem_univ x) s t) ((S.band_le hst).ae_eq x)
  exact h.mono (noiseBlockSigma_mono fun p hp => ⟨⟨(Real.rpow_pos_of_pos two_pos _).trans hp.1.1, hp.1.2.trans hr⟩, mem_univ _⟩) le_rfl

omit [NeZero d] in
theorem two_rpow_div_log (t : ℝ) : (2 : ℝ) ^ (-(t / Real.log 2)) = Real.exp (-t) := by
  rw [Real.rpow_def_of_pos two_pos]
  congr 1
  have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- the `σ`-algebra of the fields `(H_t(x))`, `0 ≤ t ≤ T`, `x ∈ ℝ^d` -/
@[instance_reducible] def heightSig (S : Setup K P) (T : ℝ) : MeasurableSpace Ω := ⨆ t ∈ Icc 0 T, ⨆ x : Space d, MeasurableSpace.comap (Mx.Ht S t x) inferInstance

theorem measurable_Ht (S : Setup K P) {t T : ℝ} (h0 : 0 ≤ t) (hT : t ≤ T) (x : Space d) : Measurable[heightSig S T] (Mx.Ht S t x) :=
  Measurable.of_comap_le (le_iSup₂_of_le t ⟨h0, hT⟩ (le_iSup_of_le x le_rfl))

theorem heightSig_le (S : Setup K P) (T : ℝ) : heightSig S T ≤ coarseSig S (Real.exp (-T)) := by
  refine iSup₂_le fun t ht => iSup_le fun x => Measurable.comap_le ?_
  refine measurable_H_coarse S (div_nonneg ht.1 (Real.log_nonneg one_le_two)) ?_ x
  rw [two_rpow_div_log]
  exact Real.exp_le_exp.2 (neg_le_neg ht.2)

/-- **The noise of the scales `≤ e^{-T}` is independent of `(H_t)_{0 ≤ t ≤ T}`.** -/
theorem indep_fine_height (S : Setup K P) (T : ℝ) : Indep (fineSig S (Real.exp (-T))) (heightSig S T) P :=
  indep_of_indep_of_le_right (indep_fine_coarse S _) (heightSig_le S T)

omit [NeZero d] in
theorem msh_le_exp {n l : ℕ} (h : lam n ≤ l) : msh l ≤ Real.exp (-(n : ℝ)) := by
  rw [← two_rpow_div_log, msh_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ((le_lam n).trans (by exact_mod_cast h)))

omit [NeZero d] in
theorem vertexBox_subset_fine (R : ℝ) (l : ℕ) (v : Zd d) : vertexBox d R l v ⊆ Ioc 0 (msh l) ×ˢ univ := fun p hp => by
  rw [msh_eq_rpow]; exact ⟨hp.1, mem_univ _⟩

omit [NeZero d] in
/-- the boxes of the level `l + 1` which enter in `Gp l v` lie in the box of `(l, v)` -/
theorem vertexBox_succ_subset {R : ℝ} (hR : 0 ≤ R) {l : ℕ} {u v : Zd d} (h : WithinInf 2 u (2 • v)) : vertexBox d R (l + 1) u ⊆ vertexBox d R l v := by
  have hs := msh_pos l
  rintro p ⟨hp, y, hy, w, hw, hyw⟩
  rw [vertexBox, ← msh_eq_rpow]
  rw [← msh_eq_rpow, msh_succ] at hp hw hy
  refine ⟨⟨hp.1, hp.2.trans (by linarith)⟩, y, fun i => ?_, w, ?_, hyw⟩
  · have h1 := abs_lt.1 (hy i)
    have h2 : |(u i : ℝ) - 2 * v i| ≤ 2 := by
      have := h i
      rw [Pi.smul_apply, nsmul_eq_mul] at this
      exact_mod_cast this
    have h2 := abs_le.1 h2
    rw [HigherDimLFPP.DGZ.latPt_apply] at h1 ⊢
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · rw [mem_closedBall_zero_iff] at hw ⊢
    exact hw.trans (by nlinarith)

end Noise

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ}

omit [NeZero d] in
theorem mem_cbox_of_ladj {l : ℕ} {v v' : Zd d} (h : LAdj v v') : latPt (msh l) v' ∈ cbox (latPt (msh l) v) (2 * msh l) := fun i => by
  have h1 : |(v i : ℝ) - v' i| ≤ 1 := by
    have h2 : |v i - v' i| ≤ ∑ j, |v j - v' j| := Finset.single_le_sum (f := fun j => |v j - v' j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : ∑ j, |v j - v' j| = 1 := h
    exact_mod_cast h2.trans h3.le
  have hs := msh_pos l
  rw [HigherDimLFPP.DGZ.latPt_apply, HigherDimLFPP.DGZ.latPt_apply, ← mul_sub, abs_mul, abs_of_pos hs, abs_sub_comm]
  nlinarith

/-- one edge cost is almost surely a function of the noise near the edge -/
theorem exists_local_ec (hd : 3 ≤ d) (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) {ζ q : ℝ} (hζ : 0 < ζ) (hD : IsStrongMetric ζ q (D ζ))
    (l : ℕ) {v v' : Zd d} (h : LAdj v v') :
    ∃ Y : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W (vertexBox d R l v)] Y ∧ ∀ᵐ ω ∂P, ec S D ζ l v v' ω = Y ω := by
  have := S.isProbabilityMeasure
  have hs := msh_pos l
  have hsub : (vertexPoly l v : Set (Space d)) ⊆ obox (latPt ((2 : ℝ) ^ (-(l : ℝ))) v) (3 * (2 : ℝ) ^ (-(l : ℝ))) := fun x hx i => by
    have h := hx i
    rw [← msh_eq_rpow] at h ⊢
    linarith
  obtain ⟨G, hG, hGe⟩ := exists_local_fam hd hD.strong S hR (HigherDimLFPP.DGZ.isOpen_obox _ _) (l : ℝ≥0) (vertexPoly l v) hsub
  rw [NNReal.coe_natCast] at hG
  have m1 : latPt (msh l) v ∈ (vertexPoly l v).1 := by
    change _ ∈ cbox _ _
    rw [← msh_eq_rpow]
    exact fun i => by rw [sub_self, abs_zero]; positivity
  have m2 : latPt (msh l) v' ∈ (vertexPoly l v).1 := by
    change _ ∈ cbox _ _
    rw [← msh_eq_rpow]
    exact mem_cbox_of_ladj h
  let p : (vertexPoly l v).1 × (vertexPoly l v).1 := (⟨_, m1⟩, ⟨_, m2⟩)
  have he : Measurable fun M : LSCOn (vertexPoly l v).1 => M p :=
    (Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (continuous_id.prodMk continuous_const)).measurable
  refine ⟨fun ω => G ω p, he.comp hG, ?_⟩
  filter_upwards [hGe, axioms_locallyRegular hd hζ hD.strong P _ (isLGFPlusCont_fineBelow hd S (l : ℝ≥0))] with ω h1 h2
  rw [← h1, h2.fam_apply]
  change intDist _ (cbox _ _) _ _ = intDist _ (cbox _ _) _ _
  rw [← msh_eq_rpow]
  rfl

/-- the good vertices, up to one null set, are events of the noise near the vertex -/
theorem exists_bad_gd (hd : 3 ≤ d) (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) (hD : IsFam Λ D) (A : ℝ) :
    ∃ B : ℕ → Zd d → Set Ω, (∀ l v, MeasurableSet[noiseBlockSigma P S.W (vertexBox d R l v)] (B l v)) ∧
      ∀ᵐ ω ∂P, ∀ l v, ω ∈ B l v ↔ ω ∉ Gd S D Λ A l v := by
  have := hD.countable.to_subtype
  choose Y hY hYe using fun (l : ℕ) (v : Zd d) (ζ : Λ) (v' : {v' // LAdj v v'}) =>
    exists_local_ec hd S hR (hD.subset ζ.2).1 (hD.strong ζ ζ.2) l v'.2
  refine ⟨fun l v => ⋃ ζ : Λ, ⋃ v' : {v' // LAdj v v'}, Y l v ζ v' ⁻¹' Ioi (ENNReal.ofReal (A * msh l ^ phi d ζ)), fun l v => ?_, ?_⟩
  · exact MeasurableSet.iUnion fun ζ => MeasurableSet.iUnion fun v' => hY l v ζ v' measurableSet_Ioi
  · filter_upwards [ae_all_iff.2 fun l => ae_all_iff.2 fun v => ae_all_iff.2 fun ζ => ae_all_iff.2 fun v' => hYe l v ζ v'] with ω h l v
    simp only [mem_iUnion, mem_preimage, mem_Ioi, Gd, mem_ofPred_eq, not_forall, not_le]
    constructor
    · rintro ⟨ζ, v', h1⟩
      exact ⟨ζ, ζ.2, v', v'.2, by rwa [h l v ζ v']⟩
    · rintro ⟨ζ, hζ, v', hv', h1⟩
      exact ⟨⟨ζ, hζ⟩, ⟨v', hv'⟩, by rwa [← h l v ⟨ζ, hζ⟩ ⟨v', hv'⟩]⟩

/-- the good⁺ vertices, up to one null set, are events of the noise near the vertex -/
theorem exists_bad_gp (hd : 3 ≤ d) (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) (hD : IsFam Λ D) (A : ℝ) :
    ∃ B : ℕ → Zd d → Set Ω, (∀ l v, MeasurableSet[noiseBlockSigma P S.W (vertexBox d R l v)] (B l v)) ∧
      ∀ᵐ ω ∂P, ∀ l v, ω ∈ B l v ↔ ω ∉ Gp S D Λ A l v := by
  obtain ⟨B, hB, hBe⟩ := exists_bad_gd hd S hR hD A
  refine ⟨fun l v => B l v ∪ ⋃ u : {u : Zd d // WithinInf 2 u (2 • v)}, B (l + 1) u, fun l v => ?_, ?_⟩
  · exact (hB l v).union (MeasurableSet.iUnion fun u => noiseBlockSigma_mono (vertexBox_succ_subset (zero_le_one.trans hR.1) u.2) _ (hB (l + 1) u))
  · filter_upwards [hBe] with ω h l v
    simp only [mem_union, mem_iUnion, h, Gp, mem_ofPred_eq, not_and_or, not_forall, Subtype.exists, exists_prop]

/-- **`StA02`, Locality.** There is a number `R₀`, which depends only on `d` and `K`, such that for every noise, every family of strong metrics and every `A` there are events `B l v` with:
* almost surely, for all `l` and `v` at once, `B l v` occurs if and only if `v` is not good⁺ at level `l`;
* `B l v` is an event of the noise of the scales `≤ 2^{-l}`;
* for each `l` and each set `V` of vertices the events `B l v`, `v ∈ V`, completed by the empty event for `v ∉ V`, have the finite range `R₀` (this is the form for `finite_range_cluster_tail`; `V = univ` is the family itself);
* for `l ≥ λ(n)` all the events `B l v` together are independent of `(H_t)_{0 ≤ t ≤ n}`. -/
theorem locality (hd : 3 ≤ d) (K : NoiseKernel d) : ∃ R₀ : ℝ, 0 ≤ R₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ A : ℝ,
      ∃ B : ℕ → Zd d → Set Ω, (∀ᵐ ω ∂P, ∀ l v, ω ∈ B l v ↔ ω ∉ Gp S D Λ A l v) ∧
        (∀ l v, MeasurableSet[fineSig S (msh l)] (B l v)) ∧
        (∀ (l : ℕ) (V : Set (Zd d)), FiniteRangeLabels P (fun v => {ω | v ∈ V ∧ ω ∈ B l v}) R₀) ∧
        ∀ n : ℕ, Indep (MeasurableSpace.generateFrom {s | ∃ l, lam n ≤ l ∧ ∃ v, s = B l v}) (heightSig S n) P := by
  obtain ⟨R, hR⟩ := Proofs.exists_isKernelRadius K
  refine ⟨6 + 2 * R, by linarith [hR.1], fun {Ω} _ {P} S Λ D hD A => ?_⟩
  obtain ⟨B, hB, hBe⟩ := exists_bad_gp hd S hR hD A
  have hf : ∀ l v, MeasurableSet[fineSig S (msh l)] (B l v) := fun l v => noiseBlockSigma_mono (vertexBox_subset_fine R l v) _ (hB l v)
  refine ⟨B, hBe, hf, fun l V => finiteRange_vertex S (ℓ := l) fun v => ?_, fun n => ?_⟩
  · exact (MeasurableSet.const (v ∈ V)).inter (hB l v)
  · refine indep_of_indep_of_le_left (indep_fine_height S n) (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨l, hl, v, rfl⟩
    exact fineSig_mono S (msh_le_exp hl) _ (hf l v)

end SubcriticalLimit.A02
