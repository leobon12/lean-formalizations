import AllChargeCovariance.PulDefs
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S09StaA

/-!
# The pulled-back metric, deterministic part

`φ` is continuous and injective on `W`.

* `intDist_pull`: for `S ⊆ W` the internal distance of `pull φ W X` in `S` is `intDist X (φ '' S) (φ x) (φ y)`.
* `pull_id_pull`: `pull id F (pull φ W X) = pull φ F X` for `F ⊆ W`; `pull_anti`: a smaller window gives a larger metric.
* `pull_isLocallyRegular`: for compact `W` and EVERY lsc metric `X` the metric `pull φ W X` is locally regular (no regularity of `X` is used).
* `measurable_pull`: `X ↦ pull φ W X` is a Borel map.
* `affMet_pull`: zoom.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AllChargeCovariance.Pul

variable {d : ℕ} {φ : Space d → Space d} {W : Set (Space d)}

theorem pull_self (φ : Space d → Space d) (W : Set (Space d)) (X : ExtMetric (Space d)) (x : Space d) : pull φ W X (x, x) = 0 := (pull φ W X).self x

theorem pull_of_mem (hφ : InjOn φ W) (X : ExtMetric (Space d)) {x y : Space d} (hx : x ∈ W) (hy : y ∈ W) :
    pull φ W X (x, y) = AllChargeCovariance.intDist X (φ '' W) (φ x) (φ y) := by
  by_cases h : x = y
  · subst h; rw [pull_self, Plane.intDist_self X (mem_image_of_mem φ hx)]
  · rw [pull_apply, pullFun, ite_eq_right h, ite_eq_left ⟨hφ, hx, hy⟩]

theorem pull_of_ne (X : ExtMetric (Space d)) {x y : Space d} (h : x ≠ y) (hW : ¬(x ∈ W ∧ y ∈ W)) : pull φ W X (x, y) = ∞ := by
  rw [pull_apply, pullFun, ite_eq_right h, ite_eq_right fun h' => hW h'.2]

theorem intDist_pull (hφ : InjOn φ W) (X : ExtMetric (Space d)) {S : Set (Space d)} (hS : S ⊆ W) {x y : Space d} (hx : x ∈ W) (hy : y ∈ W) :
    AllChargeCovariance.intDist (pull φ W X) S x y = AllChargeCovariance.intDist X (φ '' S) (φ x) (φ y) := by
  have : Nonempty (Space d) := ⟨x⟩
  have hinv : ∀ u ∈ W, Function.invFunOn φ W (φ u) = u := fun u hu => hφ.leftInvOn_invFunOn hu
  apply le_antisymm
  · have h := Plane.intDist_le_of_intDist_le (D := X) (D' := pull φ W X) (S := φ '' W) (T := φ '' S) (T' := S) (image_mono hS) (Function.invFunOn φ W)
      (by rintro _ ⟨u, hu, rfl⟩; rwa [hinv u (hS hu)])
      (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; rw [hinv u hu, hinv v hv, pull_of_mem hφ X hu hv]) (φ x) (φ y)
    rwa [hinv x hx, hinv y hy] at h
  · refine Plane.intDist_le_of_le φ (mapsTo_image φ S) (fun u hu v hv => ?_) x y
    rw [pull_of_mem hφ X (hS hu) (hS hv)]
    exact Plane.le_intDist_self _ _ _ _

theorem pull_id_pull (hφ : InjOn φ W) (X : ExtMetric (Space d)) {F : Set (Space d)} (hF : F ⊆ W) : pull id F (pull φ W X) = pull φ F X := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  by_cases h : x = y
  · subst h; rw [pull_self, pull_self]
  by_cases hm : x ∈ F ∧ y ∈ F
  · rw [pull_of_mem (injOn_id F) _ hm.1 hm.2, pull_of_mem (hφ.mono hF) _ hm.1 hm.2, image_id, id, id, intDist_pull hφ X hF (hF hm.1) (hF hm.2)]
  · rw [pull_of_ne _ h hm, pull_of_ne _ h hm]

theorem pull_anti (hφ : InjOn φ W) (X : ExtMetric (Space d)) {F : Set (Space d)} (hF : F ⊆ W) (p : Space d × Space d) : pull φ W X p ≤ pull φ F X p := by
  obtain ⟨x, y⟩ := p
  by_cases h : x = y
  · subst h; rw [pull_self, pull_self]
  by_cases hm : x ∈ F ∧ y ∈ F
  · rw [pull_of_mem hφ _ (hF hm.1) (hF hm.2), pull_of_mem (hφ.mono hF) _ hm.1 hm.2]
    exact Plane.intDist_anti _ (image_mono hF) _ _
  · rw [pull_of_ne (φ := φ) _ h hm]; exact le_top

/-- Two metrics with the same internal distances in `φ(W)` have the same pull-back. -/
theorem pull_congr (φ : Space d → Space d) (W : Set (Space d)) {X Y : ExtMetric (Space d)}
    (h : ∀ x y, AllChargeCovariance.intDist X (φ '' W) x y = AllChargeCovariance.intDist Y (φ '' W) x y) : pull φ W X = pull φ W Y := by
  refine ExtMetric.ext fun p => ?_
  simp only [pull_apply, pullFun, h]

/-- The pull-back depends only on `φ|_W`. -/
theorem pull_congr_map {φ' : Space d → Space d} (h : EqOn φ φ' W) (X : ExtMetric (Space d)) : pull φ W X = pull φ' W X := by
  refine ExtMetric.ext fun p => ?_
  rw [pull_apply, pull_apply, pullFun, pullFun]
  by_cases h1 : p.1 = p.2
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : InjOn φ W ∧ p.1 ∈ W ∧ p.2 ∈ W
  · rw [ite_eq_left h2, ite_eq_left ⟨h.injOn_iff.1 h2.1, h2.2⟩, h.image_eq, h h2.2.1, h h2.2.2]
  · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 ⟨h.injOn_iff.2 h3.1, h3.2⟩]

/-! ### Regularity -/

theorem isLength_pull (hφ : InjOn φ W) (X : ExtMetric (Space d)) : (pull φ W X).IsLength := by
  intro x y
  have e : internalEDist univ ((pull φ W X).pt x) ((pull φ W X).pt y) = AllChargeCovariance.intDist (pull φ W X) univ x y := by
    have hi : (pull φ W X).pt '' univ = univ := image_univ_of_surjective fun u => ⟨u, rfl⟩
    rw [AllChargeCovariance.intDist, hi]
  rw [e]
  refine le_antisymm ?_ (Plane.le_intDist_self (pull φ W X) univ x y)
  by_cases h : x = y
  · subst h; rw [Plane.intDist_self _ (mem_univ x)]; exact bot_le
  by_cases hm : x ∈ W ∧ y ∈ W
  · rw [pull_of_mem hφ X hm.1 hm.2, ← intDist_pull hφ X Subset.rfl hm.1 hm.2]
    exact Plane.intDist_anti _ (subset_univ W) _ _
  · rw [pull_of_ne X h hm]; exact le_top

/-- `(X, x, y) ↦ X(φ x, φ y; φ(W))` is lsc on `W × W`. -/
theorem lsc_joint (hW : IsCompact W) (hc : ContinuousOn φ W) :
    LowerSemicontinuous fun p : LSCMetric (Space d) × (W × W) => AllChargeCovariance.intDist p.1.toExtMetric (φ '' W) (φ p.2.1) (φ p.2.2) := by
  have h1 : Continuous fun x : W => φ x := hc.comp_continuous continuous_subtype_val fun x => x.2
  exact (Proofs.lsc_internal_joint (hW.image_of_continuousOn hc)).comp (g := fun p : LSCMetric (Space d) × (W × W) => (p.1, (φ p.2.1, φ p.2.2)))
    (continuous_fst.prodMk ((h1.comp (continuous_fst.comp continuous_snd)).prodMk (h1.comp (continuous_snd.comp continuous_snd))))

open Classical in
/-- `(X, x, y) ↦ (pull φ W X)(x, y)` is lsc on `ℝ^d × ℝ^d` off nothing: jointly lsc. -/
theorem lsc_pull (hW : IsCompact W) (hc : ContinuousOn φ W) (hφ : InjOn φ W) :
    LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => pull φ W p.1.toExtMetric p.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a => ?_
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  let e : LSCMetric (Space d) × (W × W) → LSCMetric (Space d) × (Space d × Space d) := Prod.map id (Prod.map Subtype.val Subtype.val)
  have hv : IsClosedEmbedding (Subtype.val : W → Space d) := hW.isClosed.isClosedEmbedding_subtypeVal
  have he : IsClosedEmbedding e := IsClosedEmbedding.id.prodMap (hv.prodMap hv)
  have h1 := he.isClosedMap _ ((lsc_joint hW hc).isClosed_preimage a)
  have h2 : IsClosed {p : LSCMetric (Space d) × (Space d × Space d) | p.2.1 = p.2.2} :=
    isClosed_eq (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  convert h1.union h2 using 1
  ext ⟨X, x, y⟩
  simp only [mem_preimage, mem_Iic, mem_union, mem_image, mem_ofPred_eq]
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inr hxy
    by_cases hm : x ∈ W ∧ y ∈ W
    · rw [pull_of_mem hφ _ hm.1 hm.2] at h
      exact Or.inl ⟨(X, (⟨x, hm.1⟩, ⟨y, hm.2⟩)), h, rfl⟩
    · rw [pull_of_ne _ hxy hm] at h; exact absurd (top_le_iff.1 h) ha
  · rintro (⟨⟨X', x', y'⟩, h, hq⟩ | h)
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      change pull φ W X'.toExtMetric ((x' : Space d), (y' : Space d)) ≤ a
      rw [pull_of_mem hφ _ x'.2 y'.2]; exact h
    · subst h; rw [pull_self]; exact bot_le

/-- **(b)**: the pull-back of an lsc metric to a compact window is locally regular. -/
theorem pull_isLocallyRegular (hW : IsCompact W) (hc : ContinuousOn φ W) (hφ : InjOn φ W) (X : LSCMetric (Space d)) : IsLocallyRegular (pull φ W X.toExtMetric) where
  isLength := isLength_pull hφ _
  escape_pos V hV ϱ hϱ := by
    have hl : LowerSemicontinuous fun p : Space d × Space d => pull φ W X.toExtMetric p :=
      (lsc_pull hW hc hφ).comp (g := fun p : Space d × Space d => (X, p)) (by fun_prop)
    let K : Set (Space d × Space d) := (W ×ˢ W) ∩ {p | p.2 ∉ obox p.1 ϱ}
    have hK : IsCompact K := by
      refine (hW.prod hW).inter_right ?_
      have : {p : Space d × Space d | p.2 ∉ obox p.1 ϱ}ᶜ = ⋂ i, {p : Space d × Space d | |p.2 i - p.1 i| < ϱ} := by
        ext p; simp [obox]
      refine isOpen_compl_iff.1 (this ▸ isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const)
      fun_prop
    obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ≥0∞, 0 < m ∧ ∀ p ∈ K, m ≤ pull φ W X.toExtMetric p := by
      rcases K.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun p hp => absurd hp (by rw [he]; exact notMem_empty p)⟩
      · obtain ⟨p, hp, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hK (hl.lowerSemicontinuousOn K)
        refine ⟨pull φ W X.toExtMetric p, pos_iff_ne_zero.2 fun h0 => hp.2 ?_, fun q hq => hmin hq⟩
        have h1 : p.1 = p.2 := ((pull φ W X.toExtMetric).eq_zero_iff p.1 p.2).1 h0
        rw [h1]; exact HigherDimLFPP.DGZ.mem_obox_self _ hϱ
    refine hm.trans_le (le_iInf₂ fun x _ => le_iInf₂ fun y hy => ?_)
    have hne : x ≠ y := fun h => hy (h ▸ HigherDimLFPP.DGZ.mem_obox_self _ hϱ)
    by_cases hm : x ∈ W ∧ y ∈ W
    · exact hmK (x, y) ⟨hm, hy⟩
    · rw [pull_of_ne _ hne hm]; exact le_top
  lsc_below V _ := by
    refine ⟨1, one_pos, fun x y x₀ y₀ _ _ _ _ hx hy _ => ?_⟩
    have hl : LowerSemicontinuous fun p : Space d × Space d => pull φ W X.toExtMetric p :=
      (lsc_pull hW hc hφ).comp (g := fun p : Space d × Space d => (X, p)) (by fun_prop)
    exact (lowerSemicontinuousAt_iff_le_liminf.1 (hl (x₀, y₀))).trans (liminf_le_liminf_of_le (hx.prodMk_nhds hy))

/-- **(a)**: `X ↦ pull φ W X` is a Borel map on the lsc metrics. -/
theorem measurable_pull (hW : IsCompact W) (hc : ContinuousOn φ W) (hφ : InjOn φ W) :
    Measurable fun X : LSCMetric (Space d) => pull φ W X.toExtMetric := by
  refine measurable_extMetric_of_regular (pull_isLocallyRegular hW hc hφ) (measurable_pi_iff.2 fun F => ?_)
  -- the internal metric in `F` is the pull-back to `F ∩ W`, up to the diagonal
  have hF : IsCompact (W ∩ (F : Set (Space d))) := hW.inter_right F.1.isClosed
  have hl := lsc_pull hF (hc.mono inter_subset_left) (hφ.mono inter_subset_left)
  have key : ∀ (X : LSCMetric (Space d)) (p : F.1 × F.1), (pull φ W X.toExtMetric).fam F p = pull φ (W ∩ (F : Set (Space d))) X.toExtMetric ((p.1 : Space d), (p.2 : Space d)) := by
    intro X p
    rw [(pull_isLocallyRegular hW hc hφ X).fam_apply F p]
    change AllChargeCovariance.intDist _ _ _ _ = _
    by_cases h : (p.1 : Space d) = p.2
    · rw [h, pull_self, Plane.intDist_self _ p.2.2]
    by_cases hm : (p.1 : Space d) ∈ W ∧ (p.2 : Space d) ∈ W
    · have hx : (p.1 : Space d) ∈ W ∩ (F : Set (Space d)) := ⟨hm.1, p.1.2⟩
      have hy : (p.2 : Space d) ∈ W ∩ (F : Set (Space d)) := ⟨hm.2, p.2.2⟩
      rw [pull_of_mem (hφ.mono inter_subset_left) _ hx hy, ← intDist_pull hφ _ inter_subset_left hm.1 hm.2]
      refine le_antisymm (Plane.intDist_anti _ inter_subset_right _ _) (Plane.le_intDist _ fun P hP hPF h0 h1 hL => ?_)
      rw [← h0, ← h1]
      refine Plane.intDist_le_len _ hP fun t ht => ⟨?_, hPF ht⟩
      by_contra ht'
      refine hL (top_le_iff.1 ?_)
      have h2 : P 0 ≠ P t := fun e => ht' (e ▸ h0 ▸ hm.1)
      have h3 := Plane.intDist_le_len (pull φ W X.toExtMetric) (S := univ) ⟨ht.1, hP.2.mono (Icc_subset_Icc le_rfl ht.2)⟩ (mapsTo_univ _ _)
      have h4 := (Plane.le_intDist_self (pull φ W X.toExtMetric) univ (P 0) (P t)).trans h3
      rw [pull_of_ne _ h2 fun h => ht' h.2] at h4
      exact h4.trans (curveLength_mono _ le_rfl ht.2)
    · rw [pull_of_ne _ h fun h' => hm ⟨h'.1.1, h'.2.1⟩]
      refine top_le_iff.1 ((le_of_eq (pull_of_ne X.toExtMetric h hm).symm).trans (Plane.le_intDist_self _ _ _ _))
  refine S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h2 := (Appendix.lowerSemicontinuous_iInf_compact_parameter
    (hl.comp (g := fun q : LSCMetric (Space d) × K => (q.1, (((q.2 : F.1 × F.1).1 : Space d), ((q.2 : F.1 × F.1).2 : Space d)))) (by fun_prop))).measurable
  simp only [iInf_subtype', key]
  exact h2

/-! ### Zoom -/

/-- If `φ(z + r x) = T(φ'(x))` on the new window, `T` injective, and `X'(u,v) = X(Tu,Tv)`, then the zoomed pull-back is a pull-back. -/
theorem affMet_pull {φ' T : Space d → Space d} (hφ : InjOn φ W) (hT : Function.Injective T) (z : Space d) (r : PosReal)
    (h : ∀ x, z + (r : ℝ) • x ∈ W → φ (z + (r : ℝ) • x) = T (φ' x)) {X X' : ExtMetric (Space d)} (hX : ∀ u v, X' (u, v) = X (T u, T v)) :
    affMet 1 r z (pull φ W X) = pull φ' ((fun x => z + (r : ℝ) • x) ⁻¹' W) X' := by
  set A : Space d → Space d := fun x => z + (r : ℝ) • x with hA
  have hAi : Function.Injective A := fun x y e => smul_right_injective _ r.2.ne' (add_left_cancel e)
  have hAs : Function.Surjective A := fun y => ⟨(r : ℝ)⁻¹ • (y - z), by simp only [hA]; rw [smul_smul, mul_inv_cancel₀ r.2.ne', one_smul, add_sub_cancel]⟩
  have hφ' : InjOn φ' (A ⁻¹' W) := fun x hx y hy e => hAi (hφ hx hy (by rw [h x hx, h y hy, e]))
  have hX' : X' = Plane.pullMet X T hT := ExtMetric.ext fun p => hX p.1 p.2
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]
  change pull φ W X (A x, A y) = _
  by_cases he : x = y
  · subst he; rw [pull_self, pull_self]
  by_cases hm : A x ∈ W ∧ A y ∈ W
  · rw [pull_of_mem hφ X hm.1 hm.2, pull_of_mem hφ' X' hm.1 hm.2, hX', Plane.intDist_pullMet, h x hm.1, h y hm.2]
    congr 1
    rw [← image_comp]
    conv_lhs => rw [← image_preimage_eq W hAs, ← image_comp]
    exact image_congr fun u hu => h u hu
  · rw [pull_of_ne X (fun e => he (hAi e)) hm, pull_of_ne X' he hm]

end AllChargeCovariance.Pul
