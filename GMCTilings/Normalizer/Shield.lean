import GMCTilings.Normalizer.Clip
import GMCTilings.Voronoi.WalkKernel

/-!
# Shielding and the local root functional (T3, Proposition 4.4, Step 1)

`shield_cell`, `shield_facet`, `shield_far`: if the cell of `o` in `S` lies in `B̄(0, R/4)`, then nuclei outside `B̄(0,R)` change neither the cell of `o` nor its facets.

`rootL R N μ` is the root ratio of a configuration `N` on `B̄(0,R)`, counted only when the cell of the root is shielded. It is measurable in `(N, μ)`, explicit, and needs no root selection.
`rootL_eventually_eq`: on the good set, for large `R` it is the root ratio of `N` itself (this is `𝗉_R → 0` of Step 1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Normalizer

open BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson

variable {d : ℕ}

/-! ### Shielding, for sets of nuclei -/

section Shield

variable {S S' : Set (Euc d)} {o : Euc d} {R : ℝ}

lemma norm_lt_of_shield (hR : 0 < R) (hC : voronoiCell S o ⊆ closedBall 0 (R / 4)) {x u : Euc d} (hx : x ∈ voronoiCell S o)
    (hu : R ≤ ‖u‖) : ‖x - o‖ < ‖x - u‖ := by
  have h1 : ‖x‖ ≤ R / 4 := by simpa using hC hx
  have h2 : ‖o‖ ≤ R / 4 := by simpa using hC (self_mem_voronoiCell S o)
  have h3 := norm_sub_le x o
  have h4 : ‖u‖ - ‖x‖ ≤ ‖x - u‖ := by
    have := norm_sub_norm_le u x
    rwa [norm_sub_rev] at this
  linarith

/-- The cell of `o` does not change. -/
theorem shield_cell (hR : 0 < R) (hsub : S ⊆ S') (hfar : ∀ u ∈ S', u ∉ S → R ≤ ‖u‖) (hC : voronoiCell S o ⊆ closedBall 0 (R / 4)) :
    voronoiCell S' o = voronoiCell S o := by
  ext x
  constructor
  · exact fun hx w hw => hx w (hsub hw)
  · intro hx u hu
    by_cases huS : u ∈ S
    · exact hx u huS
    · exact (norm_lt_of_shield hR hC hx (hfar u hu huS)).le

/-- Nuclei outside the ball do not touch the cell. -/
theorem shield_far (hR : 0 < R) (hsub : S ⊆ S') (hfar : ∀ u ∈ S', u ∉ S → R ≤ ‖u‖) (hC : voronoiCell S o ⊆ closedBall 0 (R / 4))
    (ho : o ∈ S) {w : Euc d} (hw : w ∈ S') (hwS : w ∉ S) : voronoiCell S' o ∩ voronoiCell S' w = ∅ := by
  rw [shield_cell hR hsub hfar hC]
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hxw
  have h1 := hxw o (hsub ho)
  have h2 := norm_lt_of_shield hR hC hx (hfar w hw hwS)
  linarith

/-- The facets with the nuclei of the ball do not change. -/
theorem shield_facet (hR : 0 < R) (hsub : S ⊆ S') (hfar : ∀ u ∈ S', u ∉ S → R ≤ ‖u‖) (hC : voronoiCell S o ⊆ closedBall 0 (R / 4))
    (ho : o ∈ S) (w : Euc d) : voronoiCell S' o ∩ voronoiCell S' w = voronoiCell S o ∩ voronoiCell S w := by
  have hcell := shield_cell hR hsub hfar hC
  rw [hcell]
  ext x
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, fun u hu => h2 u (hsub hu)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => ?_⟩
    have h3 : x ∈ voronoiCell S' o := hcell ▸ h1
    exact (h2 o ho).trans (h3 u hu)

/-- A cell with a nearby interior point lies in the closed ball, if its complement in the ball is null. -/
theorem subset_closedBall_of_volume_eq_zero (hS : LocFin S) {r : ℝ}
    (hvol : volume (voronoiCell S o \ closedBall 0 r) = 0) : voronoiCell S o ⊆ closedBall 0 r := by
  intro x hx
  by_contra hxr
  have hxr' : r < ‖x‖ := by simpa using hxr
  have hint : o ∈ interior (voronoiCell S o) := mem_interior_voronoiCell hS o
  have hconv := convex_voronoiCell S o
  -- a point of the open segment, outside the ball
  have hcont : Filter.Tendsto (fun t : ℝ => ‖(1 - t) • x + t • o‖) (nhdsWithin 0 (Ioi 0)) (nhds ‖(1 - (0 : ℝ)) • x + (0 : ℝ) • o‖) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hval : ‖(1 - (0 : ℝ)) • x + (0 : ℝ) • o‖ = ‖x‖ := by simp
  rw [hval] at hcont
  have hev := hcont.eventually (lt_mem_nhds hxr')
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨t, ht, ht01⟩ := (hev.and hev2).exists
  set y := (1 - t) • x + t • o with hy
  have hyint : y ∈ interior (voronoiCell S o) :=
    hconv.combo_closure_interior_mem_interior (subset_closure hx) hint (by linarith [ht01.2]) ht01.1 (by ring)
  have hopen : IsOpen (interior (voronoiCell S o) ∩ (closedBall (0 : Euc d) r)ᶜ) := isOpen_interior.inter isClosed_closedBall.isOpen_compl
  have hne : (interior (voronoiCell S o) ∩ (closedBall (0 : Euc d) r)ᶜ).Nonempty := ⟨y, hyint, by simpa using ht⟩
  have hpos := hopen.measure_pos volume hne
  have hle : volume (interior (voronoiCell S o) ∩ (closedBall (0 : Euc d) r)ᶜ) ≤ volume (voronoiCell S o \ closedBall 0 r) :=
    measure_mono fun a ha => ⟨interior_subset ha.1, ha.2⟩
  rw [hvol] at hle
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl _)

end Shield

/-! ### Atoms of configurations -/

/-- A finite configuration with finitely many atoms, each of whose sets of positive mass contains an atom. -/
structure IsAtomicFin (N : Config (Euc d)) : Prop where
  finite : N univ ≠ ⊤
  fin_nuclei : (nuclei N).Finite
  atom : ∀ A : Set (Euc d), MeasurableSet A → N A ≠ 0 → ∃ x ∈ A, N {x} ≠ 0

theorem IsAtomicFin.locPart_eq {N : Config (Euc d)} (h : IsAtomicFin N) : locPart N = N :=
  GMCTilings.Voronoi.locPart_eq fun _ => ne_top_of_le_ne_top h.finite (measure_mono (subset_univ _))

theorem IsAtomicFin.locFin {N : Config (Euc d)} (h : IsAtomicFin N) : LocFin (nuclei N) := fun _ => h.fin_nuclei.inter_of_left _

theorem IsAtomicFin.cellEq {N : Config (Euc d)} (h : IsAtomicFin N) : CellEq N := by
  intro v
  ext x
  rw [cellL, mem_ofPred_eq, h.locPart_eq]
  constructor
  · intro hx
    by_contra hne
    obtain ⟨a, ha, haN⟩ := h.atom _ measurableSet_ball hne
    have h1 := hx a haN
    have h2 : ‖x - a‖ < ‖x - v‖ := by
      have := mem_ball.1 ha
      rwa [dist_comm, dist_eq_norm] at this
    linarith
  · intro h0 w hw
    by_contra hlt
    rw [not_le] at hlt
    have hmem : w ∈ ball x ‖x - v‖ := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact hlt
    exact hw (measure_mono_null (singleton_subset_iff.2 hmem) h0)

/-- Point measures are atomic. -/
theorem IsPointMeasure.isAtomicFin {N : Config (Euc d)} (h : IsPointMeasure N) : IsAtomicFin N := by
  classical
  obtain ⟨n, a, rfl⟩ := h
  refine ⟨?_, ?_, fun A hA hne => ?_⟩
  · rw [Measure.finsetSum_apply]
    exact ENNReal.sum_ne_top.2 fun i _ => measure_ne_top _ _
  · refine (finite_range a).subset fun x hx => ?_
    simp only [nuclei, mem_ofPred_eq, Measure.finsetSum_apply] at hx
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine ⟨i, ?_⟩
    by_contra hcon
    apply hi
    rw [Measure.dirac_apply' _ (measurableSet_singleton x), indicator_of_notMem]
    exact hcon
  · rw [Measure.finsetSum_apply] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hmem : a i ∈ A := by
      by_contra hcon
      rw [Measure.dirac_apply' _ hA, indicator_of_notMem hcon] at hi
      exact hi rfl
    refine ⟨a i, hmem, ?_⟩
    rw [Measure.finsetSum_apply]
    intro h0
    have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _)
    simp at this

lemma nuclei_restrict {N : Config (Euc d)} {B : Set (Euc d)} (_hB : MeasurableSet B) : nuclei (N.restrict B : Config (Euc d)) = nuclei N ∩ B := by
  classical
  ext x
  simp only [nuclei, mem_ofPred_eq, mem_inter_iff]
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ B
  · rw [inter_eq_left.2 (singleton_subset_iff.2 hx)]
    tauto
  · have : ({x} : Set (Euc d)) ∩ B = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hx
    rw [this]
    simp [hx]

theorem IsAtomicFin.restrict {N : Config (Euc d)} (h : IsAtomicFin N) {B : Set (Euc d)} (hB : MeasurableSet B) :
    IsAtomicFin (N.restrict B : Config (Euc d)) := by
  refine ⟨?_, ?_, fun A hA hne => ?_⟩
  · rw [Measure.restrict_apply_univ]
    exact ne_top_of_le_ne_top h.finite (measure_mono (subset_univ _))
  · rw [nuclei_restrict hB]
    exact h.fin_nuclei.inter_of_left _
  · rw [Measure.restrict_apply hA] at hne
    obtain ⟨x, hx, hxN⟩ := h.atom _ (hA.inter hB) hne
    refine ⟨x, hx.1, ?_⟩
    have : x ∈ nuclei (N.restrict B : Config (Euc d)) := by
      rw [nuclei_restrict hB]
      exact ⟨hxN, hx.2⟩
    exact this

/-! ### The local root functional -/

/-- The event that `0` lies in the cell of `v`, shielded in `B̄(0,R/4)`. -/
def rootEvent (R : ℝ) (N : Config (Euc d)) : Set (Euc d) :=
  {v | (0 : Euc d) ∈ cellL N v ∧ volume (cellL N v \ closedBall 0 (R / 4)) = 0}

/-- The root ratio of a configuration in `B̄(0,R)`, counted if the root's cell is shielded. -/
noncomputable def rootL (R : ℝ) (N μ : Config (Euc d)) : ℝ≥0∞ :=
  ∫⁻ v, (rootEvent R N).indicator (fun v => piClip univ N v / locPart μ (cellL N v)) v ∂locPart N

theorem measurable_rootL (R : ℝ) {P : Type*} [MeasurableSpace P] {M K : P → Config (Euc d)} (hM : Measurable M) (hK : Measurable K) :
    Measurable fun p => rootL R (M p) (K p) := by
  refine measurable_lintegral_locPart hM ?_
  have hM' : Measurable fun q : P × Euc d => M q.1 := hM.comp measurable_fst
  have hK' : Measurable fun q : P × Euc d => K q.1 := hK.comp measurable_fst
  have hset : MeasurableSet {q : P × Euc d | q.2 ∈ rootEvent R (M q.1)} := by
    refine (measurableSet_mem_cellL hM' measurable_snd measurable_const).inter ?_
    have hA : MeasurableSet {q' : (P × Euc d) × Euc d | q'.2 ∈ cellL (M q'.1.1) q'.1.2 \ closedBall 0 (R / 4)} :=
      (measurableSet_mem_cellL (hM.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurable_snd measurableSet_closedBall).compl
    have hvol : Measurable fun q : P × Euc d => volume (cellL (M q.1) q.2 \ closedBall 0 (R / 4)) := measurable_measure_prodMk_left hA
    exact hvol (measurableSet_singleton 0)
  have hf : Measurable fun q : P × Euc d => piClip univ (M q.1) q.2 / locPart (K q.1) (cellL (M q.1) q.2) := by
    refine (measurable_piClip MeasurableSet.univ hM' measurable_snd).div ?_
    have hA : MeasurableSet {q' : (P × Euc d) × Euc d | q'.2 ∈ cellL (M q'.1.1) q'.1.2} :=
      measurableSet_mem_cellL (hM.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst) measurable_snd
    have h := measurable_locPart_section hK' hA
    have e : ∀ q : P × Euc d, Prod.mk q ⁻¹' {q' : (P × Euc d) × Euc d | q'.2 ∈ cellL (M q'.1.1) q'.1.2} = cellL (M q.1) q.2 := fun q => rfl
    simp only [e] at h
    exact h
  have e : (fun q : P × Euc d => (rootEvent R (M q.1)).indicator (fun v => piClip univ (M q.1) v / locPart (K q.1) (cellL (M q.1) v)) q.2) =
      {q : P × Euc d | q.2 ∈ rootEvent R (M q.1)}.indicator fun q => piClip univ (M q.1) q.2 / locPart (K q.1) (cellL (M q.1) q.2) := by
    funext q
    by_cases h : q.2 ∈ rootEvent R (M q.1)
    · rw [indicator_of_mem h, indicator_of_mem (show q ∈ {q : P × Euc d | q.2 ∈ rootEvent R (M q.1)} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ {q : P × Euc d | q.2 ∈ rootEvent R (M q.1)} from h)]
  rw [e]
  exact hf.indicator hset

/-! ### The cone side: eventually the root ratio -/

/-- Integrals against a point measure with simple atoms. -/
theorem lintegral_eq_tsum_nuclei {N : Config (Euc d)} (hN : IsPointMeasure N) (hs : ∀ x, N {x} ≤ 1) (F : Euc d → ℝ≥0∞) :
    ∫⁻ x, F x ∂N = ∑' x : nuclei N, F x := by
  classical
  obtain ⟨n, a, rfl⟩ := hN
  have hsingle : ∀ x, (∑ i, Measure.dirac (a i) : Measure (Euc d)) {x} = ∑ i, (if a i = x then 1 else 0) := by
    intro x
    rw [Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases h : a i = x <;> simp [h]
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have h1 := hs (a i)
    rw [hsingle] at h1
    have h2 : (2 : ℝ≥0∞) ≤ ∑ k, (if a k = a i then 1 else 0) := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have h3 := Finset.sum_le_sum_of_subset (f := fun k => if a k = a i then (1 : ℝ≥0∞) else 0) hsub
      refine le_trans ?_ h3
      rw [Finset.sum_pair hne]
      simp [hij.symm]
      norm_num
    have h3 := h2.trans h1
    norm_num at h3
  have hnuc : nuclei (∑ i, Measure.dirac (a i) : Measure (Euc d)) = range a := by
    ext x
    simp only [nuclei, mem_ofPred_eq, hsingle, mem_range]
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      refine ⟨i, ?_⟩
      by_contra hcon
      simp [hcon] at hi
    · rintro ⟨i, rfl⟩ h0
      have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _)
      simp at this
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_dirac]
  rw [tsum_congr_set_coe F hnuc, ← (Equiv.ofInjective a hinj).tsum_eq, tsum_fintype]
  rfl

/-- **`𝗉_R → 0`**: on the good set, for large `R` the local functional is the root ratio. -/
theorem rootL_eventually_eq (hd : 1 ≤ d) {N : Config (Euc d)} (hN : N ∈ goodSet d) (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      rootL R (N.restrict (closedBall 0 (R : ℝ))) (μ.restrict (closedBall 0 (R : ℝ))) = rootRatio μ (nuclei N) := by
  classical
  set S := nuclei N with hS
  have hgood := isGoodNuclei_of_mem_goodSet hd hN
  set o := enum d 0 N with ho'
  have ho : o ∈ S := (enum_spec hd hN 0).1
  have h0o : (0 : Euc d) ∈ voronoiCell S o := enum_zero_mem_cell hd hN
  obtain ⟨r, hr0, hr⟩ := exists_radius (hgood.bounded_cell o ho)
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (4 * (‖o‖ + r) + 2 * (r + 1) + ‖o‖ + 1)
  refine ⟨R₀, fun R hR => ?_⟩
  have hRR : 4 * (‖o‖ + r) + 2 * (r + 1) + ‖o‖ + 1 ≤ (R : ℝ) := hR₀.trans (by exact_mod_cast hR)
  have hR0 : (0 : ℝ) < R := by
    have := norm_nonneg o
    linarith
  set B : Set (Euc d) := closedBall 0 (R : ℝ) with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  set N' : Config (Euc d) := N.restrict B with hN'
  set S' := nuclei N' with hS'
  have hS'eq : S' = S ∩ B := nuclei_restrict hBm
  have hpt : IsPointMeasure N' := restrict_isPointMeasure hN R
  have hat := IsPointMeasure.isAtomicFin hpt
  have hlp : locPart N' = N' := hat.locPart_eq
  have hce := hat.cellEq
  have hsing : ∀ x, N' {x} ≤ 1 := fun x => (Measure.restrict_apply_le _ _).trans (singleton_le_one_of_mem_goodSet hN x)
  have hsub : S' ⊆ S := fun x hx => by rw [hS'eq] at hx; exact hx.1
  have hfar : ∀ u ∈ S, u ∉ S' → (R : ℝ) ≤ ‖u‖ := by
    intro u hu hu'
    rw [hS'eq] at hu'
    have : u ∉ B := fun h => hu' ⟨hu, h⟩
    rw [hB, mem_closedBall_zero_iff, not_le] at this
    exact this.le
  have hoB : o ∈ B := by
    rw [hB, mem_closedBall_zero_iff]
    have := norm_nonneg o
    linarith
  have hoS' : o ∈ S' := by rw [hS'eq]; exact ⟨ho, hoB⟩
  -- the cell in the ball is the cell
  have hcellEq : voronoiCell S' o = voronoiCell S o := by
    ext x
    refine ⟨fun hx => ?_, fun hx u hu => hx u (hsub hu)⟩
    refine mem_voronoiCell_of_relevant hr0 hr fun w ⟨hw, hwn⟩ => hx w ?_
    rw [hS'eq]
    refine ⟨hw, ?_⟩
    rw [hB, mem_closedBall_zero_iff]
    have h2 := norm_le_norm_add_norm_sub' w o
    have h3 := norm_nonneg o
    linarith
  have hCsub : voronoiCell S' o ⊆ closedBall 0 ((R : ℝ) / 4) := by
    rw [hcellEq]
    intro x hx
    rw [mem_closedBall_zero_iff]
    have h1 := hr x hx
    have h2 := norm_le_norm_add_norm_sub' x o
    have h3 := norm_nonneg o
    linarith
  have hCB : voronoiCell S' o ⊆ B := hCsub.trans (closedBall_subset_closedBall (by linarith))
  have hfacet := fun w => shield_facet hR0 hsub hfar hCsub hoS' w
  have hfarf := fun w (hw : w ∈ S) (hw' : w ∉ S') => shield_far hR0 hsub hfar hCsub hoS' hw hw'
  -- the event at the other nuclei
  have hother : ∀ v ∈ S', v ≠ o → v ∉ rootEvent R N' := by
    intro v hv hvo hmem
    have h1 : (0 : Euc d) ∈ voronoiCell S' v := by
      rw [hce]
      exact hmem.1
    have h2 := h1 o hoS'
    have h3 := h0o v (hsub hv)
    simp only [zero_sub, norm_neg] at h2 h3
    exact hvo (eq_of_norm_eq_of_mem_goodSet hN (hsub hv) ho (le_antisymm h2 h3))
  have hroot : o ∈ rootEvent R N' := by
    refine ⟨?_, ?_⟩
    · rw [← hce, hcellEq]
      exact h0o
    · rw [← hce]
      have : voronoiCell S' o \ closedBall 0 ((R : ℝ) / 4) = ∅ := sdiff_eq_empty.2 hCsub
      rw [this, measure_empty]
  -- the sum over the nuclei
  unfold rootL
  rw [hlp, lintegral_eq_tsum_nuclei hpt hsing, tsum_eq_single (⟨o, hoS'⟩ : S') (fun v hv => indicator_of_notMem
    (hother v v.2 fun h => hv (Subtype.ext h)) _)]
  simp only
  rw [indicator_of_mem hroot]
  -- the denominator
  have hμ : IsLocallyFiniteMeasure (μ.restrict B) := by
    have hfin : IsFiniteMeasure (μ.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall _ _).measure_lt_top⟩
    infer_instance
  have hden : locPart (μ.restrict B) (cellL N' o) = μ (voronoiCell S o) := by
    rw [locPart_of_isLocallyFinite, ← hce, Measure.restrict_apply (isClosed_voronoiCell S' o).measurableSet, inter_eq_left.2 hCB, hcellEq]
  -- the numerator
  have hnum : piClip univ N' o = voronoiPi S o := by
    unfold piClip voronoiPi
    rw [hlp, lintegral_eq_tsum_nuclei hpt hsing, tsum_subtype S' (fun w => if w = o then 0 else condClip univ N' o w)]
    rw [tsum_subtype S (fun w => if w = o then 0 else voronoiCond S o w)]
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ S'
    · rw [indicator_of_mem hw, indicator_of_mem (hsub hw)]
      by_cases hwo : w = o
      · simp [hwo]
      · simp only [hwo, ↓reduceIte]
        rw [condClip_eq MeasurableSet.univ hce hoS' hw (Ne.symm hwo), inter_univ, voronoiCond, hfacet w]
    · rw [indicator_of_notMem hw]
      by_cases hwS : w ∈ S
      · rw [indicator_of_mem hwS]
        have hwo : w ≠ o := fun h => hw (h ▸ hoS')
        simp only [hwo, ↓reduceIte, voronoiCond]
        rw [hfarf w hwS hw]
        simp
      · rw [indicator_of_notMem hwS]
  rw [hden, hnum]
  unfold rootRatio
  rw [rootNucleus_eq hd hN]

end GMCTilings.Normalizer
