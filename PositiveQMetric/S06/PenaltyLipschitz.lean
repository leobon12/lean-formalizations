import PositiveQMetric.S06.Barrier
import PositiveQMetric.S06.NetworkMass
import PositiveQMetric.S06.SectionPenalty

/-!
# Uniform Cameron--Martin bound for the literal section penalty

Step SV-06.10 of the corrected blueprint. The section kernels are selected
measurably from the finite affine edge intersections. Horizontal edges occur
only at finitely many levels, which do not affect the interval integral.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

/-- Countable measurable choice by the least natural index. -/
private theorem s06_measurable_choice {X ι : Type*} [MeasurableSpace X]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι]
    (p : X → ι → Prop) (hp : ∀ i, MeasurableSet {t | p t i})
    (hex : ∀ t, ∃ i, p t i) :
    ∃ q : X → ι, Measurable q ∧ ∀ t, p t (q t) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hn (t : X) : ∃ n, p t (e n) := by
    obtain ⟨i, hi⟩ := hex t
    obtain ⟨n, rfl⟩ := he i
    exact ⟨n, hi⟩
  refine ⟨fun t => e (Nat.find (hn t)), ?_, fun t => Nat.find_spec (hn t)⟩
  exact (measurable_of_countable e).comp (measurable_find hn fun n => hp (e n))

/-- Finite measurable maximization, retaining the active-candidate condition. -/
private theorem s06_measurable_active_max {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
    (active : ι → X → Prop) (ha : ∀ i, MeasurableSet {t | active i t})
    (value : ι → X → ℝ) (hv : ∀ i, Measurable (value i)) :
    ∃ q : X → Option ι, Measurable q ∧
      ∀ t, (∃ i, active i t) → ∃ i, q t = some i ∧ active i t ∧
        ∀ l, active l t → value l t ≤ value i t := by
  classical
  let p : X → Option ι → Prop := fun t o => match o with
    | none => ¬ ∃ i, active i t
    | some i => active i t ∧ ∀ l, active l t → value l t ≤ value i t
  have hp (o : Option ι) : MeasurableSet {t | p t o} := by
    cases o with
    | none =>
      convert (MeasurableSet.iUnion ha).compl using 1
      ext t
      simp [p]
    | some i =>
      convert (ha i).inter (MeasurableSet.iInter fun l =>
        (ha l).compl.union (measurableSet_le (hv l) (hv i)))
        using 1
      ext t
      simp [p, imp_iff_not_or]
  have hex (t : X) : ∃ o, p t o := by
    by_cases h : ∃ i, active i t
    · let s := Finset.univ.filter (fun i => active i t)
      have hs : s.Nonempty := by
        obtain ⟨i, hi⟩ := h
        exact ⟨i, by simp [s, hi]⟩
      obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => value i t) hs
      refine ⟨some i, (Finset.mem_filter.mp hi).2, ?_⟩
      intro l hl
      exact hmax l (by simp [s, hl])
    · exact ⟨none, h⟩
  obtain ⟨q, hq, hspec⟩ := s06_measurable_choice p hp hex
  refine ⟨q, hq, ?_⟩
  intro t ht
  have hh := hspec t
  cases hqt : q t with
  | none => exact False.elim ((show ¬ ∃ i, active i t from by simpa [p, hqt] using hh) ht)
  | some i => exact ⟨i, rfl, by simpa [p, hqt] using hh⟩

/-- The affine intersection with the coordinate hyperplane, for a nonhorizontal edge. -/
private def s06_edgeSection {d : ℕ} (A : PolygonalTrace (Space d))
    (j : Fin d) (i : Fin A.edgeCount) (t : ℝ) : Space d :=
  AffineMap.lineMap (A.start i) (A.finish i)
    ((t - A.start i j) / (A.finish i j - A.start i j))

private theorem s06_continuous_edgeSection {d : ℕ} (A : PolygonalTrace (Space d))
    (j : Fin d) (i : Fin A.edgeCount) : Continuous (s06_edgeSection A j i) := by
  exact AffineMap.lineMap_continuous.comp
    ((continuous_id.sub continuous_const).div_const _)

private theorem s06_edgeSection_coord {d : ℕ} (A : PolygonalTrace (Space d))
    (j : Fin d) (i : Fin A.edgeCount) (hi : A.start i j ≠ A.finish i j) (t : ℝ) :
    s06_edgeSection A j i t j = t := by
  have hn : A.finish i j - A.start i j ≠ 0 := sub_ne_zero.mpr hi.symm
  simp only [s06_edgeSection, AffineMap.lineMap_apply_module, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hn]
  <;> ring

private theorem s06_edgeSection_eq {d : ℕ} (A : PolygonalTrace (Space d))
    (j : Fin d) (i : Fin A.edgeCount) (hi : A.start i j ≠ A.finish i j)
    {x : Space d} (hx : x ∈ segment ℝ (A.start i) (A.finish i)) :
    s06_edgeSection A j i (x j) = x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  unfold s06_edgeSection
  apply congrArg (AffineMap.lineMap (A.start i) (A.finish i))
  have hn : A.finish i j - A.start i j ≠ 0 := sub_ne_zero.mpr hi.symm
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [hn]
  <;> ring

/-- The difference of attained minima is bounded by the common pointwise
bound on the same nonempty fiber. -/
private theorem s06_sectionMinimum_abs_sub_le {d : ℕ} {A : Set (Space d)}
    (hA : IsCompact A) (j : Fin d) {Z Z' : Space d → ℝ}
    (hZ : Continuous Z) (hZ' : Continuous Z') (t : (fun x : Space d => x j) '' A)
    {M : ℝ} (hM : ∀ x ∈ A, x j = t.val → |Z' x - Z x| ≤ M) :
    |sectionMinimum A (fun x => x j) Z' t -
      sectionMinimum A (fun x => x j) Z t| ≤ M := by
  have hj : Continuous (fun x : Space d => x j) := PiLp.continuous_apply 2 _ j
  obtain ⟨x, hx, hxt, hxZ⟩ := exists_sectionMinimum hA hj hZ.continuousOn t
  obtain ⟨y, hy, hyt, hyZ⟩ := exists_sectionMinimum hA hj hZ'.continuousOn t
  have hx' := sectionMinimum_le hA hj hZ'.continuousOn t hx hxt
  have hy' := sectionMinimum_le hA hj hZ.continuousOn t hy hyt
  have hbx := abs_le.mp (hM x hx hxt)
  have hby := abs_le.mp (hM y hy hyt)
  apply abs_le.mpr
  constructor <;> linarith

/-- Signed maximizing section kernels. The selected point remains a genuine
point of its coordinate fiber even at the finitely many exceptional levels. -/
private theorem s06_exists_maximizing_section_kernel {d : ℕ} (K : NoiseKernel d)
    (A : PolygonalTrace (Space d)) (j : Fin d) (m n : ℕ) (hmn : m ≤ n)
    (z : Space d) (v : WhiteNoiseIndex d) (a b : ℝ)
    (hcover : Icc a b ⊆ (fun x : Space d => x j) '' A.trace) :
    ∃ (x : ℝ → Space d) (k : ℝ → ℕ) (σ : ℝ → ℝ),
      Measurable x ∧ Measurable k ∧ Measurable σ ∧
      (∀ t ∈ Icc a b, x t ∈ A.trace ∧ x t j = t) ∧
      (∀ t, m ≤ k t ∧ k t ≤ n) ∧ (∀ t, |σ t| ≤ 1) ∧
      ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ y ∈ A.trace, y j = t →
        ∀ l < n - m + 1, |inner ℝ (s06_barrierKernel K m z (m + l) y) v| ≤
          inner ℝ (σ t • s06_barrierKernel K m z (k t) (x t)) v := by
  classical
  let ι := Fin A.edgeCount × Fin (n - m + 1)
  letI : MeasurableSpace (Option ι) := ⊤
  letI : MeasurableSingletonClass (Option ι) := ⟨fun _ => trivial⟩
  let S : Set ℝ := Set.range (fun i : Fin A.edgeCount => A.start i j)
  have hS : S.Finite := Set.finite_range _
  have hseg (i : Fin A.edgeCount) : IsCompact (segment ℝ (A.start i) (A.finish i)) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  let active : ι → ℝ → Prop := fun c t => A.start c.1 j ≠ A.finish c.1 j ∧
    s06_edgeSection A j c.1 t ∈ segment ℝ (A.start c.1) (A.finish c.1)
  have hactive (c : ι) : MeasurableSet {t | active c t} := by
    by_cases hi : A.start c.1 j = A.finish c.1 j
    · simp [active, hi]
    · convert (hseg c.1).isClosed.measurableSet.preimage
          (s06_continuous_edgeSection A j c.1).measurable using 1
      ext t
      exact and_iff_right hi
  let value : ι → ℝ → ℝ := fun c t =>
    |inner ℝ (s06_barrierKernel K m z (m + c.2.val) (s06_edgeSection A j c.1 t)) v|
  have hvalue (c : ι) : Measurable (value c) :=
    (((s06_continuous_barrierKernel K m z (m + c.2.val)).comp
      (s06_continuous_edgeSection A j c.1)).inner continuous_const).abs.measurable
  obtain ⟨q, hq, hqmax⟩ := s06_measurable_active_max active hactive value hvalue
  let raw : ℝ → Space d := fun t => match q t with
    | none => 0
    | some c => s06_edgeSection A j c.1 t
  have hraw : Measurable raw := by
    have hf : Measurable (fun p : ℝ × Option ι => match p.2 with
        | none => (0 : Space d)
        | some c => s06_edgeSection A j c.1 p.1) := by
      apply measurable_from_prod_countable_left
      intro o
      cases o with
      | none => exact measurable_const
      | some c => exact (s06_continuous_edgeSection A j c.1).measurable
    exact hf.comp (measurable_id.prodMk hq)
  let fallback : ℝ → Space d := fun t =>
    if ht : t ∈ Icc a b then (hcover ht).choose else 0
  have hfallback (t : ℝ) (ht : t ∈ Icc a b) :
      fallback t ∈ A.trace ∧ fallback t j = t := by
    simpa only [fallback, dite_eq_left ht] using (hcover ht).choose_spec
  let x : ℝ → Space d := S.piecewise fallback raw
  have hx : Measurable x := by
    apply measurable_of_measurable_on_compl_finite S hS
    have heq : Sᶜ.domRestrict x = Sᶜ.domRestrict raw := by
      funext t
      have ht : t.val ∉ S := t.property
      simp only [Set.domRestrict, x, Set.piecewise, ite_eq_right ht]
    rw [heq]
    exact hraw.comp measurable_subtype_coe
  let k : ℝ → ℕ := fun t => match q t with
    | none => m
    | some c => m + c.2.val
  have hk : Measurable k := by
    have hfun : Measurable (fun o : Option ι => (match o with
        | none => m | some c => m + c.2.val : ℕ)) := measurable_of_countable _
    exact hfun.comp hq
  have hkn (t : ℝ) : m ≤ k t ∧ k t ≤ n := by
    dsimp only [k]
    split
    · exact ⟨le_rfl, hmn⟩
    · rename_i c _
      have hc := c.2.isLt
      constructor <;> omega
  have hex (t : ℝ) (ht : t ∈ Icc a b) (htS : t ∉ S) : ∃ c, active c t := by
    obtain ⟨y, hy, hyt⟩ := hcover ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hnon : A.start i j ≠ A.finish i j := by
      intro heq
      rw [segment_eq_image_lineMap] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      have he : (AffineMap.lineMap (A.start i) (A.finish i) u) j = A.start i j := by
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, ← heq]
        ring
      apply htS
      exact ⟨i, he.symm.trans hyt⟩
    refine ⟨(i, ⟨0, by omega⟩), hnon, ?_⟩
    change s06_edgeSection A j i t ∈ segment ℝ (A.start i) (A.finish i)
    rw [← hyt, s06_edgeSection_eq A j i hnon hi]
    exact hi
  have hxsection (t : ℝ) (ht : t ∈ Icc a b) : x t ∈ A.trace ∧ x t j = t := by
    by_cases htS : t ∈ S
    · simpa only [x, Set.piecewise, ite_eq_left htS] using hfallback t ht
    · obtain ⟨c, hc, hact, hmax⟩ := hqmax t (hex t ht htS)
      have hxe : x t = s06_edgeSection A j c.1 t := by simp [x, htS, raw, hc]
      rw [hxe]
      exact ⟨mem_iUnion.mpr ⟨c.1, hact.2⟩,
        s06_edgeSection_coord A j c.1 hact.1 t⟩
  have hkernel : StronglyMeasurable (fun t => s06_barrierKernel K m z (k t) (x t)) := by
    simpa only [one_smul] using
      (s06_stronglyMeasurable_signed_barrierKernel K m z hx hk
        (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))))
  let B : ℝ → ℝ := fun t => inner ℝ (s06_barrierKernel K m z (k t) (x t)) v
  have hB : Measurable B := (hkernel.inner stronglyMeasurable_const).measurable
  let σ : ℝ → ℝ := fun t => if 0 ≤ B t then 1 else -1
  have hσ : Measurable σ :=
    measurable_const.ite (measurableSet_le measurable_const hB) measurable_const
  have hσ1 (t : ℝ) : |σ t| ≤ 1 := by dsimp [σ]; split <;> norm_num
  have hσB (t : ℝ) : inner ℝ (σ t • s06_barrierKernel K m z (k t) (x t)) v = |B t| := by
    rw [real_inner_smul_left]
    change σ t * B t = |B t|
    dsimp only [σ]
    split_ifs with h
    · simp only [one_mul, abs_of_nonneg h]
    · simp only [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  refine ⟨x, k, σ, hx, hk, hσ, hxsection, hkn, hσ1, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (hS.countable.ae_notMem volume)] with t ht htS
  obtain ⟨c, hc, hact, hmax⟩ := hqmax t (hex t ht htS)
  have hxe : x t = s06_edgeSection A j c.1 t := by simp [x, htS, raw, hc]
  have hke : k t = m + c.2.val := by simp [k, hc]
  intro y hy hyt l hl
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  have hnon : A.start i j ≠ A.finish i j := by
    intro heq
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨u, hu, rfl⟩ := hi
    have he : (AffineMap.lineMap (A.start i) (A.finish i) u) j = A.start i j := by
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, ← heq]
      ring
    exact htS ⟨i, he.symm.trans hyt⟩
  have hyedge : s06_edgeSection A j i t = y := by
    rw [← hyt]
    exact s06_edgeSection_eq A j i hnon hi
  have hiact : active (i, ⟨l, hl⟩) t := by
    exact ⟨hnon, by change s06_edgeSection A j i t ∈ _; rw [hyedge]; exact hi⟩
  have hh := hmax (i, ⟨l, hl⟩) hiact
  rw [hσB]
  simpa only [value, B, hxe, hke, hyedge] using hh

/-- SV-06.10: one Cameron--Martin Lipschitz constant works for every
polygonal mark, every finite pair of cutoffs, and every continuous base field.
The field shift and both penalties are the literal source objects. -/
theorem s06_exists_sectionPenalty_shift_bound {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (z : Space d)
      (A : PolygonalTrace (Space d)) (j : Fin d) (a b α : ℝ)
      (H : ℕ → Space d → ℝ) (v : WhiteNoiseIndex d)
      (hmn : m ≤ n) (hH : ∀ k ≤ n, Continuous (H k))
      (hcover : Icc a b ⊆ (fun x : Space d => x j) '' A.trace),
      (∀ x ∈ A.trace, ‖x - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ b - a →
      |sectionPenalty A.trace (fun x => x j)
          (s06_barrier (s06_shiftField K H v) m n z α) a b hcover -
        sectionPenalty A.trace (fun x => x j) (s06_barrier H m n z α) a b hcover| ≤
          C * ‖v‖ := by
  obtain ⟨C₀, hC₀, henergy⟩ := s06_exists_signed_section_energy_bound K hCW hcI
  refine ⟨C₀ + 1, by positivity, ?_⟩
  intro m n z A j a b α H v hmn hH hcover htarget hlen
  have hr : 0 < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hL : 0 < b - a := (mul_pos hcI hr).trans_le hlen
  have hj : Continuous (fun x : Space d => x j) := PiLp.continuous_apply 2 _ j
  have hZ : Continuous (s06_barrier H m n z α) :=
    s06_continuous_barrier_of_le H hmn hH z α
  have hZ' : Continuous (s06_barrier (s06_shiftField K H v) m n z α) :=
    s06_continuous_barrier_of_le _ hmn
      (fun k hk => s06_continuous_shiftField_at K H v k (hH k hk)) z α
  obtain ⟨x, k, σ, hx, hk, hσ, hxsection, hkn, hσ1, hmax⟩ :=
    s06_exists_maximizing_section_kernel K A j m n hmn z v a b hcover
  let f : ℝ → WhiteNoiseIndex d := fun t => σ t • s06_barrierKernel K m z (k t) (x t)
  obtain ⟨hf, hprod, hcov, hE⟩ := henergy m n z j a b x k σ hx hk hσ
    (fun t _ => (hkn t).1) (fun t _ => (hkn t).2) (fun t _ => hσ1 t)
    (fun t ht => (hxsection t ht).2)
    (fun t ht => htarget (x t) (hxsection t ht).1) hlen
  change Integrable f (volume.restrict (Icc a b)) at hf
  change ‖(b - a)⁻¹ • ∫ t in Icc a b, f t‖ ^ 2 ≤ C₀ at hE
  have hEnorm : ‖(b - a)⁻¹ • ∫ t in Icc a b, f t‖ ≤ C₀ + 1 := by
    nlinarith [sq_nonneg (‖(b - a)⁻¹ • ∫ t in Icc a b, f t‖ - 1)]
  have hfsub : Integrable (fun t : Icc a b => f t.val) (sectionLevelMeasure a b) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hf
  have hinner : Integrable (fun t : Icc a b => inner ℝ (f t.val) v)
      (sectionLevelMeasure a b) := hfsub.inner_const v
  let g : Icc a b → ℝ := fun t => sectionMinimum A.trace (fun x => x j)
    (s06_barrier H m n z α) ⟨t.val, hcover t.property⟩
  let g' : Icc a b → ℝ := fun t => sectionMinimum A.trace (fun x => x j)
    (s06_barrier (s06_shiftField K H v) m n z α) ⟨t.val, hcover t.property⟩
  have hg : Integrable g (sectionLevelMeasure a b) :=
    integrable_sectionMinimum_interval A.isCompact_trace hj hZ hcover
  have hg' : Integrable g' (sectionLevelMeasure a b) :=
    integrable_sectionMinimum_interval A.isCompact_trace hj hZ' hcover
  have hbound : ∀ᵐ t : Icc a b ∂sectionLevelMeasure a b,
      |g' t - g t| ≤ inner ℝ (f t.val) v := by
    have hmaxsub := (ae_restrict_iff_subtype measurableSet_Icc).mp hmax
    filter_upwards [hmaxsub] with t ht
    obtain ⟨y, hy, hyt⟩ := hcover t.property
    have hM : 0 ≤ inner ℝ (f t.val) v :=
      (abs_nonneg _).trans (ht y hy hyt 0 (by omega))
    apply s06_sectionMinimum_abs_sub_le A.isCompact_trace j hZ hZ'
    intro y hy hyt
    exact s06_barrier_shift_abs_le K H m n z y α v hM
      (fun l hl => ht y hy hyt l hl)
  have hintegral : |(∫ t, g' t ∂sectionLevelMeasure a b) -
      ∫ t, g t ∂sectionLevelMeasure a b| ≤
        ∫ t : Icc a b, inner ℝ (f t.val) v ∂sectionLevelMeasure a b := by
    rw [← integral_sub hg' hg]
    have habs : |∫ t, g' t - g t ∂sectionLevelMeasure a b| ≤
        ∫ t, |g' t - g t| ∂sectionLevelMeasure a b := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun t => g' t - g t) :
          ‖∫ t, g' t - g t ∂sectionLevelMeasure a b‖ ≤
            ∫ t, ‖g' t - g t‖ ∂sectionLevelMeasure a b)
    exact habs.trans (integral_mono_ae (hg'.sub hg).abs hinner hbound)
  have hint : (∫ t : Icc a b, inner ℝ (f t.val) v ∂sectionLevelMeasure a b) =
      inner ℝ (∫ t in Icc a b, f t) v := by
    rw [sectionLevelMeasure,
      integral_subtype_comap measurableSet_Icc (fun t : ℝ => inner ℝ (f t) v)]
    calc
      _ = ∫ t in Icc a b, inner ℝ v (f t) :=
        integral_congr_ae (Eventually.of_forall fun t => real_inner_comm _ _)
      _ = inner ℝ v (∫ t in Icc a b, f t) := integral_inner hf v
      _ = _ := real_inner_comm _ _
  calc
    _ = (b - a)⁻¹ * |(∫ t, g' t ∂sectionLevelMeasure a b) -
        ∫ t, g t ∂sectionLevelMeasure a b| := by
      rw [sectionPenalty, sectionPenalty, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    _ ≤ (b - a)⁻¹ * ∫ t : Icc a b,
        inner ℝ (f t.val) v ∂sectionLevelMeasure a b :=
      mul_le_mul_of_nonneg_left hintegral (inv_nonneg.mpr hL.le)
    _ = inner ℝ ((b - a)⁻¹ • ∫ t in Icc a b, f t) v := by
      rw [hint, real_inner_smul_left]
    _ ≤ |inner ℝ ((b - a)⁻¹ • ∫ t in Icc a b, f t) v| := le_abs_self _
    _ ≤ ‖(b - a)⁻¹ • ∫ t in Icc a b, f t‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (C₀ + 1) * ‖v‖ := mul_le_mul_of_nonneg_right hEnorm (norm_nonneg v)

/-- Coarse restriction preserves the same uniform penalty bound because
orthogonal projection contracts the perturbation norm. -/
theorem s06_exists_sectionPenalty_orthogonal_shift_bound {d : ℕ} (K : NoiseKernel d)
    {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Submodule ℝ (WhiteNoiseIndex d))
      [S.HasOrthogonalProjection] (m n : ℕ) (z : Space d)
      (A : PolygonalTrace (Space d)) (j : Fin d) (a b α : ℝ)
      (H : ℕ → Space d → ℝ) (v : WhiteNoiseIndex d)
      (hmn : m ≤ n) (hH : ∀ k ≤ n, Continuous (H k))
      (hcover : Icc a b ⊆ (fun x : Space d => x j) '' A.trace),
      (∀ x ∈ A.trace, ‖x - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ b - a →
      |sectionPenalty A.trace (fun x => x j)
          (s06_barrier (s06_shiftField K H (S.orthogonalProjectionOnto v)) m n z α)
            a b hcover -
        sectionPenalty A.trace (fun x => x j) (s06_barrier H m n z α) a b hcover| ≤
          C * ‖v‖ := by
  obtain ⟨C, hC, hbound⟩ := s06_exists_sectionPenalty_shift_bound K hCW hcI
  refine ⟨C, hC, ?_⟩
  intro S hS m n z A j a b α H v hmn hH hcover htarget hlen
  exact (hbound m n z A j a b α H (S.orthogonalProjectionOnto v)
    hmn hH hcover htarget hlen).trans
      (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le v) hC.le)

end PositiveQMetric
