import NonposCharge.Proofs.S07LipMark
import NonposCharge.Proofs.S07LipLen

/-!
# Lemma 7.5 (`lem:marklip`), part 5: rational endpoints suffice

`eventually_mark_le`: `U^𝗐` of the perturbed graph has the value of `G` as an upper limit (reverse Fatou lemma; for all but finitely many `τ` each point
of `G` with `x_i = τ` is a limit of points of the perturbed graphs with the same coordinate). `markF_eq_rat`: Lemma 7.5(a), first assertion.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem continuous_barrier {m : ℕ} (w : Target d m) (α : ℝ) {f : ℕ → Space d → ℝ} (hf : ∀ j, Continuous (f j)) (n : ℕ) :
    Continuous (w.barrier α f n) := by
  unfold Target.barrier
  exact Continuous.finset_sup'_apply _ fun l _ =>
    continuous_const.max ((((hf (m + l)).sub continuous_const).sub continuous_const))

/-- The integrand of `U^𝗐(G)` is measurable for compact `G`. -/
theorem measurable_slice {m : ℕ} (w : Target d m) (α : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {f : ℕ → Space d → ℝ} (hf : ∀ j, Continuous (f j)) (n : ℕ)
    {G : Set (Space d)} (hG : IsCompact G) : Measurable (Target.slice w α κ f n G) := by
  refine measurable_of_Iio fun c => ?_
  obtain ⟨F, hF, -, hFU, -⟩ := ((isOpen_obox w.center (2 * (2 : ℝ) ^ (-(m : ℝ)))).inter
    (isOpen_Iio.preimage (continuous_barrier w α hf n) (t := Iio c))).exists_iUnion_isClosed
  have h : Target.slice w α κ f n G ⁻¹' Iio c = {τ | κ < c} ∪ ⋃ k, (fun x : Space d => x w.dir) '' (G ∩ F k) := by
    ext τ
    rw [mem_preimage, mem_Iio, Target.slice, csInf_lt_iff ⟨0, Target.slice_lower w hκ α f n G τ⟩ (insert_nonempty _ _)]
    constructor
    · rintro ⟨_, rfl | ⟨x, ⟨⟨hxG, hxw⟩, hxτ⟩, rfl⟩, hc⟩
      · exact Or.inl hc
      · have : x ∈ ⋃ k, F k := by rw [hFU]; exact ⟨hxw, hc⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 this
        exact Or.inr (mem_iUnion.2 ⟨k, x, ⟨hxG, hk⟩, hxτ⟩)
    · rintro (hc | hc)
      · exact ⟨κ, mem_insert _ _, hc⟩
      · obtain ⟨k, x, ⟨hxG, hk⟩, hxτ⟩ := mem_iUnion.1 hc
        have : x ∈ ⋃ k, F k := mem_iUnion.2 ⟨k, hk⟩
        rw [hFU] at this
        exact ⟨_, mem_insert_of_mem _ ⟨x, ⟨⟨hxG, this.1⟩, hxτ⟩, rfl⟩, this.2⟩
  rw [h]
  exact (MeasurableSet.const _).union (.iUnion fun k =>
    ((hG.inter_right (hF k)).image (continuous_coord w.dir)).isClosed.measurableSet)

/-- A point of an edge which is not a vertex is the limit of points of the moved edges with the same `i`-th coordinate, if the edge is not orthogonal to `e_i`. -/
theorem exists_tendsto_point {p q x : Space d} {p' q' : ℕ → Space d} (hp' : Tendsto p' atTop (𝓝 p)) (hq' : Tendsto q' atTop (𝓝 q))
    (hx : x ∈ openSegment ℝ p q) {i : Fin d} (hi : p i ≠ q i) :
    ∃ y : ℕ → Space d, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ n in atTop, y n ∈ segment ℝ (p' n) (q' n) ∧ y n i = x i := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have hci : ∀ {u : ℕ → Space d} {v : Space d}, Tendsto u atTop (𝓝 v) → Tendsto (fun n => u n i) atTop (𝓝 (v i)) := fun h =>
    ((continuous_coord i).tendsto _).comp h
  have hcoord : ∀ (p q : Space d) (t : ℝ), (AffineMap.lineMap p q t : Space d) i = p i + t * (q i - p i) := fun p q t => by
    rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  set τ := (AffineMap.lineMap p q t : Space d) i with hτ
  have hne : q i - p i ≠ 0 := sub_ne_zero.2 hi.symm
  have htlim : Tendsto (fun n => (τ - p' n i) / (q' n i - p' n i)) atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := τ)).sub (hci hp') |>.div ((hci hq').sub (hci hp')) hne
    have h2 : (τ - p i) / (q i - p i) = t := by rw [hτ, hcoord, add_sub_cancel_left, mul_div_cancel_right₀ _ hne]
    rw [h2] at h
    exact h
  refine ⟨fun n => AffineMap.lineMap (p' n) (q' n) ((τ - p' n i) / (q' n i - p' n i)), ?_, ?_⟩
  · simp only [AffineMap.lineMap_apply_module]
    exact ((tendsto_const_nhds.sub htlim).smul hp').add (htlim.smul hq')
  · filter_upwards [htlim.eventually (isOpen_Ioo.mem_nhds ht), ((hci hq').sub (hci hp')).eventually_ne hne] with n h1 h2
    refine ⟨?_, ?_⟩
    · rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ (Ioo_subset_Icc_self h1)
    · rw [hcoord, div_mul_cancel₀ _ h2]; ring

theorem eventually_mark_le {m : ℕ} (w : Target d m) (α : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {f : ℕ → Space d → ℝ} (hf : ∀ j, Continuous (f j)) (n : ℕ)
    {V : Finset (Space d)} {D : Finset (Space d × Space d)} (hDV : ∀ e ∈ D, e.1 ∈ V ∧ e.2 ∈ V) {φ : ℕ → Space d → Space d}
    (hφ : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, w.mark α κ f n (edgeUnion D (φ k)) ≤ w.mark α κ f n (⋃ e ∈ D, segment ℝ e.1 e.2) + ε := by
  set G : Set (Space d) := ⋃ e ∈ D, segment ℝ e.1 e.2 with hG
  have hpos := sub_pos.2 w.lo_lt_hi
  have hpt : ∀ τ ∉ (V.image fun x : Space d => x w.dir),
      limsup (fun k => ENNReal.ofReal (Target.slice w α κ f n (edgeUnion D (φ k)) τ)) atTop ≤ ENNReal.ofReal (Target.slice w α κ f n G τ) := by
    intro τ hτ
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨c', hc1, hc2⟩ := exists_between hc
    refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) hc2
    have hc't : c' ≠ ∞ := (hc2.trans_le le_top).ne
    have hlt : Target.slice w α κ f n G τ < c'.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (Target.slice_nonneg w hκ _ _ _ _ _) hc't).1 hc1
    have hev : ∀ᶠ k in atTop, Target.slice w α κ f n (edgeUnion D (φ k)) τ ≤ c'.toReal := by
      obtain ⟨_, rfl | ⟨x, ⟨⟨hxG, hxw⟩, hxτ⟩, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
      · exact Eventually.of_forall fun k => (Target.slice_le w hκ _ _ _ _ _).trans hlt'.le
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hxG
        have hxV : ∀ y ∈ V, y w.dir ≠ τ := fun y hy h => hτ (Finset.mem_image.2 ⟨y, hy, h⟩)
        have h1 : e.1 ≠ x := fun h => hxV _ (hDV e he).1 (h ▸ hxτ)
        have h2 : e.2 ≠ x := fun h => hxV _ (hDV e he).2 (h ▸ hxτ)
        have hi : e.1 w.dir ≠ e.2 w.dir := by
          intro h
          have h3 := hxe
          rw [segment_eq_image_lineMap] at h3
          obtain ⟨t, -, rfl⟩ := h3
          refine hxV _ (hDV e he).1 ?_
          rw [← hxτ, AffineMap.lineMap_apply_module]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← h]; ring
        obtain ⟨y, hy, hy'⟩ := exists_tendsto_point (hφ e.1) (hφ e.2) (mem_openSegment_of_ne_left_right h1 h2 hxe) hi
        filter_upwards [hy', hy.eventually ((isOpen_obox w.center _).mem_nhds hxw),
          (((continuous_barrier w α hf n).tendsto x).comp hy).eventually_lt_const hlt'] with k h3 h4 h5
        exact (Target.slice_le_barrier w hκ α f n ⟨mem_iUnion₂.2 ⟨e, he, h3.1⟩, h4⟩ (h3.2.trans hxτ)).trans (le_of_lt h5)
    filter_upwards [hev] with k hk
    exact ENNReal.ofReal_le_of_le_toReal hk
  have hfin : ∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Target.slice w α κ f n G τ) ≠ ∞ :=
    ((Target.lintegral_slice_le w hκ α f n G).trans_lt ENNReal.ofReal_lt_top).ne
  have hls : limsup (fun k => ∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Target.slice w α κ f n (edgeUnion D (φ k)) τ)) atTop ≤
      ∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Target.slice w α κ f n G τ) := by
    refine (limsup_lintegral_le (fun _ => ENNReal.ofReal κ)
      (fun k => (measurable_slice w α hκ hf n (isCompact_edgeUnion D (φ k))).ennreal_ofReal)
      (fun k => Eventually.of_forall fun τ => ENNReal.ofReal_le_ofReal (Target.slice_le w hκ _ _ _ _ _)) ?_).trans (lintegral_mono_ae ?_)
    · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    · refine ae_restrict_of_ae ?_
      filter_upwards [(V.image fun x : Space d => x w.dir).countable_toSet.ae_notMem volume] with τ hτ
      exact hpt τ hτ
  have hlt := hls.trans_lt (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 (mul_pos hε hpos)).ne')
  filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
  exact Target.mark_le_add_of_lintegral w hκ hε.le hk.le

/-- Points with rational coordinates converging to a given point. -/
theorem exists_rat_seq (x : Space d) :
    ∃ u : ℕ → Space d, (∀ n i, ∃ q : ℚ, u n i = q) ∧ Tendsto u atTop (𝓝 x) := by
  have h : ∀ (n : ℕ) (i : Fin d), ∃ q : ℚ, x i - 1 / ((n : ℝ) + 1) < q ∧ (q : ℝ) < x i := fun n i =>
    exists_rat_btwn (sub_lt_self _ Nat.one_div_pos_of_nat)
  choose q hq using h
  refine ⟨fun n => WithLp.toLp 2 fun i => (q n i : ℝ), fun n i => ⟨q n i, rfl⟩, ?_⟩
  have h1 : Tendsto (fun n i => (q n i : ℝ)) atTop (𝓝 (WithLp.ofLp x)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => (hq n i).1.le) (fun n => (hq n i).2.le)
    simpa using (tendsto_const_nhds (x := x i)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ((PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).tendsto _).comp h1

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Every graph is approximated by a graph with rational endpoints. -/
theorem exists_rat_markJ_lt (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) {f : ℕ → Space d → ℝ}
    (hf : ∀ j, Continuous (f j)) {G : Set (Space d)} (hG : G ∈ segGraphs d) {c : ℝ≥0∞} (hc : S.markJ ξ η a M f G < c) :
    ∃ G' ∈ ratSegGraphs d, S.markJ ξ η a M f G' < c := by
  classical
  obtain ⟨hconn, hsub, F, rfl⟩ := hG
  obtain ⟨V, D, hDV, hFD, hends, hinter⟩ := exists_subdivision F
  rw [hFD] at hconn hsub hc
  set G : Set (Space d) := ⋃ e ∈ D, segment ℝ e.1 e.2 with hGdef
  have hκ := kHat_nonneg S ξ η M
  have hC := (S.envC_pos hξ η M.n).le
  choose u hurat hu using fun x : Space d => exists_rat_seq x
  set φ : ℕ → Space d → Space d := fun n x => u x n with hφdef
  have hφ : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 x) := hu
  have hDbox : ∀ e ∈ D, e.1 ∈ obox (0 : Space d) 8 ∧ e.2 ∈ obox (0 : Space d) 8 := fun e he =>
    ⟨hsub (mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩), hsub (mem_iUnion₂.2 ⟨e, he, right_mem_segment ℝ _ _⟩)⟩
  -- the choice of `ε`
  set h : ℝ → ℝ≥0∞ := fun ε => graphLen ξ a (f M.n) G + ENNReal.ofReal ε +
    ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * (M.w₀.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G + ε))) +
    ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * (M.w₁.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G + ε))) with hh
  have hcont : Continuous h := by
    have h1 : ∀ U : ℝ, Continuous fun ε : ℝ => ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * (U + ε))) := fun U =>
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact ((continuous_const.add ENNReal.continuous_ofReal).add (h1 _)).add (h1 _)
  have h0 : h 0 < c := by simpa [hh, Setup.markJ] using hc
  obtain ⟨ε, hεc, hε⟩ := (((hcont.tendsto 0).eventually_lt_const h0).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin |>.exists
  have hbox : ∀ᶠ n in atTop, ∀ e ∈ D, φ n e.1 ∈ obox (0 : Space d) 8 ∧ φ n e.2 ∈ obox (0 : Space d) 8 :=
    (Finset.eventually_all D).2 fun e he => ((hφ e.1).eventually ((isOpen_obox _ _).mem_nhds (hDbox e he).1)).and
      ((hφ e.2).eventually ((isOpen_obox _ _).mem_nhds (hDbox e he).2))
  obtain ⟨n, h1, h2, h3, h4⟩ := (hbox.and ((eventually_graphLen_lt ξ a (hf M.n) hinter hDbox hφ hε).and
    ((eventually_mark_le M.w₀ (alphaPar K ξ) hκ hf M.n hDV hφ hε).and (eventually_mark_le M.w₁ (alphaPar K ξ) hκ hf M.n hDV hφ hε)))).exists
  refine ⟨edgeUnion D (φ n), ⟨isConnected_perturb (φ n) hends hinter hconn, ?_, D.image fun e => (φ n e.1, φ n e.2), ?_, ?_⟩, ?_⟩
  · exact iUnion₂_subset fun e he => (convex_obox 8).segment_subset (h1 e he).1 (h1 e he).2
  · intro e he i
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨hurat _ _ _, hurat _ _ _⟩
  · rw [Finset.set_biUnion_finset_image]; rfl
  · refine lt_of_le_of_lt ?_ hεc
    have key : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * x)) ≤
        ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * y)) := fun hxy =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hM)) hC)
    exact add_le_add (add_le_add h2 (key h3)) (key h4)

/-- **Lemma 7.5(a)**, first assertion. -/
theorem markF_eq_rat (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) {f : ℕ → Space d → ℝ}
    (hf : ∀ j, Continuous (f j)) : S.markF ξ η a M f = ⨅ G ∈ ratSegGraphs d, S.markJ ξ η a M f G := by
  refine le_antisymm (iInf_le_iInf_of_subset ratSegGraphs_subset) (le_iInf₂ fun G hG => le_of_forall_gt fun c hc => ?_)
  obtain ⟨G', hG', h⟩ := exists_rat_markJ_lt S hξ η a M hM hf hG hc
  exact (iInf₂_le G' hG').trans_lt h

end NonposCharge.Proofs
