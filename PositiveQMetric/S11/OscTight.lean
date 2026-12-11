import PositiveQMetric.S11.FlatEvents

/-!
# Oscillation tightness of the mollified field, and Proposition 11.2's minimal unit form

Packet PR-SV-11 round 8.

* `contDiff_iteratedFDeriv_param`: parametric `y`-derivatives of a jointly smooth function are
  jointly smooth.
* `continuous_mollify_param`: for every distribution `h`, `(ε, x) ↦ (h ∗ ρ_ε)(x)` is jointly
  continuous on `[s₁, s₀] × B̄(0, r)` (`0 < s₁`). The scaled kernels form a continuous family of
  test functions with a common compact support.
* `mollify_osc_tight`: for every measurable random distribution the oscillation
  `sup_{x ∈ B} |h ∗ ρ_ε(x) - h ∗ ρ_ε(0)|` is tight uniformly over `ε ∈ [s₁, s₀]`. The supremum over
  the compact parameter set is a finite random variable.
* `S11UnitProp112PaperMin`: Proposition 11.2 at unit scale in the paper's cutoff form
  (`paper_small`, owner PR-SV-10) plus template data only. `osc_tight` is proved
  (`src_osc_tight`), constants are made unbounded by enlarging the label set, and the flat events
  are proved (`unit_flat_events`). Hence `S11Prop112A` along every cutoff sequence
  (`s11Prop112A_of_unitPaperMin`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

/-! ### Parametric derivatives -/

/-- `y`-derivatives of a jointly smooth function are jointly smooth in the parameter and `y`. -/
theorem contDiff_iteratedFDeriv_param {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f)) :
    ∀ i : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : E × F => iteratedFDeriv ℝ i (f p.1) p.2)
  | 0 => by
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ F G).symm.contDiff.comp hf
  | i + 1 => by
    have IH := contDiff_iteratedFDeriv_param hf i
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : E × F => fderiv ℝ (iteratedFDeriv ℝ i (f p.1)) p.2) :=
      ContDiff.fderiv (f := fun (p : E × F) (y : F) => iteratedFDeriv ℝ i (f p.1) y)
        (IH.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
        (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    have hL : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => F) G).symm :
          (F →L[ℝ] F [×i]→L[ℝ] G) → ContinuousMultilinearMap ℝ (fun _ : Fin (i + 1) => F) G) :=
      by exact LinearIsometryEquiv.contDiff _
    exact hL.comp hfd

/-! ### Joint continuity of the mollified field -/

section Joint

variable {d : ℕ}

/-- The scaled kernel as a smooth function of `(u, x)` and `y`, with `u = ε⁻¹`. -/
def kerU (ρ : Mollifier d) (q : ℝ × Space d) (y : Space d) : ℝ :=
  q.1 ^ d * ρ.1 (q.1 • (q.2 - y))

theorem contDiff_kerU (ρ : Mollifier d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (kerU ρ)) := by
  show ContDiff ℝ _ (fun p : (ℝ × Space d) × Space d => p.1.1 ^ d * ρ.1 (p.1.1 • (p.1.2 - p.2)))
  exact (contDiff_fst.fst.pow d).mul
    (ρ.1.contDiff.comp (contDiff_fst.fst.smul (contDiff_fst.snd.sub contDiff_snd)))

/-- **Joint continuity in cutoff and point.** For every distribution `h`,
`(ε, x) ↦ (h ∗ ρ_ε)(x)` is continuous on `[s₁, s₀] × B̄(0, r)`. -/
theorem continuous_mollify_param (ρ : Mollifier d) {s₁ s₀ r : ℝ} (hs₁ : 0 < s₁)
    (h : Distribution d) :
    Continuous (fun p : Icc s₁ s₀ × closedBall (0 : Space d) r =>
      mollify ρ ⟨p.1.1, hs₁.trans_le p.1.2.1⟩ h p.2.1) := by
  have : CompactSpace (Icc s₁ s₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (closedBall (0 : Space d) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨Rρ, hRρ⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    ρ.1.hasCompactSupport.isCompact.isBounded
  let K : TopologicalSpace.Compacts (Space d) :=
    ⟨closedBall 0 (r + s₀ * max Rρ 0 + 1), isCompact_closedBall _ _⟩
  let Ψ : Icc s₁ s₀ × closedBall (0 : Space d) r → Space d → ℝ :=
    fun p => kerU ρ ((p.1.1)⁻¹, p.2.1)
  have hσ : ∀ p : Icc s₁ s₀ × closedBall (0 : Space d) r, 0 < p.1.1 :=
    fun p => hs₁.trans_le p.1.2.1
  have hs : ∀ p, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ p) := fun p =>
    (contDiff_kerU ρ).comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ p, ∀ y ∉ (K : Set (Space d)), Ψ p y = 0 := by
    intro p y hy
    show (p.1.1)⁻¹ ^ d * ρ.1 ((p.1.1)⁻¹ • (p.2.1 - y)) = 0
    suffices hz : ρ.1 ((p.1.1)⁻¹ • (p.2.1 - y)) = 0 by rw [hz, mul_zero]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hRρ hmem
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hσ p)] at h1
    have h2 : ‖p.2.1 - y‖ ≤ p.1.1 * Rρ := (inv_mul_le_iff₀ (hσ p)).1 h1
    have h3 : p.1.1 * Rρ ≤ s₀ * max Rρ 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left Rρ 0) (hσ p).le).trans
        (mul_le_mul_of_nonneg_right p.1.2.2 (le_max_right Rρ 0))
    have hx : ‖p.2.1‖ ≤ r := by
      have := p.2.2
      rwa [mem_closedBall, dist_zero_right] at this
    have hy' : r + s₀ * max Rρ 0 + 1 < ‖y‖ := by
      have : y ∉ closedBall (0 : Space d) (r + s₀ * max Rρ 0 + 1) := hy
      rwa [mem_closedBall, dist_zero_right, not_le] at this
    have h4 : ‖y‖ ≤ ‖p.2.1‖ + ‖p.2.1 - y‖ := by
      have := norm_sub_norm_le y p.2.1
      rw [norm_sub_rev] at this
      linarith
    linarith
  have hD : ∀ i : ℕ, Continuous fun q : (Icc s₁ s₀ × closedBall (0 : Space d) r) × Space d =>
      iteratedFDeriv ℝ i (Ψ q.1) q.2 := by
    intro i
    have hc := (contDiff_iteratedFDeriv_param (contDiff_kerU ρ) i).continuous
    have hinv : Continuous fun q : (Icc s₁ s₀ × closedBall (0 : Space d) r) × Space d =>
        ((q.1.1 : ℝ))⁻¹ :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv₀
        (fun q => (hσ q.1).ne')
    exact hc.comp ((hinv.prodMk (continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
  have hc := HigherDimLQGMetric.continuous_testFamK K Ψ hs hK hD
  have he : (fun p : Icc s₁ s₀ × closedBall (0 : Space d) r =>
      mollify ρ ⟨p.1.1, hs₁.trans_le p.1.2.1⟩ h p.2.1) =
      fun p => h (HigherDimLQGMetric.ofSuppRd K (HigherDimLQGMetric.testFamK K Ψ hs hK p)) := by
    funext p
    show h (mollifierTest ρ _ p.2.1) = h _
    congr 1
    apply TestFunction.ext
    intro y
    change mollifierAt ρ _ (p.2.1 - y) = (p.1.1)⁻¹ ^ d * ρ.1 ((p.1.1)⁻¹ • (p.2.1 - y))
    rw [mollifierAt, inv_pow]
  rw [he]
  exact h.continuous.comp ((HigherDimLQGMetric.ofSuppRd K).continuous.comp hc)

/-- **Oscillation tightness.** For a measurable random distribution `H`, a bounded set `B` and a
compact cutoff range `[s₁, s₀]` (`0 < s₁`), the oscillation of `H ∗ ρ_ε` on `B` relative to the
origin is tight uniformly in `ε`. -/
theorem mollify_osc_tight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Mollifier d) {H : Ω → Distribution d} (hH : Measurable H) {B : Set (Space d)}
    (hB : Bornology.IsBounded B) {s₁ : ℝ} (hs₁ : 0 < s₁) (s₀ : ℝ) {qq : ℝ} (hqq : 0 < qq) :
    ∃ L : ℝ, ∀ s : Scale, s₁ ≤ s.1 → s.1 ≤ s₀ →
      P.real {ω | ∃ x ∈ B, L < |mollify ρ s (H ω) x - mollify ρ s (H ω) 0|} ≤ qq := by
  obtain ⟨r₀, hr₀⟩ := hB.subset_closedBall (0 : Space d)
  set r := max r₀ 0
  have hr : B ⊆ closedBall (0 : Space d) r :=
    hr₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have h0 : (0 : Space d) ∈ closedBall (0 : Space d) r := mem_closedBall_self (le_max_right _ _)
  have : CompactSpace (Icc s₁ s₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (closedBall (0 : Space d) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g : Icc s₁ s₀ × closedBall (0 : Space d) r → Ω → ℝ := fun p ω =>
    |mollify ρ ⟨p.1.1, hs₁.trans_le p.1.2.1⟩ (H ω) p.2.1 -
      mollify ρ ⟨p.1.1, hs₁.trans_le p.1.2.1⟩ (H ω) 0|
  have hgc : ∀ ω, Continuous fun p => g p ω := by
    intro ω
    have h1 := continuous_mollify_param ρ (s₀ := s₀) (r := r) hs₁ (H ω)
    have h2 : Continuous fun p : Icc s₁ s₀ × closedBall (0 : Space d) r =>
        mollify ρ ⟨p.1.1, hs₁.trans_le p.1.2.1⟩ (H ω) 0 :=
      h1.comp (continuous_fst.prodMk continuous_const :
        Continuous fun p : Icc s₁ s₀ × closedBall (0 : Space d) r =>
          (p.1, (⟨0, h0⟩ : closedBall (0 : Space d) r)))
    exact (h1.sub h2).abs
  have hgm : ∀ p, Measurable (g p) := fun p =>
    continuous_abs.measurable.comp
      (((HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ _ p.2.1)).comp hH).sub
        ((HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ _ 0)).comp hH))
  let A : ℕ → Set Ω := fun n => {ω | ∃ p, (n : ℝ) < g p ω}
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense
    (Icc s₁ s₀ × closedBall (0 : Space d) r)
  have hA : ∀ n, MeasurableSet (A n) := by
    intro n
    have e : A n = ⋃ p ∈ T, {ω | (n : ℝ) < g p ω} := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨p, hp⟩
        exact hTd.exists_mem_open (isOpen_lt continuous_const (hgc ω)) ⟨p, hp⟩
      · rintro ⟨p, _, hp⟩
        exact ⟨p, hp⟩
    rw [e]
    exact MeasurableSet.biUnion hTc fun p _ => measurableSet_lt measurable_const (hgm p)
  have hanti : Antitone A := fun m n hmn ω ⟨p, hp⟩ =>
    ⟨p, lt_of_le_of_lt (Nat.cast_le.2 hmn) hp⟩
  have hI : (⋂ n, A n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨C, hC⟩ := (isCompact_range (hgc ω)).isBounded.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, ?_⟩
    rintro ⟨p, hp⟩
    have := hC (mem_range_self p)
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (hA n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top P _⟩
  rw [hI, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hqq))).exists
  refine ⟨n, fun s hs hs' => ?_⟩
  have hsub : {ω | ∃ x ∈ B, (n : ℝ) < |mollify ρ s (H ω) x - mollify ρ s (H ω) 0|} ⊆ A n := by
    rintro ω ⟨x, hx, hlt⟩
    exact ⟨(⟨s.1, hs, hs'⟩, ⟨x, hr hx⟩), hlt⟩
  calc P.real _ ≤ P.real (A n) := measureReal_mono hsub
    _ ≤ qq := ENNReal.toReal_le_of_le_ofReal hqq.le hn.le

end Joint

/-- **`osc_tight` on the source model.** -/
theorem src_osc_tight (p : Parameters) {B : Set (Space p.d)} (hB : Bornology.IsBounded B)
    (s₀ : ℝ) : ∀ s₁ : ℝ, 0 < s₁ → ∀ qq : ℝ, 0 < qq → ∃ L : ℝ, ∀ s : Scale, s₁ ≤ s.1 → s.1 ≤ s₀ →
      srcP.real {ω | ∃ x ∈ B,
        L < |mollify p.ρ s (srcField p.d ω) x - mollify p.ρ s (srcField p.d ω) 0|} ≤ qq :=
  fun _ hs₁ _ hqq => mollify_osc_tight srcP p.ρ (srcField_measurable p.d) hB hs₁ _ hqq

/-! ### The minimal unit form -/

/-- **Proposition 11.2 at unit scale, minimal form**: the template data, the condition that the
unit menu meets the working set, and Proposition 11.2 at unit scale in SV-10.16's cutoff form
(`paper_small`, owner PR-SV-10). -/
structure S11UnitProp112PaperMin (p : Parameters) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  Θ₀ : Type
  C0 : Θ₀ → ℝ≥0
  /-- S11's cutoff range at unit scale: cutoffs `s ≤ s₀`. -/
  s₀ : ℝ
  hs₀ : 0 < s₀
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (ratPt v) (ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  /-- Covariant menus: the menu at `(q, m)` contains the scaled, translated unit menu. -/
  menu_covariant : ∀ q m, ∀ v ∈ menu 0 0, ∃ w ∈ menu q m,
    (dyScale m).1 • ratPt v + ratPt q = ratPt w
  /-- Template condition: the unit menu meets the working set. -/
  menu_meets : ∃ q ∈ menu 0 0, ratPt q ∈ B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
    (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))
  /-- Named input: **Proposition 11.2 at unit scale** as SV-10.16 states it: the cutoff threshold
  `s₁` may depend on the failure level. Owner: PR-SV-10. -/
  paper_small : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : Scale, s.1 ≤ s₁ →
    srcP.real {ω | ¬ S11EventsAt p s (srcField p.d ω)
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)} ≤ qq

namespace S11UnitProp112PaperMin

variable {p : Parameters} (U : S11UnitProp112PaperMin p)

/-- The oscillation form: labels `Θ₀ × ℕ` with constants `max (C0 θ) n` (unbounded), and
`osc_tight` from `src_osc_tight`. -/
def toPaperOsc : S11UnitProp112PaperOsc p where
  a1 := U.a1
  a0 := U.a0
  b0 := U.b0
  b1 := U.b1
  lt10 := U.lt10
  lt00 := U.lt00
  lt01 := U.lt01
  menu := U.menu
  Θ₀ := U.Θ₀ × ℕ
  C0 := fun θ => max (U.C0 θ.1) (θ.2 : ℝ≥0)
  s₀ := U.s₀
  hs₀ := U.hs₀
  menuSize := U.menuSize
  menu_card := U.menu_card
  menuRadius := U.menuRadius
  menu_close := U.menu_close
  menu_covariant := U.menu_covariant
  menu_meets := U.menu_meets
  paper_small := by
    intro qq hqq
    obtain ⟨θ, s₁, hs₁, h⟩ := U.paper_small qq hqq
    refine ⟨(θ, 0), s₁, hs₁, fun s hs => le_trans (measureReal_mono fun ω hω => ?_) (h s hs)⟩
    exact fun hev => hω (s11EventsAt_mono p s _ (le_max_left _ _) hev)
  C0_unbounded := by
    intro C
    obtain ⟨θ, -⟩ := U.paper_small 1 one_pos
    exact ⟨(θ, ⌈C⌉₊), (Nat.le_ceil C).trans (le_max_right _ _)⟩
  osc_tight := src_osc_tight p
    (((isCompact_B_band _ _).union (isCompact_B_band _ _)).isBounded) U.s₀

include U in
/-- **`S11Prop112A` along every cutoff sequence** from the minimal unit form. -/
theorem s11Prop112A_of_unitPaperMin {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop112A p ε) :=
  U.toPaperOsc.s11Prop112A_of_unitPaperOsc hε

end S11UnitProp112PaperMin

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.contDiff_iteratedFDeriv_param
#print axioms PositiveQMetric.S11.continuous_mollify_param
#print axioms PositiveQMetric.S11.mollify_osc_tight
#print axioms PositiveQMetric.S11.src_osc_tight
#print axioms PositiveQMetric.S11.S11UnitProp112PaperMin.toPaperOsc
#print axioms PositiveQMetric.S11.S11UnitProp112PaperMin.s11Prop112A_of_unitPaperMin
