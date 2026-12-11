import MinkowskiContent.Field.Scaling

/-!
# The log-time filtration `𝓕_t`, independence (F4), finite range (F5) and the band covariance (A3.6)

Source: [MC] §3, (3.5) and the paragraph after (3.4); blueprint `blueprint/A.md` §A3.2 (F4), (F5) and §A3.6.

The white noise lives on `L²(ℝ × ℝ^d)` with the **Euclidean scale** first; log-time `t` corresponds to the scale
`e^{-t}`. For `b = e^{-t}`:

* `coarseNoiseSpace b`: the vectors vanishing a.e. on the fine region `(0, b) × ℝ^d`;
* `filt P W t = 𝓕_t`: `σ(W(f) : f ∈ coarseNoiseSpace e^{-t})`, completed by `P`-null sets (`wnsComplete`); it is
  increasing in `t` (`filt_mono`);
* `fineSigma P W t`: HigherDimLQGMetric's `𝒢(ℝ^d, e^{-t})` (`wnsSigma`, the completed noise of the fine region).

Results:
* **(F4)** `indep_fineSigma_filt`: `fineSigma t ⊥ 𝓕_t`; `measurable_fineX_fineSigma`, `measurable_fineShift_fineSigma`
  (`X^{<e^{-t}}`, `X'_{t,z}` are fine-noise measurable); `measurable_bandField_filt` (`X_s(x)` is `𝓕_t`-measurable,
  `s ≤ t`: adaptedness), `measurable_coarseC_filt`; `indepFun_fineX_filt`, `indepFun_fineShift_filt` (the fine fields are
  independent of every `𝓕_t`-measurable variable); `measurable_bandField_sub_fineSigma`, `indepFun_bandField_sub_filt`
  (independent increments of `t ↦ X_t(x)` with respect to `(𝓕_t)`).
* **(F5)** `fieldSigmaOn_fineX_le`: the restriction of `X^{<e^{-t}}` to `V` is measurable for the noise in
  `(0, e^{-t}) × thickening e^{-t} V`; `iIndep_wnsSigma_filt`: the noise σ-algebras of pairwise disjoint regions at
  scales `< e^{-t}` and `𝓕_t` are mutually independent.
* **(A3.6)** `covariance_bandField`: `Cov(X_s(x), X_t(y)) = ∫_0^{s∧t} k(e^u (x − y)) du`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- the σ-algebras below are used through `MeasurableSet[...]`/`Measurable[...]`, not as instances
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec bandKernel)
open HigherDimLQGMetric (DistRd TestRd ofCont affineComp testAffinePull wnsFine wnsFn wnsConv kappa0 wnsComplete
  wnsSigma wnsSigma0 wnsNoiseSpace fieldSigmaOn)
open ConformalDimension.Chaos (bandField bandT bandG)

namespace MinkowskiContent.Field

variable {d : ℕ} {Ω : Type*}

/-! ## Completion by null sets: monotonicity and independence -/

theorem wnsComplete_mono {m m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (h : m ≤ m') : wnsComplete m P ≤ wnsComplete m' P := fun _ hA =>
  ⟨hA.1, hA.2.choose, h _ hA.2.choose_spec.1, hA.2.choose_spec.2⟩

/-- **Completion preserves independence** of two σ-algebras. -/
theorem indep_wnsComplete {m₁ m₂ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (h : Indep m₁ m₂ P) : Indep (wnsComplete m₁ P) (wnsComplete m₂ P) P := by
  rw [Indep_iff] at h ⊢
  intro A₁ A₂ hA₁ hA₂
  obtain ⟨-, B₁, hB₁, hAB₁⟩ := hA₁
  obtain ⟨-, B₂, hB₂, hAB₂⟩ := hA₂
  rw [measure_congr (hAB₁.inter hAB₂), measure_congr hAB₁, measure_congr hAB₂]
  exact h B₁ B₂ hB₁ hB₂

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The noise spaces and the σ-algebras -/

/-- The white-noise vectors vanishing a.e. on the fine region `(0, b) × ℝ^d`. -/
def coarseNoiseSpace (b : ℝ) : Set (WN d) :=
  {f | ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p.1 ∈ Ioo 0 b → (f : ℝ × Rd d → ℝ) p = 0}

/-- `σ(W(f) : f ∈ coarseNoiseSpace e^{-t})` (not completed). -/
def filt0 (W : WN d → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (f : coarseNoiseSpace (d := d) (Real.exp (-t))) => W f ω)
    MeasurableSpace.pi

/-- **The log-time filtration `𝓕_t`**: the noise of Euclidean scales `≥ e^{-t}` (and of the non-positive scale
half-space), completed by `P`-null sets. -/
def filt (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  wnsComplete (filt0 W t) P

/-- The completed noise of the fine region `(0, e^{-t}) × ℝ^d` (HigherDimLQGMetric's `𝒢(ℝ^d, e^{-t})`). -/
def fineSigma (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  wnsSigma P W univ (Real.exp (-t))

theorem filt_le (t : ℝ) : filt P W t ≤ mΩ := HigherDimLQGMetric.wnsComplete_le _ P

theorem fineSigma_le (t : ℝ) : fineSigma P W t ≤ mΩ := HigherDimLQGMetric.wnsComplete_le _ P

theorem coarseNoiseSpace_mono {b b' : ℝ} (h : b' ≤ b) :
    coarseNoiseSpace (d := d) b ⊆ coarseNoiseSpace b' := fun f hf => by
  change ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p.1 ∈ Ioo 0 b' → (f : ℝ × Rd d → ℝ) p = 0
  filter_upwards [show ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p.1 ∈ Ioo 0 b → (f : ℝ × Rd d → ℝ) p = 0
    from hf] with p hp hp'
  exact hp ⟨hp'.1, lt_of_lt_of_le hp'.2 h⟩

omit mΩ in
theorem measurable_filt0 (W : WN d → Ω → ℝ) {t : ℝ} {f : WN d}
    (hf : f ∈ coarseNoiseSpace (Real.exp (-t))) : Measurable[filt0 W t] (W f) := by
  have h : Measurable[filt0 W t]
      (fun ω (g : coarseNoiseSpace (d := d) (Real.exp (-t))) => W g ω) := comap_measurable _
  exact (measurable_pi_apply (⟨f, hf⟩ : coarseNoiseSpace (Real.exp (-t)))).comp h

omit mΩ in
theorem filt0_mono (W : WN d → Ω → ℝ) {s t : ℝ} (hst : s ≤ t) : filt0 W s ≤ filt0 W t := by
  have hincl : coarseNoiseSpace (d := d) (Real.exp (-s)) ⊆ coarseNoiseSpace (Real.exp (-t)) :=
    coarseNoiseSpace_mono (Real.exp_le_exp.2 (neg_le_neg hst))
  have h : Measurable[filt0 W t]
      (fun ω (g : coarseNoiseSpace (d := d) (Real.exp (-t))) => W g ω) := comap_measurable _
  have hres : Measurable fun (F : coarseNoiseSpace (d := d) (Real.exp (-t)) → ℝ)
      (f : coarseNoiseSpace (d := d) (Real.exp (-s))) => F ⟨f, hincl f.2⟩ :=
    Measurable.of_eval fun f => measurable_pi_apply _
  exact (hres.comp h).comap_le

/-- `𝓕_s ≤ 𝓕_t` for `s ≤ t`. -/
theorem filt_mono {s t : ℝ} (hst : s ≤ t) : filt P W s ≤ filt P W t :=
  wnsComplete_mono (filt0_mono W hst)

theorem filt0_le (hW : IsWhiteNoise P W) (t : ℝ) : filt0 W t ≤ mΩ :=
  (measurable_pi_iff.2 fun f : coarseNoiseSpace (d := d) (Real.exp (-t)) =>
    hW.measurable f.1).comap_le

/-- A real random variable a.e. equal to `W(f)`, `f` vanishing on the fine region `(0, e^{-t}) × ℝ^d`, is
`𝓕_t`-measurable. -/
theorem measurable_filt_of_ae_eq {t : ℝ} {X : Ω → ℝ} (hX : Measurable X) {f : WN d}
    (hf : f ∈ coarseNoiseSpace (Real.exp (-t))) (hXf : X =ᵐ[P] W f) : Measurable[filt P W t] X :=
  HigherDimLQGMetric.measurable_wnsComplete_of_ae_eq hX (measurable_filt0 W hf) hXf

/-! ## (F4): independence of the fine noise and `𝓕_t` -/

/-- Vectors supported in the fine region are orthogonal to vectors vanishing there. -/
theorem inner_eq_zero_of_mem_coarseNoiseSpace {S : Set (Rd d)} {b : ℝ} {f g : WN d}
    (hf : f ∈ wnsNoiseSpace S b) (hg : g ∈ coarseNoiseSpace b) : ⟪f, g⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf, hg] with p hp hp'
  simp only [Pi.zero_apply]
  by_cases h : p ∈ Ioo 0 b ×ˢ S
  · rw [hp' (mem_prod.1 h).1, inner_zero_right]
  · rw [hp h, inner_zero_left]

/-- **(F4)**: the fine noise `fineSigma t` (scales `< e^{-t}`) is independent of `𝓕_t`. -/
theorem indep_fineSigma_filt (hW : IsWhiteNoise P W) (t : ℝ) :
    Indep (fineSigma P W t) (filt P W t) P := by
  refine indep_wnsComplete ?_
  have h := hW.indepFun_of_ae_eq
    (fun f : wnsNoiseSpace (univ : Set (Rd d)) (Real.exp (-t)) => (f : WN d))
    (fun f : coarseNoiseSpace (d := d) (Real.exp (-t)) => (f : WN d))
    (fun f g => inner_eq_zero_of_mem_coarseNoiseSpace f.2 g.2)
    (X := fun f ω => W f ω) (Y := fun g ω => W g ω) (fun _ => EventuallyEq.rfl)
    (fun _ => EventuallyEq.rfl)
  exact (IndepFun_iff_Indep _ _ _).1 h

/-- Every `fineSigma t`-measurable variable is independent of every `𝓕_t`-measurable variable. -/
theorem indepFun_of_fineSigma_filt (hW : IsWhiteNoise P W) {t : ℝ} {β γ : Type*} [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] {f : Ω → β} {g : Ω → γ} (hf : Measurable[fineSigma P W t] f)
    (hg : Measurable[filt P W t] g) : IndepFun f g P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_fineSigma_filt hW t)
    hf.comap_le) hg.comap_le

/-- `wnsFine b φ` lies in the noise space of the fine region `(0, b) × ℝ^d`. -/
theorem wnsFine_mem_wnsNoiseSpace [NeZero d] {b : ℝ} (hb : 0 < b) (φ : TestRd d) :
    wnsFine b φ ∈ wnsNoiseSpace (univ : Set (Rd d)) b := by
  filter_upwards [HigherDimLQGMetric.coeFn_wnsFine hb φ] with p hp hpn
  rw [hp]
  have h : p.1 ∉ Ioo 0 b := fun h => hpn (mem_prod.2 ⟨h, mem_univ _⟩)
  simp only [wnsFn, indicator_of_notMem h]

/-- **(F4)**: `X^{<e^{-t}}` is measurable for the fine noise (`t ≥ 0`). -/
theorem measurable_fineX_fineSigma [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[fineSigma P W t] (fineX P W t) := by
  refine (@HigherDimLQGMetric.measurable_distOn_iff d ⊤ Ω (fineSigma P W t) (fineX P W t)).2
    fun φ => ?_
  exact HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    (HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_fineX hW t) φ)
    (wnsFine_mem_wnsNoiseSpace (Real.exp_pos (-t)) φ) (fineX_ae hW ht φ)

/-- **(F4)**: the rescaled fine field `X'_{t,z}` is measurable for the fine noise (`t ≥ 0`). -/
theorem measurable_fineShift_fineSigma [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    (z : Rd d) : Measurable[fineSigma P W t] (fineShift P W t z) :=
  (HigherDimLQGMetric.measurable_affineComp _ z).comp (measurable_fineX_fineSigma hW ht)

/-- The band vector `bandT s x` vanishes on the fine region `(0, e^{-t}) × ℝ^d` for `s ≤ t`. -/
theorem bandT_mem_coarseNoiseSpace {s t : ℝ} (hst : s ≤ t) (x : Rd d) :
    bandT s x ∈ coarseNoiseSpace (Real.exp (-t)) := by
  filter_upwards [HigherDimLFPP.coeFn_bandVec ConformalDimension.Field.isLFPPKernel_kappa0
    (Real.exp_pos (-s)) 1 x] with p hp hpt
  rw [ConformalDimension.Chaos.bandT, hp]
  have hle : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (neg_le_neg hst)
  have h : p.1 ∉ Ioo (Real.exp (-s)) 1 := fun h => absurd (lt_trans h.1 (lt_of_lt_of_le hpt.2 hle))
    (lt_irrefl _)
  simp only [bandKernel, indicator_of_notMem h]

/-- **Adaptedness**: `X_s(x)` is `𝓕_t`-measurable for `s ≤ t`. -/
theorem measurable_bandField_filt (hW : IsWhiteNoise P W) {s t : ℝ} (hst : s ≤ t) (x : Rd d) :
    Measurable[filt P W t] (bandField P W s x) :=
  measurable_filt_of_ae_eq (measurable_bandField s x) (bandT_mem_coarseNoiseSpace hst x)
    ((ConformalDimension.Chaos.isBandField_bandField hW).ae_eq s x)

/-- The increment `wnsPt 1 x − wnsPt 1 0` of the coarse point vectors (scales `≥ 1`; the `θ`-terms cancel) vanishes on
the fine region `(0, e^{-t}) × ℝ^d` for `t ≥ 0`. -/
theorem wnsPt_sub_mem_coarseNoiseSpace [NeZero d] {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    HigherDimLQGMetric.wnsPt 1 x - HigherDimLQGMetric.wnsPt 1 0 ∈ coarseNoiseSpace (Real.exp (-t)) := by
  filter_upwards [Lp.coeFn_sub (HigherDimLQGMetric.wnsPt 1 x) (HigherDimLQGMetric.wnsPt 1 0),
    HigherDimLQGMetric.coeFn_wnsPt one_pos x, HigherDimLQGMetric.coeFn_wnsPt one_pos 0]
    with p h1 h2 h3 hp
  rw [h1, Pi.sub_apply, h2, h3]
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
  have h4 : p.1 ∉ Ici (1 : ℝ) := fun h => absurd (lt_of_lt_of_le hp.2 hle) (not_lt.2 (mem_Ici.1 h))
  simp only [HigherDimLQGMetric.wnsPtRep, indicator_of_notMem h4]
  ring

/-- **The non-constant part of `c₁` is coarse**: `c₁(x) − c₁(0)` is `𝓕_t`-measurable (`t ≥ 0`). (`c₁` itself is not:
it contains the random constant `−W(fine part of θ)`.) -/
theorem measurable_coarsePt_sub_filt [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    (x : Rd d) : Measurable[filt P W t] fun ω => coarsePt P W 1 x ω - coarsePt P W 1 0 ω := by
  refine measurable_filt_of_ae_eq ((measurable_coarsePt 1 x).sub (measurable_coarsePt 1 0))
    (wnsPt_sub_mem_coarseNoiseSpace ht x) ?_
  filter_upwards [coarsePt_ae hW one_pos x, coarsePt_ae hW one_pos 0,
    hW.sub_ae (HigherDimLQGMetric.wnsPt 1 x) (HigherDimLQGMetric.wnsPt 1 0)] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- **Adaptedness** of the random continuous function `X_s` (`s ≤ t`). -/
theorem measurable_coarseC_filt (hW : IsWhiteNoise P W) {s t : ℝ} (hst : s ≤ t) :
    Measurable[filt P W t] (coarseC P W s) :=
  (@ContinuousMap.measurable_iff_eval (Rd d) ℝ _ _ _ _ _ _ _ _ Ω (filt P W t) (coarseC P W s)).2
    fun x => measurable_bandField_filt hW hst x

/-- **(F4)**: `X^{<e^{-t}}` is independent of every `𝓕_t`-measurable variable (`t ≥ 0`). -/
theorem indepFun_fineX_filt [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) {β : Type*}
    [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[filt P W t] Y) : IndepFun (fineX P W t) Y P :=
  indepFun_of_fineSigma_filt hW (measurable_fineX_fineSigma hW ht) hY

/-- **(F4)**: `X'_{t,z} = X^{<e^{-t}}(e^{-t} · + z)` is independent of every `𝓕_t`-measurable variable (`t ≥ 0`). -/
theorem indepFun_fineShift_filt [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d)
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[filt P W t] Y) :
    IndepFun (fineShift P W t z) Y P :=
  indepFun_of_fineSigma_filt hW (measurable_fineShift_fineSigma hW ht z) hY

/-- The increment band `bandT t x − bandT s x` (`0 ≤ s ≤ t`) is supported in the fine region of scale `e^{-s}`. -/
theorem bandT_sub_mem_wnsNoiseSpace {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Rd d) :
    bandT t x - bandT s x ∈ wnsNoiseSpace (univ : Set (Rd d)) (Real.exp (-s)) := by
  rw [ConformalDimension.Chaos.bandT_sub_bandT hs hst x]
  filter_upwards [HigherDimLFPP.coeFn_bandVec ConformalDimension.Field.isLFPPKernel_kappa0
    (Real.exp_pos (-t)) (Real.exp (-s)) x] with p hp hpn
  rw [hp]
  have h : p.1 ∉ Ioo (Real.exp (-t)) (Real.exp (-s)) := fun h =>
    hpn (mem_prod.2 ⟨⟨lt_trans (Real.exp_pos _) h.1, h.2⟩, mem_univ _⟩)
  simp only [bandKernel, indicator_of_notMem h]

/-- **Increments are fine-noise measurable**: `X_t(x) − X_s(x)` is `fineSigma s`-measurable (`0 ≤ s ≤ t`). -/
theorem measurable_bandField_sub_fineSigma (hW : IsWhiteNoise P W) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (x : Rd d) :
    Measurable[fineSigma P W s] fun ω => bandField P W t x ω - bandField P W s x ω := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  refine HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    ((measurable_bandField t x).sub (measurable_bandField s x)) (bandT_sub_mem_wnsNoiseSpace hs hst x) ?_
  filter_upwards [hH.ae_eq t x, hH.ae_eq s x, hW.sub_ae (bandT t x) (bandT s x)] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- **Independent increments** of `t ↦ X_t(x)` with respect to `(𝓕_t)`: `X_t(x) − X_s(x)` is independent of every
`𝓕_s`-measurable variable (`0 ≤ s ≤ t`). -/
theorem indepFun_bandField_sub_filt (hW : IsWhiteNoise P W) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Rd d) {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[filt P W s] Y) :
    IndepFun (fun ω => bandField P W t x ω - bandField P W s x ω) Y P :=
  indepFun_of_fineSigma_filt hW (measurable_bandField_sub_fineSigma hW hs hst x) hY

/-- **(F4)**: the fine field `X^{<e^{-t}}` and the coarse field `X_t` are independent (`t ≥ 0`). -/
theorem indepFun_fineX_coarseC [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    IndepFun (fineX P W t) (coarseC P W t) P :=
  indepFun_fineX_filt hW ht (measurable_coarseC_filt hW le_rfl)

/-- **(F4), joint law**: for `Y` `𝓕_t`-measurable, `(X'_{t,z}, Y)` has the law `law(X) ⊗ law(Y)` (`t ≥ 0`). -/
theorem map_prod_fineShift [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d)
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable[filt P W t] Y) :
    P.map (fun ω => (fineShift P W t z ω, Y ω)) = (P.map (fieldX P W)).prod (P.map Y) := by
  have := hW.isProbabilityMeasure
  have hYm : Measurable Y := hY.mono (filt_le t) le_rfl
  rw [← map_fineShift hW ht z]
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_fineShift hW t z).aemeasurable
    hYm.aemeasurable).1 (indepFun_fineShift_filt hW ht z hY)

/-- **(A3.3)**: `t ↦ X_t(x)` is the radial Brownian motion of the translated noise: a.s., for all `t ≥ 0`,
`X_t(x) = B^x_{-t}` (`B^x = radialBM P W^x`, a standard two-sided Brownian motion). -/
theorem ae_bandField_eq_radialBM (hW : IsWhiteNoise P W) (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → bandField P W t x ω =
      ConformalDimension.Field.radialBM P (ConformalDimension.Field.wnTranslate W x) ω (-t) :=
  (ConformalDimension.Chaos.isBandField_bandField hW).ae_eq_radialBM hW x

/-- `𝒢(S, b)` is monotone in the region `S`. -/
theorem wnsSigma_mono {S S' : Set (Rd d)} (hS : S ⊆ S') (b : ℝ) :
    wnsSigma P W S b ≤ wnsSigma P W S' b := by
  have hincl : wnsNoiseSpace (d := d) S b ⊆ wnsNoiseSpace S' b := fun f hf => by
    filter_upwards [show ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b ×ˢ S →
        (f : ℝ × Rd d → ℝ) p = 0 from hf] with p hp hpn
    exact hp fun h => hpn (mem_prod.2 ⟨(mem_prod.1 h).1, hS (mem_prod.1 h).2⟩)
  have h : Measurable[wnsSigma0 W S' b] (fun ω (g : wnsNoiseSpace (d := d) S' b) => W g ω) :=
    comap_measurable _
  have hres : Measurable fun (F : wnsNoiseSpace (d := d) S' b → ℝ) (f : wnsNoiseSpace (d := d) S b) =>
      F ⟨f, hincl f.2⟩ :=
    Measurable.of_eval fun f => measurable_pi_apply _
  exact wnsComplete_mono (hres.comp h).comap_le

/-- The increment band `bandT t x − bandT s x` (`0 ≤ s ≤ t`) uses only the noise in `(0, e^{-s}) × B(x, e^{-s})`
(`supp κ₀ ⊆ B̄(0, 1)`). -/
theorem bandT_sub_mem_wnsNoiseSpace_ball {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Rd d) :
    bandT t x - bandT s x ∈ wnsNoiseSpace (Metric.ball x (Real.exp (-s))) (Real.exp (-s)) := by
  rw [ConformalDimension.Chaos.bandT_sub_bandT hs hst x]
  filter_upwards [HigherDimLFPP.coeFn_bandVec ConformalDimension.Field.isLFPPKernel_kappa0
    (Real.exp_pos (-t)) (Real.exp (-s)) x] with p hp hpn
  rw [hp]
  obtain ⟨r, y⟩ := p
  by_cases hr : r ∈ Ioo (Real.exp (-t)) (Real.exp (-s))
  · have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr.1
    have hy : y ∉ Metric.ball x (Real.exp (-s)) := fun hy => hpn (mem_prod.2 ⟨⟨hr0, hr.2⟩, hy⟩)
    have hk : HigherDimLQGMetric.kappa0 d (r⁻¹ • (x - y)) = 0 := by
      refine ConformalDimension.Field.kappa0_eq_zero ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), ← dist_eq_norm, inv_mul_eq_div,
        le_div_iff₀ hr0, one_mul]
      have h1 : Real.exp (-s) ≤ dist y x := not_lt.1 fun h => hy (Metric.mem_ball.2 h)
      rw [dist_comm] at h1
      exact le_trans hr.2.le h1
    simp only [bandKernel, indicator_of_mem hr, HigherDimLFPP.scaleKernel, hk, mul_zero]
  · simp only [bandKernel, indicator_of_notMem hr]

/-- **Increments are local fine-noise measurable**: `X_t(x) − X_s(x)` is `𝒢(B(x, e^{-s}), e^{-s})`-measurable
(`0 ≤ s ≤ t`). -/
theorem measurable_bandField_sub_wnsSigma_ball (hW : IsWhiteNoise P W) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (x : Rd d) :
    Measurable[wnsSigma P W (Metric.ball x (Real.exp (-s))) (Real.exp (-s))]
      fun ω => bandField P W t x ω - bandField P W s x ω := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  refine HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    ((measurable_bandField t x).sub (measurable_bandField s x))
    (bandT_sub_mem_wnsNoiseSpace_ball hs hst x) ?_
  filter_upwards [hH.ae_eq t x, hH.ae_eq s x, hW.sub_ae (bandT t x) (bandT s x)] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- A σ-algebra contained in the completion of `m'` has its completion contained in it. -/
theorem wnsComplete_le_of_le {m m' : MeasurableSpace Ω} (h : m ≤ wnsComplete m' P) :
    wnsComplete m P ≤ wnsComplete m' P := fun A hA => by
  obtain ⟨hAm, B, hB, hAB⟩ := hA
  obtain ⟨-, B', hB', hBB'⟩ := h B hB
  exact ⟨hAm, B', hB', hAB.trans hBB'⟩

/-- **The band filtration** `σ(X_s(y) : 0 ≤ s ≤ t, y ∈ ℝ^d)`, completed (blueprint C's `𝓕_t`). -/
def bandFilt (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  wnsComplete (⨆ (s : ℝ) (_ : 0 ≤ s ∧ s ≤ t) (y : Rd d),
    MeasurableSpace.comap (bandField P W s y) (inferInstance : MeasurableSpace ℝ)) P

/-- The band filtration is contained in `𝓕_t`: every statement of independence from `𝓕_t` holds for it. -/
theorem bandFilt_le_filt (hW : IsWhiteNoise P W) (t : ℝ) : bandFilt P W t ≤ filt P W t := by
  refine wnsComplete_le_of_le (iSup₂_le fun s hs => iSup_le fun y => ?_)
  exact (measurable_bandField_filt hW hs.2 y).comap_le

/-! ## (F5): finite range -/

/-- `wnsFine b φ` vanishes a.e. outside `(0, b) × thickening b V` when `tsupport φ ⊆ V` (`supp κ₀ ⊆ B̄(0, 1)`). -/
theorem wnsFine_mem_wnsNoiseSpace_thickening [NeZero d] {b : ℝ} (hb : 0 < b) {V : Set (Rd d)}
    (φ : TestRd d) (hφ : tsupport (φ : Rd d → ℝ) ⊆ V) :
    wnsFine b φ ∈ wnsNoiseSpace (Metric.thickening b V) b := by
  filter_upwards [HigherDimLQGMetric.coeFn_wnsFine hb φ] with p hp hpn
  rw [hp]
  obtain ⟨t, y⟩ := p
  by_cases ht : t ∈ Ioo 0 b
  · have hy : y ∉ Metric.thickening b V := fun hy => hpn (mem_prod.2 ⟨ht, hy⟩)
    simp only [wnsFn, indicator_of_mem ht]
    unfold wnsConv
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    simp only [Pi.zero_apply]
    by_cases hw : (φ : Rd d → ℝ) w = 0
    · rw [hw, mul_zero]
    · have hwV : w ∈ V := hφ (subset_tsupport _ hw)
      have hdist : b ≤ dist y w := by
        by_contra hlt
        exact hy (Metric.mem_thickening_iff.2 ⟨w, hwV, not_le.1 hlt⟩)
      have ht0 : 0 < t := ht.1
      have hk : HigherDimLQGMetric.kappa0 d (t⁻¹ • (w - y)) = 0 := by
        refine ConformalDimension.Field.kappa0_eq_zero ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), ← dist_eq_norm, dist_comm,
          inv_mul_eq_div, le_div_iff₀ ht0, one_mul]
        exact le_trans ht.2.le hdist
      simp only [HigherDimLFPP.scaleKernel, hk, mul_zero, zero_mul]
  · simp only [wnsFn, indicator_of_notMem ht]

/-- **(F5), finite range**: the restriction of `X^{<e^{-t}}` to `V` (pairings with test functions supported in `V`) is
measurable for the noise in `(0, e^{-t}) × thickening e^{-t} V` (`t ≥ 0`). -/
theorem fieldSigmaOn_fineX_le [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    (V : Set (Rd d)) :
    fieldSigmaOn (fineX P W t) V ≤
      wnsSigma P W (Metric.thickening (Real.exp (-t)) V) (Real.exp (-t)) := by
  rw [fieldSigmaOn, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun ψ => ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  exact HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
    (HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_fineX hW t) ψ.1)
    (wnsFine_mem_wnsNoiseSpace_thickening (Real.exp_pos (-t)) ψ.1 ψ.2) (fineX_ae hW ht ψ.1)

/-- **Restrictions of rescaled fields**: `σ(h(r · + z)|_V) ≤ σ(h|_{z + rV})` (`r > 0`). -/
theorem fieldSigmaOn_affineComp_le {Ω' : Type*} [MeasurableSpace Ω'] (h : Ω' → DistRd d) {r : ℝ}
    (hr : 0 < r) (z : Rd d) (V : Set (Rd d)) :
    fieldSigmaOn (fun ω => affineComp r z (h ω)) V ≤ fieldSigmaOn h ((fun u => r • u + z) '' V) := by
  rw [fieldSigmaOn, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun ψ => ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have hsupp : tsupport (testAffinePull r z ψ.1 : Rd d → ℝ) ⊆ (fun u => r • u + z) '' V := by
    rw [HigherDimLQGMetric.tsupport_testAffinePull hr.ne']
    exact image_mono ψ.2
  have hm : Measurable[fieldSigmaOn h ((fun u => r • u + z) '' V)]
      (fun ω => h ω (testAffinePull r z ψ.1)) := by
    have h0 : Measurable[fieldSigmaOn h ((fun u => r • u + z) '' V)]
        (fun ω (χ : {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ (fun u => r • u + z) '' V}) =>
          h ω χ.1) := comap_measurable _
    exact (measurable_pi_apply (⟨testAffinePull r z ψ.1, hsupp⟩ :
      {φ : TestRd d // tsupport (φ : Rd d → ℝ) ⊆ (fun u => r • u + z) '' V})).comp h0
  exact hm.const_mul _

/-- **(F5) for the rescaled fine field**: the restriction of `X'_{t,z}` to `V` is measurable for the noise in
`(0, e^{-t}) × thickening e^{-t} (z + e^{-t} V)` (`t ≥ 0`). -/
theorem fieldSigmaOn_fineShift_le [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d)
    (V : Set (Rd d)) :
    fieldSigmaOn (fineShift P W t z) V ≤
      wnsSigma P W (Metric.thickening (Real.exp (-t)) ((fun u => Real.exp (-t) • u + z) '' V))
        (Real.exp (-t)) :=
  (fieldSigmaOn_affineComp_le (fineX P W t) (Real.exp_pos (-t)) z V).trans
    (fieldSigmaOn_fineX_le hW ht _)

/-- The noise spaces of the σ-algebras of `iIndep_wnsSigma_filt`. -/
def regionNoiseSpace {ι : Type*} (S : ι → Set (Rd d)) (b : ℝ) : Option ι → Set (WN d)
  | none => coarseNoiseSpace b
  | some i => wnsNoiseSpace (S i) b

/-- **(F5), joint independence**: for pairwise disjoint regions `S i`, the fine noise σ-algebras
`𝒢(S i, e^{-t})` and `𝓕_t` are mutually independent. -/
theorem iIndep_wnsSigma_filt (hW : IsWhiteNoise P W) {ι : Type*} {S : ι → Set (Rd d)}
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (t : ℝ) :
    iIndep (fun k : Option ι => Option.elim k (filt P W t)
      fun i => wnsSigma P W (S i) (Real.exp (-t))) P := by
  set b : ℝ := Real.exp (-t) with hb
  have horth : ∀ k₁ k₂ : Option ι, k₁ ≠ k₂ → ∀ (f₁ : regionNoiseSpace S b k₁)
      (f₂ : regionNoiseSpace S b k₂), ⟪(f₁ : WN d), (f₂ : WN d)⟫ = 0 := by
    intro k₁ k₂ hk f₁ f₂
    rcases k₁ with _ | i <;> rcases k₂ with _ | j
    · exact absurd rfl hk
    · rw [real_inner_comm]
      exact inner_eq_zero_of_mem_coarseNoiseSpace f₂.2 f₁.2
    · exact inner_eq_zero_of_mem_coarseNoiseSpace f₁.2 f₂.2
    · exact HigherDimLQGMetric.inner_eq_zero_of_mem_wnsNoiseSpace
        (hS fun h => hk (congrArg some h)) f₁.2 f₂.2
  have h := hW.iIndepFun_of_ae_eq (fun k (f : regionNoiseSpace S b k) => (f : WN d)) horth
    (X := fun k (f : regionNoiseSpace S b k) ω => W f ω) (fun _ _ => EventuallyEq.rfl)
  have h' := HigherDimLQGMetric.iIndep_wnsComplete (P := P) h.iIndep
  convert h' using 2 with k
  rcases k with _ | i <;> rfl

/-- **(F5), finite range with independence of the past**: if the `e^{-t}`-thickenings of the sets `V i` are pairwise
disjoint (e.g. the `V i` are at mutual distance `> 2 e^{-t}`), the restrictions of `X^{<e^{-t}}` to the `V i` and
`𝓕_t` are mutually independent (`t ≥ 0`). -/
theorem iIndep_fieldSigmaOn_fineX_filt [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    {ι : Type*} {V : ι → Set (Rd d)}
    (hV : Pairwise fun i j => Disjoint (Metric.thickening (Real.exp (-t)) (V i))
      (Metric.thickening (Real.exp (-t)) (V j))) :
    iIndep (fun k : Option ι => Option.elim k (filt P W t)
      fun i => fieldSigmaOn (fineX P W t) (V i)) P := by
  refine iIndep_of_iIndep_of_le (iIndep_wnsSigma_filt hW hV t) fun k => ?_
  rcases k with _ | i
  · exact le_rfl
  · exact fieldSigmaOn_fineX_le hW ht (V i)

/-! ## (A3.6): covariance of the coarse field -/

/-- **(A3.6)**: `Cov(X_s(x), X_t(y)) = ∫_0^{s∧t} k(e^u (x − y)) du` (`s, t ≥ 0`). -/
theorem covariance_bandField (hW : IsWhiteNoise P W) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Rd d) :
    cov[bandField P W s x, bandField P W t y; P] =
      ∫ u in (0 : ℝ)..min s t, ConformalDimension.Field.kk d (Real.exp u • (x - y)) := by
  rw [(ConformalDimension.Chaos.isBandField_bandField hW).covariance_eq hW,
    ConformalDimension.Chaos.bandG_eq_integral_exp (le_min hs ht)]

end MinkowskiContent.Field
