import GMCTilings.Environment.ExtAvgGeom
import GMCTilings.Forgetting.Local

/-!
# Measure-theoretic tools for the exterior averages (T5 Theorem 6.5, Steps 4 and 5)

* `measurable_lintegral_of_finite`, `measurable_integral_of_finite`: `a ↦ ∫ f(a, b) μ_a(db)` is measurable for a measurable family of
  finite measures (no uniform bound, so no `IsSFiniteKernel` instance is needed);
* `measurable_measure_of_lintegral_Cc`: a family of finite measures on `ℝ^d` whose integrals of every `f ∈ C_c(ℝ^d, ℝ≥0)` are
  measurable is measurable (the open sets form a π-system);
* the completion `aeSigma` (GST-W3): composition with a map, lifting to a product, and measurable versions
  (`exists_measurable_ae_eq_of_aeSigma`);
* the exterior σ-algebra `extSigmaU`: the exterior configuration and the field's exterior coordinates are measurable for it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric
open GMCTilings.Forgetting (aeSigma le_aeSigma)

/-! ### Integrals against a measurable family of finite measures -/

section FiniteFamily

variable {α β : Type*} {mα : MeasurableSpace α} [MeasurableSpace β]

theorem measurable_lintegral_of_finite {μ : α → Measure β} (hμ : Measurable μ) (hfin : ∀ a, IsFiniteMeasure (μ a))
    {f : α × β → ℝ≥0∞} (hf : Measurable f) : Measurable fun a => ∫⁻ b, f (a, b) ∂μ a := by
  let κ : Kernel α β := ⟨μ, hμ⟩
  let F : ℕ → SimpleFunc (α × β) ℝ≥0∞ := SimpleFunc.eapprox f
  have h : ∀ p, ⨆ n, F n p = f p := SimpleFunc.iSup_eapprox_apply hf
  have e : ∀ a, (∫⁻ b, f (a, b) ∂μ a) = ⨆ n, ∫⁻ b, F n (a, b) ∂μ a := by
    intro a
    rw [show (fun b => f (a, b)) = fun b => ⨆ n, F n (a, b) from funext fun b => (h (a, b)).symm]
    rw [lintegral_iSup]
    · exact fun n => (F n).measurable.comp measurable_prodMk_left
    · exact fun i j hij b => SimpleFunc.monotone_eapprox f hij _
  simp_rw [e]
  refine Measurable.iSup fun n => ?_
  refine SimpleFunc.induction (motive := fun g => Measurable fun a => ∫⁻ b, g (a, b) ∂μ a) ?_ ?_ (F n)
  · intro c t ht
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const, SimpleFunc.coe_zero,
      Set.piecewise_eq_indicator]
    have e2 : (fun a => ∫⁻ b, t.indicator (Function.const (α × β) c) (a, b) ∂μ a) =
        fun a => c * μ a (Prod.mk a ⁻¹' t) := by
      funext a
      exact lintegral_indicator_const_comp measurable_prodMk_left ht c
    rw [e2]
    exact (Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) ht hfin).const_mul c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have h_add : (fun a => ∫⁻ b, g₁ (a, b) + g₂ (a, b) ∂μ a) =
        (fun a => ∫⁻ b, g₁ (a, b) ∂μ a) + fun a => ∫⁻ b, g₂ (a, b) ∂μ a := by
      funext a
      rw [Pi.add_apply, lintegral_add_left (f := fun b => g₁ (a, b)) (g₁.measurable.comp measurable_prodMk_left)]
    rw [h_add]
    exact hm₁.add hm₂

theorem measurable_integral_of_finite {μ : α → Measure β} (hμ : Measurable μ) (hfin : ∀ a, IsFiniteMeasure (μ a))
    {f : α × β → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ p, |f p| ≤ C) : Measurable fun a => ∫ b, f (a, b) ∂μ a := by
  have e : ∀ a, ∫ b, f (a, b) ∂μ a = (∫⁻ b, ENNReal.ofReal (f (a, b)) ∂μ a).toReal -
      (∫⁻ b, ENNReal.ofReal (-f (a, b)) ∂μ a).toReal := by
    intro a
    have := hfin a
    have hi : Integrable (fun b => f (a, b)) (μ a) :=
      (integrable_const C).mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hC _)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  simp_rw [e]
  exact (measurable_lintegral_of_finite hμ hfin hf.ennreal_ofReal).ennreal_toReal.sub
    (measurable_lintegral_of_finite hμ hfin hf.neg.ennreal_ofReal).ennreal_toReal

end FiniteFamily

/-! ### Measure-valued maps through their integrals of `C_c` functions -/

section Cc

variable {d : ℕ}

/-- The bumps `ψ_n = (min 1 (n - ‖x‖))⁺`. -/
noncomputable def bumpN (n : ℕ) (x : Euc d) : ℝ≥0 := Real.toNNReal (min 1 ((n : ℝ) - ‖x‖))

lemma continuous_bumpN (n : ℕ) : Continuous (bumpN (d := d) n) :=
  continuous_real_toNNReal.comp (continuous_const.min (continuous_const.sub continuous_norm))

lemma hasCompactSupport_bumpN (n : ℕ) : HasCompactSupport (bumpN (d := d) n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) n) fun x hx => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  simp only [bumpN, Real.toNNReal_eq_zero]
  exact (min_le_right _ _).trans (by linarith)

lemma bumpN_mono (x : Euc d) : Monotone fun n : ℕ => bumpN n x := fun i j hij =>
  Real.toNNReal_le_toNNReal (min_le_min le_rfl (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith))

lemma bumpN_le_one (n : ℕ) (x : Euc d) : bumpN n x ≤ 1 := by
  simp only [bumpN]
  rw [Real.toNNReal_le_one]
  exact min_le_left _ _

lemma bumpN_eventually_one (x : Euc d) : ∀ᶠ n : ℕ in atTop, bumpN n x = 1 := by
  obtain ⟨K, hK⟩ := exists_nat_ge (‖x‖ + 1)
  filter_upwards [eventually_ge_atTop K] with n hn
  have : (K : ℝ) ≤ n := by exact_mod_cast hn
  simp only [bumpN]
  rw [min_eq_left (by linarith), Real.toNNReal_one]

lemma iSup_bumpN (x : Euc d) : ⨆ n : ℕ, (bumpN n x : ℝ≥0∞) = 1 := by
  refine le_antisymm (iSup_le fun n => by exact_mod_cast bumpN_le_one n x) ?_
  obtain ⟨n, hn⟩ := (bumpN_eventually_one x).exists
  exact le_iSup_of_le n (by rw [hn]; simp)

/-- The cut-offs `(min 1 ((n + 1) dist(x, Uᶜ)))⁺`. -/
noncomputable def openCut (U : Set (Euc d)) (n : ℕ) (x : Euc d) : ℝ≥0 :=
  Real.toNNReal (min 1 (((n : ℝ) + 1) * infDist x Uᶜ))

lemma continuous_openCut (U : Set (Euc d)) (n : ℕ) : Continuous (openCut U n) :=
  continuous_real_toNNReal.comp (continuous_const.min (continuous_const.mul (continuous_infDist_pt _)))

lemma openCut_mono (U : Set (Euc d)) (x : Euc d) : Monotone fun n : ℕ => openCut U n x := fun i j hij =>
  Real.toNNReal_le_toNNReal (min_le_min le_rfl (mul_le_mul_of_nonneg_right
    (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith) infDist_nonneg))

lemma openCut_le_one (U : Set (Euc d)) (n : ℕ) (x : Euc d) : openCut U n x ≤ 1 := by
  simp only [openCut]
  rw [Real.toNNReal_le_one]
  exact min_le_left _ _

lemma openCut_eventually_one {U : Set (Euc d)} (hU : IsOpen U) (hne : (Uᶜ).Nonempty) {x : Euc d} (hx : x ∈ U) :
    ∀ᶠ n : ℕ in atTop, openCut U n x = 1 := by
  have hd : 0 < infDist x Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx
  obtain ⟨K, hK⟩ := exists_nat_ge (infDist x Uᶜ)⁻¹
  filter_upwards [eventually_ge_atTop K] with n hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ ((n : ℝ) + 1) * infDist x Uᶜ := by
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (infDist x Uᶜ)⁻¹ ≤ (n : ℝ) + 1) hd.le
    rwa [inv_mul_cancel₀ hd.ne'] at h2
  simp only [openCut]
  rw [min_eq_left h1, Real.toNNReal_one]

lemma openCut_eq_zero {U : Set (Euc d)} {x : Euc d} (hx : x ∉ U) (n : ℕ) : openCut U n x = 0 := by
  have h0 : infDist x Uᶜ = 0 := infDist_zero_of_mem hx
  simp [openCut, h0]

/-- **A family of finite measures is measurable as soon as its integrals of `C_c` functions are.** -/
theorem measurable_measure_of_lintegral_Cc {α : Type*} {mα : MeasurableSpace α} {μ : α → Measure (Euc d)}
    (hfin : ∀ a, IsFiniteMeasure (μ a))
    (h : ∀ f : Euc d → ℝ≥0, Continuous f → HasCompactSupport f → Measurable fun a => ∫⁻ x, (f x : ℝ≥0∞) ∂μ a) :
    Measurable μ := by
  have hopen : ∀ U : Set (Euc d), IsOpen U → Measurable fun a => μ a U := by
    intro U hU
    by_cases hne : (Uᶜ).Nonempty
    · let F : ℕ → Euc d → ℝ≥0 := fun n x => openCut U n x * bumpN n x
      have hF : ∀ n, Measurable fun x => (F n x : ℝ≥0∞) := fun n =>
        ((continuous_openCut U n).mul (continuous_bumpN n)).measurable.coe_nnreal_ennreal
      have hmono : Monotone fun n x => (F n x : ℝ≥0∞) := fun i j hij x => by
        simp only [F, ENNReal.coe_mul]
        exact mul_le_mul' (ENNReal.coe_le_coe.2 (openCut_mono U x hij)) (ENNReal.coe_le_coe.2 (bumpN_mono x hij))
      have hlim : ∀ x, ⨆ n, (F n x : ℝ≥0∞) = U.indicator 1 x := by
        intro x
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, Pi.one_apply]
          refine le_antisymm (iSup_le fun n => ?_) ?_
          · simp only [F]
            exact_mod_cast mul_le_one' (openCut_le_one U n x) (bumpN_le_one n x)
          · obtain ⟨n, hn1, hn2⟩ := ((openCut_eventually_one hU hne hx).and (bumpN_eventually_one x)).exists
            exact le_iSup_of_le n (by simp [F, hn1, hn2])
        · rw [indicator_of_notMem hx]
          simp [F, openCut_eq_zero hx]
      have e : (fun a => μ a U) = fun a => ⨆ n, ∫⁻ x, (F n x : ℝ≥0∞) ∂μ a := by
        funext a
        rw [← lintegral_iSup hF hmono]
        simp_rw [hlim]
        rw [lintegral_indicator_one hU.measurableSet]
      rw [e]
      exact Measurable.iSup fun n => h (F n) ((continuous_openCut U n).mul (continuous_bumpN n))
        ((hasCompactSupport_bumpN n).mul_left)
    · have hU' : U = univ := by
        rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
        exact hne
      have e : (fun a => μ a U) = fun a => ⨆ n, ∫⁻ x, (bumpN n x : ℝ≥0∞) ∂μ a := by
        funext a
        rw [← lintegral_iSup (fun n => (continuous_bumpN n).measurable.coe_nnreal_ennreal)
          (fun i j hij x => ENNReal.coe_le_coe.2 (bumpN_mono x hij))]
        simp_rw [iSup_bumpN]
        rw [hU', lintegral_one]
      rw [e]
      exact Measurable.iSup fun n => h _ (continuous_bumpN n) (hasCompactSupport_bumpN n)
  have := hfin
  exact Measurable.measure_of_isPiSystem (S := {s : Set (Euc d) | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
    (fun s hs => hopen s hs) (hopen univ isOpen_univ)

end Cc

/-! ### The completion `aeSigma` -/

section AeSigma

lemma measurable_aeSigma_comp_map {Ω Y Z : Type*} {m : MeasurableSpace Y} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Measure Ω} {h : Ω → Y} (hh : AEMeasurable h P) {Φ : Y → Z} (hΦ : Measurable[aeSigma (ae (P.map h)) m] Φ) :
    Measurable[aeSigma (ae P) (m.comap h)] (Φ ∘ h) := by
  intro S hS
  obtain ⟨A', hA', e⟩ := hΦ hS
  exact ⟨h ⁻¹' A', ⟨A', hA', rfl⟩, ae_of_ae_map hh (p := fun y => (Φ ⁻¹' S) y = A' y) e⟩

lemma measurable_aeSigma_mono {Ω Z : Type*} [MeasurableSpace Z] {l : Filter Ω} [CountableInterFilter l] {m m' : MeasurableSpace Ω}
    (hm : m ≤ m') {Φ : Ω → Z} (hΦ : Measurable[aeSigma l m] Φ) : Measurable[aeSigma l m'] Φ := by
  intro S hS
  obtain ⟨A', hA', e⟩ := hΦ hS
  exact ⟨A', hm _ hA', e⟩

lemma measurable_aeSigma_fst {Ω W Z : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace Z] {P : Measure Ω} {Q : Measure W} [SFinite Q] {Φ : Ω → Z} (hΦ : Measurable[aeSigma (ae P) m] Φ) :
    Measurable[aeSigma (ae (P.prod Q)) (m.prod inferInstance)] fun x : Ω × W => Φ x.1 := by
  intro S hS
  obtain ⟨A', hA', e⟩ := hΦ hS
  exact ⟨Prod.fst ⁻¹' A', (@measurable_fst Ω W m _) hA', Measure.quasiMeasurePreserving_fst.ae e⟩

lemma measurable_aeSigma_snd {Ω W : Type*} [MeasurableSpace W] {l : Filter (Ω × W)} [CountableInterFilter l]
    {m : MeasurableSpace Ω} : Measurable[aeSigma l (m.prod inferInstance)] (Prod.snd : Ω × W → W) :=
  fun _ hS => le_aeSigma l _ _ ((@measurable_snd Ω W m _) hS)

/-- **Measurable versions**, for `ℝ≥0∞`-valued functions. -/
theorem exists_measurable_ae_eq_of_aeSigma_ennreal {α : Type*} {m : MeasurableSpace α} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : Measurable[aeSigma (ae μ) m] f) : ∃ g : α → ℝ≥0∞, Measurable[m] g ∧ f =ᵐ[μ] g := by
  have hS : ∀ q : ℚ, ∃ A : Set α, MeasurableSet[m] A ∧
      {x | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < f x} =ᵐ[μ] A := fun q => hf measurableSet_Ioi
  choose A hAm hA using hS
  refine ⟨fun x => ⨆ q : ℚ, (A q).indicator (fun _ => ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)) x,
    Measurable.iSup fun q => (@measurable_const _ _ _ m _).indicator (hAm q), ?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, (((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < f x) = (x ∈ A q) := ae_all_iff.2 hA
  filter_upwards [hall] with x hx
  refine le_antisymm ?_ (iSup_le fun q => ?_)
  · refine le_of_forall_lt fun b hb => ?_
    obtain ⟨q, -, hbq, hqf⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb
    have hxA : x ∈ A q := by rw [← hx q]; exact hqf
    exact lt_of_lt_of_le hbq (le_iSup_of_le q (by rw [indicator_of_mem hxA]))
  · by_cases hxA : x ∈ A q
    · rw [indicator_of_mem hxA]
      rw [← hx q] at hxA
      exact hxA.le
    · rw [indicator_of_notMem hxA]
      exact bot_le

/-- **Measurable versions**, for real functions. -/
theorem exists_measurable_ae_eq_of_aeSigma {α : Type*} {m : MeasurableSpace α} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable[aeSigma (ae μ) m] f) : ∃ g : α → ℝ, Measurable[m] g ∧ f =ᵐ[μ] g := by
  obtain ⟨g₁, hg₁, e₁⟩ := exists_measurable_ae_eq_of_aeSigma_ennreal (μ := μ) (m := m) (f := fun x => ENNReal.ofReal (f x))
    (ENNReal.measurable_ofReal.comp hf)
  obtain ⟨g₂, hg₂, e₂⟩ := exists_measurable_ae_eq_of_aeSigma_ennreal (μ := μ) (m := m) (f := fun x => ENNReal.ofReal (-f x))
    (ENNReal.measurable_ofReal.comp hf.neg)
  refine ⟨fun x => (g₁ x).toReal - (g₂ x).toReal, hg₁.ennreal_toReal.sub hg₂.ennreal_toReal, ?_⟩
  filter_upwards [e₁, e₂] with x h1 h2
  simp only [← h1, ← h2, ENNReal.toReal_ofReal', max_zero_sub_eq_self]

end AeSigma

/-! ### The exterior σ-algebra -/

section Exterior

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

lemma measurable_restrict_extSigmaU (R : ℕ) (h : Ω → DistRd d) {N : Ω → Config (Euc d)} :
    Measurable[extSigmaU R h N] fun ω => (N ω).restrict (exteriorSet R) := by
  refine @Measure.measurable_of_measurable_coe _ _ _ (extSigmaU R h N) _ fun A hA => ?_
  simp_rw [Measure.restrict_apply hA]
  refine Measurable.mono (comap_measurable (fun ω => N ω (A ∩ exteriorSet R))) ?_ le_rfl
  exact le_sup_of_le_right (le_iSup_of_le ⟨A ∩ exteriorSet R, hA.inter (measurableSet_exteriorSet R), inter_subset_right⟩ le_rfl)

lemma comap_sigR_le_extSigmaU (R : ℕ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) :
    MeasurableSpace.comap h (Forgetting.sigR d R) ≤ extSigmaU R h N := by
  rw [Forgetting.sigR, MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  refine @measurable_pi_iff Ω _ _ (extSigmaU R h N) _ _ |>.2 fun φ => ?_
  refine Measurable.mono (comap_measurable (fun ω => h ω φ.1)) ?_ le_rfl
  exact le_sup_of_le_left (le_iSup_of_le ⟨φ.1, φ.2⟩ le_rfl)

end Exterior

end GMCTilings.Environment
