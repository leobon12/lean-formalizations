import GMCTilings.Forgetting.ConeField
import GMCTilings.Forgetting.PoissonIndep
import GMCTilings.GMC.Vague
import GMCTilings.Interfaces.Inputs

/-!
# Locality of the chaos

For `U_R = ℝ^d \ B̄_R`, the measure `(gmc β f)|_{U_R}` is measurable with respect to the completion of `σ(f|_{U_R})` (`measurable_gmc_restrict`), when the limit of Definition 4.B exists almost surely.
This is "Locality of the measures" in the proof of Theorem 2.5, and T5 (I3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-! ### The completion of a sub-σ-algebra -/

/-- The sets equal modulo the filter `l` (in practice `ae μ`) to a set of `m`. -/
@[instance_reducible] def aeSigma {α : Type*} (l : Filter α) [CountableInterFilter l] (m : MeasurableSpace α) : MeasurableSpace α where
  MeasurableSet' A := ∃ A', MeasurableSet[m] A' ∧ A =ᶠ[l] A'
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, EventuallyEq.rfl⟩
  measurableSet_compl A := by
    rintro ⟨A', h, e⟩
    exact ⟨A'ᶜ, h.compl, e.compl⟩
  measurableSet_iUnion f := by
    intro hf
    choose A' h e using hf
    exact ⟨⋃ i, A' i, MeasurableSet.iUnion h, Filter.EventuallyEqSet.countable_iUnion e⟩

lemma le_aeSigma {α : Type*} (l : Filter α) [CountableInterFilter l] (m : MeasurableSpace α) : m ≤ aeSigma l m :=
  fun A hA => ⟨A, hA, EventuallyEq.rfl⟩

lemma measurableSet_aeSigma_of_null {α : Type*} {l : Filter α} [CountableInterFilter l] (m : MeasurableSpace α) {A : Set α} (h : A =ᶠ[l] univ) :
    MeasurableSet[aeSigma l m] A := ⟨univ, MeasurableSet.univ, h⟩

/-- A function a.e. equal to a function measurable for the completion is measurable for the completion. -/
lemma Measurable.aeSigma_congr {α β : Type*} [MeasurableSpace β] {l : Filter α} [CountableInterFilter l] {m : MeasurableSpace α} {u v : α → β}
    (hv : Measurable[aeSigma l m] v) (h : u =ᶠ[l] v) : Measurable[aeSigma l m] u := by
  intro S hS
  obtain ⟨A', hA', e⟩ := hv hS
  refine ⟨A', hA', Filter.EventuallyEq.trans ?_ e⟩
  filter_upwards [h] with a ha
  refine propext ?_
  show u a ∈ S ↔ v a ∈ S
  rw [ha]

/-- An a.e. limit of `m`-measurable functions is measurable for the completion. -/
lemma measurable_aeSigma_of_tendsto {α : Type*} {l : Filter α} [CountableInterFilter l] {m : MeasurableSpace α} {φ : ℕ → α → ℝ} (hφ : ∀ k, Measurable[m] (φ k))
    {u : α → ℝ} (hlim : ∀ᶠ a in l, Tendsto (fun k => φ k a) atTop (𝓝 (u a))) : Measurable[aeSigma l m] u := by
  classical
  set E := {a | Tendsto (fun k => φ k a) atTop (𝓝 (u a))} with hE
  have hEm : MeasurableSet[aeSigma l m] E := measurableSet_aeSigma_of_null m (by
    filter_upwards [hlim] with a ha
    exact propext ⟨fun _ => trivial, fun _ => ha⟩)
  let v : α → ℝ := fun a => if a ∈ E then u a else 0
  have hv : Measurable[aeSigma l m] v := by
    have hψ : ∀ k, Measurable[aeSigma l m] fun a => if a ∈ E then φ k a else 0 := fun k =>
      Measurable.ite hEm ((hφ k).mono (le_aeSigma l m) le_rfl) (@measurable_const _ _ _ (aeSigma l m) _)
    refine @measurable_of_tendsto_metrizable _ _ (aeSigma l m) _ _ _ _ _ _ hψ (tendsto_pi_nhds.2 fun a => ?_)
    by_cases ha : a ∈ E
    · simp only [v, ha, ite_true]
      exact ha
    · simp only [v, ha, ite_false]
      exact tendsto_const_nhds
  refine Measurable.aeSigma_congr hv ?_
  filter_upwards [hlim] with a ha
  have : a ∈ E := ha
  simp only [v, this, ite_true]

/-! ### The approximations -/

/-- The mollified field is local. -/
lemma measurable_mollField_local (R : ℕ) {δ : ℝ} (hδ : 0 < δ) {x : Rd d} (hgap : closedBall x δ ⊆ (closedBall (0 : Rd d) R)ᶜ) :
    Measurable[sigR d R] fun f : DistRd d => f (mollTest δ x) := by
  have hmem : mollTest δ x ∈ extSub d R := (tsupport_mollTest_subset hδ x).trans hgap
  exact (measurable_pi_apply (⟨mollTest δ x, hmem⟩ : extSub d R)).comp (comap_measurable (extCoord d R))

/-- **`μ^δ(g)` is a function of the field on `U_R`.** -/
theorem measurable_gmcInt_local (β : ℝ) (R : ℕ) {g : Rd d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x ∈ tsupport g, closedBall x δ ⊆ (closedBall (0 : Rd d) R)ᶜ) :
    Measurable[sigR d R] fun f : DistRd d => gmcInt β f δ g := by
  set K := tsupport g with hK
  have hKm : MeasurableSet K := (isClosed_tsupport g).measurableSet
  have e : ∀ f : DistRd d, gmcInt β f δ g = ∫ x : K, g x * gmcDens β f δ x ∂(Measure.comap Subtype.val volume) := fun f => by
    rw [integral_subtype_comap hKm (fun x => g x * gmcDens β f δ x)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  simp_rw [e]
  let _ : MeasurableSpace (DistRd d) := sigR d R
  let u : K → DistRd d → ℝ := fun x f => g x * gmcDens β f δ x
  have hu : Measurable (Function.uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun f => ?_) fun x => ?_
    · exact (hg.comp continuous_subtype_val).mul ((continuous_gmcDens β f hδ).comp continuous_subtype_val)
    · have h1 := measurable_mollField_local (d := d) R hδ (hgap x.1 x.2)
      show Measurable fun f : DistRd d => g x * (gmcConst d β * δ ^ (β ^ 2 / 2) * Real.exp (β * f (mollTest δ x.1)))
      exact ((Real.measurable_exp.comp (h1.const_mul β)).const_mul _).const_mul _
  have hu' : Measurable fun q : DistRd d × K => u q.2 q.1 := hu.comp measurable_swap
  have hfin : IsFiniteMeasure (Measure.comap (Subtype.val : K → Rd d) volume) := ⟨by
    rw [(MeasurableEmbedding.subtype_coe hKm).comap_apply]
    simpa using hgc.isCompact.measure_lt_top⟩
  exact (hu'.stronglyMeasurable.integral_prod_right' (ν := Measure.comap Subtype.val volume)).measurable

lemma exists_gap_compact {K : Set (Rd d)} (hK : IsCompact K) {R : ℕ} (h : K ⊆ (closedBall (0 : Rd d) R)ᶜ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ K, closedBall x δ₀ ⊆ (closedBall (0 : Rd d) R)ᶜ := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    have h1 : (R : ℝ) < ‖y₀‖ := by simpa [mem_closedBall, dist_zero_right] using h hy₀
    refine ⟨(‖y₀‖ - R) / 2, by linarith, fun x hx z hz => ?_⟩
    have h2 : ‖y₀‖ ≤ ‖x‖ := hmin hx
    rw [mem_closedBall, dist_eq_norm] at hz
    have h3 := norm_sub_norm_le x z
    rw [norm_sub_rev] at h3
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    linarith

variable {μ : Measure (DistRd d)}

/-- **`μ(g)` is measurable for the completion of `σ(f|_{U_R})`.** -/
theorem measurable_integral_gmc_local {β : ℝ} (hE : ∀ᵐ f ∂μ, ∃ ν, IsGMCLimit β f ν) (R : ℕ) {g : Rd d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hsupp : tsupport g ⊆ (closedBall (0 : Rd d) R)ᶜ) :
    Measurable[aeSigma (ae μ) (sigR d R)] fun f : DistRd d => ∫ x, g x ∂(gmc β f) := by
  obtain ⟨δ₀, hδ₀, hgap⟩ := exists_gap_compact hgc.isCompact hsupp
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt δ₀⁻¹
  let δs : ℕ → ℝ := fun k => ((k : ℝ) + k₀ + 1)⁻¹
  have hδs : ∀ k, 0 < δs k := fun k => by simp only [δs]; positivity
  have hδle : ∀ k, δs k ≤ δ₀ := fun k => by
    simp only [δs]
    rw [inv_le_comm₀ (by positivity) hδ₀]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hlimδ : Tendsto δs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδs⟩
    have : Tendsto (fun k : ℕ => (k : ℝ) + k₀ + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact this.inv_tendsto_atTop
  refine measurable_aeSigma_of_tendsto (φ := fun k f => gmcInt β f (δs k) g)
    (fun k => measurable_gmcInt_local β R hg hgc (hδs k) fun x hx => (closedBall_subset_closedBall (hδle k)).trans (hgap x hx)) ?_
  filter_upwards [hE] with f hf
  have hlim := (gmc_isGMCLimit hf).2 g hg hgc
  rw [tendsto_gmcInt_iff] at hlim
  exact hlim.comp hlimδ

/-- `μ(W)` is measurable for the completion, for `W` open, bounded, in `U_R`. -/
theorem measurable_gmc_open_local {β : ℝ} (hE : ∀ᵐ f ∂μ, ∃ ν, IsGMCLimit β f ν) (R : ℕ) {W : Set (Rd d)} (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hsub : W ⊆ (closedBall (0 : Rd d) R)ᶜ) : Measurable[aeSigma (ae μ) (sigR d R)] fun f : DistRd d => gmc β f W := by
  have hne : (Wᶜ).Nonempty := ⟨0, fun h0 => by
    have := hsub h0
    simp [mem_closedBall] at this⟩
  let F : ℕ → Rd d → ℝ := fun k x => min 1 (max 0 (((k : ℝ) + 1) * infDist x Wᶜ - 1))
  have hFc : ∀ k, Continuous (F k) := fun k =>
    continuous_const.min (continuous_const.max ((continuous_const.mul (continuous_infDist_pt _)).sub continuous_const))
  have hF0 : ∀ k x, 0 ≤ F k x := fun k x => le_min zero_le_one (le_max_left _ _)
  have hpos : ∀ x, 0 < infDist x Wᶜ → x ∈ W := fun x hx => by
    by_contra hn
    have : infDist x Wᶜ = 0 := infDist_zero_of_mem hn
    linarith
  have hclosed : ∀ k : ℕ, IsClosed {x : Rd d | 1 ≤ ((k : ℝ) + 1) * infDist x Wᶜ} := fun k =>
    isClosed_le continuous_const (continuous_const.mul (continuous_infDist_pt _))
  have hts : ∀ k, tsupport (F k) ⊆ W := fun k => by
    refine (closure_minimal ?_ (hclosed k)).trans ?_
    · intro x hx
      by_contra hn
      have h1 : ((k : ℝ) + 1) * infDist x Wᶜ - 1 ≤ 0 := by
        have : ((k : ℝ) + 1) * infDist x Wᶜ < 1 := not_le.1 hn
        linarith
      exact hx (by simp [F, max_eq_left h1])
    · intro x hx
      refine hpos x ?_
      by_contra hn
      have h2 : infDist x Wᶜ = 0 := le_antisymm (not_lt.1 hn) infDist_nonneg
      have h3 : 1 ≤ ((k : ℝ) + 1) * infDist x Wᶜ := hx
      rw [h2, mul_zero] at h3
      linarith
  have hFS : ∀ k, HasCompactSupport (F k) := fun k =>
    hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) ((hts k).trans subset_closure)
  have hmono : ∀ x, Monotone fun k => F k x := by
    intro x i j hij
    refine min_le_min le_rfl (max_le_max le_rfl ?_)
    have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (i : ℝ) + 1 ≤ (j : ℝ) + 1) (infDist_nonneg (x := x) (s := Wᶜ))
    linarith
  have hlim : ∀ x, Tendsto (fun k => ENNReal.ofReal (F k x)) atTop (𝓝 (W.indicator 1 x)) := by
    intro x
    by_cases hx : x ∈ W
    · have hd : 0 < infDist x Wᶜ := (hW.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx
      rw [indicator_of_mem hx]
      have hev : ∀ᶠ k : ℕ in atTop, F k x = 1 := by
        obtain ⟨K, hK⟩ := exists_nat_ge (2 * (infDist x Wᶜ)⁻¹)
        filter_upwards [eventually_ge_atTop K] with k hk
        refine min_eq_left (le_max_of_le_right ?_)
        have h1 : 2 * (infDist x Wᶜ)⁻¹ ≤ (k : ℝ) + 1 := by
          have : (K : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hd.le
        rw [mul_assoc, inv_mul_cancel₀ hd.ne', mul_one] at h2
        linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      simp [hk]
    · rw [indicator_of_notMem hx]
      have : ∀ k, F k x = 0 := fun k => image_eq_zero_of_notMem_tsupport fun h => hx (hts k h)
      simp [this]
  have hkey : ∀ f : DistRd d, gmc β f W = ⨆ k, ENNReal.ofReal (∫ x, F k x ∂(gmc β f)) := by
    intro f
    have := isLocallyFiniteMeasure_gmc β f
    have hofr : ∀ k, ENNReal.ofReal (∫ x, F k x ∂(gmc β f)) = ∫⁻ x, ENNReal.ofReal (F k x) ∂(gmc β f) := fun k =>
      ofReal_integral_eq_lintegral_ofReal ((hFc k).integrable_of_hasCompactSupport (hFS k)) (ae_of_all _ (hF0 k))
    simp_rw [hofr]
    rw [← lintegral_iSup (fun k => (hFc k).measurable.ennreal_ofReal) (fun i j hij x => ENNReal.ofReal_le_ofReal (hmono x hij))]
    have e : ∀ x, ⨆ k, ENNReal.ofReal (F k x) = W.indicator 1 x := fun x =>
      tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => ENNReal.ofReal_le_ofReal (hmono x hij)) (hlim x)
    simp_rw [e]
    rw [lintegral_indicator_one hW.measurableSet]
  simp_rw [hkey]
  let _ : MeasurableSpace (DistRd d) := aeSigma (ae μ) (sigR d R)
  refine Measurable.iSup fun k => ?_
  exact (measurable_integral_gmc_local hE R (hFc k) (hFS k) ((hts k).trans hsub)).ennreal_ofReal

/-- **Locality:** `(gmc β f)|_{U_R}` is measurable for the completion of `σ(f|_{U_R})`. -/
theorem measurable_gmc_restrict {β : ℝ} (hE : ∀ᵐ f ∂μ, ∃ ν, IsGMCLimit β f ν) (R : ℕ) :
    Measurable[aeSigma (ae μ) (sigR d R)] fun f : DistRd d => (gmc β f).restrict (closedBall (0 : Rd d) R)ᶜ := by
  set U := (closedBall (0 : Rd d) R)ᶜ with hU
  have hUo : IsOpen U := isClosed_closedBall.isOpen_compl
  let _ : MeasurableSpace (DistRd d) := aeSigma (ae μ) (sigR d R)
  let m : ℕ → DistRd d → Measure (Rd d) := fun n f => (gmc β f).restrict (ball 0 (n : ℝ) ∩ U)
  have hfin : ∀ n f, IsFiniteMeasure (m n f) := fun n f => by
    have := isLocallyFiniteMeasure_gmc β f
    exact ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBounded_ball.subset inter_subset_left).measure_lt_top⟩
  have hm : ∀ n, Measurable (m n) := by
    intro n
    refine Measurable.measure_of_isPiSystem (S := {s : Set (Rd d) | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_
    · intro s hs
      have hs' : IsOpen s := hs
      have e : (fun f => m n f s) = fun f => gmc β f (s ∩ (ball 0 (n : ℝ) ∩ U)) := by
        funext f
        exact Measure.restrict_apply' (isOpen_ball.inter hUo).measurableSet
      show Measurable fun f => m n f s
      rw [e]
      exact measurable_gmc_open_local hE R (hs'.inter (isOpen_ball.inter hUo))
        (isBounded_ball.subset (inter_subset_right.trans inter_subset_left)) (inter_subset_right.trans inter_subset_right)
    · have e : (fun f => m n f univ) = fun f => gmc β f (ball 0 (n : ℝ) ∩ U) := by
        funext f
        exact Measure.restrict_apply_univ _
      rw [e]
      exact measurable_gmc_open_local hE R (isOpen_ball.inter hUo) (isBounded_ball.subset inter_subset_left) inter_subset_right
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun f => (gmc β f).restrict U s) = fun f => ⨆ n : ℕ, m n f s := by
    funext f
    have hmono : Monotone fun n : ℕ => s ∩ (ball (0 : Rd d) (n : ℝ) ∩ U) := fun i j hij =>
      inter_subset_inter_right _ (inter_subset_inter_left _ (ball_subset_ball (by exact_mod_cast hij)))
    have hUn : ⋃ n : ℕ, s ∩ (ball (0 : Rd d) (n : ℝ) ∩ U) = s ∩ U := by
      rw [← inter_iUnion, ← iUnion_inter, iUnion_ball_nat, univ_inter]
    have h1 := hmono.measure_iUnion (μ := gmc β f)
    rw [hUn] at h1
    rw [Measure.restrict_apply hs, h1]
    refine iSup_congr fun n => ?_
    show gmc β f (s ∩ (ball 0 (n : ℝ) ∩ U)) = (gmc β f).restrict (ball 0 (n : ℝ) ∩ U) s
    rw [Measure.restrict_apply hs]
  rw [e]
  exact Measurable.iSup fun n => (Measure.measurable_coe hs).comp (hm n)

/-- `M ↦ M ⊗ L`. -/
lemma measurable_prod_right {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (L : Measure F) [SFinite L] :
    Measurable fun M : Measure E => M.prod L := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [Measure.prod_apply hs]
  exact Measure.measurable_lintegral (measurable_measure_prodMk_left hs)

/-- The marked intensity restricted to `U_R × ℝ`. -/
lemma markedIntensity_restrict (M : Measure (Rd d)) [SFinite M] (R : ℕ) :
    (markedIntensity M).restrict ((closedBall (0 : Rd d) R)ᶜ ×ˢ univ) =
      (M.restrict (closedBall (0 : Rd d) R)ᶜ).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  conv_rhs => rw [← Measure.restrict_univ (μ := volume.restrict (Ioo (0 : ℝ) 1))]
  rw [Measure.prod_restrict]
  rfl

theorem measurable_marked_restrict {β : ℝ} (hE : ∀ᵐ f ∂μ, ∃ ν, IsGMCLimit β f ν) (R : ℕ) :
    Measurable[aeSigma (ae μ) (sigR d R)] fun f : DistRd d => (markedIntensity (gmc β f)).restrict ((closedBall (0 : Rd d) R)ᶜ ×ˢ univ) := by
  have e : (fun f : DistRd d => (markedIntensity (gmc β f)).restrict ((closedBall (0 : Rd d) R)ᶜ ×ˢ univ)) =
      fun f => ((gmc β f).restrict (closedBall (0 : Rd d) R)ᶜ).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    funext f
    have := isLocallyFiniteMeasure_gmc β f
    exact markedIntensity_restrict _ R
  rw [e]
  exact (measurable_prod_right _).comp (measurable_gmc_restrict hE R)

theorem measurable_marked (β : ℝ) : Measurable fun f : DistRd d => markedIntensity (gmc β f) :=
  (measurable_prod_right _).comp (measurable_gmc β)

instance sigmaFinite_marked (β : ℝ) (f : DistRd d) : SigmaFinite (markedIntensity (gmc β f)) := by
  have := isLocallyFiniteMeasure_gmc β f
  unfold markedIntensity
  infer_instance

end GMCTilings.Forgetting
