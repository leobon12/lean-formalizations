import GMCTilings.Rerooting.PathCampbell

/-!
# The Campbell identity as an identity of measures at a fixed path (block F)

For fixed `(c, w)`: `M₁ = Law(H)(dH) dF_{g_H, w}(s)` is the image of `Law(H) ⊗ Leb` under `(H, U) ↦ (H, F⁻¹ U)`, and `M₂` is the image of `W_c(s) ds ⊗ Law(H)` under `(s, H) ↦ (H + α C(·, w_s), s)`. `pathCampbell_lintegral`: they agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ}

/-- The Lebesgue measure of `{U : F⁻¹ U ∈ (a, b]}`. -/
theorem volume_invR_preimage {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : PathR d} (hg : IsGoodClock ν w) (a b : ℝ) :
    volume {U : ℝ | invR ν w U ∈ Ioc a b} = ENNReal.ofReal (clkR ν w b - clkR ν w a) := by
  have hset : {U : ℝ | invR ν w U ∈ Ioc a b} = Ioc (clkR ν w a) (clkR ν w b) := by
    ext U
    have h1 := (hg.invR_spec U).1
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨h2, h3⟩
      have h4 := hg.strictMono h2
      have h5 := hg.strictMono.monotone h3
      rw [h1] at h4 h5
      exact ⟨h4, h5⟩
    · rintro ⟨h2, h3⟩
      rw [← h1] at h2 h3
      exact ⟨hg.strictMono.lt_iff_lt.1 h2, hg.strictMono.le_iff_le.1 h3⟩
  rw [hset, Real.volume_Ioc]

/-- The left measure. -/
noncomputable def mOne (α c : ℝ) (w : PathR d) : Measure (DistRd d × ℝ) :=
  ((normLGFLaw d).prod (volume : Measure ℝ)).map fun x => (x.1, invR (gmc α (gField α c x.1)) w x.2)

/-- The density of the right measure. -/
noncomputable def wPath (α c : ℝ) (w : PathR d) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (α * c)) * wIns α (w s) * ENNReal.ofReal (Normalizer.qDens α (w s))

/-- The right measure. -/
noncomputable def mTwo (α c : ℝ) (w : PathR d) : Measure (DistRd d × ℝ) :=
  (((volume : Measure ℝ).withDensity (wPath α c w)).prod (normLGFLaw d)).map fun x => (x.2 + Normalizer.insF α (w x.1), x.1)

theorem measurable_invR_field (α c : ℝ) (w : PathR d) : Measurable fun x : DistRd d × ℝ => invR (gmc α (gField α c x.1)) w x.2 :=
  Measurable.comp (g := fun x : (DistRd d × PathR d) × ℝ => invE α x.1 x.2) (f := fun x : DistRd d × ℝ => (((gField α c x.1, w), x.2) : (DistRd d × PathR d) × ℝ))
    (measurable_invE α) ((((measurable_gField α c).comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)

theorem measurable_wPath (hd : 2 ≤ d) (α c : ℝ) (w : PathR d) : Measurable (wPath α c w) := by
  have hq : Measurable fun z : Euc d => ENNReal.ofReal (Normalizer.qDens α z) := by
    unfold Normalizer.qDens
    exact (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_sphPot hd)))).measurable.ennreal_ofReal
  exact (((measurable_wIns α).comp w.continuous.measurable).const_mul _).mul (hq.comp w.continuous.measurable)

theorem lintegral_mOne (hd : 2 ≤ d) (α c : ℝ) (w : PathR d) {Ψ : DistRd d × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ x, Ψ x ∂mOne α c w = ∫⁻ H, ∫⁻ U, Ψ (H, invR (gmc α (gField α c H)) w U) ∂(volume : Measure ℝ) ∂normLGFLaw d := by
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  have hm : Measurable fun x : DistRd d × ℝ => (x.1, invR (gmc α (gField α c x.1)) w x.2) := measurable_fst.prodMk (measurable_invR_field α c w)
  rw [mOne, lintegral_map hΨ hm, lintegral_prod (fun x : DistRd d × ℝ => Ψ (x.1, invR (gmc α (gField α c x.1)) w x.2)) (hΨ.comp hm).aemeasurable]

theorem lintegral_mTwo (hd : 2 ≤ d) (α c : ℝ) (w : PathR d) {Ψ : DistRd d × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ x, Ψ x ∂mTwo α c w = ∫⁻ s, wPath α c w s * ∫⁻ H, Ψ (H + Normalizer.insF α (w s), s) ∂normLGFLaw d := by
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  have hm : Measurable fun x : ℝ × DistRd d => (x.2 + Normalizer.insF α (w x.1), x.1) :=
    (Normalizer.measurable_add_insF hd α measurable_snd (w.continuous.measurable.comp measurable_fst)).prodMk measurable_fst
  have hin : Measurable fun s : ℝ => ∫⁻ H, Ψ (H + Normalizer.insF α (w s), s) ∂normLGFLaw d := (hΨ.comp hm).lintegral_prod_right'
  rw [mTwo, lintegral_map hΨ hm, lintegral_prod (fun x : ℝ × DistRd d => Ψ (x.2 + Normalizer.insF α (w x.1), x.1)) (hΨ.comp hm).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_wPath hd α c w) hin]
  rfl

section Rect

variable {c : ℝ} {w : PathR d} {J : Finset (TestRd d)} (f : (J → ℝ) →ᵇ ℝ≥0)

/-- The right side on a time interval. -/
theorem setLIntegral_mTwo (hd : 2 ≤ d) (a b : ℝ) :
    ∫⁻ x in univ ×ˢ Ioc a b, cylF f x.1 ∂mTwo α c w = ∫⁻ u in Ioc a b, gbOf α c (cylF f) (w u) := by
  have hm : Measurable fun x : DistRd d × ℝ => cylF f x.1 := (measurable_cylF f).comp measurable_fst
  have hset : MeasurableSet (univ ×ˢ Ioc a b : Set (DistRd d × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioc
  have hind : Measurable ((univ ×ˢ Ioc a b : Set (DistRd d × ℝ)).indicator fun x : DistRd d × ℝ => cylF f x.1) := hm.indicator hset
  rw [← lintegral_indicator hset, lintegral_mTwo hd α c w hind, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc a b
  · rw [indicator_of_mem hs]
    have e : ∀ H : DistRd d, (univ ×ˢ Ioc a b : Set (DistRd d × ℝ)).indicator (fun x : DistRd d × ℝ => cylF f x.1) (H + Normalizer.insF α (w s), s) = cylF f (H + Normalizer.insF α (w s)) :=
      fun H => indicator_of_mem (by simp [hs]) _
    simp_rw [e]
    rfl
  · rw [indicator_of_notMem hs]
    have e : ∀ H : DistRd d, (univ ×ˢ Ioc a b : Set (DistRd d × ℝ)).indicator (fun x : DistRd d × ℝ => cylF f x.1) (H + Normalizer.insF α (w s), s) = 0 :=
      fun H => indicator_of_notMem (by simp [hs]) _
    simp_rw [e]
    simp

/-- The left side on a time interval, by the Campbell identity. -/
theorem setLIntegral_mOne (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) {a b : ℝ} (hab : a ≤ b) (hw : ∀ u ∈ Icc a b, w u ≠ 0)
    (hE : pathEnergy (α ^ 2) (zOf w a) (b - a).toNNReal < ⊤) (hgood : ∀ᵐ H ∂normLGFLaw d, IsGoodClock (gmc α (gField α c H)) w) :
    ∫⁻ x in univ ×ˢ Ioc a b, cylF f x.1 ∂mOne α c w = ∫⁻ u in Ioc a b, gbOf α c (cylF f) (w u) := by
  have hd2 : 2 ≤ d := by omega
  have hm : Measurable fun x : DistRd d × ℝ => cylF f x.1 := (measurable_cylF f).comp measurable_fst
  have hset : MeasurableSet (univ ×ˢ Ioc a b : Set (DistRd d × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioc
  have hind : Measurable ((univ ×ˢ Ioc a b : Set (DistRd d × ℝ)).indicator fun x : DistRd d × ℝ => cylF f x.1) := hm.indicator hset
  rw [← lintegral_indicator hset, lintegral_mOne hd2 α c w hind, ← rect_eq hd hα hα0 hα1 c w hab hw hE hgood f]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with H hH
  have hlf := isLocallyFiniteMeasure_gmc α (gField α c H)
  rw [← volume_invR_preimage hH a b]
  have hmU : MeasurableSet {U : ℝ | invR (gmc α (gField α c H)) w U ∈ Ioc a b} := by
    have : Measurable fun U : ℝ => invR (gmc α (gField α c H)) w U :=
      Measurable.comp (g := fun x : DistRd d × ℝ => invR (gmc α (gField α c x.1)) w x.2) (f := fun U : ℝ => (H, U)) (measurable_invR_field α c w) measurable_prodMk_left
    exact this measurableSet_Ioc
  rw [← lintegral_indicator_const hmU]
  refine lintegral_congr fun U => ?_
  by_cases hU : invR (gmc α (gField α c H)) w U ∈ Ioc a b
  · rw [indicator_of_mem (show (H, invR (gmc α (gField α c H)) w U) ∈ (univ ×ˢ Ioc a b : Set (DistRd d × ℝ)) by simp [hU]), indicator_of_mem (show U ∈ {U : ℝ | invR (gmc α (gField α c H)) w U ∈ Ioc a b} from hU)]
  · rw [indicator_of_notMem (show (H, invR (gmc α (gField α c H)) w U) ∉ (univ ×ˢ Ioc a b : Set (DistRd d × ℝ)) by simp [hU]), indicator_of_notMem (show U ∉ {U : ℝ | invR (gmc α (gField α c H)) w U ∈ Ioc a b} from hU)]

/-- The right side of `rect_eq` is finite on a time interval avoiding `0`. -/
theorem setLIntegral_gbOf_ne_top (hd : 2 ≤ d) {a b : ℝ} (hw : ∀ u ∈ Icc a b, w u ≠ 0) :
    ∫⁻ u in Ioc a b, gbOf α c (cylF f) (w u) ≠ ⊤ := by
  have hco : ContinuousOn (fun u => gbOf α c (cylF f) (w u)) (Icc a b) := fun u hu =>
    ((continuousAt_gbOf_cyl hd α c f (hw u hu)).comp w.continuous.continuousAt).continuousWithinAt
  rcases (Icc a b).eq_empty_or_nonempty with he | hne
  · have hE : Ioc a b = ∅ := by
      ext x
      simp only [mem_Ioc, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h1
      by_contra h2
      rw [not_lt] at h2
      have : x ∈ Icc a b := ⟨h1.le, h2⟩
      rw [he] at this
      exact this
    simp [hE]
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hco
  have hfin : gbOf α c (cylF f) (w u₀) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (lintegral_cylF_ne_top hd f _)
  have hle : ∫⁻ u in Ioc a b, gbOf α c (cylF f) (w u) ≤ ∫⁻ _ in Ioc a b, gbOf α c (cylF f) (w u₀) :=
    setLIntegral_mono measurable_const fun u hu => hmax (Ioc_subset_Icc_self hu)
  refine ne_top_of_le_ne_top ?_ hle
  rw [setLIntegral_const, Real.volume_Ioc]
  exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top

end Rect

/-- The constant test function `1`. -/
noncomputable def oneTest (d : ℕ) : ((∅ : Finset (TestRd d)) → ℝ) →ᵇ ℝ≥0 := BoundedContinuousFunction.const _ 1

theorem cylF_oneTest (H : DistRd d) : cylF (oneTest d) H = 1 := by simp [cylF, oneTest]

/-- **The Campbell identity on the rectangles of a time interval avoiding `0`.** -/
theorem restrict_mOne_eq (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) {c : ℝ} {w : PathR d} {p q : ℝ} (hpq : p ≤ q) (hw : ∀ u ∈ Icc p q, w u ≠ 0)
    (hE : ∀ a b, p ≤ a → a ≤ b → b ≤ q → pathEnergy (α ^ 2) (zOf w a) (b - a).toNNReal < ⊤) (hgood : ∀ᵐ H ∂normLGFLaw d, IsGoodClock (gmc α (gField α c H)) w) :
    (mOne α c w).restrict (univ ×ˢ Ioc p q) = (mTwo α c w).restrict (univ ×ˢ Ioc p q) := by
  have hd2 : 2 ≤ d := by omega
  have hset : MeasurableSet (univ ×ˢ Ioc p q : Set (DistRd d × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioc
  have hsub : ∀ {a b : ℝ}, p ≤ a → b ≤ q → ∀ u ∈ Icc a b, w u ≠ 0 := fun ha hb u hu => hw u ⟨ha.trans hu.1, hu.2.trans hb⟩
  have hone : mOne α c w (univ ×ˢ Ioc p q) = ∫⁻ u in Ioc p q, gbOf α c (cylF (oneTest d)) (w u) := by
    have h := setLIntegral_mOne (α := α) (c := c) (w := w) (oneTest d) hd hα hα0 hα1 hpq hw (hE p q le_rfl hpq le_rfl) hgood
    simp_rw [cylF_oneTest] at h
    rw [← h]
    simp
  have htwo : mTwo α c w (univ ×ˢ Ioc p q) = ∫⁻ u in Ioc p q, gbOf α c (cylF (oneTest d)) (w u) := by
    have h := setLIntegral_mTwo (α := α) (c := c) (w := w) (oneTest d) hd2 p q
    simp_rw [cylF_oneTest] at h
    rw [← h]
    simp
  have hfin : IsFiniteMeasure ((mOne α c w).restrict (univ ×ˢ Ioc p q)) := ⟨by
    rw [Measure.restrict_apply_univ, hone]
    exact (setLIntegral_gbOf_ne_top (oneTest d) hd2 hw).lt_top⟩
  refine ext_of_bc_cylinder (Z := ℝ) (𝒟 := {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S}) ?_ ?_ ?_ ?_ ?_
  · rw [BorelSpace.measurable_eq (α := ℝ)]
    exact (borel_eq_generateFrom_Ioc ℝ).symm
  · simpa using isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)
  · refine ⟨fun n : ℕ => Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), fun n => ⟨_, _, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], rfl⟩, ?_⟩
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    have hx := abs_le.1 (le_refl |x|)
    exact ⟨n, by linarith [hx.1], by linarith [hx.2]⟩
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hone, htwo]
  · rintro J f D ⟨l, u, -, rfl⟩
    have hT : MeasurableSet (univ ×ˢ Ioc l u : Set (DistRd d × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioc
    rw [Measure.restrict_restrict hT, Measure.restrict_restrict hT]
    have hinter : (univ ×ˢ Ioc l u : Set (DistRd d × ℝ)) ∩ (univ ×ˢ Ioc p q) = univ ×ˢ Ioc (max l p) (min u q) := by
      rw [prod_inter_prod, univ_inter, Ioc_inter_Ioc]
    rw [hinter]
    rcases le_total (max l p) (min u q) with hle | hle
    · have h1 := setLIntegral_mOne (α := α) (c := c) (w := w) f hd hα hα0 hα1 hle (hsub (le_max_right _ _) (min_le_right _ _))
        (hE _ _ (le_max_right _ _) hle (min_le_right _ _)) hgood
      have h2 := setLIntegral_mTwo (α := α) (c := c) (w := w) f hd2 (max l p) (min u q)
      exact h1.trans h2.symm
    · have hemp : Ioc (max l p) (min u q) = ∅ := Ioc_eq_empty (not_lt.2 hle)
      simp [hemp]

/-- **Time `0` carries no mass.** -/
theorem mOne_zero (hd : 2 ≤ d) {c : ℝ} {w : PathR d} (hgood : ∀ᵐ H ∂normLGFLaw d, IsGoodClock (gmc α (gField α c H)) w) :
    mOne α c w (univ ×ˢ {0}) = 0 := by
  have hset : MeasurableSet (univ ×ˢ {0} : Set (DistRd d × ℝ)) := MeasurableSet.univ.prod (measurableSet_singleton 0)
  have hm : Measurable fun x : DistRd d × ℝ => (x.1, invR (gmc α (gField α c x.1)) w x.2) := measurable_fst.prodMk (measurable_invR_field α c w)
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  rw [mOne, Measure.map_apply hm hset, Measure.prod_apply (hm hset)]
  rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left (hm hset))]
  filter_upwards [hgood] with H hH
  have hlf := isLocallyFiniteMeasure_gmc α (gField α c H)
  have hsub : Prod.mk H ⁻¹' ((fun x : DistRd d × ℝ => (x.1, invR (gmc α (gField α c x.1)) w x.2)) ⁻¹' univ ×ˢ {0}) ⊆ {0} := by
    intro U hU
    have h0 : invR (gmc α (gField α c H)) w U = 0 := by simpa using hU
    have h1 := (hH.invR_spec U).1
    rw [h0, hH.clkR_zero] at h1
    exact h1.symm
  exact measure_mono_null hsub (by simp)

theorem mTwo_zero (hd : 2 ≤ d) {c : ℝ} {w : PathR d} : mTwo α c w (univ ×ˢ {0}) = 0 := by
  have hset : MeasurableSet (univ ×ˢ {0} : Set (DistRd d × ℝ)) := MeasurableSet.univ.prod (measurableSet_singleton 0)
  have hind : Measurable ((univ ×ˢ {0} : Set (DistRd d × ℝ)).indicator (1 : DistRd d × ℝ → ℝ≥0∞)) := measurable_one.indicator hset
  rw [← lintegral_indicator_one hset, lintegral_mTwo hd α c w hind]
  have hae : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
  rw [lintegral_eq_zero_iff' (by
    have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
    have hj : Measurable fun x : ℝ × DistRd d => (univ ×ˢ {0} : Set (DistRd d × ℝ)).indicator (1 : DistRd d × ℝ → ℝ≥0∞) (x.2 + Normalizer.insF α (w x.1), x.1) :=
      hind.comp ((Normalizer.measurable_add_insF hd α measurable_snd (w.continuous.measurable.comp measurable_fst)).prodMk measurable_fst)
    exact ((measurable_wPath hd α c w).mul hj.lintegral_prod_right').aemeasurable)]
  filter_upwards [hae] with s hs
  have e : ∀ H : DistRd d, (univ ×ˢ {0} : Set (DistRd d × ℝ)).indicator (1 : DistRd d × ℝ → ℝ≥0∞) (H + Normalizer.insF α (w s), s) = 0 :=
    fun H => indicator_of_notMem (by simp [hs]) _
  simp [e]

/-- **The Campbell identity at a fixed path, as measures.** -/
theorem mOne_eq_mTwo (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) (hα0 : α ^ 2 + α * α < 1) (hα1 : α ^ 2 < 1) {c : ℝ} {w : PathR d} (hpol : ∀ s : ℝ, s ≠ 0 → w s ≠ 0)
    (hE : ∀ a b, a ≤ b → pathEnergy (α ^ 2) (zOf w a) (b - a).toNNReal < ⊤) (hgood : ∀ᵐ H ∂normLGFLaw d, IsGoodClock (gmc α (gField α c H)) w) :
    mOne α c w = mTwo α c w := by
  have hd2 : 2 ≤ d := by omega
  -- the cover
  let ι := Option {x : ℚ × ℚ // (x.1 : ℝ) < x.2 ∧ (0 < (x.1 : ℝ) ∨ (x.2 : ℝ) < 0)}
  let S : ι → Set (DistRd d × ℝ) := fun o => match o with
    | none => univ ×ˢ {0}
    | some x => univ ×ˢ Ioc (x.1.1 : ℝ) (x.1.2 : ℝ)
  have hcover : ⋃ o, S o = univ := by
    ext ⟨H, s⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases lt_trichotomy s 0 with hs | hs | hs
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - 1 < s by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hs
      refine ⟨some ⟨(a, b), ?_, Or.inr hb2⟩, ?_⟩
      · exact_mod_cast (show (a : ℝ) < b by linarith)
      · exact ⟨mem_univ _, ha2, hb1.le⟩
    · exact ⟨none, mem_univ _, hs⟩
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hs
      obtain ⟨b, hb1, -⟩ := exists_rat_btwn (show s < s + 1 by linarith)
      refine ⟨some ⟨(a, b), ?_, Or.inl ha1⟩, ?_⟩
      · exact_mod_cast (show (a : ℝ) < b by linarith)
      · exact ⟨mem_univ _, ha2, hb1.le⟩
  refine (Measure.ext_iff_of_iUnion_eq_univ hcover).2 fun o => ?_
  rcases o with _ | ⟨⟨a, b⟩, hab, hsign⟩
  · have h1 := mOne_zero (α := α) (c := c) (w := w) hd2 hgood
    have h2 := mTwo_zero (α := α) (c := c) (w := w) hd2
    show (mOne α c w).restrict (univ ×ˢ {0}) = (mTwo α c w).restrict (univ ×ˢ {0})
    rw [Measure.restrict_eq_zero.2 h1, Measure.restrict_eq_zero.2 h2]
  · refine restrict_mOne_eq hd hα hα0 hα1 hab.le ?_ (fun x y _ hxy _ => hE x y hxy) hgood
    intro u hu
    refine hpol u ?_
    rcases hsign with h | h
    · have : 0 < u := h.trans_le hu.1
      exact this.ne'
    · have : u < 0 := hu.2.trans_lt h
      exact this.ne

end Rerooting
end GMCTilings
