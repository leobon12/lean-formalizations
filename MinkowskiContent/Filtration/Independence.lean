import MinkowskiContent.Filtration.Brownian

/-!
# Independence of the band increments from the past, and the freezing lemma (blueprint C, nodes F2, F3)

Source: [MC] §6.1 ((6.8)–(6.9)), §10; blueprint `blueprint/C.md` §C.F, **F2**, **F3**. The filtration is MA-1's
`𝓕_t = filt P W t` (noise of Euclidean scales `≥ e^{-t}`, completed), which contains blueprint C's band filtration
(`MinkowskiContent.Field.bandFilt_le_filt`); so every independence statement below holds a fortiori for blueprint C's
`𝓕_t`. `𝒢_t(S) = wnsSigma P W S (e^{-t})`.

* **F2 (a)** is MA-1's `MinkowskiContent.Field.iIndep_wnsSigma_filt` (`𝓕_t`, `𝒢_t(S_i)` mutually independent for
  pairwise disjoint `S_i`); not re-proved.
* **F2 (b)** `measurable_incrPath_wnsSigma`: the whole increment path `D^{s,x}` is `𝒢_s(B(x, e^{-s}))`-measurable (the
  pointwise version is MA-1's `measurable_bandField_sub_wnsSigma_ball`); the heights `Y^a_u(x)` and the survival events
  `{u < τ_a(x)}`, `u ≤ t`, are `𝓕_t`-measurable (`measurable_height_filt`, `measurableSet_alive_filt` in `Defs`).
* **F2 (c)** `indep_incrPath_filt`, `indepFun_neg_incrPath`: `D^{s,x}` is independent of `𝓕_s` (and is a Brownian motion,
  F1); `iIndep_filt_incrPath_pair`: for `|x − x'| ≥ 2e^{-s}`, `𝓕_s`, `σ(D^{s,x})`, `σ(D^{s,x'})` are mutually independent;
  `indepFun_neg_incrPath_pair`, `map_neg_incrPath_pair` (joint law `W ⊗ W`).
* **F3** (freezing lemma) `lintegral_freeze`, `integral_freeze`: for independent `V`, `U` and measurable `Φ`,
  `E Φ(V, U) = E φ(V)` with `φ(v) = E Φ(v, U)`; blueprint form on events `setLIntegral_freeze`, `setIntegral_freeze`:
  `V` `𝓕`-measurable, `σ(U) ⊥ 𝓕`, `A ∈ 𝓕` ⟹ `E[1_A Φ(V, U)] = E[1_A φ(V)]`.
* Specializations to the field: `lintegral_freeze_point`, `integral_freeze_point` (`U = −D^{s,x}`, law `W`),
  `integral_freeze_pair` (`U = (−D^{s,x}, −D^{s,x'})`, law `W ⊗ W`, `|x − x'| ≥ 2e^{-s}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt fineSigma)

namespace MinkowskiContent.Filtration

variable {d : ℕ} {Ω : Type*}

/-! ## F3: the freezing lemma -/

section Freeze

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']

/-- **F3, freezing lemma** (`[0, ∞]`-valued): if `V ⊥ U`, then `E Φ(V, U) = E φ(V)`, `φ(v) = E Φ(v, U)`. -/
theorem lintegral_freeze {V : Ω → E} {U : Ω → E'} (hV : Measurable V) (hU : Measurable U)
    (hVU : IndepFun V U P) {Φ : E × E' → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (V ω, U ω) ∂P = ∫⁻ ω, ∫⁻ u, Φ (V ω, u) ∂(P.map U) ∂P := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 hVU
  calc ∫⁻ ω, Φ (V ω, U ω) ∂P = ∫⁻ p, Φ p ∂(P.map fun ω => (V ω, U ω)) :=
        (lintegral_map hΦ (hV.prodMk hU)).symm
    _ = ∫⁻ p, Φ p ∂((P.map V).prod (P.map U)) := by rw [h]
    _ = ∫⁻ v, ∫⁻ u, Φ (v, u) ∂(P.map U) ∂(P.map V) := lintegral_prod _ hΦ.aemeasurable
    _ = ∫⁻ ω, ∫⁻ u, Φ (V ω, u) ∂(P.map U) ∂P := lintegral_map hΦ.lintegral_prod_right' hV

/-- **F3, freezing lemma** (real-valued, `Φ(V, U)` integrable): if `V ⊥ U`, then `E Φ(V, U) = E φ(V)`,
`φ(v) = E Φ(v, U)`. -/
theorem integral_freeze {V : Ω → E} {U : Ω → E'} (hV : Measurable V) (hU : Measurable U)
    (hVU : IndepFun V U P) {Φ : E × E' → ℝ} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω => Φ (V ω, U ω)) P) :
    ∫ ω, Φ (V ω, U ω) ∂P = ∫ ω, ∫ u, Φ (V ω, u) ∂(P.map U) ∂P := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 hVU
  have hVUm : Measurable fun ω => (V ω, U ω) := hV.prodMk hU
  have hint' : Integrable Φ ((P.map V).prod (P.map U)) := by
    rw [← h]
    exact (integrable_map_measure hΦ.aestronglyMeasurable hVUm.aemeasurable).2 hint
  calc ∫ ω, Φ (V ω, U ω) ∂P = ∫ p, Φ p ∂(P.map fun ω => (V ω, U ω)) :=
        (integral_map hVUm.aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂((P.map V).prod (P.map U)) := by rw [h]
    _ = ∫ v, ∫ u, Φ (v, u) ∂(P.map U) ∂(P.map V) := integral_prod _ hint'
    _ = ∫ ω, ∫ u, Φ (V ω, u) ∂(P.map U) ∂P :=
        integral_map hV.aemeasurable hΦ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

end Freeze

section FreezeSet

-- the sub-σ-algebra `m` is bound before the ambient instance, so that instance resolution picks the ambient one
variable {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']

/-- **F3, freezing lemma on events** (blueprint form, `[0, ∞]`-valued): if `V` is `𝓕`-measurable, `σ(U) ⊥ 𝓕` and
`A ∈ 𝓕`, then `E[1_A Φ(V, U)] = E[1_A φ(V)]`, `φ(v) = E Φ(v, U)`. -/
theorem setLIntegral_freeze (hm : m ≤ mΩ) {V : Ω → E} {U : Ω → E'} (hV : Measurable[m] V)
    (hU : Measurable U) (hind : Indep m (MeasurableSpace.comap U inferInstance) P) {Φ : E × E' → ℝ≥0∞}
    (hΦ : Measurable Φ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, Φ (V ω, U ω) ∂P = ∫⁻ ω in A, ∫⁻ u, Φ (V ω, u) ∂(P.map U) ∂P := by
  have hAm : MeasurableSet A := hm A hA
  have hV' : Measurable[m] fun ω => (V ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
    hV.prodMk (measurable_const.indicator hA)
  have hind' : IndepFun (fun ω => (V ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω)) U P := by
    rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le_left hind hV'.comap_le
  have hΦ' : Measurable fun p : (E × ℝ≥0∞) × E' => p.1.2 * Φ (p.1.1, p.2) :=
    (measurable_snd.comp measurable_fst).mul (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have h := lintegral_freeze (hV'.mono hm le_rfl) hU hind' hΦ'
  have e1 : (fun ω => A.indicator (fun ω => Φ (V ω, U ω)) ω) =
      fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω * Φ (V ω, U ω) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : (fun ω => A.indicator (fun ω => ∫⁻ u, Φ (V ω, u) ∂(P.map U)) ω) =
      fun ω => ∫⁻ u, A.indicator (fun _ => (1 : ℝ≥0∞)) ω * Φ (V ω, u) ∂(P.map U) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm, e1, e2]
  exact h

/-- **F3, freezing lemma on events** (blueprint form, real-valued, `Φ(V, U)` integrable): if `V` is `𝓕`-measurable,
`σ(U) ⊥ 𝓕` and `A ∈ 𝓕`, then `E[1_A Φ(V, U)] = E[1_A φ(V)]`, `φ(v) = E Φ(v, U)`. -/
theorem setIntegral_freeze (hm : m ≤ mΩ) {V : Ω → E} {U : Ω → E'} (hV : Measurable[m] V)
    (hU : Measurable U) (hind : Indep m (MeasurableSpace.comap U inferInstance) P) {Φ : E × E' → ℝ}
    (hΦ : Measurable Φ) (hint : Integrable (fun ω => Φ (V ω, U ω)) P) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ ω in A, Φ (V ω, U ω) ∂P = ∫ ω in A, ∫ u, Φ (V ω, u) ∂(P.map U) ∂P := by
  have hAm : MeasurableSet A := hm A hA
  have hV' : Measurable[m] fun ω => (V ω, A.indicator (fun _ => (1 : ℝ)) ω) :=
    hV.prodMk (measurable_const.indicator hA)
  have hind' : IndepFun (fun ω => (V ω, A.indicator (fun _ => (1 : ℝ)) ω)) U P := by
    rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le_left hind hV'.comap_le
  have hΦ' : Measurable fun p : (E × ℝ) × E' => p.1.2 * Φ (p.1.1, p.2) :=
    (measurable_snd.comp measurable_fst).mul (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hint' : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * Φ (V ω, U ω)) P := by
    refine (hint.indicator hAm).congr (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  have h := integral_freeze (hV'.mono hm le_rfl) hU hind' hΦ' hint'
  have e1 : (fun ω => A.indicator (fun ω => Φ (V ω, U ω)) ω) =
      fun ω => A.indicator (fun _ => (1 : ℝ)) ω * Φ (V ω, U ω) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : (fun ω => A.indicator (fun ω => ∫ u, Φ (V ω, u) ∂(P.map U)) ω) =
      fun ω => ∫ u, A.indicator (fun _ => (1 : ℝ)) ω * Φ (V ω, u) ∂(P.map U) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [← integral_indicator hAm, ← integral_indicator hAm, e1, e2]
  exact h

end FreezeSet

section Field

variable [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## F2 (b): the increment path is local fine noise -/

/-- **F2 (b)**: the increment path `D^{s,x}` is measurable for the noise in `(0, e^{-s}) × B(x, e^{-s})` (`s ≥ 0`). -/
theorem measurable_incrPath_wnsSigma (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) :
    Measurable[wnsSigma P W (Metric.ball x (Real.exp (-s))) (Real.exp (-s))] (incrPath P W s x) :=
  (@ContinuousMap.measurable_iff_eval ℝ≥0 ℝ _ _ _ _ _ _ _ _ Ω
    (wnsSigma P W (Metric.ball x (Real.exp (-s))) (Real.exp (-s))) (incrPath P W s x)).2 fun u =>
      MinkowskiContent.Field.measurable_bandField_sub_wnsSigma_ball hW hs (le_add_of_nonneg_right u.2) x

/-- The increment path is fine-noise measurable (scales `< e^{-s}`). -/
theorem measurable_incrPath_fineSigma (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) :
    Measurable[fineSigma P W s] (incrPath P W s x) :=
  (measurable_incrPath_wnsSigma hW hs x).mono
    (MinkowskiContent.Field.wnsSigma_mono (subset_univ _) _) le_rfl

/-! ## F2 (c): independence of the increments from the past -/

/-- **F2 (c)**: `σ(D^{s,x})` is independent of `𝓕_s` (`s ≥ 0`). -/
theorem indep_incrPath_filt (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) :
    Indep (MeasurableSpace.comap (incrPath P W s x) inferInstance) (filt P W s) P :=
  indep_of_indep_of_le_left (MinkowskiContent.Field.indep_fineSigma_filt hW s)
    (measurable_incrPath_fineSigma hW hs x).comap_le

/-- **F2 (c)**: every `𝓕_s`-measurable variable is independent of `−D^{s,x}` (`s ≥ 0`). -/
theorem indepFun_neg_incrPath (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) {E : Type*}
    [MeasurableSpace E] {V : Ω → E} (hV : Measurable[filt P W s] V) :
    IndepFun V (fun ω => -incrPath P W s x ω) P := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_incrPath_filt hW hs x).symm
    hV.comap_le) ?_
  exact ((measurable_neg_path.comp (comap_measurable (incrPath P W s x)))).comap_le

/-- Balls of radius `e^{-s}` around points at distance `≥ 2e^{-s}` are disjoint. -/
theorem disjoint_balls {s : ℝ} {x x' : Rd d} (hxx : 2 * Real.exp (-s) ≤ dist x x') :
    Disjoint (Metric.ball x (Real.exp (-s))) (Metric.ball x' (Real.exp (-s))) :=
  Metric.ball_disjoint_ball (by linarith)

/-- **F2 (c)**: for `|x − x'| ≥ 2e^{-s}` (`s ≥ 0`), `𝓕_s`, `σ(D^{s,x})` and `σ(D^{s,x'})` are mutually independent
(index `none ↦ 𝓕_s`, `some true ↦ σ(D^{s,x})`, `some false ↦ σ(D^{s,x'})`). -/
theorem iIndep_filt_incrPath_pair (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') :
    iIndep (fun k : Option Bool => Option.elim k (filt P W s) fun b =>
      MeasurableSpace.comap (incrPath P W s (if b then x else x')) inferInstance) P := by
  have hS : Pairwise fun b b' : Bool => Disjoint (Metric.ball (if b then x else x') (Real.exp (-s)))
      (Metric.ball (if b' then x else x') (Real.exp (-s))) := by
    intro b b' hbb
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact absurd rfl hbb
    · exact (disjoint_balls hxx).symm
    · exact disjoint_balls hxx
    · exact absurd rfl hbb
  refine iIndep_of_iIndep_of_le (MinkowskiContent.Field.iIndep_wnsSigma_filt hW hS s) fun k => ?_
  rcases k with _ | b
  · exact le_rfl
  · exact (measurable_incrPath_wnsSigma hW hs _).comap_le

/-- **F2 (c)**, consequence: `𝓕_s` is independent of `σ(D^{s,x}, D^{s,x'})` for `|x − x'| ≥ 2e^{-s}`. -/
theorem indep_filt_incrPath_pair (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') :
    Indep (filt P W s) (MeasurableSpace.comap (fun ω => (incrPath P W s x ω, incrPath P W s x' ω))
      inferInstance) P := by
  have hle : ∀ k : Option Bool, (Option.elim k (filt P W s) fun b =>
      MeasurableSpace.comap (incrPath P W s (if b then x else x') : Ω → C(ℝ≥0, ℝ)) inferInstance) ≤
        (inferInstance : MeasurableSpace Ω) := by
    rintro (_ | b)
    · exact MinkowskiContent.Field.filt_le s
    · exact (measurable_incrPath s _).comap_le
  have h := indep_iSup_of_disjoint hle (iIndep_filt_incrPath_pair hW hs hxx)
    (S := {none}) (T := {some true, some false}) (by simp)
  rw [iSup_singleton] at h
  refine indep_of_indep_of_le_right h ?_
  refine (MeasurableSpace.comap_prodMk (incrPath P W s x) (incrPath P W s x')).le.trans (sup_le ?_ ?_)
  · exact le_iSup₂_of_le (some true) (by simp) (le_of_eq (by simp))
  · exact le_iSup₂_of_le (some false) (by simp) (le_of_eq (by simp))

/-- **F2 (c)**: every `𝓕_s`-measurable variable is independent of the pair `(−D^{s,x}, −D^{s,x'})`,
`|x − x'| ≥ 2e^{-s}`. -/
theorem indepFun_neg_incrPath_pair (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') {E : Type*} [MeasurableSpace E] {V : Ω → E}
    (hV : Measurable[filt P W s] V) :
    IndepFun V (fun ω => (-incrPath P W s x ω, -incrPath P W s x' ω)) P := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_filt_incrPath_pair hW hs hxx)
    hV.comap_le) ?_
  have hm : Measurable fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => (-p.1, -p.2) :=
    (measurable_neg_path.comp measurable_fst).prodMk (measurable_neg_path.comp measurable_snd)
  exact (hm.comp (comap_measurable fun ω => (incrPath P W s x ω, incrPath P W s x' ω))).comap_le

/-- **F2 (c)** with F1: for `|x − x'| ≥ 2e^{-s}` the pair `(−D^{s,x}, −D^{s,x'})` has the law `W ⊗ W`. -/
theorem map_neg_incrPath_pair (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') :
    P.map (fun ω => (-incrPath P W s x ω, -incrPath P W s x' ω)) =
      BouRabeeGwynne.realWienerLaw.prod BouRabeeGwynne.realWienerLaw := by
  have := hW.isProbabilityMeasure
  have h := (iIndep_filt_incrPath_pair hW hs hxx).indep (i := some true) (j := some false) (by simp)
  have hind : IndepFun (fun ω => -incrPath P W s x ω) (fun ω => -incrPath P W s x' ω) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
    · exact (measurable_neg_path.comp (comap_measurable (incrPath P W s x))).comap_le
    · exact (measurable_neg_path.comp (comap_measurable (incrPath P W s x'))).comap_le
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_neg_incrPath s x).aemeasurable
    (measurable_neg_incrPath s x').aemeasurable).1 hind, map_neg_incrPath hW hs x, map_neg_incrPath hW hs x']

/-! ## The freezing lemma at the band increments -/

/-- **Freezing at a point** (F3 with F1, F2 (c)): for `V` `𝓕_s`-measurable and `Φ ≥ 0` measurable,
`E Φ(V, −D^{s,x}) = E ∫ Φ(V, w) dW(w)`. -/
theorem lintegral_freeze_point (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) {E : Type*}
    [MeasurableSpace E] {V : Ω → E} (hV : Measurable[filt P W s] V) {Φ : E × C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (V ω, -incrPath P W s x ω) ∂P =
      ∫⁻ ω, ∫⁻ w, Φ (V ω, w) ∂BouRabeeGwynne.realWienerLaw ∂P := by
  have := hW.isProbabilityMeasure
  rw [lintegral_freeze (hV.mono (MinkowskiContent.Field.filt_le s) le_rfl) (measurable_neg_incrPath s x)
    (indepFun_neg_incrPath hW hs x hV) hΦ, map_neg_incrPath hW hs x]

/-- **Freezing at a point**, real version. -/
theorem integral_freeze_point (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) (x : Rd d) {E : Type*}
    [MeasurableSpace E] {V : Ω → E} (hV : Measurable[filt P W s] V) {Φ : E × C(ℝ≥0, ℝ) → ℝ}
    (hΦ : Measurable Φ) (hint : Integrable (fun ω => Φ (V ω, -incrPath P W s x ω)) P) :
    ∫ ω, Φ (V ω, -incrPath P W s x ω) ∂P =
      ∫ ω, ∫ w, Φ (V ω, w) ∂BouRabeeGwynne.realWienerLaw ∂P := by
  have := hW.isProbabilityMeasure
  rw [integral_freeze (hV.mono (MinkowskiContent.Field.filt_le s) le_rfl) (measurable_neg_incrPath s x)
    (indepFun_neg_incrPath hW hs x hV) hΦ hint, map_neg_incrPath hW hs x]

/-- **Freezing at two far points** (F3 with F1, F2 (c)): for `|x − x'| ≥ 2e^{-s}`, `V` `𝓕_s`-measurable,
`E Φ(V, (−D^{s,x}, −D^{s,x'})) = E ∫ Φ(V, w) d(W ⊗ W)(w)`. -/
theorem integral_freeze_pair (hW : IsWhiteNoise P W) {s : ℝ} (hs : 0 ≤ s) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') {E : Type*} [MeasurableSpace E] {V : Ω → E}
    (hV : Measurable[filt P W s] V) {Φ : E × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) → ℝ} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω => Φ (V ω, (-incrPath P W s x ω, -incrPath P W s x' ω))) P) :
    ∫ ω, Φ (V ω, (-incrPath P W s x ω, -incrPath P W s x' ω)) ∂P =
      ∫ ω, ∫ w, Φ (V ω, w) ∂(BouRabeeGwynne.realWienerLaw.prod BouRabeeGwynne.realWienerLaw) ∂P := by
  have := hW.isProbabilityMeasure
  rw [integral_freeze (U := fun ω => (-incrPath P W s x ω, -incrPath P W s x' ω))
    (hV.mono (MinkowskiContent.Field.filt_le s) le_rfl)
    ((measurable_neg_incrPath s x).prodMk (measurable_neg_incrPath s x'))
    (indepFun_neg_incrPath_pair hW hs hxx hV) hΦ hint, map_neg_incrPath_pair hW hs hxx]

end Field

end MinkowskiContent.Filtration
