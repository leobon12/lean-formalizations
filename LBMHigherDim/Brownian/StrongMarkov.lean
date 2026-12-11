import LBMHigherDim.Brownian.Basic

/-!
# The strong Markov property at `𝓕⁺`-stopping times and the Blumenthal 0–1 law (block BM)

Blueprint L2, §"Brownian motion": [KS91, Thm 2.6.15] (strong Markov property for `𝓕⁺`-stopping times) and [KS91,
Thm 2.7.17] (Blumenthal), both proved here (ruling L4).

BouRabeeGwynne proves the strong Markov property of the Wiener law for stopping times of the natural filtration
(`standardBrownianLaw_boundedStoppingENNReal_map_restrict`). An `𝓕⁺`-stopping time `τ` is approximated from above by the
natural stopping times `τ + ε` (`isStoppingTime_add_const`): an event of `𝓕⁺_τ` is an event of `𝓕⁰_{τ+ε}`, and the
shifted paths converge by continuity.

* `wiener_map_restrict_shift`: the increments after `τ` are independent of `𝓕⁺_τ` on `{τ < ∞}`, with the Wiener law;
* `wiener_map_hist_shift`: the joint law of an `𝓕⁺_τ`-measurable history and the increments after `τ`;
* `lintegral_bm_strongMarkov`: **the strong Markov property of `(P_x)`** at `𝓕⁺`-stopping times, history–future form;
* `setLIntegral_bm_strongMarkov`: the form `E_x[F ∘ θ_τ; A ∩ {τ < ∞}] = E_x[E_{B_τ}[F]; A ∩ {τ < ∞}]`;
* `bm_blumenthal`: the Blumenthal 0–1 law `P_x(A) ∈ {0, 1}` for `A ∈ 𝓕⁺_0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Preliminaries -/

private lemma add_coe_le_coe_iff {a : ℝ≥0∞} {b c : ℝ≥0} (hbc : b ≤ c) :
    a + b ≤ c ↔ a ≤ ((c - b : ℝ≥0) : ℝ≥0∞) := by
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe a =>
    norm_cast
    exact (le_tsub_iff_right hbc).symm

theorem untopA_eq_toNNReal {a : ℝ≥0∞} (ha : a ≠ ⊤) : WithTop.untopA a = a.toNNReal := by
  induction a using ENNReal.recTopCoe with
  | top => exact absurd rfl ha
  | coe a => rfl

/-- The whole `𝓕⁺` generates the Borel `σ`-algebra of the path space. -/
theorem iSup_pathFiltPlus (d : ℕ) : ⨆ t, pathFiltPlus d t = brownianPathMeasurableSpace d := by
  refine le_antisymm (iSup_le (pathFiltPlus d).le) ?_
  refine (ContinuousMap.measurableSpace_eq_iSup_comap_eval (X := ℝ≥0) (Y := Euc d)).le.trans ?_
  refine iSup_le fun s => le_iSup_of_le s ?_
  refine le_trans ?_ ((brownianNaturalFiltration d).le_rightCont s)
  rw [← pathSigma_eq]
  intro A hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact ⟨(fun v : Set.Iic s → Euc d => v ⟨s, Set.mem_Iic.mpr le_rfl⟩) ⁻¹' B,
    (measurable_pi_apply (⟨s, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic s)) hB, rfl⟩

theorem measurableSet_of_pathFiltPlus {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {A : Set (BrownianPath d)} :
    MeasurableSet[hτ.measurableSpace] A ↔
      MeasurableSet A ∧ ∀ t : ℝ≥0, MeasurableSet[pathSigmaPlus d t] (A ∩ {ω | τ ω ≤ t}) := by
  show (MeasurableSet[⨆ t, pathFiltPlus d t] A ∧
    ∀ i : ℝ≥0, MeasurableSet[pathFiltPlus d i] (A ∩ {ω | τ ω ≤ i})) ↔ _
  rw [iSup_pathFiltPlus]
  refine and_congr Iff.rfl (forall_congr' fun t => ?_)
  rw [pathFiltPlus_apply]

/-- `τ + ε` is a natural stopping time when `τ` is an `𝓕⁺`-stopping time and `ε > 0`. -/
theorem isStoppingTime_add_const {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {ε : ℝ≥0} (hε : 0 < ε) : IsStoppingTime (brownianNaturalFiltration d) (fun ω => (τ ω + ε : ℝ≥0∞)) := by
  intro t
  by_cases htε : ε ≤ t
  · have h1 := hτ (t - ε)
    rw [pathFiltPlus_apply] at h1
    have h2 := pathSigmaPlus_le_pathSigma (d := d) (tsub_lt_self (hε.trans_le htε) hε) _ h1
    rw [pathSigma_eq] at h2
    convert h2 using 1
    ext ω
    exact add_coe_le_coe_iff htε
  · convert @MeasurableSet.empty _ (brownianNaturalFiltration d t)
      using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => htε (ENNReal.coe_le_coe.mp (le_add_self.trans h))

/-- An event of `𝓕⁺_τ` is an event of `𝓕⁰_{τ + ε}`. -/
theorem measurableSet_add_const {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {ε : ℝ≥0} (hε : 0 < ε) {A : Set (BrownianPath d)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_add_const hτ hε).measurableSpace] A := by
  rw [measurableSet_of_pathFiltPlus] at hA
  refine ⟨?_, fun t => ?_⟩
  · have : brownianPathMeasurableSpace d ≤ ⨆ t, brownianNaturalFiltration d t := by
      refine (iSup_pathFiltPlus d).ge.trans (iSup_le fun s => le_trans ?_ (le_iSup _ (s + 1)))
      rw [pathFiltPlus_apply, ← pathSigma_eq]
      exact pathSigmaPlus_le_pathSigma (lt_add_one s)
    exact this _ hA.1
  · by_cases htε : ε ≤ t
    · have h2 := pathSigmaPlus_le_pathSigma (d := d) (tsub_lt_self (hε.trans_le htε) hε) _ (hA.2 (t - ε))
      rw [pathSigma_eq] at h2
      convert h2 using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr Iff.rfl (add_coe_le_coe_iff htε)
    · convert @MeasurableSet.empty _ (brownianNaturalFiltration d t)
        using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ h => htε (ENNReal.coe_le_coe.mp (le_add_self.trans h))

theorem measurable_shift_toNNReal {τ : BrownianPath d → ℝ≥0∞} (hτ : Measurable τ) :
    Measurable fun ω : BrownianPath d => shiftedBrownianPath (τ ω).toNNReal ω :=
  measurable_variable_shiftedBrownianPath (ENNReal.measurable_toNNReal.comp hτ)

/-! ### The Wiener law at `𝓕⁺`-stopping times -/

private theorem wiener_map_restrict_shift_lt {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {A : Set (BrownianPath d)} (hA : MeasurableSet[hτ.measurableSpace] A) (N : ℕ) :
    ((euclideanWienerLaw d).restrict (A ∩ {ω | τ ω < ((N : ℝ≥0) : ℝ≥0∞)})).map
        (fun ω => shiftedBrownianPath (τ ω).toNNReal ω) =
      euclideanWienerLaw d (A ∩ {ω | τ ω < ((N : ℝ≥0) : ℝ≥0∞)}) • euclideanWienerLaw d := by
  set AN := A ∩ {ω | τ ω < ((N : ℝ≥0) : ℝ≥0∞)} with hAN_def
  have hAN : MeasurableSet[hτ.measurableSpace] AN := hA.inter (hτ.measurableSet_lt' (N : ℝ≥0))
  have hANm : MeasurableSet AN := hτ.measurableSpace_le _ hAN
  set ε : ℕ → ℝ≥0 := fun n => (1 / 2 : ℝ≥0) ^ (n + 1) with hε_def
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => pow_le_one₀ (by positivity) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hσ : ∀ n, IsStoppingTime (brownianNaturalFiltration d)
      (fun ω => min (τ ω + ε n : ℝ≥0∞) (((N : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞)) := fun n =>
    (isStoppingTime_add_const hτ (hε n)).min_const ((N : ℝ≥0) + 1)
  -- `AN` is an event at each approximating time
  have hANσ : ∀ n, MeasurableSet[(hσ n).measurableSpace] AN := by
    intro n
    have h1 : MeasurableSet[(isStoppingTime_add_const hτ (hε n)).measurableSpace] AN :=
      measurableSet_add_const hτ (hε n) hAN
    refine ⟨h1.1, fun t => ?_⟩
    convert h1.2 t using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hωA => ?_
    have hlt : τ ω < ((N : ℝ≥0) : ℝ≥0∞) := hωA.2
    have hle : τ ω + (ε n : ℝ≥0∞) ≤ (((N : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      exact add_le_add hlt.le (by exact_mod_cast hε1 n)
    exact Iff.of_eq (congrArg (fun z : ℝ≥0∞ => z ≤ ((t : ℝ≥0) : ℝ≥0∞)) (min_eq_left hle))
  have hlaw : ∀ n, ((euclideanWienerLaw d).restrict AN).map
      (fun ω => shiftedBrownianPath (min (τ ω + ε n : ℝ≥0∞) (((N : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞)).toNNReal ω) =
        euclideanWienerLaw d AN • euclideanWienerLaw d := fun n =>
    standardBrownianLaw_boundedStoppingENNReal_map_restrict (isStandardBrownianLaw_euclideanWienerLaw d) (hσ n)
      ((N : ℝ≥0) + 1) (fun ω => min_le_right _ _) (hANσ n)
  refine map_eq_of_ae_tendsto_of_map_eq (measurable_shift_toNNReal hτ.measurable')
    (fun n => measurable_shift_toNNReal (hσ n).measurable') hlaw ?_
  refine ae_restrict_of_forall_mem hANm fun ω hω => ?_
  have hlt : τ ω < ((N : ℝ≥0) : ℝ≥0∞) := hω.2
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, τ ω = a := ⟨(τ ω).toNNReal, (ENNReal.coe_toNNReal hlt.ne_top).symm⟩
  have haN : a < (N : ℝ≥0) := by rw [ha] at hlt; exact_mod_cast hlt
  have hval : ∀ n, (min (τ ω + ε n : ℝ≥0∞) (((N : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞)).toNNReal = a + ε n := by
    intro n
    rw [ha, min_eq_left]
    · rfl
    · exact_mod_cast add_le_add haN.le (hε1 n)
  have hconv : Tendsto (fun n => a + ε n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add hεlim
  have hconv' : Tendsto (fun n => shiftedBrownianPath (a + ε n) ω) atTop (𝓝 (shiftedBrownianPath a ω)) :=
    (continuous_shiftedBrownianPath.tendsto (a, ω)).comp (hconv.prodMk_nhds tendsto_const_nhds)
  have hlim : (τ ω).toNNReal = a := by rw [ha]; rfl
  rw [hlim]
  exact hconv'.congr fun n => congrArg (fun u => shiftedBrownianPath u ω) (hval n).symm

/-- **The increments after an `𝓕⁺`-stopping time** are independent of `𝓕⁺_τ` on `{τ < ∞}` and have the Wiener law. -/
theorem wiener_map_restrict_shift {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {A : Set (BrownianPath d)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((euclideanWienerLaw d).restrict (A ∩ {ω | τ ω < ⊤})).map
        (fun ω => shiftedBrownianPath (τ ω).toNNReal ω) =
      euclideanWienerLaw d (A ∩ {ω | τ ω < ⊤}) • euclideanWienerLaw d := by
  set W := euclideanWienerLaw d
  have hf := measurable_shift_toNNReal hτ.measurable'
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  have hτm : Measurable τ := hτ.measurable'
  set s : ℕ → Set (BrownianPath d) := fun N => A ∩ {ω | τ ω < ((N : ℝ≥0) : ℝ≥0∞)} with hs_def
  have hmono : Monotone s := by
    intro m n hmn ω hω
    exact ⟨hω.1, lt_of_lt_of_le (show τ ω < ((m : ℝ≥0) : ℝ≥0∞) from hω.2) (by exact_mod_cast hmn)⟩
  have hU : (⋃ N, s N) = A ∩ {ω | τ ω < ⊤} := by
    ext ω
    simp only [s, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, h1, h2⟩
      exact ⟨h1, lt_top_of_lt h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (τ ω).toNNReal
      refine ⟨N, h1, ?_⟩
      rw [← ENNReal.coe_toNNReal h2.ne_top]
      exact_mod_cast hN
  ext S hS
  rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS), Measure.smul_apply, smul_eq_mul]
  have heq : ∀ N, W ((fun ω => shiftedBrownianPath (τ ω).toNNReal ω) ⁻¹' S ∩ s N) = W (s N) * W S := by
    intro N
    have h := congrArg (fun m : Measure (BrownianPath d) => m S) (wiener_map_restrict_shift_lt hτ hA N)
    rwa [Measure.map_apply hf hS, Measure.restrict_apply (hf hS), Measure.smul_apply, smul_eq_mul] at h
  have h1 : Tendsto (fun N => W ((fun ω => shiftedBrownianPath (τ ω).toNNReal ω) ⁻¹' S ∩ s N)) atTop
      (𝓝 (W ((fun ω => shiftedBrownianPath (τ ω).toNNReal ω) ⁻¹' S ∩ (A ∩ {ω | τ ω < ⊤})))) := by
    rw [← hU, Set.inter_iUnion]
    exact tendsto_measure_iUnion_atTop fun m n hmn => Set.inter_subset_inter_right _ (hmono hmn)
  have h2 : Tendsto (fun N => W (s N) * W S) atTop (𝓝 (W (A ∩ {ω | τ ω < ⊤}) * W S)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr (measure_ne_top _ _))
    rw [← hU]
    exact tendsto_measure_iUnion_atTop hmono
  exact tendsto_nhds_unique (h1.congr heq) h2

/-- The joint law of an `𝓕⁺_τ`-measurable history and the increments after `τ`, on `{τ < ∞}`. -/
theorem wiener_map_hist_shift {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    {H : Type*} [MeasurableSpace H] {hist : BrownianPath d → H} (hhist : Measurable[hτ.measurableSpace] hist) :
    ((euclideanWienerLaw d).restrict {ω | τ ω < ⊤}).map
        (fun ω => (hist ω, shiftedBrownianPath (τ ω).toNNReal ω)) =
      (((euclideanWienerLaw d).restrict {ω | τ ω < ⊤}).map hist).prod (euclideanWienerLaw d) := by
  have hmH : Measurable hist := hhist.mono hτ.measurableSpace_le le_rfl
  have hf := measurable_shift_toNNReal hτ.measurable'
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (hmH.prodMk hf) (hs.prod ht), Measure.map_apply hmH hs,
    Measure.restrict_apply (hmH hs), Measure.restrict_apply ((hmH.prodMk hf) (hs.prod ht))]
  have h := congrArg (fun m : Measure (BrownianPath d) => m t) (wiener_map_restrict_shift hτ (hhist hs))
  rw [Measure.map_apply hf ht, Measure.restrict_apply (hf ht), Measure.smul_apply, smul_eq_mul] at h
  convert h using 2
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
  tauto

/-! ### Transfer to the laws `P_x` -/

/-- The translation `w ↦ x + w` as a measurable equivalence of the path space. -/
noncomputable def pathFromEquiv (x : Euc d) : BrownianPath d ≃ᵐ BrownianPath d where
  toFun := GMCTilings.pathFrom x
  invFun := GMCTilings.pathFrom (-x)
  left_inv w := by ext t; simp
  right_inv w := by ext t; simp
  measurable_toFun := GMCTilings.measurable_pathFrom x
  measurable_invFun := GMCTilings.measurable_pathFrom (-x)

theorem bm_eq_map_pathFromEquiv (x : Euc d) : bm x = (euclideanWienerLaw d).map (pathFromEquiv x) := rfl

theorem setLIntegral_bm (x : Euc d) (s : Set (BrownianPath d)) (f : BrownianPath d → ℝ≥0∞) :
    ∫⁻ ω in s, f ω ∂(bm x) =
      ∫⁻ w in GMCTilings.pathFrom x ⁻¹' s, f (GMCTilings.pathFrom x w) ∂(euclideanWienerLaw d) := by
  rw [bm_eq_map_pathFromEquiv, MeasurableEquiv.restrict_map, lintegral_map_equiv]
  rfl

theorem measurable_pathFrom_pathSigma (x : Euc d) (t : ℝ≥0) :
    Measurable[pathSigma d t, pathSigma d t] (GMCTilings.pathFrom x) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (GMCTilings.pathFrom x)
      (MeasurableSpace.comap (fun (ω : BrownianPath d) (s : Set.Iic t) => ω s) MeasurableSpace.pi) ≤
    MeasurableSpace.comap (fun (ω : BrownianPath d) (s : Set.Iic t) => ω s) MeasurableSpace.pi
  rw [MeasurableSpace.comap_comp]
  have hT : Measurable fun (v : Set.Iic t → Euc d) (s : Set.Iic t) => x + v s :=
    measurable_pi_iff.mpr fun s => measurable_const.add (measurable_pi_apply s)
  have : (fun (ω : BrownianPath d) (s : Set.Iic t) => ω s) ∘ GMCTilings.pathFrom x =
      (fun (v : Set.Iic t → Euc d) (s : Set.Iic t) => x + v s) ∘ (fun (ω : BrownianPath d) (s : Set.Iic t) => ω s) :=
    rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hT)

theorem measurable_pathFrom_pathSigmaPlus (x : Euc d) (t : ℝ≥0) :
    Measurable[pathSigmaPlus d t, pathSigmaPlus d t] (GMCTilings.pathFrom x) := by
  intro B hB
  simp only [MeasurableSpace.measurableSet_iInf] at hB ⊢
  exact fun u hu => measurable_pathFrom_pathSigma x u (hB u hu)

theorem isStoppingTime_comp_pathFrom {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    (x : Euc d) : IsStoppingTime (pathFiltPlus d) (fun w => τ (GMCTilings.pathFrom x w)) := by
  rw [isStoppingTime_pathFiltPlus_iff] at hτ ⊢
  exact fun t => measurable_pathFrom_pathSigmaPlus x t (hτ t)

theorem measurableSet_comp_pathFrom {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ)
    (x : Euc d) {A : Set (BrownianPath d)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_comp_pathFrom hτ x).measurableSpace] (GMCTilings.pathFrom x ⁻¹' A) := by
  rw [measurableSet_of_pathFiltPlus] at hA ⊢
  exact ⟨GMCTilings.measurable_pathFrom x hA.1, fun t => measurable_pathFrom_pathSigmaPlus x t (hA.2 t)⟩

/-- The position at an `𝓕⁺`-stopping time is `𝓕⁺_τ`-measurable (Mathlib's `stoppedValue`; it is `ω (τ ω)` on
`{τ < ∞}`, `untopA_eq_toNNReal`). -/
theorem measurable_stoppedValue_path {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (pathFiltPlus d) τ) :
    Measurable[hτ.measurableSpace] (stoppedValue (fun (t : ℝ≥0) (ω : BrownianPath d) => ω t) τ) := by
  have hadapt : StronglyAdapted (pathFiltPlus d) (fun (t : ℝ≥0) (ω : BrownianPath d) => ω t) := by
    intro t
    have h := Filtration.stronglyAdapted_natural (u := fun (t : ℝ≥0) (ω : BrownianPath d) => ω t)
      (fun t => (continuous_eval_const t).stronglyMeasurable) t
    exact h.mono ((brownianNaturalFiltration d).le_rightCont t)
  exact measurable_stoppedValue (hadapt.isStronglyProgressive_of_continuous fun ω => ω.continuous) hτ

theorem measurable_shiftPath_toNNReal {τ : BrownianPath d → ℝ≥0∞} (hτ : Measurable τ) :
    Measurable fun ω : BrownianPath d => shiftPath (τ ω).toNNReal ω := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  exact heval.comp (measurable_id.prodMk ((ENNReal.measurable_toNNReal.comp hτ).add_const u))

theorem measurable_eval_toNNReal {τ : BrownianPath d → ℝ≥0∞} (hτ : Measurable τ) :
    Measurable fun ω : BrownianPath d => ω (τ ω).toNNReal := by
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  exact heval.comp (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp hτ))

/-- **The strong Markov property of `(P_x)` at `𝓕⁺`-stopping times** ([KS91, Thm 2.6.15]; blueprint L2,
§"Brownian motion"), history–future form: for an `𝓕⁺_τ`-measurable history `H` and Borel `G ≥ 0`,
`E_x[G(H, θ_τ B); τ < ∞] = E_x[E_{B_τ}[G(H, ·)]; τ < ∞]`. -/
theorem lintegral_bm_strongMarkov (x : Euc d) {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (pathFiltPlus d) τ) {H : Type*} [MeasurableSpace H] {hist : BrownianPath d → H}
    (hhist : Measurable[hτ.measurableSpace] hist) {G : H × BrownianPath d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω in {ω | τ ω < ⊤}, G (hist ω, shiftPath (τ ω).toNNReal ω) ∂(bm x) =
      ∫⁻ ω in {ω | τ ω < ⊤}, ∫⁻ ω', G (hist ω, ω') ∂(bm (ω (τ ω).toNNReal)) ∂(bm x) := by
  set W := euclideanWienerLaw d
  have hτ' := isStoppingTime_comp_pathFrom hτ x
  set τ' : BrownianPath d → ℝ≥0∞ := fun w => τ (GMCTilings.pathFrom x w) with hτ'_def
  set hist' : BrownianPath d → H × Euc d :=
    fun w => (hist (GMCTilings.pathFrom x w), x + stoppedValue (fun (t : ℝ≥0) (ω : BrownianPath d) => ω t) τ' w)
    with hhist'_def
  have hhist' : Measurable[hτ'.measurableSpace] hist' := by
    refine Measurable.prodMk ?_ (measurable_const.add (measurable_stoppedValue_path hτ'))
    intro S hS
    exact measurableSet_comp_pathFrom hτ x (hhist hS)
  have hjoint := wiener_map_hist_shift hτ' hhist'
  set G' : (H × Euc d) × BrownianPath d → ℝ≥0∞ := fun p => G (p.1.1, GMCTilings.pathFrom p.1.2 p.2) with hG'_def
  have hG' : Measurable G' :=
    hG.comp ((measurable_fst.comp measurable_fst).prodMk (GMCTilings.measurable_pathFrom_uncurry.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hmH' : Measurable hist' := hhist'.mono hτ'.measurableSpace_le le_rfl
  have hf := measurable_shift_toNNReal hτ'.measurable'
  have hτ'm : Measurable τ' := hτ'.measurable'
  have hsetW : MeasurableSet {w : BrownianPath d | τ' w < ⊤} := measurableSet_lt hτ'm measurable_const
  -- the left side at the Wiener level
  have hL : ∫⁻ ω in {ω | τ ω < ⊤}, G (hist ω, shiftPath (τ ω).toNNReal ω) ∂(bm x) =
      ∫⁻ w in {w | τ' w < ⊤}, G' (hist' w, shiftedBrownianPath (τ' w).toNNReal w) ∂W := by
    rw [setLIntegral_bm]
    refine setLIntegral_congr_fun hsetW fun w hw => ?_
    have hw' : τ' w ≠ ⊤ := ne_of_lt hw
    simp only [hG'_def, hhist'_def]
    congr 2
    refine ContinuousMap.ext fun u => ?_
    simp only [stoppedValue, untopA_eq_toNNReal hw']
    change x + w ((τ' w).toNNReal + u) = (x + w (τ' w).toNNReal) + (w ((τ' w).toNNReal + u) - w (τ' w).toNNReal)
    abel
  -- the right side at the Wiener level
  have hR : ∫⁻ ω in {ω | τ ω < ⊤}, ∫⁻ ω', G (hist ω, ω') ∂(bm (ω (τ ω).toNNReal)) ∂(bm x) =
      ∫⁻ w in {w | τ' w < ⊤}, ∫⁻ w', G' (hist' w, w') ∂W ∂W := by
    rw [setLIntegral_bm]
    refine setLIntegral_congr_fun hsetW fun w hw => ?_
    have hw' : τ' w ≠ ⊤ := ne_of_lt hw
    have h := lintegral_bm (F := fun ω' => G (hist (GMCTilings.pathFrom x w), ω'))
      ((GMCTilings.pathFrom x w) (τ (GMCTilings.pathFrom x w)).toNNReal)
      (hG.comp (measurable_const.prodMk measurable_id))
    rw [h]
    simp only [hG'_def, hhist'_def, stoppedValue, untopA_eq_toNNReal hw']
    rfl
  rw [hL, hR]
  have h1 : ∫⁻ w in {w | τ' w < ⊤}, G' (hist' w, shiftedBrownianPath (τ' w).toNNReal w) ∂W =
      ∫⁻ p, G' p ∂((W.restrict {w | τ' w < ⊤}).map fun w => (hist' w, shiftedBrownianPath (τ' w).toNNReal w)) :=
    (lintegral_map hG' (hmH'.prodMk hf)).symm
  rw [h1, hjoint, lintegral_prod _ hG'.aemeasurable, lintegral_map hG'.lintegral_prod_right' hmH']

/-- The strong Markov property in event form: for `A ∈ 𝓕⁺_τ` and Borel `F ≥ 0`,
`E_x[F(θ_τ B); A ∩ {τ < ∞}] = E_x[E_{B_τ}[F]; A ∩ {τ < ∞}]`. -/
theorem setLIntegral_bm_strongMarkov (x : Euc d) {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (pathFiltPlus d) τ) {A : Set (BrownianPath d)} (hA : MeasurableSet[hτ.measurableSpace] A)
    {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, F (shiftPath (τ ω).toNNReal ω) ∂(bm x) =
      ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, ∫⁻ ω', F ω' ∂(bm (ω (τ ω).toNNReal)) ∂(bm x) := by
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  have hhist : Measurable[hτ.measurableSpace] (A.indicator (1 : BrownianPath d → ℝ≥0∞)) :=
    Measurable.indicator (m := hτ.measurableSpace) measurable_const hA
  have hG : Measurable fun p : ℝ≥0∞ × BrownianPath d => p.1 * F p.2 :=
    measurable_fst.mul (hF.comp measurable_snd)
  have h := lintegral_bm_strongMarkov x hτ hhist hG
  rw [← Measure.restrict_restrict hAm, ← lintegral_indicator hAm, ← lintegral_indicator hAm]
  have e1 : (A.indicator fun ω => F (shiftPath (τ ω).toNNReal ω)) =
      fun ω => A.indicator 1 ω * F (shiftPath (τ ω).toNNReal ω) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : (A.indicator fun ω => ∫⁻ ω', F ω' ∂(bm (ω (τ ω).toNNReal))) =
      fun ω => ∫⁻ ω', A.indicator 1 ω * F ω' ∂(bm (ω (τ ω).toNNReal)) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [e1, e2]
  exact h

/-- **The Blumenthal 0–1 law** ([KS91, Thm 2.7.17]; blueprint L2, §"Brownian motion"): `P_x(A) ∈ {0, 1}` for
`A ∈ 𝓕⁺_0`. -/
theorem bm_blumenthal (x : Euc d) {A : Set (BrownianPath d)} (hA : MeasurableSet[pathSigmaPlus d 0] A) :
    bm x A = 0 ∨ bm x A = 1 := by
  have hτ : IsStoppingTime (pathFiltPlus d) (fun _ : BrownianPath d => ((0 : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const (pathFiltPlus d) 0
  have hA' : MeasurableSet[hτ.measurableSpace] A := by
    rw [measurableSet_of_pathFiltPlus]
    refine ⟨pathSigmaPlus_le d 0 _ hA, fun t => ?_⟩
    have : A ∩ {ω : BrownianPath d | ((0 : ℝ≥0) : ℝ≥0∞) ≤ t} = A := by ext; simp
    rw [this]
    exact pathSigmaPlus_mono (zero_le : (0 : ℝ≥0) ≤ t) _ hA
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA'
  have h := setLIntegral_bm_strongMarkov x hτ hA' (measurable_one.indicator hAm)
  have huniv : A ∩ {ω : BrownianPath d | ((0 : ℝ≥0) : ℝ≥0∞) < ⊤} = A := by
    ext ω; simp
  rw [huniv] at h
  have hshift : ∀ ω : BrownianPath d, shiftPath (((0 : ℝ≥0) : ℝ≥0∞)).toNNReal ω = ω := fun ω => by
    refine ContinuousMap.ext fun u => ?_
    simp [shiftPath]
  simp only [hshift] at h
  rw [lintegral_indicator_one hAm, Measure.restrict_apply hAm, Set.inter_self] at h
  have h2 : ∫⁻ ω in A, ∫⁻ ω', A.indicator 1 ω' ∂(bm (ω ((0 : ℝ≥0∞)).toNNReal)) ∂(bm x) = bm x A * bm x A := by
    have hae : ∀ᵐ ω ∂((bm x).restrict A), ∫⁻ ω', A.indicator 1 ω' ∂(bm (ω ((0 : ℝ≥0∞)).toNNReal)) = bm x A := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_bm_eval_zero x] with ω hω
      rw [lintegral_indicator_one hAm]
      simp [hω]
    rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      mul_comm]
  have h3 : bm x A = bm x A * bm x A := h.trans h2
  by_cases h0 : bm x A = 0
  · exact Or.inl h0
  · right
    have hne : bm x A ≠ ⊤ := measure_ne_top _ _
    have h4 : bm x A * bm x A = bm x A * 1 := by rw [mul_one]; exact h3.symm
    exact (ENNReal.mul_right_inj h0 hne).mp h4

end LBMHigherDim
