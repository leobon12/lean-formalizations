import ParameterizedWalk.Brownian.ExitTimes
import ParameterizedWalk.Analysis.BallGreenBound
import ParameterizedWalk.Frozen.IsAdmissible
import ParameterizedWalk.NonVacuity.LebesguePCAF

/-!
# The occupation measure of `B` killed on leaving an open set

Blueprint W5, Convention 9.0(d), Lemma 9.9.A. For `x` and an open set `W`, `occupationMeasure W x` is the expected
occupation measure `E ↦ E_x ∫_0^{τ_W} 1_E(B_s) ds`. So `IsGreenFunction W G` says that it has density `G x` on `W`.

* `lintegral_occupationMeasure`: `∫ g dm = E_x ∫_0^{τ_W} g(B_s) ds`, in the frozen `brownianLIntegral`, `occupationIntegral`;
* `occupationMeasure_compl`, `occupationMeasure_univ`: `m` lives on `W` and has mass `E_x[τ_W]`;
* `integral_occupationMeasure`: the real form for continuous bounded `h ≥ 0`;
* `integral_regularizedLaplacian_occupationMeasure`: `∫ ψ_ε(u - y) m(du) = Γ^ε(x - y) - E_x[Γ^ε(B_{τ_W} - y)]`, Dynkin's
  formula for the explicit kernel `Γ^ε`;
* `exhaustionCutoff`: cutoffs `χ_n ↑ 1_W`, continuous and compactly supported in a bounded open `W`;
* `measure_eq_of_compactSupport`: finite measures on `W` are determined by continuous compactly supported functions.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Cutoffs -/

/-- `χ_n(y) = min(1, (n dist(y, Wᶜ) - 1)⁺)`: continuous, nondecreasing in `n`, `χ_n ↑ 1` on the open set `W`, and it
vanishes unless `dist(y, Wᶜ) ≥ 1/n`. -/
noncomputable def exhaustionCutoff (W : Set (Euc d)) (n : ℕ) (y : Euc d) : ℝ :=
  min 1 (max 0 (n * infDist y Wᶜ - 1))

lemma continuous_exhaustionCutoff (W : Set (Euc d)) (n : ℕ) : Continuous (exhaustionCutoff W n) := by
  unfold exhaustionCutoff
  have := continuous_infDist_pt (Wᶜ : Set (Euc d))
  fun_prop

lemma exhaustionCutoff_nonneg (W : Set (Euc d)) (n : ℕ) (y : Euc d) : 0 ≤ exhaustionCutoff W n y :=
  le_min zero_le_one (le_max_left _ _)

lemma exhaustionCutoff_le_one (W : Set (Euc d)) (n : ℕ) (y : Euc d) : exhaustionCutoff W n y ≤ 1 :=
  min_le_left _ _

lemma exhaustionCutoff_mono (W : Set (Euc d)) {m n : ℕ} (hmn : m ≤ n) (y : Euc d) :
    exhaustionCutoff W m y ≤ exhaustionCutoff W n y := by
  unfold exhaustionCutoff
  have h0 : 0 ≤ infDist y Wᶜ := infDist_nonneg
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  gcongr

lemma exhaustionCutoff_eq_zero_of_lt {W : Set (Euc d)} {n : ℕ} {y : Euc d}
    (h : (n : ℝ) * infDist y Wᶜ ≤ 1) : exhaustionCutoff W n y = 0 := by
  unfold exhaustionCutoff
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

lemma exhaustionCutoff_eq_zero_of_notMem {W : Set (Euc d)} (n : ℕ) {y : Euc d} (hy : y ∉ W) :
    exhaustionCutoff W n y = 0 := by
  refine exhaustionCutoff_eq_zero_of_lt ?_
  rw [infDist_zero_of_mem (mem_compl hy)]
  simp

lemma exhaustionCutoff_eq_one_of_le {W : Set (Euc d)} {n : ℕ} {y : Euc d}
    (h : 2 ≤ (n : ℝ) * infDist y Wᶜ) : exhaustionCutoff W n y = 1 := by
  unfold exhaustionCutoff
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- A point of the open set `W ≠ univ` has positive distance to the complement. -/
lemma infDist_compl_pos {W : Set (Euc d)} (hW : IsOpen W) (hne : (Wᶜ).Nonempty) {y : Euc d}
    (hy : y ∈ W) : 0 < infDist y Wᶜ := by
  have hc : IsClosed Wᶜ := hW.isClosed_compl
  exact (hc.notMem_iff_infDist_pos hne).mp (fun h => h hy)

lemma compl_nonempty_of_isBounded [Nontrivial (Euc d)] {W : Set (Euc d)}
    (hb : Bornology.IsBounded W) : (Wᶜ).Nonempty := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ (Euc d) C
  exact ⟨x, fun hxW => absurd (hC x hxW) (not_le.mpr hx)⟩

lemma tendsto_exhaustionCutoff {W : Set (Euc d)} (hW : IsOpen W) (hne : (Wᶜ).Nonempty) {y : Euc d}
    (hy : y ∈ W) : ∀ᶠ n : ℕ in atTop, exhaustionCutoff W n y = 1 := by
  have hpos := infDist_compl_pos hW hne hy
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / infDist y Wᶜ)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine exhaustionCutoff_eq_one_of_le ?_
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 / infDist y Wᶜ ≤ n := hN.trans h1
  rwa [div_le_iff₀ hpos] at h2

/-- The compact set `{y : dist(y, Wᶜ) ≥ 1/n}` carrying `χ_n`. -/
lemma isCompact_infDist_ge {W : Set (Euc d)} (hb : Bornology.IsBounded W)
    {κ : ℝ} (hκ : 0 < κ) : IsCompact {y : Euc d | κ ≤ infDist y Wᶜ} := by
  have hsub : {y : Euc d | κ ≤ infDist y Wᶜ} ⊆ W := by
    intro y hy
    by_contra hyW
    have : infDist y Wᶜ = 0 := infDist_zero_of_mem (mem_compl hyW)
    simp only [mem_ofPred_eq, this] at hy
    linarith
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (continuous_infDist_pt _)) (hb.subset hsub)

lemma tsupport_exhaustionCutoff_subset {W : Set (Euc d)} {n : ℕ} (hn : 0 < n) :
    tsupport (exhaustionCutoff W n) ⊆ {y : Euc d | (1 : ℝ) / n ≤ infDist y Wᶜ} := by
  refine closure_minimal ?_ (isClosed_le continuous_const (continuous_infDist_pt _))
  intro y hy
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [mem_ofPred_eq, div_le_iff₀ hn']
  by_contra hlt
  exact hy (exhaustionCutoff_eq_zero_of_lt (by linarith))

lemma hasCompactSupport_exhaustionCutoff {W : Set (Euc d)}
    (hb : Bornology.IsBounded W) {n : ℕ} (hn : 0 < n) : HasCompactSupport (exhaustionCutoff W n) :=
  (isCompact_infDist_ge hb (by positivity)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_exhaustionCutoff_subset hn)

lemma tsupport_exhaustionCutoff_subset_self {W : Set (Euc d)} {n : ℕ} (hn : 0 < n) :
    tsupport (exhaustionCutoff W n) ⊆ W := by
  intro y hy
  have h := tsupport_exhaustionCutoff_subset hn hy
  by_contra hyW
  have h0 : infDist y Wᶜ = 0 := infDist_zero_of_mem (mem_compl hyW)
  simp only [mem_ofPred_eq, h0] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

/-- Monotone limit along the cutoffs of an open set: `∫ χ_n h dm ↑ ∫_W h dm`. -/
lemma tendsto_lintegral_exhaustionCutoff {W : Set (Euc d)} (hW : IsOpen W) (hne : (Wᶜ).Nonempty)
    (m : Measure (Euc d)) {h : Euc d → ℝ≥0∞} (hh : Measurable h) :
    Tendsto (fun n : ℕ => ∫⁻ y, ENNReal.ofReal (exhaustionCutoff W n y) * h y ∂m) atTop
      (𝓝 (∫⁻ y in W, h y ∂m)) := by
  have hmeas : ∀ n : ℕ, Measurable fun y => ENNReal.ofReal (exhaustionCutoff W n y) * h y := fun n =>
    ((continuous_exhaustionCutoff W n).measurable.ennreal_ofReal).mul hh
  have hmono : Monotone fun n : ℕ => fun y => ENNReal.ofReal (exhaustionCutoff W n y) * h y := by
    intro k n hkn y
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exhaustionCutoff_mono W hkn y)) _
  have hlim : ∀ y, Tendsto (fun n : ℕ => ENNReal.ofReal (exhaustionCutoff W n y) * h y) atTop
      (𝓝 (W.indicator h y)) := by
    intro y
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_exhaustionCutoff hW hne hy] with n hn
      simp [hn]
    · rw [indicator_of_notMem hy]
      simp [exhaustionCutoff_eq_zero_of_notMem _ hy]
  rw [← lintegral_indicator hW.measurableSet]
  exact lintegral_tendsto_of_tendsto_of_monotone (fun n => (hmeas n).aemeasurable)
    (Eventually.of_forall fun y k n hkn => hmono hkn y) (Eventually.of_forall hlim)

/-- Finite measures on a bounded open set `W` are determined by the integrals of continuous nonnegative functions with
compact support in `W`. -/
theorem measure_eq_of_compactSupport [Nontrivial (Euc d)] {W : Set (Euc d)} (hW : IsOpen W)
    (hb : Bornology.IsBounded W) {m₁ m₂ : Measure (Euc d)} [IsFiniteMeasure m₁]
    (h₁ : m₁ Wᶜ = 0) (h₂ : m₂ Wᶜ = 0)
    (h : ∀ φ : Euc d → ℝ, Continuous φ → (∀ y, 0 ≤ φ y) → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫⁻ y, ENNReal.ofReal (φ y) ∂m₁ = ∫⁻ y, ENNReal.ofReal (φ y) ∂m₂) : m₁ = m₂ := by
  have hopen : ∀ O : Set (Euc d), IsOpen O → m₁ O = m₂ O := by
    intro O hO
    have hOW : IsOpen (O ∩ W) := hO.inter hW
    have hbO : Bornology.IsBounded (O ∩ W) := hb.subset inter_subset_right
    have hne : ((O ∩ W)ᶜ).Nonempty := compl_nonempty_of_isBounded hbO
    have key : ∀ m : Measure (Euc d), m Wᶜ = 0 → m O = m (O ∩ W) := by
      intro m hm
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      calc m O ≤ m ((O ∩ W) ∪ Wᶜ) := measure_mono fun y hy => by
            by_cases hyW : y ∈ W
            · exact Or.inl ⟨hy, hyW⟩
            · exact Or.inr hyW
        _ ≤ m (O ∩ W) + m Wᶜ := measure_union_le _ _
        _ = m (O ∩ W) := by rw [hm, add_zero]
    rw [key m₁ h₁, key m₂ h₂]
    have hl : ∀ m : Measure (Euc d), Tendsto (fun n : ℕ =>
        ∫⁻ y, ENNReal.ofReal (exhaustionCutoff (O ∩ W) n y) ∂m) atTop (𝓝 (m (O ∩ W))) := by
      intro m
      have := tendsto_lintegral_exhaustionCutoff hOW hne m (h := fun _ => 1) measurable_const
      simpa using this
    refine tendsto_nhds_unique_of_eventuallyEq (hl m₁) (hl m₂) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine h _ (continuous_exhaustionCutoff _ n) (exhaustionCutoff_nonneg _ n)
      (hasCompactSupport_exhaustionCutoff hbO hn) ?_
    exact (tsupport_exhaustionCutoff_subset_self hn).trans inter_subset_right
  refine ext_of_generate_finite {s | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
    (fun s hs => hopen s hs) (hopen univ isOpen_univ)

/-! ### The occupation measure -/

/-- `(ω, t) ↦ B_t` is measurable. -/
lemma measurable_startAt_time (x : Euc d) :
    Measurable fun p : BrownianPath d × ℝ => startAt x p.1 p.2.toNNReal := by
  have h : Measurable fun p : ℝ≥0 × BrownianPath d => startAt x p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (ω : BrownianPath d) => startAt x ω t)
      (fun ω => (startAt x ω).continuous) (fun t => (continuous_eval_const t).measurable.comp (measurable_startAt x))
  exact h.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

lemma measurableSet_lt_exit {W : Set (Euc d)} (hW : IsOpen W) (x : Euc d) :
    MeasurableSet {p : BrownianPath d × ℝ | (p.2.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x p.1)} :=
  measurableSet_lt (measurable_real_toNNReal.comp measurable_snd).coe_nnreal_ennreal
    ((isStoppingTime_pathExitTime hW x).measurable'.comp measurable_fst)

/-- The expected occupation measure `E ↦ E_x ∫_0^{τ_W} 1_E(B_s) ds` of `B` from `x` killed on leaving `W`. -/
noncomputable def occupationMeasure (W : Set (Euc d)) (x : Euc d) : Measure (Euc d) :=
  (((euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ)))).restrict
    {p : BrownianPath d × ℝ | (p.2.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x p.1)}).map
    fun p => startAt x p.1 p.2.toNNReal

/-- `∫ g dm = E_x ∫_0^{τ_W} g(B_s) ds`. -/
theorem lintegral_occupationMeasure {W : Set (Euc d)} (hW : IsOpen W) (x : Euc d) {g : Euc d → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, g y ∂occupationMeasure W x = brownianLIntegral x (occupationIntegral W g) := by
  have hS := measurableSet_lt_exit hW x
  rw [occupationMeasure, lintegral_map hg (measurable_startAt_time x), ← lintegral_indicator hS,
    lintegral_prod _ (Measurable.indicator (f := fun a : BrownianPath d × ℝ =>
      g ((startAt x a.1) a.2.toNNReal)) (hg.comp (measurable_startAt_time x)) hS).aemeasurable,
    brownianLIntegral]
  refine lintegral_congr fun ω => ?_
  rw [occupationIntegral]
  refine lintegral_congr fun t => ?_
  by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x ω)
  · rw [indicator_of_mem (show (ω, t) ∈ _ from ht), indicator_of_mem (show t ∈ _ from ht)]
  · rw [indicator_of_notMem (show (ω, t) ∉ _ from ht), indicator_of_notMem (show t ∉ _ from ht)]

/-- The occupation measure lives on `W`. -/
theorem occupationMeasure_compl {W : Set (Euc d)} (hW : IsOpen W) (x : Euc d) :
    occupationMeasure W x Wᶜ = 0 := by
  have hS := measurableSet_lt_exit hW x
  rw [occupationMeasure, Measure.map_apply (measurable_startAt_time x) hW.measurableSet.compl,
    Measure.restrict_apply ((measurable_startAt_time x) hW.measurableSet.compl)]
  convert measure_empty (μ := (euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ))))
  ext ⟨ω, t⟩
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hout ht
  exact hout (mem_of_lt_pathExitTime ht)

/-- The occupation measure has total mass `E_x[τ_W]`. -/
theorem occupationMeasure_univ {W : Set (Euc d)} (hW : IsOpen W) (x : Euc d) :
    occupationMeasure W x univ = ∫⁻ ω, pathExitTime W (startAt x ω) ∂euclideanWienerLaw d := by
  have h := lintegral_occupationMeasure (g := fun _ => 1) hW x measurable_const
  simp only [lintegral_one] at h
  rw [h, brownianLIntegral]
  exact lintegral_congr fun ω => occupationIntegral_one W _

theorem isFiniteMeasure_occupationMeasure (hd : 1 ≤ d) {W : Set (Euc d)} (hW : IsOpen W)
    (hb : Bornology.IsBounded W) (x : Euc d) : IsFiniteMeasure (occupationMeasure W x) :=
  ⟨by
    rw [occupationMeasure_univ hW]
    exact (lintegral_pathExitTime_ne_top hd hb x).lt_top⟩

/-- The real form of `lintegral_occupationMeasure`, for continuous bounded `h ≥ 0`. -/
theorem integral_occupationMeasure (hd : 1 ≤ d) {W : Set (Euc d)} (hW : IsOpen W)
    (hb : Bornology.IsBounded W) {h : Euc d → ℝ} (hc : Continuous h) (hnn : ∀ y, 0 ≤ h y) {C : ℝ}
    (hC : ∀ y, h y ≤ C) (x : Euc d) :
    ∫ y, h y ∂occupationMeasure W x =
      ∫ ω, timeIntegral (fun u => h (startAt x ω u)) (pathExitTime W (startAt x ω)).toNNReal
        ∂euclideanWienerLaw d := by
  have hC0 : 0 ≤ C := (hnn 0).trans (hC 0)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hc.aestronglyMeasurable,
    lintegral_occupationMeasure hW x hc.measurable.ennreal_ofReal,
    brownianLIntegral_occupationIntegral_ofReal hd hW hb hc hnn hC x, ENNReal.toReal_ofReal]
  exact integral_nonneg fun ω => intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => hnn _

end ParameterizedWalk
