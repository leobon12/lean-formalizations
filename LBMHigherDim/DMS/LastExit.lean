import LBMHigherDim.DMS.Downcross

/-!
# The path after a last exit is a conditioned Brownian motion with drift (block DMS)

Blueprint L5B, Lemma L5B.7(b),(c). Under the real Wiener law, with `X_u = w_u − κu`, `ρ` the last exit from `[y, ∞)` and
`ĝ = inf{u ≥ ρ : X_u ≤ y − ε}` (`ghat`), the increments `Ŷ = (X_{ĝ+v} − X_ĝ)_v` are independent of every history functional
that agrees, on the event of the `k`-th last downcrossing, with an `𝓕_{D_k}`-measurable one, and have the law of
`(B_v − κv)_v` conditioned to stay below `ε`. The proof sums the strong Markov property at the stopping times `D_k`
(`lintegral_strongMarkov`) over the a.s. partition `{N = k}` of `{R_0 < ∞}` (`exists_last`, `last_unique`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open BouRabeeGwynne

/-! ### Stopped paths and the strong Markov property in integral form -/

/-- `s ↦ (s ∧ T)` as a time (`s` if `T = ∞`). -/
noncomputable def stopTime (T : ℝ≥0∞) (s : ℝ≥0) : ℝ≥0 := (min (s : ℝ≥0∞) T).toNNReal

theorem stopTime_coe (T s : ℝ≥0) : stopTime T s = min s T := by
  rw [stopTime, ← ENNReal.coe_min, ENNReal.toNNReal_coe]

theorem stopTime_top (s : ℝ≥0) : stopTime ⊤ s = s := by simp [stopTime]

theorem continuous_stopTime (T : ℝ≥0∞) : Continuous (stopTime T) := by
  induction T using ENNReal.recTopCoe with
  | top =>
    have e : stopTime ⊤ = id := funext stopTime_top
    rw [e]; exact continuous_id
  | coe T =>
    have e : stopTime (T : ℝ≥0∞) = fun s => min s T := funext (stopTime_coe T)
    rw [e]; exact continuous_id.min continuous_const

/-- The path stopped at `T`: `w(· ∧ T)`. -/
noncomputable def stopR (T : ℝ≥0∞) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := w.comp ⟨stopTime T, continuous_stopTime T⟩

@[simp] theorem stopR_apply (T : ℝ≥0∞) (w : C(ℝ≥0, ℝ)) (s : ℝ≥0) : stopR T w s = w (stopTime T s) := rfl

theorem isStronglyProgressive_realFilt :
    IsStronglyProgressive realFilt (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) := by
  have hadapt : StronglyAdapted realFilt (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) := fun t =>
    (measurable_eval_realFilt le_rfl).stronglyMeasurable
  exact hadapt.isStronglyProgressive_of_continuous fun w => w.continuous

/-- `ContinuousMap.measurable_iff_eval` for an arbitrary σ-algebra on the source. -/
theorem measurable_cmap_of_eval {Z : Type*} {m : MeasurableSpace Z} {g : Z → C(ℝ≥0, ℝ)}
    (h : ∀ s, Measurable[m] fun z => g z s) : Measurable[m] g :=
  ContinuousMap.measurable_iff_eval.2 h

/-- The stopped path is `𝓕_T`-measurable (blueprint L5B, Lemma L5B.5(c)). -/
theorem measurable_stopR {T : C(ℝ≥0, ℝ) → ℝ≥0∞} (hT : IsStoppingTime realFilt T) :
    Measurable[hT.measurableSpace] fun w => stopR (T w) w := by
  refine measurable_cmap_of_eval (m := hT.measurableSpace) fun s => ?_
  have hmin := hT.min_const s
  have h1 := measurable_stoppedValue isStronglyProgressive_realFilt hmin
  have e : (fun w => stopR (T w) w s) =
      stoppedValue (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) fun w => min (T w) (s : ℝ≥0∞) := by
    funext w
    have hne : min (T w) (s : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    simp only [stopR_apply, stopTime, stoppedValue, min_comm (s : ℝ≥0∞) (T w)]
    exact congrArg w (untopA_eq_toNNReal hne).symm
  rw [e]
  exact h1.mono (IsStoppingTime.measurableSpace_mono hmin hT fun _ => min_le_left _ _) le_rfl

theorem measurable_stopR_uncurry : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => stopR p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have hev : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 := continuous_eval.measurable
  have ht : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => stopTime p.1 s :=
    ENNReal.measurable_toNNReal.comp (measurable_const.min measurable_fst)
  exact hev.comp (measurable_snd.prodMk ht)

/-- **The strong Markov property, integral form**: for an `𝓕_T`-measurable `A ≥ 0` and Borel `c ≥ 0`,
`E[A c(ϑ⁰_T w); T < ∞] = E[A; T < ∞] · E[c]`. -/
theorem lintegral_strongMarkov {T : C(ℝ≥0, ℝ) → ℝ≥0∞} (hT : IsStoppingTime realFilt T) {A : C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hA : Measurable[hT.measurableSpace] A) {c : C(ℝ≥0, ℝ) → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ w in {w | T w < ⊤}, A w * c (realShift (T w).toNNReal w) ∂realWienerLaw =
      (∫⁻ w in {w | T w < ⊤}, A w ∂realWienerLaw) * ∫⁻ w, c w ∂realWienerLaw := by
  have hmA : Measurable A := hA.mono hT.measurableSpace_le le_rfl
  have hjoint := realWiener_map_hist_shift hT hA
  have hF : Measurable fun w => (A w, realShift (T w).toNNReal w) :=
    hmA.prodMk (measurable_realShift_toNNReal hT.measurable')
  have hG : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => p.1 * c p.2 := measurable_fst.mul (hc.comp measurable_snd)
  have h1 : ∫⁻ w in {w | T w < ⊤}, A w * c (realShift (T w).toNNReal w) ∂realWienerLaw =
      ∫⁻ p, p.1 * c p.2 ∂((realWienerLaw.restrict {w | T w < ⊤}).map fun w => (A w, realShift (T w).toNNReal w)) :=
    (lintegral_map hG hF).symm
  have h2 := lintegral_prod_mul (μ := (realWienerLaw.restrict {w | T w < ⊤}).map A) (ν := realWienerLaw)
    (f := fun x : ℝ≥0∞ => x) measurable_id.aemeasurable hc.aemeasurable
  rw [h1, hjoint, h2]
  congr 1
  exact lintegral_map measurable_id hmA

/-! ### The downcrossing decomposition -/

/-- `𝒰_ε = {f : f(v) < ε for every v}`. -/
def belowPaths (ε : ℝ) : Set C(ℝ≥0, ℝ) := {f | ∀ v, f v < ε}

theorem measurableSet_belowPaths (ε : ℝ) : MeasurableSet (belowPaths ε) := by
  have h : belowPaths ε = ⋂ n : ℕ, {f : C(ℝ≥0, ℝ) | MapsTo f (Icc 0 (n : ℝ≥0)) (Iio ε)} := by
    ext f
    simp only [belowPaths, mem_ofPred_eq, mem_iInter, MapsTo, mem_Icc, mem_Iio]
    constructor
    · intro hf n t _; exact hf t
    · intro hf t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact hf n ⟨zero_le, hn⟩
  rw [h]
  exact MeasurableSet.iInter fun n => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio).measurableSet

variable {κ y ε : ℝ}

/-- `ĝ = inf{u ≥ ρ : X_u ≤ y − ε}`, the first passage at `y − ε` after the last exit `ρ` from `[y, ∞)`. -/
noncomputable def ghat (κ y ε : ℝ) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  hitLeAfter (drPath κ) (y - ε) (fun w => (lastExit κ y w : ℝ≥0∞)) w

/-- `Ŷ = (X_{ĝ+v} − X_ĝ)_v`. -/
noncomputable def postY (κ y ε : ℝ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  drPath κ (realShift (ghat κ y ε w).toNNReal w)

/-- On the event of the `k`-th last downcrossing, `ĝ = D_k` (blueprint L5B, Lemma L5B.7(a)). -/
theorem ghat_eq_downT (hε : 0 < ε) {k : ℕ} {w : C(ℝ≥0, ℝ)}
    (hk : downT κ y ε k w ≠ ⊤ ∧ upT κ y ε (k + 1) w = ⊤) : ghat κ y ε w = downT κ y ε k w := by
  obtain ⟨-, hρD, -, -, hgt⟩ := lastExit_spec hε hk
  have hD := hk.1
  have hXD := drPath_downT_eq hε hD
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · rw [← ENNReal.coe_toNNReal hD]
    exact hitLeAfter_le (V := drPath κ) (S := fun w => (lastExit κ y w : ℝ≥0∞)) (by exact_mod_cast hρD.le)
      hXD.le
  · have hne : ghat κ y ε w ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨h1, h2⟩ := hitLeAfter_spec (V := drPath κ) (S := fun w => (lastExit κ y w : ℝ≥0∞)) hne
    have h1' : lastExit κ y w ≤ (ghat κ y ε w).toNNReal := by exact_mod_cast h1
    have h3 : (ghat κ y ε w).toNNReal < (downT κ y ε k w).toNNReal := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hne, ENNReal.coe_toNNReal hD]; exact hlt
    have := hgt _ h1' h3
    exact absurd h2 (not_le.2 this)

theorem postY_eq (hε : 0 < ε) {k : ℕ} {w : C(ℝ≥0, ℝ)} (hk : downT κ y ε k w ≠ ⊤ ∧ upT κ y ε (k + 1) w = ⊤) :
    postY κ y ε w = drPath κ (realShift (downT κ y ε k w).toNNReal w) := by
  rw [postY, ghat_eq_downT hε hk]

/-- **The downcrossing decomposition** (blueprint L5B, Lemma L5B.7(b)): if `A` agrees on `{N = k}` with an
`𝓕_{D_k}`-measurable `A'_k`, then `E[A b(Ŷ); R_0 < ∞] = (Σ_k E[A'_k; D_k < ∞]) · E[b(X); X ∈ 𝒰_ε]`. -/
theorem lintegral_postY_decomp (hε : 0 < ε) {A : C(ℝ≥0, ℝ) → ℝ≥0∞} {A' : ℕ → C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hA' : ∀ k, Measurable[(isStoppingTime_downT κ y ε k).measurableSpace] (A' k))
    (hAA : ∀ k w, downT κ y ε k w ≠ ⊤ → upT κ y ε (k + 1) w = ⊤ → A w = A' k w)
    (hX : ∀ᵐ w ∂realWienerLaw, Tendsto (drPath κ w) atTop atBot)
    {b : C(ℝ≥0, ℝ) → ℝ≥0∞} (hb : Measurable b) :
    ∫⁻ w in {w | upT κ y ε 0 w ≠ ⊤}, A w * b (postY κ y ε w) ∂realWienerLaw =
      (∑' k, ∫⁻ w in {w | downT κ y ε k w < ⊤}, A' k w ∂realWienerLaw) *
        ∫⁻ f in belowPaths ε, b f ∂(realWienerLaw.map (drPath κ)) := by
  set W := realWienerLaw
  set Y : ℕ → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun k w => drPath κ (realShift (downT κ y ε k w).toNNReal w) with hY
  set term : ℕ → C(ℝ≥0, ℝ) → ℝ≥0∞ := fun k => {w | downT κ y ε k w < ⊤}.indicator
    fun w => A' k w * (belowPaths ε).indicator b (Y k w) with hterm
  have hDm : ∀ k, Measurable (downT κ y ε k) := fun k => (isStoppingTime_downT κ y ε k).measurable'
  have hYm : ∀ k, Measurable (Y k) := fun k =>
    (measurable_drPath κ).comp (measurable_realShift_toNNReal (hDm k))
  have hA'm : ∀ k, Measurable (A' k) := fun k =>
    (hA' k).mono (isStoppingTime_downT κ y ε k).measurableSpace_le le_rfl
  have hc : Measurable ((belowPaths ε).indicator b) := hb.indicator (measurableSet_belowPaths ε)
  have hsetD : ∀ k, MeasurableSet {w | downT κ y ε k w < ⊤} := fun k => measurableSet_lt (hDm k) measurable_const
  have hE : MeasurableSet {w | upT κ y ε 0 w ≠ ⊤} :=
    (measurableSet_eq_fun ((isStoppingTime_upT κ y ε 0).measurable') measurable_const).compl
  -- Step 1: the a.s. decomposition
  have hdec : ∀ᵐ w ∂W, {w | upT κ y ε 0 w ≠ ⊤}.indicator (fun w => A w * b (postY κ y ε w)) w =
      ∑' k, term k w := by
    filter_upwards [hX] with w hw
    by_cases h0 : upT κ y ε 0 w = ⊤
    · have hzero : ∀ k, term k w = 0 := by
        intro k
        have : ¬ downT κ y ε k w < ⊤ := fun hlt =>
          (upT_ne_top_of_downT k hlt.ne) (top_le_iff.1 (h0 ▸ upT_mono (Nat.zero_le k)))
        simp [hterm, this]
      simp [h0, hzero]
    · obtain ⟨k, hk⟩ := exists_last hε hw h0
      have hzero : ∀ j, j ≠ k → term j w = 0 := by
        intro j hj
        by_cases hDj : downT κ y ε j w < ⊤
        · have hYj : Y j w ∉ belowPaths ε := fun hmem =>
            hj (last_unique ⟨hDj.ne, (upT_succ_eq_top_iff hε hDj.ne).2 hmem⟩ hk)
          simp [hterm, hDj, hYj]
        · simp [hterm, hDj]
      rw [tsum_eq_single k hzero]
      have hYk : Y k w ∈ belowPaths ε := (upT_succ_eq_top_iff hε hk.1).1 hk.2
      have hDk : downT κ y ε k w < ⊤ := lt_top_iff_ne_top.2 hk.1
      simp only [hterm, indicator_of_mem (show w ∈ {w | upT κ y ε 0 w ≠ ⊤} from h0),
        indicator_of_mem (show w ∈ {w | downT κ y ε k w < ⊤} from hDk), indicator_of_mem hYk]
      rw [hAA k w hk.1 hk.2, postY_eq hε hk]
  -- Step 2: integrate term by term
  have htm : ∀ k, Measurable (term k) := fun k =>
    Measurable.indicator ((hA'm k).mul (hc.comp (hYm k))) (hsetD k)
  rw [← lintegral_indicator hE, lintegral_congr_ae hdec, lintegral_tsum fun k => (htm k).aemeasurable]
  -- Step 3: the strong Markov property at each `D_k`
  have hstep : ∀ k, ∫⁻ w, term k w ∂W =
      (∫⁻ w in {w | downT κ y ε k w < ⊤}, A' k w ∂W) * ∫⁻ f in belowPaths ε, b f ∂(W.map (drPath κ)) := by
    intro k
    rw [lintegral_indicator (hsetD k)]
    have h := lintegral_strongMarkov (isStoppingTime_downT κ y ε k) (hA' k)
      (hc.comp (measurable_drPath κ))
    simp only [Function.comp_apply] at h
    rw [h, ← lintegral_indicator (measurableSet_belowPaths ε), lintegral_map hc (measurable_drPath κ)]
  simp_rw [hstep]
  exact ENNReal.tsum_mul_right

/-- **Lemma L5B.7(b)** (blueprint L5B), conditioned form: `E[A b(Ŷ); R_0 < ∞] = E[A; R_0 < ∞] · E[b(Y) | Y ∈ 𝒰_ε]`,
`Y = (B_v − κv)_v`. -/
theorem lintegral_postY (hε : 0 < ε) {A : C(ℝ≥0, ℝ) → ℝ≥0∞} {A' : ℕ → C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hA' : ∀ k, Measurable[(isStoppingTime_downT κ y ε k).measurableSpace] (A' k))
    (hAA : ∀ k w, downT κ y ε k w ≠ ⊤ → upT κ y ε (k + 1) w = ⊤ → A w = A' k w)
    (hX : ∀ᵐ w ∂realWienerLaw, Tendsto (drPath κ w) atTop atBot)
    (hp : realWienerLaw.map (drPath κ) (belowPaths ε) ≠ 0)
    {b : C(ℝ≥0, ℝ) → ℝ≥0∞} (hb : Measurable b) :
    ∫⁻ w in {w | upT κ y ε 0 w ≠ ⊤}, A w * b (postY κ y ε w) ∂realWienerLaw =
      (∫⁻ w in {w | upT κ y ε 0 w ≠ ⊤}, A w ∂realWienerLaw) *
        ∫⁻ f, b f ∂ProbabilityTheory.cond (realWienerLaw.map (drPath κ)) (belowPaths ε) := by
  set M := realWienerLaw.map (drPath κ)
  have : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff (measurable_drPath κ).aemeasurable).2 inferInstance
  have h1 := lintegral_postY_decomp hε hA' hAA hX hb
  have h2 := lintegral_postY_decomp hε hA' hAA hX (b := fun _ => 1) measurable_const
  simp only [mul_one, setLIntegral_const, one_mul] at h2
  rw [h1, h2, ProbabilityTheory.cond, lintegral_smul_measure, mul_assoc, smul_eq_mul, ← mul_assoc (M _),
    ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_mul]

end DMS
end LBMHigherDim
