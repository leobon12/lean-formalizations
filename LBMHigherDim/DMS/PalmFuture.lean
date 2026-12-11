import LBMHigherDim.DMS.TwoSided

/-!
# The future of the record–Palm law is a Brownian motion independent of the past (block DMS)

Blueprint L5B, Lemmas L5B.10 and L5B.12. With `ω = twoSidedPath (w₁, w₂)` (`w₁` the future, `w₂` the reversed past), the first
passage `σ_y(ω)` lies in `(0, 1]` iff the past stays above `−y` and the one-sided first passage `T_y(w₁)` of `w₁ − κ·` at `−y`
is at most `1` (`firstPassage_tsp_mem_iff`); then `θ_σ ω` has future `ϑ⁰_T w₁` and reversed past a measurable function of
`(T, w₁(· ∧ T), w₂)` (`glueBack`). The strong Markov property at `T`, for each fixed `(y, w₂)`, gives
`P⋆(ω|_{[0,∞)} ∈ A, Z ∈ B) = W(A) P⋆(Z ∈ B)` (`palm_fwd_indep`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim
namespace DMS

open GMCTilings GMCTilings.Cone BouRabeeGwynne

/-- `ω|_{[0,∞)}`. -/
def fwdPath (ω : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t => ω t, by fun_prop⟩

/-- `Z^ω_s = ω(−s) + κs`, the reversed past with the drift restored (blueprint L5B, Proposition L5B.13). -/
def zPath (κ : ℝ) (ω : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun s => ω (-(s : ℝ)) + κ * s, by fun_prop⟩

@[simp] theorem fwdPath_apply (ω : C(ℝ, ℝ)) (t : ℝ≥0) : fwdPath ω t = ω t := rfl
@[simp] theorem zPath_apply (κ : ℝ) (ω : C(ℝ, ℝ)) (s : ℝ≥0) : zPath κ ω s = ω (-(s : ℝ)) + κ * s := rfl

theorem measurable_fwdPath : Measurable fwdPath :=
  ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (t : ℝ)

theorem measurable_zPath (κ : ℝ) : Measurable (zPath κ) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (ContinuousMap.measurable_eval _).add measurable_const

/-- `s ↦ f(u − s) + w₂(s − u) − f(u) + κs`: the reversed past of `θ_u (twoSidedPath (w₁, w₂))` with the drift restored,
for `f = w₁(· ∧ u)`. -/
def glueBack (κ : ℝ) (u : ℝ≥0) (f w₂ : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun s => f (u - s) + w₂ (s - u) - f u + κ * s, by
    have h1 : Continuous fun s : ℝ≥0 => u - s := continuous_const.sub continuous_id
    have h2 : Continuous fun s : ℝ≥0 => s - u := continuous_id.sub continuous_const
    exact (((f.continuous.comp h1).add (w₂.continuous.comp h2)).sub continuous_const).add
      (continuous_const.mul NNReal.continuous_coe)⟩

theorem measurable_glueBack (κ : ℝ) (w₂ : C(ℝ≥0, ℝ)) :
    Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => glueBack κ p.1.toNNReal p.2 w₂ := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have hev : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 := continuous_eval.measurable
  have hu : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => p.1.toNNReal := ENNReal.measurable_toNNReal.comp measurable_fst
  have h1 : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => p.2 (p.1.toNNReal - s) :=
    hev.comp (measurable_snd.prodMk (hu.sub measurable_const))
  have h2 : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => w₂ (s - p.1.toNNReal) :=
    (w₂.continuous.measurable).comp (measurable_const.sub hu)
  have h3 : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => p.2 p.1.toNNReal := hev.comp (measurable_snd.prodMk hu)
  exact ((h1.add h2).sub h3).add measurable_const

/-! ### The two-sided path built from `(w₁, w₂)` -/

section Det

variable {w₁ w₂ : C(ℝ≥0, ℝ)}

theorem tsp_of_nonneg (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    GMCTilings.twoSidedPath (w₁, w₂) t = w₁ t.toNNReal := by
  rw [GMCTilings.twoSidedPath_apply, Real.toNNReal_of_nonpos (by linarith : -t ≤ 0)]
  simp [h1, h2]

theorem tsp_coe (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0) (u : ℝ≥0) : GMCTilings.twoSidedPath (w₁, w₂) (u : ℝ) = w₁ u := by
  rw [tsp_of_nonneg h1 h2 (NNReal.coe_nonneg u), Real.toNNReal_coe]

theorem tsp_neg_coe (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0) (s : ℝ≥0) : GMCTilings.twoSidedPath (w₁, w₂) (-(s : ℝ)) = w₂ s := by
  rw [GMCTilings.twoSidedPath_apply, neg_neg, Real.toNNReal_coe, Real.toNNReal_of_nonpos (by simp)]
  simp [h1, h2]

variable {κ y : ℝ}

/-- The first passage of the two-sided path, when the past stays above `−y` and `w₁ − κ·` reaches `−y`. -/
theorem firstPassage_tsp_eq (hκ : 0 < κ) (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0)
    (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂))) (hpast : ∀ s : ℝ≥0, -y < w₂ s + κ * s)
    (hT : hitLeAfter (drPath κ) (-y) (fun _ => 0) w₁ ≠ ⊤) :
    firstPassage κ (GMCTilings.twoSidedPath (w₁, w₂)) y = (hitLeAfter (drPath κ) (-y) (fun _ => 0) w₁).toNNReal := by
  set u := (hitLeAfter (drPath κ) (-y) (fun _ => 0) w₁).toNNReal with hu
  have hy : -y < 0 := by simpa [h2] using hpast 0
  have hXu : drPath κ w₁ u = -y := by
    refine hitLeAfter_eq_of_lt hT ENNReal.zero_ne_top ?_
    simp [h1, hy]
  have hleast : IsLeast {t | GMCTilings.twoSidedPath (w₁, w₂) t - κ * t = -y} (u : ℝ) := by
    refine ⟨?_, fun t ht => ?_⟩
    · show GMCTilings.twoSidedPath (w₁, w₂) (u : ℝ) - κ * u = -y
      rw [tsp_coe h1 h2]; simpa using hXu
    · simp only [mem_ofPred_eq] at ht
      rcases lt_or_ge t 0 with htn | htp
      · have := hpast (-t).toNNReal
        rw [Real.coe_toNNReal _ (by linarith), ← tsp_neg_coe h1 h2, Real.coe_toNNReal _ (by linarith), neg_neg] at this
        linarith
      · by_contra hlt
        have hv : t.toNNReal < u := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ htp]; exact not_le.1 hlt
        have h3 := lt_of_lt_hitLeAfter (V := drPath κ) (S := fun _ => 0) (u := t.toNNReal) bot_le
          (by rw [← ENNReal.coe_toNNReal hT]; exact_mod_cast hv)
        rw [tsp_of_nonneg h1 h2 htp] at ht
        simp only [drPath_apply, Real.coe_toNNReal _ htp] at h3
        linarith
  exact (isLeast_firstPassage hκ hS y).unique hleast

/-- `σ_y(ω) ∈ (0, 1]` iff the past stays above `−y` and `T_y(w₁) ≤ 1`. -/
theorem firstPassage_tsp_mem_iff (hκ : 0 < κ) (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0)
    (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂))) :
    firstPassage κ (GMCTilings.twoSidedPath (w₁, w₂)) y ∈ Ioc 0 1 ↔
      (∀ s : ℝ≥0, -y < w₂ s + κ * s) ∧ hitLeAfter (drPath κ) (-y) (fun _ => 0) w₁ ≤ 1 := by
  constructor
  · rintro ⟨hpos, hle⟩
    refine ⟨fun s => ?_, ?_⟩
    · have := drift_gt_of_lt_firstPassage hκ hS (s := -(s : ℝ)) (by linarith [s.2])
      simpa [drift, tsp_neg_coe h1 h2] using this
    · set σ := firstPassage κ (GMCTilings.twoSidedPath (w₁, w₂)) y
      have hX : GMCTilings.twoSidedPath (w₁, w₂) σ - κ * σ = -y := drift_firstPassage hκ hS y
      have hσ : ((σ.toNNReal : ℝ≥0) : ℝ) = σ := Real.coe_toNNReal _ hpos.le
      refine (hitLeAfter_le (V := drPath κ) (S := fun _ => 0) (u := σ.toNNReal) bot_le ?_).trans ?_
      · have e := tsp_coe h1 h2 σ.toNNReal
        rw [hσ] at e
        simp only [drPath_apply, hσ]
        rw [← e, hX]
      · exact_mod_cast (show σ.toNNReal ≤ 1 by rw [← NNReal.coe_le_coe, hσ]; simpa using hle)
  · rintro ⟨hpast, hT⟩
    have hT' : hitLeAfter (drPath κ) (-y) (fun _ => 0) w₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hT
    rw [firstPassage_tsp_eq hκ h1 h2 hS hpast hT']
    set u := (hitLeAfter (drPath κ) (-y) (fun _ => 0) w₁).toNNReal
    have hy : -y < 0 := by simpa [h2] using hpast 0
    have hXu : drPath κ w₁ u = -y := hitLeAfter_eq_of_lt hT' ENNReal.zero_ne_top (by simp [h1, hy])
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne u.2 fun h0 => ?_
      have : u = 0 := by exact_mod_cast h0.symm
      rw [this] at hXu
      simp [h1] at hXu
      linarith
    · have : u ≤ 1 := by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hT']; exact_mod_cast hT
      exact_mod_cast this

theorem fwdPath_pathShift_tsp (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0) (u : ℝ≥0) :
    fwdPath (pathShift u (GMCTilings.twoSidedPath (w₁, w₂))) = realShift u w₁ := by
  ext t
  simp only [fwdPath_apply, pathShift_apply, realShift_apply]
  rw [← NNReal.coe_add, tsp_coe h1 h2, tsp_coe h1 h2]

theorem zPath_pathShift_tsp (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0) (u : ℝ≥0) :
    zPath κ (pathShift u (GMCTilings.twoSidedPath (w₁, w₂))) = glueBack κ u (stopR u w₁) w₂ := by
  ext s
  simp only [zPath_apply, pathShift_apply, glueBack, ContinuousMap.coe_mk, stopR_apply, stopTime_coe,
    min_self]
  rw [tsp_coe h1 h2]
  rcases le_total s u with hsu | hus
  · have e : (u : ℝ) + -(s : ℝ) = ((u - s : ℝ≥0) : ℝ) := by rw [NNReal.coe_sub hsu]; ring
    rw [e, tsp_coe h1 h2, tsub_eq_zero_of_le hsu, h2, min_eq_left tsub_le_self]
    ring
  · have e : (u : ℝ) + -(s : ℝ) = -((s - u : ℝ≥0) : ℝ) := by rw [NNReal.coe_sub hus]; ring
    rw [e, tsp_neg_coe h1 h2, tsub_eq_zero_of_le hus, min_eq_left (zero_le : (0 : ℝ≥0) ≤ u), h1]
    ring

end Det

/-! ### The level form of the Palm law (Lemma L5B.10) -/

/-- `P⋆ = palmLaw W₂ κ`. -/
noncomputable abbrev palmStar (κ : ℝ) : Measure C(ℝ, ℝ) := palmLaw twoSidedWienerLaw κ

/-- **Lemma L5B.10** (blueprint L5B), set form with a general window: `κ P⋆(S) |A| = ∫∫∫ 1{(y, ω) ∈ E_A(S)} dW(w₁) dW(w₂) dy`,
`ω = twoSidedPath (w₁, w₂)`, `E_A(S) = {σ_y(ω) ∈ A, θ_{σ_y} ω ∈ S}` (GMCTilings' `palmEvent`). -/
theorem palm_level {κ : ℝ} (hκ : 0 < κ) {A : Set ℝ} (hA : MeasurableSet A) {S : Set C(ℝ, ℝ)} (hS : MeasurableSet S) :
    ENNReal.ofReal κ * palmStar κ S * volume A =
      ∫⁻ y, ∫⁻ w₂, ∫⁻ w₁, (palmEvent κ A S).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞) (y, GMCTilings.twoSidedPath (w₁, w₂))
        ∂realWienerLaw ∂realWienerLaw := by
  have hE := measurableSet_palmEvent hκ hA hS
  rw [← (recordLaw_twoSidedWienerLaw hκ).lintegral_palmMass hA hS]
  have h1 : ∀ ω, palmMass κ A S ω = ∫⁻ y, (palmEvent κ A S).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞) (y, ω) := fun ω => by
    rw [palmMass, ← lintegral_indicator_one (measurable_prodMk_right hE)]
    rfl
  simp_rw [h1]
  have hm : Measurable (Function.uncurry fun (ω : C(ℝ, ℝ)) (y : ℝ) => (palmEvent κ A S).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞) (y, ω)) :=
    (measurable_one.indicator hE).comp measurable_swap
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  exact lintegral_twoSidedWienerLaw ((measurable_one.indicator hE).comp measurable_prodMk_left)

/-! ### The strong Markov property at the first passage (Lemma L5B.12) -/

/-- `T_y(w₁) = inf{u : w₁(u) − κu ≤ −y}`. -/
noncomputable def passT (κ y : ℝ) : C(ℝ≥0, ℝ) → ℝ≥0∞ := hitLeAfter (drPath κ) (-y) fun _ => 0

theorem isStoppingTime_passT (κ y : ℝ) : IsStoppingTime realFilt (passT κ y) :=
  isStoppingTime_hitLeAfter (isAdaptedPath_drPath κ) _ (isStoppingTime_const realFilt 0)

open Classical in
/-- The `𝓕_T`-measurable germ: past above `−y`, `T ≤ 1`, reversed past in `B`. -/
noncomputable def futGerm (κ y : ℝ) (B : Set C(ℝ≥0, ℝ)) (w₂ w₁ : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  (if ∀ s : ℝ≥0, -y < w₂ s + κ * s then 1 else 0) * {w | passT κ y w ≤ 1}.indicator 1 w₁ *
    B.indicator 1 (glueBack κ (passT κ y w₁).toNNReal (stopR (passT κ y w₁) w₁) w₂)

theorem measurable_indicator_one_of {α : Type*} {m : MeasurableSpace α} {s : Set α} (hs : MeasurableSet[m] s) :
    Measurable[m] (s.indicator (1 : α → ℝ≥0∞)) :=
  measurable_one.indicator hs

theorem measurable_futGerm (κ y : ℝ) {B : Set C(ℝ≥0, ℝ)} (hB : MeasurableSet B) (w₂ : C(ℝ≥0, ℝ)) :
    Measurable[(isStoppingTime_passT κ y).measurableSpace] (futGerm κ y B w₂) := by
  have hT := isStoppingTime_passT κ y
  have hTm : Measurable[hT.measurableSpace] (passT κ y) := hT.measurable
  have hpair : Measurable[hT.measurableSpace] fun w => (passT κ y w, stopR (passT κ y w) w) :=
    hTm.prodMk (measurable_stopR hT)
  have h3 : Measurable[hT.measurableSpace] fun w =>
      B.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) (glueBack κ (passT κ y w).toNNReal (stopR (passT κ y w) w) w₂) :=
    ((measurable_one.indicator hB).comp (measurable_glueBack κ w₂)).comp hpair
  have hset : MeasurableSet[hT.measurableSpace] {w | passT κ y w ≤ 1} := by
    have h := hT.measurableSet_le' (1 : ℝ≥0)
    have e : {w | passT κ y w ≤ 1} = {w | passT κ y w ≤ ((1 : ℝ≥0) : ℝ≥0∞)} := by simp
    rw [e]; exact h
  have h2 := measurable_indicator_one_of hset
  exact (measurable_const.mul h2).mul h3

theorem mem_palmEvent_tsp_iff {κ y : ℝ} (hκ : 0 < κ) {w₁ w₂ : C(ℝ≥0, ℝ)} (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0)
    (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂))) {A B : Set C(ℝ≥0, ℝ)} :
    (y, GMCTilings.twoSidedPath (w₁, w₂)) ∈ palmEvent κ (Ioc 0 1) {ω | fwdPath ω ∈ A ∧ zPath κ ω ∈ B} ↔
      ((∀ s : ℝ≥0, -y < w₂ s + κ * s) ∧ passT κ y w₁ ≤ 1) ∧
        realShift (passT κ y w₁).toNNReal w₁ ∈ A ∧
          glueBack κ (passT κ y w₁).toNNReal (stopR (passT κ y w₁) w₁) w₂ ∈ B := by
  have hiff := firstPassage_tsp_mem_iff (y := y) hκ h1 h2 hS
  show fpM κ (y, _) ∈ Ioc 0 1 ∧ recenterM κ (y, _) ∈ {ω | fwdPath ω ∈ A ∧ zPath κ ω ∈ B} ↔ _
  rw [fpM_of_sublinear hS, recenterM_of_sublinear hS, hiff]
  refine and_congr_right fun hc => ?_
  have hT : passT κ y w₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc.2
  have hσ := firstPassage_tsp_eq hκ h1 h2 hS hc.1 hT
  have hTu : passT κ y w₁ = ((passT κ y w₁).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hT).symm
  have hrec : recenter κ y (GMCTilings.twoSidedPath (w₁, w₂)) =
      pathShift ((passT κ y w₁).toNNReal : ℝ) (GMCTilings.twoSidedPath (w₁, w₂)) := by
    rw [recenter]; exact congrArg (fun t => pathShift t _) hσ
  rw [hrec]
  show fwdPath _ ∈ A ∧ zPath κ _ ∈ B ↔ _
  rw [fwdPath_pathShift_tsp h1 h2, zPath_pathShift_tsp h1 h2, ← hTu]

/-- The pointwise identity behind Lemma L5B.12: the Palm event in terms of `T_y(w₁)` and the germ. -/
theorem palmEvent_indicator_eq {κ y : ℝ} (hκ : 0 < κ) {w₁ w₂ : C(ℝ≥0, ℝ)} (h1 : w₁ 0 = 0) (h2 : w₂ 0 = 0)
    (hS : IsSublinear (GMCTilings.twoSidedPath (w₁, w₂))) {A B : Set C(ℝ≥0, ℝ)} :
    (palmEvent κ (Ioc 0 1) {ω | fwdPath ω ∈ A ∧ zPath κ ω ∈ B}).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞)
        (y, GMCTilings.twoSidedPath (w₁, w₂)) =
      {w | passT κ y w < ⊤}.indicator
        (fun w => futGerm κ y B w₂ w * A.indicator 1 (realShift (passT κ y w).toNNReal w)) w₁ := by
  have hm := mem_palmEvent_tsp_iff (y := y) (A := A) (B := B) hκ h1 h2 hS
  by_cases hc : (∀ s : ℝ≥0, -y < w₂ s + κ * s) ∧ passT κ y w₁ ≤ 1
  · have hT : passT κ y w₁ < ⊤ := lt_of_le_of_lt hc.2 ENNReal.one_lt_top
    rw [Set.indicator_of_mem (show w₁ ∈ {w | passT κ y w < ⊤} from hT)]
    simp only [futGerm, hc.1, hc.2, mem_ofPred_eq, Set.indicator_of_mem, Pi.one_apply]
    by_cases hA' : realShift (passT κ y w₁).toNNReal w₁ ∈ A <;>
      by_cases hB' : glueBack κ (passT κ y w₁).toNNReal (stopR (passT κ y w₁) w₁) w₂ ∈ B <;>
        simp [hm, hc, hA', hB']
  · rw [Set.indicator_of_notMem (fun h => hc (hm.1 h).1)]
    by_cases hT : passT κ y w₁ < ⊤
    · rw [Set.indicator_of_mem (show w₁ ∈ {w | passT κ y w < ⊤} from hT)]
      rw [not_and_or] at hc
      rcases hc with hc | hc <;> simp [futGerm, hc]
    · rw [Set.indicator_of_notMem (show w₁ ∉ {w | passT κ y w < ⊤} from hT)]

/-- For fixed `(y, w₂)`: the strong Markov property at `T_y` (Lemma L5B.5(b)). -/
theorem lintegral_w₁_palmEvent {κ : ℝ} (hκ : 0 < κ) (y : ℝ) {w₂ : C(ℝ≥0, ℝ)} (h2 : w₂ 0 = 0)
    (hsub : ∀ᵐ w₁ ∂realWienerLaw, IsSublinear (GMCTilings.twoSidedPath (w₁, w₂)))
    {A B : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ w₁, (palmEvent κ (Ioc 0 1) {ω | fwdPath ω ∈ A ∧ zPath κ ω ∈ B}).indicator (1 : ℝ × C(ℝ, ℝ) → ℝ≥0∞)
        (y, GMCTilings.twoSidedPath (w₁, w₂)) ∂realWienerLaw =
      (∫⁻ w₁ in {w | passT κ y w < ⊤}, futGerm κ y B w₂ w₁ ∂realWienerLaw) * realWienerLaw A := by
  have hT := isStoppingTime_passT κ y
  have hTm : Measurable (passT κ y) := hT.measurable'
  have hset : MeasurableSet {w : C(ℝ≥0, ℝ) | passT κ y w < ⊤} := measurableSet_lt hTm measurable_const
  rw [lintegral_congr_ae (by
    filter_upwards [ae_realWiener_zero, hsub] with w₁ h1 hS
    exact palmEvent_indicator_eq hκ h1 h2 hS), lintegral_indicator hset]
  have h := lintegral_strongMarkov hT (measurable_futGerm κ y hB w₂) (measurable_one.indicator hA)
  rw [h, lintegral_indicator_one hA]

theorem measurableSet_fwd_zPath (κ : ℝ) {A B : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {ω : C(ℝ, ℝ) | fwdPath ω ∈ A ∧ zPath κ ω ∈ B} :=
  (measurable_fwdPath hA).inter (measurable_zPath κ hB)

/-- `W`-a.s. in `w₂`: `w₂(0) = 0` and `twoSidedPath (w₁, w₂)` is `W`-a.s. sublinear in `w₁`. -/
theorem ae_good_w₂ {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ w₂ ∂realWienerLaw, w₂ 0 = 0 ∧ ∀ᵐ w₁ ∂realWienerLaw, IsSublinear (GMCTilings.twoSidedPath (w₁, w₂)) := by
  have hsub := (recordLaw_twoSidedWienerLaw hκ).sublinear
  rw [twoSidedWienerLaw] at hsub
  have hp := ae_of_ae_map GMCTilings.measurable_twoSidedPath.aemeasurable hsub
  have hmeas : MeasurableSet {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) | IsSublinear (GMCTilings.twoSidedPath (p.1, p.2))} :=
    GMCTilings.measurable_twoSidedPath measurableSet_isSublinear
  have h2 := (Measure.ae_ae_comm hmeas).1 (Measure.ae_ae_of_ae_prod hp)
  filter_upwards [ae_realWiener_zero, h2] with w₂ hw₂ hs using ⟨hw₂, hs⟩

/-- **Lemma L5B.12** (blueprint L5B): under `P⋆`, the future `ω|_{[0,∞)}` is a standard Brownian motion independent of the
past; here in the form `P⋆(ω|_{[0,∞)} ∈ A, Z^ω ∈ B) = W(A) P⋆(Z^ω ∈ B)`. -/
theorem palm_fwd_indep {κ : ℝ} (hκ : 0 < κ) {A B : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    palmStar κ {ω | fwdPath ω ∈ A ∧ zPath κ ω ∈ B} = realWienerLaw A * palmStar κ {ω | zPath κ ω ∈ B} := by
  have key : ∀ A' : Set C(ℝ≥0, ℝ), MeasurableSet A' →
      ENNReal.ofReal κ * palmStar κ {ω | fwdPath ω ∈ A' ∧ zPath κ ω ∈ B} =
        (∫⁻ y, ∫⁻ w₂, ∫⁻ w₁ in {w | passT κ y w < ⊤}, futGerm κ y B w₂ w₁ ∂realWienerLaw ∂realWienerLaw) *
          realWienerLaw A' := by
    intro A' hA'
    have h := palm_level hκ (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (measurableSet_fwd_zPath κ hA' hB)
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one] at h
    rw [h, ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_mul_const' _ _ (measure_ne_top _ _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good_w₂ hκ] with w₂ hw₂
    exact lintegral_w₁_palmEvent hκ y hw₂.1 hw₂.2 hA' hB
  have h1 := key A hA
  have h2 := key univ MeasurableSet.univ
  have e : {ω : C(ℝ, ℝ) | fwdPath ω ∈ (univ : Set C(ℝ≥0, ℝ)) ∧ zPath κ ω ∈ B} = {ω | zPath κ ω ∈ B} := by
    ext ω; simp
  rw [e, measure_univ, mul_one] at h2
  have hκ0 : ENNReal.ofReal κ ≠ 0 := by simpa using hκ
  refine (ENNReal.mul_right_inj hκ0 ENNReal.ofReal_ne_top).1 ?_
  rw [h1, ← h2]
  ring

end DMS
end LBMHigherDim
