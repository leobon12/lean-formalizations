import MinkowskiContent.Killed.Defs
import LBMHigherDim.DMS.Hitting
import ConformalDimension.Radial.FreshStartMarkov

/-!
# The reflection formula: the density of Brownian motion killed at `0` (blueprint C, node K1)

Source: [MC] §6.1 ("the driftless reflection formula"), §10; blueprint `blueprint/C.md` §C.K, node **K1**.

Brownian motion is the canonical process `w` under BouRabeeGwynne's Wiener law `realWienerLaw` on `C([0,∞), ℝ)`
(blueprint C §C.K: every statement about "a BM" is a statement about this law, transported). For `y > 0`, `t > 0`:

* `setLIntegral_survSet_eq` (**K1**): `E[f(y + w_t); min_{[0,t]}(y + w) > 0] = ∫_0^∞ f(z) p⁺_t(y,z) dz` for every Borel
  `f ≥ 0`, the survival event being `survSet y 0 t = {w | ∀ u ≤ t, 0 < y + 0·u + w_u}`;
* `map_restrict_survSet_eq`: the same as an identity of measures on `ℝ`.

Proof (blueprint K1, "alternative"): the strong Markov property of the Wiener law at the hitting time
`killTime y = inf{u : w_u ≤ -y}` (LBMHigherDim's `realWiener_map_hist_shift`, stopping time by `isStoppingTime_hitLeAfter`)
and the sign invariance `map_negPath_realWienerLaw` give the reflection identity
`E[g(y + w_t); τ ≤ t] = E[g(-(y + w_t)); τ ≤ t]` (`setLIntegral_killTime_le_reflect`). For `g` supported in `(0,∞)` the
right side is `E g(-(y + w_t)) = ∫ g(z) p_t(z+y) dz`, and `E g(y + w_t) = ∫ g(z) p_t(z-y) dz`; subtract.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

open LBMHigherDim LBMHigherDim.DMS

/-! ### The survival event and the hitting time -/

/-- The survival event of `y + μu + w_u` on `[0, t]`: `{w | ∀ u ≤ t, 0 < y + μu + w_u}`. With `μ = 0` it is the event
`min_{[0,t]}(y + w) > 0` of node K1; with `μ ≠ 0` the event of node K2. -/
def survSet (y μ : ℝ) (t : ℝ≥0) : Set C(ℝ≥0, ℝ) := {w | ∀ u ≤ t, 0 < y + μ * u + w u}

/-- The first time the path is `≤ -y`: `inf{u ≥ 0 : w_u ≤ -y}` (`⊤` if there is none). -/
def killTime (y : ℝ) : C(ℝ≥0, ℝ) → ℝ≥0∞ := hitLeAfter id (-y) fun _ => ((0 : ℝ≥0) : ℝ≥0∞)

theorem isStoppingTime_killTime (y : ℝ) : IsStoppingTime realFilt (killTime y) :=
  isStoppingTime_hitLeAfter (fun _ => measurable_eval_realFilt le_rfl) (-y) (isStoppingTime_const realFilt 0)

theorem measurable_killTime (y : ℝ) : Measurable (killTime y) := (isStoppingTime_killTime y).measurable'

/-- Before the hitting time the path stays above `-y`, and conversely. -/
theorem lt_killTime_iff (y : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    (t : ℝ≥0∞) < killTime y w ↔ ∀ u ≤ t, -y < w u := by
  constructor
  · intro h u hu
    exact lt_of_lt_hitLeAfter (V := id) (S := fun _ => ((0 : ℝ≥0) : ℝ≥0∞)) (by simp)
      (lt_of_le_of_lt (by exact_mod_cast hu) h)
  · intro h
    by_contra hle
    have hle : killTime y w ≤ t := not_lt.1 hle
    have hne : killTime y w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    obtain ⟨-, hv⟩ := hitLeAfter_spec hne
    have hle' : (killTime y w).toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
      exact hle
    exact absurd (h _ hle') (not_lt.2 hv)

theorem survSet_zero_eq (y : ℝ) (t : ℝ≥0) : survSet y 0 t = {w | (t : ℝ≥0∞) < killTime y w} := by
  ext w
  simp only [survSet, mem_ofPred_eq, zero_mul, add_zero, lt_killTime_iff]
  constructor
  · intro h u hu
    linarith [h u hu]
  · intro h u hu
    linarith [h u hu]

/-- The drifted survival event is the driftless one for `w + μ·`. -/
theorem survSet_eq_preimage (y μ : ℝ) (t : ℝ≥0) : survSet y μ t = driftPath μ 0 ⁻¹' survSet y 0 t := by
  ext w
  simp only [survSet, mem_ofPred_eq, mem_preimage, ConformalDimension.Radial.driftPath_apply', zero_mul,
    add_zero, zero_add]
  constructor
  · intro h u hu
    linarith [h u hu]
  · intro h u hu
    linarith [h u hu]

theorem measurableSet_survSet (y μ : ℝ) (t : ℝ≥0) : MeasurableSet (survSet y μ t) := by
  have h0 : MeasurableSet (survSet y 0 t) := by
    rw [survSet_zero_eq]
    exact measurableSet_lt measurable_const (measurable_killTime y)
  rw [survSet_eq_preimage]
  exact ConformalDimension.Radial.measurable_driftPath μ 0 h0

theorem survSet_mono_time (y μ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) : survSet y μ t ⊆ survSet y μ s :=
  fun _ hw u hu => hw u (hu.trans hst)

/-- The path `u ↦ y + μu + w_u`, jointly in `(y, w)`. -/
def startDrift (μ : ℝ) (p : ℝ × C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun u => p.1 + μ * u + p.2 u, by fun_prop⟩

theorem measurable_startDrift (μ : ℝ) : Measurable (startDrift μ) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    (measurable_fst.add_const _).add ((continuous_eval_const u).measurable.comp measurable_snd)

/-- **Joint measurability** of the survival event in the starting point and the path (for freezing arguments). -/
theorem measurableSet_survSet_uncurry (μ : ℝ) (t : ℝ≥0) :
    MeasurableSet {p : ℝ × C(ℝ≥0, ℝ) | p.2 ∈ survSet p.1 μ t} := by
  have e : {p : ℝ × C(ℝ≥0, ℝ) | p.2 ∈ survSet p.1 μ t} = startDrift μ ⁻¹' survSet 0 0 t := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, survSet, startDrift, ContinuousMap.coe_mk, zero_mul, add_zero,
      zero_add]
  rw [e]
  exact measurable_startDrift μ (measurableSet_survSet 0 0 t)

/-- On the survival event the endpoint is positive. -/
theorem pos_of_mem_survSet {y μ : ℝ} {t : ℝ≥0} {w : C(ℝ≥0, ℝ)} (hw : w ∈ survSet y μ t) :
    0 < y + μ * t + w t := hw t le_rfl

/-! ### The reflection identity -/

/-- **Strong Markov + sign invariance at the hitting time**: on `{τ < ∞}`, replacing the post-`τ` increments by their
negatives does not change the law of (`τ`, increments). -/
theorem setLIntegral_killTime_shift_neg (y : ℝ) {Φ : ℝ≥0∞ × C(ℝ≥0, ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w in {w | killTime y w < ⊤}, Φ (killTime y w, realShift (killTime y w).toNNReal w)
        ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ w in {w | killTime y w < ⊤}, Φ (killTime y w, negPath (realShift (killTime y w).toNNReal w))
        ∂BouRabeeGwynne.realWienerLaw := by
  set W := BouRabeeGwynne.realWienerLaw
  set τ := killTime y with hτdef
  have hτ : IsStoppingTime realFilt τ := isStoppingTime_killTime y
  have hτm : Measurable τ := hτ.measurable'
  set A := {w | τ w < ⊤}
  have hpair : Measurable fun w => (τ w, realShift (τ w).toNNReal w) :=
    hτm.prodMk (measurable_realShift_toNNReal hτm)
  have key := realWiener_map_hist_shift hτ (hist := τ) hτ.measurable
  have hΦ' : Measurable fun p : ℝ≥0∞ × C(ℝ≥0, ℝ) => Φ (p.1, negPath p.2) :=
    hΦ.comp (measurable_fst.prodMk (measurable_negPath.comp measurable_snd))
  calc ∫⁻ w in A, Φ (τ w, realShift (τ w).toNNReal w) ∂W
      = ∫⁻ p, Φ p ∂((W.restrict A).map fun w => (τ w, realShift (τ w).toNNReal w)) :=
        (lintegral_map hΦ hpair).symm
    _ = ∫⁻ p, Φ p ∂(((W.restrict A).map τ).prod W) := by rw [key]
    _ = ∫⁻ s, ∫⁻ v, Φ (s, v) ∂W ∂((W.restrict A).map τ) := lintegral_prod _ hΦ.aemeasurable
    _ = ∫⁻ s, ∫⁻ v, Φ (s, negPath v) ∂W ∂((W.restrict A).map τ) := by
        refine lintegral_congr fun s => ?_
        have hs : Measurable fun v => Φ (s, v) := hΦ.comp (measurable_const.prodMk measurable_id)
        calc ∫⁻ v, Φ (s, v) ∂W = ∫⁻ v, Φ (s, v) ∂(W.map negPath) := by rw [map_negPath_realWienerLaw]
          _ = ∫⁻ v, Φ (s, negPath v) ∂W := lintegral_map hs measurable_negPath
    _ = ∫⁻ p, Φ (p.1, negPath p.2) ∂(((W.restrict A).map τ).prod W) :=
        (lintegral_prod _ hΦ'.aemeasurable).symm
    _ = ∫⁻ p, Φ (p.1, negPath p.2) ∂((W.restrict A).map fun w => (τ w, realShift (τ w).toNNReal w)) := by
        rw [key]
    _ = ∫⁻ w in A, Φ (τ w, negPath (realShift (τ w).toNNReal w)) ∂W := lintegral_map hΦ' hpair

/-- At a finite hitting time (and `w₀ = 0`) the path is exactly at `-y`. -/
theorem eval_killTime {y : ℝ} (hy : 0 < y) {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) (hne : killTime y w ≠ ⊤) :
    w (killTime y w).toNNReal = -y := by
  have h := hitLeAfter_eq_of_lt (V := id) (c := -y) (S := fun _ => ((0 : ℝ≥0) : ℝ≥0∞)) (w := w) hne
    ENNReal.coe_ne_top (by simp [h0, hy])
  exact h

/-- On `{τ ≤ t}`, the endpoint `y + w_t` is the post-`τ` increment over `[τ, t]`. -/
theorem realShift_killTime_eq {y : ℝ} (hy : 0 < y) {t : ℝ≥0} {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0)
    (hle : killTime y w ≤ t) :
    realShift (killTime y w).toNNReal w (t - (killTime y w).toNNReal) = y + w t := by
  have hne : killTime y w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hle' : (killTime y w).toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
    exact hle
  rw [realShift_apply, add_tsub_cancel_of_le hle', eval_killTime hy h0 hne]
  ring

/-- **The reflection identity**: `E[g(y + w_t); τ ≤ t] = E[g(-(y + w_t)); τ ≤ t]` (`y > 0`). -/
theorem setLIntegral_killTime_le_reflect {y : ℝ} (hy : 0 < y) (t : ℝ≥0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in {w | killTime y w ≤ t}, g (y + w t) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ w in {w | killTime y w ≤ t}, g (-(y + w t)) ∂BouRabeeGwynne.realWienerLaw := by
  set W := BouRabeeGwynne.realWienerLaw
  set τ := killTime y
  have hτm : Measurable τ := measurable_killTime y
  set A := {w | τ w < ⊤}
  have hA : MeasurableSet A := measurableSet_lt hτm measurable_const
  set B := {w | τ w ≤ t}
  have hB : MeasurableSet B := measurableSet_le hτm measurable_const
  have hBA : B ⊆ A := fun w hw => lt_of_le_of_lt hw ENNReal.coe_lt_top
  -- the functional of (τ, post-τ increments)
  set Φ : ℝ≥0∞ × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p => if p.1 ≤ (t : ℝ≥0∞) then g (p.2 (t - p.1.toNNReal)) else 0
  have hΦ : Measurable Φ := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
    refine hg.comp ?_
    exact ConformalDimension.Radial.measurable_eval_uncurry.comp (measurable_snd.prodMk
      ((continuous_const.sub continuous_id).measurable.comp (ENNReal.measurable_toNNReal.comp measurable_fst)))
  have hconv : ∀ G : ℝ → ℝ, (∀ x, G x = x ∨ G x = -x) → Measurable (fun x => g (G x)) →
      ∫⁻ w in B, g (G (y + w t)) ∂W = ∫⁻ w in A, B.indicator (fun w => g (G (y + w t))) w ∂W := by
    intro G _ _
    rw [setLIntegral_indicator hB, inter_eq_left.2 hBA]
  have h0 : ∀ᵐ w ∂W, w 0 = 0 := ae_realWiener_zero
  have hL : ∫⁻ w in A, B.indicator (fun w => g (y + w t)) w ∂W =
      ∫⁻ w in A, Φ (τ w, realShift (τ w).toNNReal w) ∂W := by
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [h0] with w hw _
    by_cases hwB : w ∈ B
    · have h' : τ w ≤ (t : ℝ≥0∞) := hwB
      rw [indicator_of_mem hwB]
      simp only [Φ, h', ↓reduceIte]
      rw [realShift_killTime_eq hy hw hwB]
    · have h' : ¬ τ w ≤ (t : ℝ≥0∞) := hwB
      rw [indicator_of_notMem hwB]
      simp only [Φ, h', ↓reduceIte]
  have hR : ∫⁻ w in A, B.indicator (fun w => g (-(y + w t))) w ∂W =
      ∫⁻ w in A, Φ (τ w, negPath (realShift (τ w).toNNReal w)) ∂W := by
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [h0] with w hw _
    by_cases hwB : w ∈ B
    · have h' : τ w ≤ (t : ℝ≥0∞) := hwB
      rw [indicator_of_mem hwB]
      simp only [Φ, h', ↓reduceIte, negPath_apply]
      rw [realShift_killTime_eq hy hw hwB]
    · have h' : ¬ τ w ≤ (t : ℝ≥0∞) := hwB
      rw [indicator_of_notMem hwB]
      simp only [Φ, h', ↓reduceIte]
  have e1 := hconv id (fun x => Or.inl rfl) (by simpa using hg)
  have e2 := hconv (fun x => -x) (fun x => Or.inr rfl) (hg.comp measurable_neg)
  simp only [id] at e1
  rw [e1, e2, hL, hR]
  exact setLIntegral_killTime_shift_neg y hΦ

/-! ### Gaussian marginals -/

/-- `E[F(w_t)] = ∫ F(x) p_t(x) dx` under the Wiener law (`t > 0`). -/
theorem lintegral_eval_realWienerLaw {t : ℝ≥0} (ht : 0 < t) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (w t) ∂BouRabeeGwynne.realWienerLaw = ∫⁻ x, ENNReal.ofReal (heatDens t x) * F x := by
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => w t := (continuous_eval_const t).measurable
  rw [← lintegral_map hF hev, (ConformalDimension.Radial.hasLaw_eval_realWienerLaw t).map_eq,
    gaussianReal_of_var_ne_zero _ (ne_of_gt ht),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  congr 2
  simp [gaussianPDFReal, heatDens]

/-- `E[g(y + w_t)] = ∫ g(z) p_t(z-y) dz`. -/
theorem lintegral_add_eval_realWienerLaw {t : ℝ≥0} (ht : 0 < t) (y : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g (y + w t) ∂BouRabeeGwynne.realWienerLaw = ∫⁻ z, ENNReal.ofReal (heatDens t (z - y)) * g z := by
  refine (lintegral_eval_realWienerLaw ht (F := fun x => g (y + x))
    (hg.comp (measurable_const.add measurable_id))).trans ?_
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun z => ENNReal.ofReal (heatDens t (z - y)) * g z) y
  simp only [add_sub_cancel_right] at h
  rw [← h]
  refine lintegral_congr fun x => ?_
  rw [add_comm y x]

/-- `E[g(-(y + w_t))] = ∫ g(z) p_t(z+y) dz`. -/
theorem lintegral_neg_add_eval_realWienerLaw {t : ℝ≥0} (ht : 0 < t) (y : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ w, g (-(y + w t)) ∂BouRabeeGwynne.realWienerLaw = ∫⁻ z, ENNReal.ofReal (heatDens t (z + y)) * g z := by
  refine (lintegral_eval_realWienerLaw ht (F := fun x => g (-(y + x)))
    (hg.comp (measurable_const.add measurable_id).neg)).trans ?_
  have h := lintegral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun x => ENNReal.ofReal (heatDens t x) * g (-(y + x)))
  rw [← h]
  have h2 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun z => ENNReal.ofReal (heatDens t (z + y)) * g z) (-y)
  rw [← h2]
  refine lintegral_congr fun x => ?_
  rw [heatDens_neg, show x + -y + y = x by ring, show -(y + -x) = x + -y by ring]

/-! ### K1 -/

/-- **K1 as an identity of measures**: under the Wiener law, the law of `y + w_t` on the survival event
`min_{[0,t]}(y + w) > 0` is `p⁺_t(y,z) dz` on `(0,∞)` (`y > 0`, `t > 0`). -/
theorem map_restrict_survSet_eq {y : ℝ} (hy : 0 < y) {t : ℝ≥0} (ht : 0 < t) :
    (BouRabeeGwynne.realWienerLaw.restrict (survSet y 0 t)).map (fun w => y + w t) =
      (volume.restrict (Ioi 0)).withDensity fun z => ENNReal.ofReal (killedDens t y z) := by
  set W := BouRabeeGwynne.realWienerLaw
  set S := survSet y 0 t
  have hS : MeasurableSet S := measurableSet_survSet y 0 t
  have hScompl : Sᶜ = {w | killTime y w ≤ t} := by
    ext w; simp [S, survSet_zero_eq]
  have hpos : ∀ w ∈ S, 0 < y + w t := fun w hw => by
    have := pos_of_mem_survSet hw
    simpa using this
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => y + w t := measurable_const.add (continuous_eval_const t).measurable
  ext B hB
  rw [Measure.map_apply hev hB, Measure.restrict_apply (hev hB), withDensity_apply _ hB,
    Measure.restrict_restrict hB]
  set C := B ∩ Ioi (0 : ℝ)
  have hC : MeasurableSet C := hB.inter measurableSet_Ioi
  set g : ℝ → ℝ≥0∞ := C.indicator 1
  have hg : Measurable g := measurable_one.indicator hC
  -- the four integrals
  have hplus : ∫⁻ w, g (y + w t) ∂W = ∫⁻ z in C, ENNReal.ofReal (heatDens t (z - y)) := by
    rw [lintegral_add_eval_realWienerLaw ht y hg, ← lintegral_indicator hC]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ C <;> simp [g, hz]
  have hminus : ∫⁻ w, g (-(y + w t)) ∂W = ∫⁻ z in C, ENNReal.ofReal (heatDens t (z + y)) := by
    rw [lintegral_neg_add_eval_realWienerLaw ht y hg, ← lintegral_indicator hC]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ C <;> simp [g, hz]
  have hSint : ∫⁻ w in S, g (y + w t) ∂W = W (S ∩ (fun w => y + w t) ⁻¹' B) := by
    rw [← lintegral_indicator_one (hS.inter (hev hB)), ← lintegral_indicator hS]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ S
    · have hw0 := hpos w hw
      by_cases hwB : y + w t ∈ B
      · simp [g, C, hw, hwB, hw0, indicator_of_mem]
      · simp [g, C, hw, hwB]
    · simp [hw]
  have hSneg : ∫⁻ w in S, g (-(y + w t)) ∂W = 0 := by
    refine setLIntegral_eq_zero hS fun w hw => ?_
    have hw0 := hpos w hw
    have : -(y + w t) ∉ C := fun h => by
      have := h.2
      simp only [mem_Ioi] at this
      linarith
    simp only [Pi.zero_apply]
    exact indicator_of_notMem this _
  have hrefl := setLIntegral_killTime_le_reflect hy t hg
  rw [← hScompl] at hrefl
  have htot := lintegral_add_compl (fun w => g (y + w t)) hS (μ := W)
  have htot' := lintegral_add_compl (fun w => g (-(y + w t))) hS (μ := W)
  rw [hSneg, zero_add, ← hrefl, hminus] at htot'
  rw [hSint, htot', hplus] at htot
  -- `ν(B) + ρ₋(C) = ρ₊(C)`, with `ρ₋(C) < ∞`
  have hfin : ∫⁻ z in C, ENNReal.ofReal (heatDens t (z + y)) ≠ ⊤ := by
    have h1 : ∫⁻ z in C, ENNReal.ofReal (heatDens t (z + y)) ≤ ∫⁻ w, g (-(y + w t)) ∂W := hminus.ge
    refine ne_top_of_le_ne_top ?_ h1
    have h2 : ∫⁻ w, g (-(y + w t)) ∂W ≤ ∫⁻ _w, 1 ∂W := lintegral_mono fun w =>
      Set.indicator_le_self _ _ _
    refine ne_top_of_le_ne_top ?_ h2
    simp
  have hmeas : Measurable fun z => ENNReal.ofReal (heatDens t (z + y)) :=
    ((measurable_heatDens t).comp (measurable_id.add measurable_const)).ennreal_ofReal
  have hle : (fun z => ENNReal.ofReal (heatDens t (z + y))) ≤ᵐ[volume.restrict C]
      fun z => ENNReal.ofReal (heatDens t (z - y)) := by
    refine (ae_restrict_iff' hC).2 (ae_of_all _ fun z hz => ?_)
    refine ENNReal.ofReal_le_ofReal (heatDens_le_heatDens_of_sq_le ht ?_)
    have hz0 : 0 < z := hz.2
    nlinarith
  have hsub : ∫⁻ z in C, ENNReal.ofReal (killedDens t y z) =
      (∫⁻ z in C, ENNReal.ofReal (heatDens t (z - y))) - ∫⁻ z in C, ENNReal.ofReal (heatDens t (z + y)) := by
    refine Eq.trans ?_ (lintegral_sub hmeas hfin hle)
    refine setLIntegral_congr_fun hC fun z _ => ?_
    rw [killedDens, ENNReal.ofReal_sub _ (heatDens_nonneg _ _)]
  have hfinal : W (S ∩ (fun w => y + w t) ⁻¹' B) =
      (∫⁻ z in C, ENNReal.ofReal (heatDens t (z - y))) - ∫⁻ z in C, ENNReal.ofReal (heatDens t (z + y)) :=
    ENNReal.eq_sub_of_add_eq hfin htot
  rw [hsub, inter_comm]
  exact hfinal

/-- **K1** (blueprint C; [MC] §6.1, §10): for `y > 0`, `t > 0` and every Borel `f ≥ 0`,
`E[f(y + w_t); min_{u ≤ t}(y + w_u) > 0] = ∫_0^∞ f(z) p⁺_t(y,z) dz` under the Wiener law. -/
theorem setLIntegral_survSet_eq {y : ℝ} (hy : 0 < y) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w in survSet y 0 t, f (y + w t) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (killedDens t y z) := by
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => y + w t := measurable_const.add (continuous_eval_const t).measurable
  rw [← lintegral_map hf hev, map_restrict_survSet_eq hy ht,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_killedDens t y).ennreal_ofReal hf]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm]

end MinkowskiContent.Killed
