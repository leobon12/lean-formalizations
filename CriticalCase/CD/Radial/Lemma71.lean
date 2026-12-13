import CriticalCase.CD.Radial.PathMeasure
import CriticalCase.Prob.BesselLaw

/-!
# R3d: Lemma 7.1 — existence of `Q_L` and (7.3) (CD-R R3.5–R3.7)

Packet R3d of `planning/PACKETS-CD.md` (blueprint `blueprint/CD-R.md` §R3, Lemma R3.5, Theorems R3.6 and R3.7; source CD
l. 1062–1140). Owned file `CriticalCase/CD/Radial/Lemma71.lean`. Nodes `cd.lem.7.1` and `cd.lem.7.1#construction-of-N`.

**Early start (plan rule D-6, ruling CR16).** The predecessors R2d (`map_uShift_critLaw`) and R3c
(`exists_critN_sup_lt_eq`) have not landed. Every main theorem here is therefore *conditional*, under a distinct name
`…_of`, with exactly the R2d and R3c plan headlines as extra `Prop`-valued hypotheses `hR2d`, `hR3c` (copied verbatim
from `planning/PACKETS-CD.md`). The
third start predecessor, P-QL (`CriticalCase.Prob.IsQL`, `IsQL.unique`), has landed and is used unconditionally, as are
R1 (`critLaw`, `critPastLaw`, `barrierEnvLaw`, …) and R3b's regeneration lemma (`lintegral_critN_regen_of`, itself
conditional on the same `hR2d`). No node is closed here.

Notation: `ν = critPastLaw ξ` (the inward law `P_*^-`), `J(X) = ∫_0^∞ e^{ξ X_s} ds` (`realJ`), `{M < L} = supLt L`.
R3c gives `κ > 0` with `∫ J · 1{M < L} dν = κ L` for `L ≥ 0`.

Route.
1. **Prefix densities** (CD-R R3.5, `lintegral_prefix_supLt`):
   `{M < L} = {max_{[0,t]} X < L} ∩ {M(X_{t+·} − X_t) < L − X_t}`, R3b's regeneration of `N = J · ν` (joint form)
   and R3c give
   `∫ J · Φ(X|_t) · 1{M < L} dν = ∫ Φ(B|_t) · 1{max_{[0,t]} B < L} · κ (L − B_t) dW`.
2. **Existence of `Q_L`** (CD-R R3.6): `Q_L := ν.withDensity (κ⁻¹ J / L · 1{M < L})` (`qL`) is a probability measure
   (R3c at `L`) and satisfies `IsQL L` (step 1 divided by `κ L`).
3. **(7.3)** (CD-R R3.7): `barrierEnvLaw d Q_L μG = glue_*((W ⊗ ν ⊗ μG ⊗ Haar).withDensity (κ⁻¹ J / L · 1{M<L}))`
   (Mathlib `prod_withDensity_left/right`), and on `{J₀ ≤ T}` the density is at most `κ⁻¹ T / L`, so
   `L · E_{Q_L}[1{J₀ ≤ T} Φ] ≤ κ⁻¹ T · E_* Φ`. The constant `κ⁻¹` stands for the paper's `ξ/2` (contract GCR-C5: the
   normalization `κ = 2/ξ` needs the paper's Bessel computation, not planned).
4. **`N`** (node `#construction-of-N`): `N := ν.withDensity (κ⁻¹ J)` is σ-finite and `N|_{M<L} = L Q_L` for every
   `L > 0` (so the consistency `L' Q_{L'}|_{M<L} = L Q_L` holds), and `J < ∞` `Q_L`-a.s. (the Bochner `J` vanishes off
   integrability, where the density vanishes).
5. **Lemma 7.1** (node `cd.lem.7.1`, with `c = κ⁻¹` in place of `ξ/2`): `N = c J · P_*^-`, `N|_{M<L} = L Q_L`, the
   `J`-marginal `N(f(J)) = c ∫ f(1/q)/q dExp(2/ξ²)(q)` (R1: `1/J₀ ∼ Exp(2/ξ²)` under `P_*`), `N(J⁻¹) = c`, `P_*^-`
   is the law of the inward path `(w(−s))_{s ≥ 0}` under `P_*`, `dQ_L/dP_*^- = c J 1{M<L}/L` and (7.3) with constant
   `c T`.

## Main results (namespace `CriticalCase.CD.Radial`)
* `exists_isQL_barrierEnvLaw_le_of` — the R3d headline, conditional on R2d and R3c.
* `exists_critN_restrict_eq_of` — node `cd.lem.7.1#construction-of-N` (contract `@crit-1`), conditional.
* `lemma71_crit_of` — node `cd.lem.7.1` (contract `@crit-1` under GCR-C5), conditional.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace Lemma71

/-! ### Objects -/

/-- `J(X) = ∫_0^∞ e^{ξ X_s} ds` (real-valued Bochner integral, as in the R3c headline; `0` off integrability). -/
def realJ (ξ : ℝ) (X : C(ℝ≥0, ℝ)) : ℝ := ∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)

/-- The event `{M < L} = {X | ∃ m < L, ∀ s, X s ≤ m}` (as in the R3c headline). -/
def supLt (L : ℝ) : Set C(ℝ≥0, ℝ) := {X | ∃ m < L, ∀ s, X s ≤ m}

theorem measurable_realJ (ξ : ℝ) : Measurable (realJ ξ) := by
  have hc : Continuous fun p : C(ℝ≥0, ℝ) × ℝ => Real.exp (ξ * p.1 p.2.toNNReal) := by fun_prop
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem realJ_nonneg (ξ : ℝ) (X : C(ℝ≥0, ℝ)) : 0 ≤ realJ ξ X :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le

theorem isClosed_forall_le (r : ℝ) : IsClosed {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ r} := by
  have h : {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ r} = ⋂ s, {Y : C(ℝ≥0, ℝ) | Y s ≤ r} := by
    ext Y; simp
  rw [h]
  exact isClosed_iInter fun s => isClosed_le (continuous_eval_const s) continuous_const

theorem supLt_eq_iUnion (L : ℝ) :
    supLt L = ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < L), {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ q} := by
  ext Y
  simp only [supLt, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨m, hm, hY⟩
    obtain ⟨q, hmq, hqL⟩ := exists_rat_btwn hm
    exact ⟨q, hqL, fun s => (hY s).trans hmq.le⟩
  · rintro ⟨q, hq, hY⟩
    exact ⟨q, hq, hY⟩

theorem supLt_mono {L L' : ℝ} (h : L ≤ L') : supLt L ⊆ supLt L' := fun _ hX => by
  obtain ⟨m, hm, hX⟩ := hX
  exact ⟨m, hm.trans_le h, hX⟩

theorem measurableSet_supLt (L : ℝ) : MeasurableSet (supLt L) := by
  rw [supLt_eq_iUnion]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => (isClosed_forall_le q).measurableSet

/-- The joint event `{(a, Y) | M(Y) < L − a_t}`. -/
def supLtSub (t : ℝ≥0) (L : ℝ) : Set (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) := {p | p.2 ∈ supLt (L - p.1 t)}

theorem measurableSet_supLtSub (t : ℝ≥0) (L : ℝ) : MeasurableSet (supLtSub t L) := by
  have h : supLtSub t L =
      ⋃ q : ℚ, {a : C(ℝ≥0, ℝ) | (q : ℝ) < L - a t} ×ˢ {Y : C(ℝ≥0, ℝ) | ∀ s, Y s ≤ q} := by
    ext ⟨a, Y⟩
    simp only [supLtSub, supLt_eq_iUnion, mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop]
  rw [h]
  refine MeasurableSet.iUnion fun q => MeasurableSet.prod ?_ (isClosed_forall_le q).measurableSet
  exact measurableSet_lt measurable_const (measurable_const.sub (ContinuousMap.measurable_eval t))

theorem indicator_supLtSub (t : ℝ≥0) (L : ℝ) (a Y : C(ℝ≥0, ℝ)) :
    (supLtSub t L).indicator (1 : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞) (a, Y) = (supLt (L - a t)).indicator 1 Y := rfl

/-! ### Pathwise decompositions of `{M < L}` -/

/-- `M < L` iff the prefix maximum is `< L` and the recentred future has maximum `< L − X_t`. -/
theorem mem_supLt_iff_stopAt (t : ℝ≥0) (L : ℝ) (X : C(ℝ≥0, ℝ)) :
    X ∈ supLt L ↔ stopAt t X ∈ supLt L ∧
      (stopAt t X, LBMHigherDim.DMS.realShift t X) ∈ supLtSub t L := by
  simp only [supLtSub, supLt, mem_ofPred_eq, stopAt_apply, min_self, LBMHigherDim.DMS.realShift_apply]
  constructor
  · rintro ⟨m, hm, hX⟩
    exact ⟨⟨m, hm, fun r => hX _⟩, ⟨m - X t, by linarith, fun s => by linarith [hX (t + s)]⟩⟩
  · rintro ⟨⟨m₁, hm₁, h₁⟩, ⟨m₂, hm₂, h₂⟩⟩
    refine ⟨max m₁ (m₂ + X t), max_lt hm₁ (by linarith), fun s => ?_⟩
    rcases le_total s t with hs | hs
    · have h := h₁ s
      rw [min_eq_left hs] at h
      exact h.trans (le_max_left _ _)
    · have h := h₂ (s - t)
      rw [add_tsub_cancel_of_le hs] at h
      exact (by linarith : X s ≤ m₂ + X t).trans (le_max_right _ _)

theorem indicator_supLt_eq (t : ℝ≥0) (L : ℝ) (X : C(ℝ≥0, ℝ)) :
    (supLt L).indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X = (supLt L).indicator 1 (stopAt t X) *
      (supLtSub t L).indicator 1 (stopAt t X, LBMHigherDim.DMS.realShift t X) := by
  by_cases hX : X ∈ supLt L
  · obtain ⟨hA, hB⟩ := (mem_supLt_iff_stopAt t L X).1 hX
    rw [indicator_of_mem hX, indicator_of_mem hA, indicator_of_mem hB]
    simp only [Pi.one_apply, mul_one]
  · rw [indicator_of_notMem hX]
    by_cases hA : stopAt t X ∈ supLt L
    · have hB : (stopAt t X, LBMHigherDim.DMS.realShift t X) ∉ supLtSub t L := fun hB =>
        hX ((mem_supLt_iff_stopAt t L X).2 ⟨hA, hB⟩)
      rw [indicator_of_notMem hB, mul_zero]
    · rw [indicator_of_notMem hA, zero_mul]

/-- The stopped path has maximum `< L` iff the path stays below `L` on `[0, t]` (compactness of `[0, t]`). -/
theorem stopAt_mem_supLt_iff (t : ℝ≥0) (L : ℝ) (B : C(ℝ≥0, ℝ)) :
    stopAt t B ∈ supLt L ↔ ∀ s ≤ t, B s < L := by
  simp only [supLt, mem_ofPred_eq, stopAt_apply]
  constructor
  · rintro ⟨m, hm, hB⟩ s hs
    have h := hB s
    rw [min_eq_left hs] at h
    linarith
  · intro h
    obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
      ⟨0, left_mem_Icc.2 bot_le⟩ B.continuous.continuousOn
    exact ⟨B s₀, h s₀ hs₀.2, fun r => hmax ⟨bot_le, min_le_right r t⟩⟩

/-! ### Prefix densities (CD-R Lemma R3.5) -/

/-- **CD-R Lemma R3.5 (prefix densities)**, from R3b's regeneration (conditional on R2d) and the linear law
`∫ J · 1{M < L} dν = κ L` (R3c headline, as the hypothesis `hκ`):
`∫ J · Φ(X|_t) · 1{M < L} dν = ∫ Φ(B|_t) · 1{max_{[0,t]} B < L} · κ (L − B_t) dW`. -/
theorem lintegral_prefix_supLt
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    {ξ : ℝ} (hξ : 0 < ξ) {κ : ℝ}
    (hκ : ∀ L : ℝ, 0 ≤ L →
      ∫⁻ X, ENNReal.ofReal (realJ ξ X) * (supLt L).indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
        ENNReal.ofReal (κ * L))
    (L : ℝ) (t : ℝ≥0) {Φ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ X, ENNReal.ofReal (realJ ξ X) * (Φ (stopAt t X) * (supLt L).indicator 1 X) ∂(critPastLaw ξ) =
      ∫⁻ B, Φ (stopAt t B) * (supLt L).indicator 1 (stopAt t B) * ENNReal.ofReal (κ * (L - B t))
        ∂BouRabeeGwynne.realWienerLaw := by
  have := isProbabilityMeasure_critPastLaw hξ
  set K : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p =>
    Φ p.1 * ((supLt L).indicator 1 p.1 * (supLtSub t L).indicator 1 p) with hK_def
  have hKm : Measurable K :=
    (hΦ.comp measurable_fst).mul (((measurable_one.indicator (measurableSet_supLt L)).comp measurable_fst).mul
      (measurable_one.indicator (measurableSet_supLtSub t L)))
  have hJm : Measurable fun X => ENNReal.ofReal (realJ ξ X) := ENNReal.measurable_ofReal.comp (measurable_realJ ξ)
  have hsw : Measurable (Function.uncurry fun X B : C(ℝ≥0, ℝ) => ENNReal.ofReal (realJ ξ X) * K (stopAt t B, X)) :=
    (hJm.comp measurable_fst).mul (hKm.comp (((PathMeasure.measurable_stopAt t).comp measurable_snd).prodMk
      measurable_fst))
  calc ∫⁻ X, ENNReal.ofReal (realJ ξ X) * (Φ (stopAt t X) * (supLt L).indicator 1 X) ∂(critPastLaw ξ)
      = ∫⁻ X, ENNReal.ofReal (realJ ξ X) * K (stopAt t X, LBMHigherDim.DMS.realShift t X) ∂(critPastLaw ξ) := by
        refine lintegral_congr fun X => ?_
        rw [indicator_supLt_eq t L X]
    _ = ∫⁻ X, ENNReal.ofReal (realJ ξ X) * ∫⁻ B, K (stopAt t B, X) ∂BouRabeeGwynne.realWienerLaw
          ∂(critPastLaw ξ) := lintegral_critN_regen_of hR2d hξ t hKm
    _ = ∫⁻ X, ∫⁻ B, ENNReal.ofReal (realJ ξ X) * K (stopAt t B, X) ∂BouRabeeGwynne.realWienerLaw
          ∂(critPastLaw ξ) := by
        refine lintegral_congr fun X => ?_
        exact (lintegral_const_mul (f := fun B => K (stopAt t B, X)) _
          (hKm.comp ((PathMeasure.measurable_stopAt t).prodMk measurable_const))).symm
    _ = ∫⁻ B, ∫⁻ X, ENNReal.ofReal (realJ ξ X) * K (stopAt t B, X) ∂(critPastLaw ξ)
          ∂BouRabeeGwynne.realWienerLaw := lintegral_lintegral_swap hsw.aemeasurable
    _ = _ := by
        refine lintegral_congr fun B => ?_
        have hrw : ∀ X, ENNReal.ofReal (realJ ξ X) * K (stopAt t B, X) =
            Φ (stopAt t B) * (supLt L).indicator 1 (stopAt t B) *
              (ENNReal.ofReal (realJ ξ X) * (supLt (L - B t)).indicator 1 X) := by
          intro X
          rw [hK_def]
          simp only
          rw [indicator_supLtSub, stopAt_apply, min_self]
          ring
        simp_rw [hrw]
        rw [lintegral_const_mul (f := fun X => ENNReal.ofReal (realJ ξ X) * (supLt (L - B t)).indicator 1 X) _
          (hJm.mul (measurable_one.indicator (measurableSet_supLt _)))]
        by_cases hA : stopAt t B ∈ supLt L
        · have hBt : B t < L := (stopAt_mem_supLt_iff t L B).1 hA t le_rfl
          rw [hκ (L - B t) (by linarith)]
        · rw [indicator_of_notMem hA, mul_zero, zero_mul, zero_mul]

/-! ### The barrier law `Q_L` (CD-R Theorem R3.6) -/

/-- The density `κ⁻¹ J / L · 1{M < L}` of `Q_L` with respect to `P_*^- = critPastLaw ξ` (paper: `ξ J/(2L) 1{M<L}`). -/
def qLDens (ξ κ L : ℝ) (X : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (κ⁻¹ * realJ ξ X / L) * (supLt L).indicator 1 X

/-- The barrier law `Q_L := (κ L)⁻¹ N|_{M<L}` (CD-R Theorem R3.6). -/
def qL (ξ κ L : ℝ) : Measure C(ℝ≥0, ℝ) := (critPastLaw ξ).withDensity (qLDens ξ κ L)

theorem measurable_qLDens (ξ κ L : ℝ) : Measurable (qLDens ξ κ L) :=
  (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_realJ ξ)).div_const L)).mul
    (measurable_one.indicator (measurableSet_supLt L))

theorem lintegral_qL {ξ κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) {f : C(ℝ≥0, ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f X ∂(qL ξ κ L) =
      ENNReal.ofReal (κ⁻¹ / L) * ∫⁻ X, ENNReal.ofReal (realJ ξ X) * (f X * (supLt L).indicator 1 X)
        ∂(critPastLaw ξ) := by
  rw [qL, lintegral_withDensity_eq_lintegral_mul _ (measurable_qLDens ξ κ L) hf, ← lintegral_const_mul]
  · refine lintegral_congr fun X => ?_
    simp only [Pi.mul_apply, qLDens]
    rw [show κ⁻¹ * realJ ξ X / L = κ⁻¹ / L * realJ ξ X by ring,
      ENNReal.ofReal_mul (div_nonneg (inv_nonneg.2 hκ.le) hL.le)]
    ring
  · exact (ENNReal.measurable_ofReal.comp (measurable_realJ ξ)).mul
      (hf.mul (measurable_one.indicator (measurableSet_supLt L)))

theorem isProbabilityMeasure_qL {ξ κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hκL : ∫⁻ X, ENNReal.ofReal (realJ ξ X) * (supLt L).indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
      ENNReal.ofReal (κ * L)) :
    IsProbabilityMeasure (qL ξ κ L) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_qL hκ hL measurable_const]
  simp only [one_mul]
  rw [hκL, ← ENNReal.ofReal_mul (div_nonneg (inv_nonneg.2 hκ.le) hL.le)]
  rw [show κ⁻¹ / L * (κ * L) = 1 by field_simp, ENNReal.ofReal_one]

open Classical in
/-- **CD-R Theorem R3.6 (existence of `Q_L`)**, conditional on R2d (through R3b's regeneration) and on the linear law
`hκL` (R3c headline): `qL ξ κ L` satisfies the Doob-transform characterization `IsQL L` of P-QL. -/
theorem isQL_qL
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    {ξ : ℝ} (hξ : 0 < ξ) {κ : ℝ} (hκ : 0 < κ)
    (hκL : ∀ L : ℝ, 0 ≤ L →
      ∫⁻ X, ENNReal.ofReal (realJ ξ X) * (supLt L).indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
        ENNReal.ofReal (κ * L))
    {L : ℝ} (hL : 0 < L) : CriticalCase.Prob.IsQL L (qL ξ κ L) := by
  refine ⟨isProbabilityMeasure_qL hκ hL (hκL L hL.le), fun t Φ hΦ hdep => ?_⟩
  have hstop : ∀ X, Φ (stopAt t X) = Φ X := fun X => hdep _ _ fun s hs => stopAt_apply_of_le hs X
  rw [lintegral_qL hκ hL hΦ]
  rw [lintegral_congr fun X => by rw [← hstop X], lintegral_prefix_supLt hR2d hξ hκL L t hΦ,
    ← lintegral_const_mul]
  · refine lintegral_congr fun B => ?_
    have hS : (supLt L).indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) (stopAt t B) = if ∀ s ≤ t, B s < L then 1 else 0 := by
      by_cases h : ∀ s ≤ t, B s < L
      · rw [indicator_of_mem ((stopAt_mem_supLt_iff t L B).2 h), Pi.one_apply]
        exact (ite_eq_left_of_eq_true _ _ (eq_true h)).symm
      · rw [indicator_of_notMem (fun h' => h ((stopAt_mem_supLt_iff t L B).1 h'))]
        exact (ite_eq_right_of_eq_false _ _ (eq_false h)).symm
    have hc : ENNReal.ofReal (κ⁻¹ / L) * ENNReal.ofReal (κ * (L - B t)) = ENNReal.ofReal ((L - B t) / L) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (inv_nonneg.2 hκ.le) hL.le)]
      congr 1
      field_simp
    rw [hstop B, hS, ← hc]
    ring
  · exact ((hΦ.comp (PathMeasure.measurable_stopAt t)).mul
      ((measurable_one.indicator (measurableSet_supLt L)).comp (PathMeasure.measurable_stopAt t))).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_const.sub (ContinuousMap.measurable_eval t))))

/-- `J < ∞` holds `Q_L`-a.s.: the Bochner `J` vanishes off integrability, and so does the density. -/
theorem ae_integrableOn_qL (ξ κ L : ℝ) :
    ∀ᵐ X ∂(qL ξ κ L), IntegrableOn (fun s : ℝ => Real.exp (ξ * X s.toNNReal)) (Ioi 0) := by
  rw [qL, ae_withDensity_iff (measurable_qLDens ξ κ L)]
  refine ae_of_all _ fun X hX => ?_
  by_contra hni
  apply hX
  have h0 : realJ ξ X = 0 := integral_undef hni
  simp [qLDens, h0]

/-! ### The barrier environment law and (7.3) (CD-R Theorem R3.7) -/

variable {d : ℕ}

/-- `barrierEnvLaw d Q_L μG` is the glued product law with the density of `Q_L` on the inward path. -/
theorem barrierEnvLaw_qL (ξ κ L : ℝ) (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    barrierEnvLaw d (qL ξ κ L) μG =
      (((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)).withDensity
        fun p => qLDens ξ κ L p.1.2).map glueEnv := by
  have := isProbabilityMeasure_critPastLaw hξ
  rw [barrierEnvLaw, qL, prod_withDensity_right (measurable_qLDens ξ κ L),
    prod_withDensity_left (f := fun z : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => qLDens ξ κ L z.2)
      ((measurable_qLDens ξ κ L).comp measurable_snd)]

/-- **(7.3), environment form** (CD-R Theorem R3.7, with `κ⁻¹` in place of `ξ/2`):
`E_{Q_L}[1{J₀ ≤ T} Φ] ≤ (κ⁻¹ T / L) E_* Φ` for the glued barrier environment. -/
theorem lintegral_barrierEnvLaw_qL_le {ξ κ L : ℝ} (hξ : 0 < ξ) (hκ : 0 < κ) (hL : 0 < L)
    (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] {T : ℝ} {Φ : envSpace d → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω ∂(barrierEnvLaw d (qL ξ κ L) μG) ≤
      ENNReal.ofReal (κ⁻¹ * T / L) * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG) := by
  have := isProbabilityMeasure_critPastLaw hξ
  have hF : Measurable fun ω : envSpace d => (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω :=
    ((measurable_one.indicator measurableSet_Iic).comp (measurable_jInt ξ 0)).mul hΦ
  have hd : Measurable fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => qLDens ξ κ L p.1.2 :=
    (measurable_qLDens ξ κ L).comp (measurable_snd.comp measurable_fst)
  rw [barrierEnvLaw_qL ξ κ L hξ μG, lintegral_map hF measurable_glueEnv,
    lintegral_withDensity_eq_lintegral_mul _ hd
      (g := fun p => (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ (glueEnv p) 0) * Φ (glueEnv p))
      (hF.comp measurable_glueEnv), critLaw,
    lintegral_map hΦ measurable_glueEnv,
    ← lintegral_const_mul (f := fun p => Φ (glueEnv p)) _ (hΦ.comp measurable_glueEnv)]
  have hae : ∀ᵐ p ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)),
      p.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (PathMeasure.ae_critPastLaw_zero hξ))
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with p hp
  obtain ⟨⟨B, X⟩, x⟩ := p
  simp only [Pi.mul_apply] at hp ⊢
  rw [PathMeasure.jInt_glueEnv_zero ξ hp x, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  change qLDens ξ κ L X * (Iic T).indicator (1 : ℝ → ℝ≥0∞) (realJ ξ X) ≤ _
  by_cases hJ : realJ ξ X ≤ T
  · rw [indicator_of_mem (show realJ ξ X ∈ Iic T from hJ), Pi.one_apply, mul_one, qLDens]
    calc ENNReal.ofReal (κ⁻¹ * realJ ξ X / L) * (supLt L).indicator 1 X
        ≤ ENNReal.ofReal (κ⁻¹ * realJ ξ X / L) * 1 := by
          gcongr
          exact indicator_le (fun _ _ => le_rfl) X
      _ ≤ ENNReal.ofReal (κ⁻¹ * T / L) := by
          rw [mul_one]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
  · rw [indicator_of_notMem (show realJ ξ X ∉ Iic T from hJ), mul_zero]
    exact zero_le

/-! ### The σ-finite measure `N` (node `cd.lem.7.1#construction-of-N`) -/

/-- `N := κ⁻¹ J · P_*^-`, normalized so that `N|_{M<L} = L Q_L` (paper: `N = (ξ/2) J · P_*^-`, i.e. `κ⁻¹ = ξ/2`). -/
def critN (ξ κ : ℝ) : Measure C(ℝ≥0, ℝ) := (critPastLaw ξ).withDensity fun X => ENNReal.ofReal (κ⁻¹ * realJ ξ X)

theorem sigmaFinite_critN {ξ : ℝ} (hξ : 0 < ξ) (κ : ℝ) : SigmaFinite (critN ξ κ) := by
  have := isProbabilityMeasure_critPastLaw hξ
  unfold critN
  infer_instance

theorem critN_restrict_supLt {ξ κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    (critN ξ κ).restrict (supLt L) = ENNReal.ofReal L • qL ξ κ L := by
  rw [critN, restrict_withDensity (measurableSet_supLt L), ← withDensity_indicator (measurableSet_supLt L), qL,
    ← withDensity_smul _ (measurable_qLDens ξ κ L)]
  congr 1
  funext X
  simp only [Pi.smul_apply, smul_eq_mul, qLDens]
  by_cases hX : X ∈ supLt L
  · rw [indicator_of_mem hX, indicator_of_mem hX, Pi.one_apply, mul_one, ← ENNReal.ofReal_mul hL.le]
    congr 1
    field_simp
  · rw [indicator_of_notMem hX, indicator_of_notMem hX, mul_zero, mul_zero]

/-! ### The `J`-law of `P_*^-` and the inward radial law -/

/-- Under `P_*^- = critPastLaw ξ`, `J = 1/q` with `q ∼ Exp(2/ξ²)` (R1 `map_inv_jInt_critLaw`, read on the glued
environment with `d = 1`, `μG = δ₀`): `∫ h(J) dP_*^- = ∫ h(1/q) dExp(2/ξ²)`. -/
theorem lintegral_critPastLaw_realJ {ξ : ℝ} (hξ : 0 < ξ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ X, h (realJ ξ X) ∂(critPastLaw ξ) = ∫⁻ q, h q⁻¹ ∂(expMeasure (2 / ξ ^ 2)) := by
  have := isProbabilityMeasure_critPastLaw hξ
  have hae : ∀ᵐ p ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
      ((Measure.dirac (0 : DistRd 1)).prod circleLaw)), p.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (PathMeasure.ae_critPastLaw_zero hξ))
  have hmJ : Measurable fun ω : envSpace 1 => h (jInt ξ ω 0) := hh.comp (measurable_jInt ξ 0)
  calc ∫⁻ X, h (realJ ξ X) ∂(critPastLaw ξ)
      = ∫⁻ p, h (realJ ξ p.1.2) ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
          ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) :=
        (PathMeasure.lintegral_comp_snd_fst (hh.comp (measurable_realJ ξ))).symm
    _ = ∫⁻ p, h (jInt ξ (glueEnv p) 0) ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
          ((Measure.dirac (0 : DistRd 1)).prod circleLaw)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with p hp
        obtain ⟨⟨B, X⟩, x⟩ := p
        simp only at hp ⊢
        rw [PathMeasure.jInt_glueEnv_zero ξ hp x]
        rfl
    _ = ∫⁻ ω, h (jInt ξ ω 0) ∂(critLaw 1 ξ (Measure.dirac 0)) :=
        (lintegral_map hmJ measurable_glueEnv).symm
    _ = ∫⁻ ω, (fun q => h q⁻¹) ((jInt ξ ω 0)⁻¹) ∂(critLaw 1 ξ (Measure.dirac 0)) := by
        simp only [inv_inv]
    _ = ∫⁻ q, h q⁻¹ ∂((critLaw 1 ξ (Measure.dirac 0)).map fun ω => (jInt ξ ω 0)⁻¹) :=
        (lintegral_map (hh.comp measurable_inv) (measurable_jInt ξ 0).inv).symm
    _ = _ := by rw [map_inv_jInt_critLaw (d := 1) (μG := Measure.dirac 0) hξ]

/-- `P_*^-` is the inward radial law: the law of `(w(−s))_{s ≥ 0}` under `P_*`. -/
theorem map_pastHalf_critLaw {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => pastHalf ω.1) = critPastLaw ξ := by
  have := isProbabilityMeasure_critPastLaw hξ
  have hae : ∀ᵐ p ∂((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)),
      p.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (PathMeasure.ae_critPastLaw_zero hξ))
  rw [critLaw, Measure.map_map (g := fun ω : envSpace d => pastHalf ω.1) (measurable_pastHalf.comp measurable_fst)
    measurable_glueEnv]
  rw [Measure.map_congr (g := fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => p.1.2) ?_]
  · rw [show (fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => p.1.2) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  · filter_upwards [hae] with p hp
    obtain ⟨⟨B, X⟩, x⟩ := p
    exact PathMeasure.pastHalf_glueEnv B hp x

end Lemma71

/-! ### The R3d headline and the node theorems (conditional on R2d and R3c; plan rule D-6) -/

section Main

open Lemma71

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **R3d headline, conditional on R2d and R3c** (CD Lemma 7.1, l. 1062–1140; CD-R Theorems R3.6–R3.7): the barrier
law `Q_L` exists, and (7.3) holds with some finite constant (contract GCR-C5; the delivered constant is `C = κ⁻¹ T`,
the paper's `ξT/2` when `κ = 2/ξ`). The statement of `CriticalCase.CD.Radial.exists_isQL_barrierEnvLaw_le`
(`planning/PACKETS-CD.md`, packet R3d; `planning/drafts/PLAN-CD/ProbeR.lean`) under the R2d headline `hR2d`
(`map_uShift_critLaw`) and the R3c headline `hR3c` (`exists_critN_sup_lt_eq`), copied verbatim as `Prop`-valued binders.
The P-QL predicate `IsQL` and R3b's regeneration are used as landed. Closes no graph node. -/
theorem exists_isQL_barrierEnvLaw_le_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hR3c : ∀ {ξ : ℝ}, 0 < ξ → ∃ κ : ℝ, 0 < κ ∧ ∀ L : ℝ, 0 ≤ L →
      ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
          {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
        ENNReal.ofReal (κ * L))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (_hG : IsDilationInvariant μG)
    {L : ℝ} (hL : 0 < L) :
    ∃ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q ∧ ∀ T : ℝ, 0 < T → ∃ C : ℝ,
      ∀ Φ : envSpace d → ℝ≥0∞, Measurable Φ →
        ENNReal.ofReal L * ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω ∂(barrierEnvLaw d Q μG) ≤
          ENNReal.ofReal C * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG) := by
  obtain ⟨κ, hκ, hκL⟩ := hR3c hξ
  refine ⟨qL ξ κ L, isQL_qL hR2d hξ hκ hκL hL, fun T _ => ⟨κ⁻¹ * T, fun Φ hΦ => ?_⟩⟩
  calc ENNReal.ofReal L * ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω
        ∂(barrierEnvLaw d (qL ξ κ L) μG)
      ≤ ENNReal.ofReal L * (ENNReal.ofReal (κ⁻¹ * T / L) * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG)) := by
        gcongr
        exact lintegral_barrierEnvLaw_qL_le hξ hκ hL μG hΦ
    _ = ENNReal.ofReal (κ⁻¹ * T) * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hL.le]
        congr 2
        field_simp

/-- **Node `cd.lem.7.1#construction-of-N`** (contract `cd.lem.7.1#construction-of-N@crit-1`; CD l. 1066–1071 and proof
l. 1081–1084), conditional on R2d and R3c (plan rule D-6): there is a σ-finite measure `N` on the paths with
`N|_{M<L} = L Q_L` for every `L > 0`, `J < ∞` on every such restriction, and the consistency
`L' Q_{L'}|_{M<L} = L Q_L` for `0 < L ≤ L'`. Route GCR-B4 (CD-R R3): `N = κ⁻¹ J · P_*^-` with `κ` from R3c, instead of
the Bessel construction. Closes no node yet (conditional). -/
theorem exists_critN_restrict_eq_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hR3c : ∀ {ξ : ℝ}, 0 < ξ → ∃ κ : ℝ, 0 < κ ∧ ∀ L : ℝ, 0 ≤ L →
      ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
          {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
        ENNReal.ofReal (κ * L))
    (hξ : 0 < ξ) :
    ∃ N : Measure C(ℝ≥0, ℝ), SigmaFinite N ∧
      (∀ L : ℝ, 0 < L → ∃ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q ∧
        N.restrict {X | ∃ m < L, ∀ s, X s ≤ m} = ENNReal.ofReal L • Q ∧
        ∀ᵐ X ∂Q, IntegrableOn (fun s : ℝ => Real.exp (ξ * X s.toNNReal)) (Ioi 0)) ∧
      (∀ L L' : ℝ, 0 < L → L ≤ L' → ∀ Q Q' : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
        CriticalCase.Prob.IsQL L' Q' →
        (ENNReal.ofReal L' • Q').restrict {X | ∃ m < L, ∀ s, X s ≤ m} = ENNReal.ofReal L • Q) := by
  obtain ⟨κ, hκ, hκL⟩ := hR3c hξ
  have hQ : ∀ L : ℝ, 0 < L → CriticalCase.Prob.IsQL L (qL ξ κ L) := fun L hL => isQL_qL hR2d hξ hκ hκL hL
  refine ⟨critN ξ κ, sigmaFinite_critN hξ κ, fun L hL => ⟨qL ξ κ L, hQ L hL, critN_restrict_supLt hκ hL,
    ae_integrableOn_qL ξ κ L⟩, fun L L' hL hLL' Q Q' hQL hQL' => ?_⟩
  rw [(hQ L' (hL.trans_le hLL')).unique hQL' |>.symm, (hQ L hL).unique hQL |>.symm]
  rw [← critN_restrict_supLt hκ (hL.trans_le hLL')]
  change ((critN ξ κ).restrict (supLt L')).restrict (supLt L) = _
  rw [Measure.restrict_restrict (measurableSet_supLt L)]
  rw [inter_eq_left.2 (supLt_mono hLL')]
  exact critN_restrict_supLt hκ hL

open Classical in
/-- **Node `cd.lem.7.1`** (contract `cd.lem.7.1@crit-1` under GCR-C5; CD Lemma 7.1, l. 1066–1080, proof l. 1081–1139),
conditional on R2d and R3c (plan rule D-6). With an unknown constant `c > 0` in place of the paper's `ξ/2` (GCR-C5;
here `c = κ⁻¹`, `κ` from R3c): a σ-finite `N` with
* `N = c J · P_*^-` (i.e. `dP_*^- = c⁻¹ J⁻¹ dN`), `P_*^- = critPastLaw ξ`;
* `N|_{M<L} = L Q_L` for every `L > 0` (the first identity of (7.2));
* the `J`-marginal: `N(f(J)) = c ∫ f(1/q) q⁻¹ dExp(2/ξ²)(q)` (for `c = ξ/2`:
  `N(J ∈ dj) = ξ⁻¹ j⁻¹ e^{−2/(ξ² j)} dj`);
* `N(J⁻¹) = c`;
* `P_*^-` is the inward radial law: the law of `(w(−s))_{s ≥ 0}` under `P_*`;
* (7.3): `dQ_L/dP_*^- = c J 1{M<L}/L` and `L E_{Q_L}[1{J₀ ≤ T} Φ] ≤ c T E_* Φ` (paper: `ξT/2`), for `Φ` on the whole
  environment (the product structure of `P_*`, graph note I4).
Closes no node yet (conditional). -/
theorem lemma71_crit_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hR3c : ∀ {ξ : ℝ}, 0 < ξ → ∃ κ : ℝ, 0 < κ ∧ ∀ L : ℝ, 0 ≤ L →
      ∫⁻ X, ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) *
          {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X ∂(critPastLaw ξ) =
        ENNReal.ofReal (κ * L))
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    ∃ c : ℝ, 0 < c ∧ ∃ N : Measure C(ℝ≥0, ℝ), SigmaFinite N ∧
      N = (critPastLaw ξ).withDensity
        (fun X => ENNReal.ofReal (c * ∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))) ∧
      (∀ L : ℝ, 0 < L → ∃ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q ∧
        N.restrict {X | ∃ m < L, ∀ s, X s ≤ m} = ENNReal.ofReal L • Q) ∧
      (∀ f : ℝ → ℝ≥0∞, Measurable f →
        ∫⁻ X, f (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) ∂N =
          ENNReal.ofReal c * ∫⁻ q, ENNReal.ofReal q⁻¹ * f q⁻¹ ∂(expMeasure (2 / ξ ^ 2))) ∧
      ∫⁻ X, ENNReal.ofReal ((∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))⁻¹) ∂N = ENNReal.ofReal c ∧
      (critLaw d ξ μG).map (fun ω => pastHalf ω.1) = critPastLaw ξ ∧
      (∀ L : ℝ, 0 < L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
        Q = (critPastLaw ξ).withDensity (fun X =>
          ENNReal.ofReal (c * (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) / L) *
            {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X) ∧
        ∀ T : ℝ, 0 < T → ∀ Φ : envSpace d → ℝ≥0∞, Measurable Φ →
          ENNReal.ofReal L * ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω ∂(barrierEnvLaw d Q μG) ≤
            ENNReal.ofReal (c * T) * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG)) := by
  obtain ⟨κ, hκ, hκL⟩ := hR3c hξ
  have := isProbabilityMeasure_critPastLaw hξ
  have hc : 0 < κ⁻¹ := inv_pos.2 hκ
  have hQ : ∀ L : ℝ, 0 < L → CriticalCase.Prob.IsQL L (qL ξ κ L) := fun L hL => isQL_qL hR2d hξ hκ hκL hL
  have hNdens : Measurable fun X : C(ℝ≥0, ℝ) => ENNReal.ofReal (κ⁻¹ * realJ ξ X) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_realJ ξ))
  -- the `J`-marginal of `N`
  have hmarg : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ X, f (realJ ξ X) ∂(critN ξ κ) =
        ENNReal.ofReal κ⁻¹ * ∫⁻ q, ENNReal.ofReal q⁻¹ * f q⁻¹ ∂(expMeasure (2 / ξ ^ 2)) := by
    intro f hf
    rw [critN, lintegral_withDensity_eq_lintegral_mul _ hNdens (g := fun X => f (realJ ξ X))
        (hf.comp (measurable_realJ ξ)),
      ← lintegral_critPastLaw_realJ hξ (h := fun j => ENNReal.ofReal j * f j)
        (ENNReal.measurable_ofReal.mul hf), ← lintegral_const_mul]
    · refine lintegral_congr fun X => ?_
      simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_mul hc.le, mul_assoc]
    · exact (ENNReal.measurable_ofReal.comp (measurable_realJ ξ)).mul (hf.comp (measurable_realJ ξ))
  refine ⟨κ⁻¹, hc, critN ξ κ, sigmaFinite_critN hξ κ, rfl,
    fun L hL => ⟨qL ξ κ L, hQ L hL, critN_restrict_supLt hκ hL⟩, hmarg, ?_, map_pastHalf_critLaw hξ μG,
    fun L hL Q hQL => ⟨((hQ L hL).unique hQL).symm, fun T _ Φ hΦ => ?_⟩⟩
  · -- `N(J⁻¹) = c`
    rw [show (fun X : C(ℝ≥0, ℝ) => ENNReal.ofReal ((∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal))⁻¹)) =
        fun X => (fun j : ℝ => ENNReal.ofReal j⁻¹) (realJ ξ X) from rfl,
      hmarg (fun j : ℝ => ENNReal.ofReal j⁻¹) (ENNReal.measurable_ofReal.comp measurable_inv)]
    have hpos : ∀ᵐ q ∂(expMeasure (2 / ξ ^ 2)), 0 < q := ae_pos_qLaw hξ
    rw [lintegral_congr_ae (g := fun _ => 1) ?_]
    · have : IsProbabilityMeasure (expMeasure (2 / ξ ^ 2)) := isProbabilityMeasure_qLaw hξ
      rw [lintegral_const, measure_univ, mul_one, mul_one]
    · filter_upwards [hpos] with q hq
      simp only [inv_inv]
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hq.le), inv_mul_cancel₀ hq.ne', ENNReal.ofReal_one]
  · -- (7.3)
    rw [← (hQ L hL).unique hQL]
    calc ENNReal.ofReal L * ∫⁻ ω, (Iic T).indicator (1 : ℝ → ℝ≥0∞) (jInt ξ ω 0) * Φ ω
          ∂(barrierEnvLaw d (qL ξ κ L) μG)
        ≤ ENNReal.ofReal L * (ENNReal.ofReal (κ⁻¹ * T / L) * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG)) := by
          gcongr
          exact lintegral_barrierEnvLaw_qL_le hξ hκ hL μG hΦ
      _ = ENNReal.ofReal (κ⁻¹ * T) * ∫⁻ ω, Φ ω ∂(critLaw d ξ μG) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hL.le]
          congr 2
          field_simp

end Main

end CriticalCase.CD.Radial
