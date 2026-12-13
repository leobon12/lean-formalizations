import InteractingSLE.Spec.Ito.Localize
import ConformalDimension.Radial.FreshStartHitting
import LBMHigherDim.DMS.Hitting
import CriticalCase.CD.Radial.CritLaw

/-!
# R2a: the u-time Laplace transform of the fresh-start process (CD-R Lemma R2.1)

Packet P-CD-R2a of `planning/PACKETS-CD.md` (blueprint `blueprint/CD-R.md` §R2, Lemma R2.1). For `ξ, y > 0`, `θ, ℓ ≥ 0`
and `V` a standard Brownian motion (`BouRabeeGwynne.realWienerLaw`), with `Y_ℓ = fwdY ξ y V ℓ = y e^{ξ(V_{τ(ℓ)} − ℓ)}`
(`τ(ℓ)` the first time `ξ² y A_t(V)` reaches `e^{ξℓ} − 1`, `A_t = ∫_0^t e^{ξ V}`) and `σ_ℓ = (1 − e^{−ξℓ})/2`:

  `E e^{−θ Y_ℓ} = (1 + θ σ_ℓ)^{−1} exp(−θ e^{−ξℓ} y / (1 + θ σ_ℓ))`.

## Proof

Put `k = θ e^{−ξℓ} y`, `β = k ξ²/2`, `D₀ = 1 + θ σ_ℓ` and
`Φ(a, v) = D(a)^{−1} exp(−k e^{ξ v} / D(a))`, `D(a) = D₀ − β a`.
On `{D > 0}`, `∂_a Φ · e^{ξ v} + ½ ∂²_v Φ = 0` (`itoGen_lapPhi`): this is the blueprint's function
`F(v, J) = G_{ℓ − ξ⁻¹ log(J/J₀)}(e^{ξ v}/(ξ² J))` written in `a = J − J₀`; `D` is affine in `a` and `D(x_ℓ) = 1` at the
level `x_ℓ = (e^{ξℓ} − 1)/(ξ² y)`. Hence `Φ(A_t, V_t)` is a martingale up to `τ(ℓ)`: InteractingSLE's localized Itô
formula `Ito.martingale_itoLocalized` (no MathFin in its imports), applied to the canonical Brownian motion re-zeroed at
time `0` in its natural filtration (`isFilteredBrownianReal_zeroBM`, the `IsFilteredBrownianReal` bridge) and to the
stopping time `σ_n = n ∧ inf{u : |V_u| ≥ n or ξ² y A_u ≥ e^{ξℓ} − 1}` (LBMHigherDim `DMS.hitLeAfter`). So
`E Φ(A_{σ_n}, V_{σ_n}) = Φ(0, 0) = D₀^{−1} e^{−k/D₀}` for every `n`; `0 ≤ Φ ≤ 1` on the stopped range, and a.s.
`σ_n = τ(ℓ)` for large `n` as soon as the level is reached (recurrence, R1.3), where `Φ(A_τ, V_τ) = e^{−θ Y_ℓ}`.
Bounded convergence concludes.

## Main results

* `lintegral_exp_neg_fwdY` — **headline** (exact statement of `planning/drafts/PLAN-CD/ProbeR.lean`): the soft-start
  form below with R1's recurrence `CriticalCase.Prob.ae_fwdA_tendsto_top` (`CriticalCase/CD/Radial/CritLaw.lean`, R1.3).
* `lintegral_exp_neg_fwdY_of_recurrence` — the identity from the recurrence hypothesis (R1.3); the conditional
  soft-start form (closes no node).
* `isFilteredBrownianReal_zeroBM` — the bridge `realWienerLaw`/`realFilt` → `InteractingSLE.IsFilteredBrownianReal`.
* `itoGen_lapPhi` — the generator identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace CriticalCase.Prob

open LBMHigherDim.DMS ConformalDimension.Radial

/-- `σ_ℓ = (1 − e^{−ξℓ})/2`. -/
def sigmaU (ξ ℓ : ℝ) : ℝ := (1 - Real.exp (-(ξ * ℓ))) / 2

/-! ### The `IsFilteredBrownianReal` bridge -/

/-- The canonical path re-zeroed at time `0`: `s ↦ w_s − w_0`. -/
def zpath (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun s => w s - w 0, by fun_prop⟩

@[simp] theorem zpath_apply (w : C(ℝ≥0, ℝ)) (s : ℝ≥0) : zpath w s = w s - w 0 := rfl

theorem zpath_zero (w : C(ℝ≥0, ℝ)) : zpath w 0 = 0 := by simp

theorem zpath_of_zero {w : C(ℝ≥0, ℝ)} (hw : w 0 = 0) : zpath w = w := by
  ext s; simp [hw]

/-- `zpath` is adapted: `realFilt t`-measurable into `realFilt t`. -/
theorem measurable_zpath_realFilt (t : ℝ≥0) : Measurable[realFilt t, realFilt t] zpath :=
  measurable_realFilt_of_eval fun _ hr =>
    (measurable_eval_realFilt hr).sub (measurable_eval_realFilt (zero_le : (0 : ℝ≥0) ≤ t))

theorem measurable_zpath : Measurable zpath :=
  ContinuousMap.measurable_iff_eval.2 fun s =>
    (ContinuousMap.measurable_eval s).sub (ContinuousMap.measurable_eval 0)

/-- The re-zeroed canonical process `B_t(w) = w_t − w_0`. -/
def zeroBM (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ := zpath w t

theorem driftBMLaw_zero_zero : LBMHigherDim.driftBMLaw 0 0 = BouRabeeGwynne.realWienerLaw := by
  have e : LBMHigherDim.driftPath 0 0 = id := by
    funext w; ext t; simp
  rw [LBMHigherDim.driftBMLaw, e, Measure.map_id]

/-- Simple Markov property of the Wiener law (set form): for `A ∈ realFilt s` and measurable `S`,
`W(A ∩ {w(s + ·) − w(s) ∈ S}) = W(A) · W(S)`. -/
theorem measure_inter_realShift {s : ℝ≥0} {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet[realFilt s] A)
    {S : Set C(ℝ≥0, ℝ)} (hS : MeasurableSet S) :
    BouRabeeGwynne.realWienerLaw (A ∩ realShift s ⁻¹' S) =
      BouRabeeGwynne.realWienerLaw A * BouRabeeGwynne.realWienerLaw S := by
  have h := setLIntegral_realShift_driftBMLaw (a := 0) hA (F := S.indicator fun _ => (1 : ℝ≥0∞))
    (measurable_const.indicator hS)
  rw [driftBMLaw_zero_zero] at h
  have hAm : MeasurableSet A := realFilt.le s _ hA
  have hpre : MeasurableSet (realShift s ⁻¹' S) := measurable_realShift s hS
  rw [lintegral_indicator_const hS, one_mul] at h
  rw [← h]
  have e : (fun V => S.indicator (fun _ => (1 : ℝ≥0∞)) (realShift s V)) =
      (realShift s ⁻¹' S).indicator fun _ => 1 := by
    funext V; by_cases hV : realShift s V ∈ S <;> simp [hV]
  rw [e, lintegral_indicator_const hpre, one_mul, Measure.restrict_apply hpre, inter_comm]

/-- **The bridge** (CD-R R2.1, "Bridge `realWienerLaw`/`realFilt` → `IsFilteredBrownianReal`"): the re-zeroed canonical
process is a Brownian motion in the natural filtration of the canonical path, under the Wiener law. -/
theorem isFilteredBrownianReal_zeroBM :
    InteractingSLE.IsFilteredBrownianReal realFilt zeroBM BouRabeeGwynne.realWienerLaw := by
  refine ⟨?_, ?_, ?_⟩
  · have h := BouRabeeGwynne.isBrownianReal_realWienerLaw.shift 0
    simp only [zero_add] at h
    exact h
  · intro t
    exact (measurable_eval_realFilt le_rfl).sub (measurable_eval_realFilt (zero_le : (0 : ℝ≥0) ≤ t))
  · intro s t hst
    rw [Indep_iff]
    rintro _ A ⟨C, hC, rfl⟩ hA
    have e : (fun ω => zeroBM t ω - zeroBM s ω) ⁻¹' C =
        realShift s ⁻¹' {V : C(ℝ≥0, ℝ) | V (t - s) ∈ C} := by
      ext ω
      simp only [zeroBM, zpath_apply, mem_preimage, realShift_apply, mem_ofPred_eq,
        add_tsub_cancel_of_le hst]
      ring_nf
    have hS : MeasurableSet {V : C(ℝ≥0, ℝ) | V (t - s) ∈ C} :=
      (ContinuousMap.measurable_eval (t - s)) hC
    rw [e, inter_comm, measure_inter_realShift hA hS, mul_comm]
    congr 1
    have h1 := measure_inter_realShift (MeasurableSet.univ : MeasurableSet[realFilt s] univ) hS
    rw [univ_inter, measure_univ, one_mul] at h1
    exact h1.symm

/-! ### The test function `Φ` and the generator identity -/

/-- `D(a) = D₀ − (k ξ²/2) a`. -/
def lapD (ξ D0 k a : ℝ) : ℝ := D0 - k * ξ ^ 2 / 2 * a

/-- `Φ(a, v) = D(a)⁻¹ exp(−k e^{ξ v} D(a)⁻¹)`. -/
def lapPhi (ξ D0 k : ℝ) (p : ℝ × ℝ) : ℝ :=
  (lapD ξ D0 k p.1)⁻¹ * Real.exp (-(k * Real.exp (ξ * p.2) * (lapD ξ D0 k p.1)⁻¹))

/-- The open set `{D > 0}` where `Φ` is smooth. -/
def lapU (ξ D0 k : ℝ) : Set (ℝ × ℝ) := {p | 0 < lapD ξ D0 k p.1}

section TestFunction

variable {ξ D0 k : ℝ}

theorem continuous_lapD : Continuous (lapD ξ D0 k) := by unfold lapD; fun_prop

theorem isOpen_lapU : IsOpen (lapU ξ D0 k) :=
  isOpen_lt continuous_const (continuous_lapD.comp continuous_fst)

theorem contDiffOn_lapPhi : ContDiffOn ℝ 3 (lapPhi ξ D0 k) (lapU ξ D0 k) := by
  have hD : ContDiff ℝ 3 fun p : ℝ × ℝ => lapD ξ D0 k p.1 :=
    contDiff_const.sub (contDiff_const.mul contDiff_fst)
  have hinv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (lapD ξ D0 k p.1)⁻¹) (lapU ξ D0 k) :=
    hD.contDiffOn.inv fun p hp => ne_of_gt hp
  have hexp : ContDiff ℝ 3 fun p : ℝ × ℝ => Real.exp (ξ * p.2) :=
    (contDiff_const.mul contDiff_snd).exp
  exact hinv.mul ((contDiff_const.mul hexp).contDiffOn.mul hinv).neg.exp

/-- `∂_a Φ` (`u = D⁻¹`, `e = e^{ξ v}`, `g = e^{−k e u}`): `(kξ²/2) u² g (1 − k e u)`. -/
theorem hasDerivAt_lapPhi_fst {a v : ℝ} (ha : 0 < lapD ξ D0 k a) :
    HasDerivAt (fun s => lapPhi ξ D0 k (s, v))
      (k * ξ ^ 2 / 2 * (lapD ξ D0 k a)⁻¹ ^ 2 *
        Real.exp (-(k * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹)) *
        (1 - k * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹)) a := by
  have hD : HasDerivAt (fun s => lapD ξ D0 k s) (-(k * ξ ^ 2 / 2 * 1)) a :=
    ((hasDerivAt_id a).const_mul (k * ξ ^ 2 / 2)).const_sub D0
  have hu := hD.inv (ne_of_gt ha)
  have hg := ((hu.const_mul (k * Real.exp (ξ * v))).neg).exp
  have h := hu.mul hg
  refine h.congr_deriv ?_
  have hne : lapD ξ D0 k a ≠ 0 := ne_of_gt ha
  simp only [Pi.inv_apply, Pi.neg_apply]
  field_simp
  ring

/-- `∂_v Φ = −k ξ e u² g`. -/
theorem hasDerivAt_lapPhi_snd (a v : ℝ) :
    HasDerivAt (fun t => lapPhi ξ D0 k (a, t))
      (-(k * ξ * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹ ^ 2 *
        Real.exp (-(k * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹)))) v := by
  have he : HasDerivAt (fun t => Real.exp (ξ * t)) (Real.exp (ξ * v) * (ξ * 1)) v :=
    ((hasDerivAt_id v).const_mul ξ).exp
  have hg := (((he.const_mul k).mul_const (lapD ξ D0 k a)⁻¹).neg).exp
  have h := hg.const_mul (lapD ξ D0 k a)⁻¹
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- `∂²_v Φ = −k ξ² e u² g + k² ξ² e² u³ g`. -/
theorem hasDerivAt_lapPhi_snd_snd (a v : ℝ) :
    HasDerivAt (fun t => -(k * ξ * Real.exp (ξ * t) * (lapD ξ D0 k a)⁻¹ ^ 2 *
        Real.exp (-(k * Real.exp (ξ * t) * (lapD ξ D0 k a)⁻¹))))
      (-(k * ξ ^ 2 * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹ ^ 2 *
          Real.exp (-(k * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹))) +
        k ^ 2 * ξ ^ 2 * Real.exp (ξ * v) ^ 2 * (lapD ξ D0 k a)⁻¹ ^ 3 *
          Real.exp (-(k * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹))) v := by
  have he : HasDerivAt (fun t => Real.exp (ξ * t)) (Real.exp (ξ * v) * (ξ * 1)) v :=
    ((hasDerivAt_id v).const_mul ξ).exp
  have hg := (((he.const_mul k).mul_const (lapD ξ D0 k a)⁻¹).neg).exp
  have h := ((((he.const_mul k).const_mul ξ).mul_const ((lapD ξ D0 k a)⁻¹ ^ 2)).mul hg).neg
  have hf : (fun t => -(k * ξ * Real.exp (ξ * t) * (lapD ξ D0 k a)⁻¹ ^ 2 *
        Real.exp (-(k * Real.exp (ξ * t) * (lapD ξ D0 k a)⁻¹)))) =
      fun t => -(ξ * (k * Real.exp (ξ * t)) * (lapD ξ D0 k a)⁻¹ ^ 2 *
        Real.exp (-(k * Real.exp (ξ * t) * (lapD ξ D0 k a)⁻¹))) := by
    funext t; ring
  rw [hf]
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- The directional derivative along `(1, 0)` from a one-variable derivative. -/
theorem fderiv_apply_one_zero {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) {d : ℝ}
    (hd : HasDerivAt (fun s => F (s, p.2)) d p.1) : fderiv ℝ F p (1, 0) = d := by
  have hc : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h := hF.hasFDerivAt.comp_hasDerivAt p.1 hc
  exact h.unique hd

/-- The directional derivative along `(0, 1)` from a one-variable derivative. -/
theorem fderiv_apply_zero_one {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) {d : ℝ}
    (hd : HasDerivAt (fun t => F (p.1, t)) d p.2) : fderiv ℝ F p (0, 1) = d := by
  have hc : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h := hF.hasFDerivAt.comp_hasDerivAt p.2 hc
  exact h.unique hd

theorem differentiableAt_lapPhi {p : ℝ × ℝ} (hp : p ∈ lapU ξ D0 k) :
    DifferentiableAt ℝ (lapPhi ξ D0 k) p :=
  (contDiffOn_lapPhi.contDiffAt (isOpen_lapU.mem_nhds hp)).differentiableAt (by norm_num)

/-- **The generator identity**: on `{D > 0}`, `∂_a Φ(a, v) e^{ξ v} + ½ ∂²_v Φ(a, v) = 0`. -/
theorem itoGen_lapPhi {p : ℝ × ℝ} (hp : p ∈ lapU ξ D0 k) :
    InteractingSLE.Ito.itoGen (lapPhi ξ D0 k) p (Real.exp (ξ * p.2)) = 0 := by
  obtain ⟨a, v⟩ := p
  have hU : ∀ t : ℝ, ((a, t) : ℝ × ℝ) ∈ lapU ξ D0 k := fun t => hp
  -- first-order part
  have h1 : InteractingSLE.Ito.partialFst (lapPhi ξ D0 k) (a, v) (Real.exp (ξ * v)) =
      Real.exp (ξ * v) * (k * ξ ^ 2 / 2 * (lapD ξ D0 k a)⁻¹ ^ 2 *
        Real.exp (-(k * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹)) *
        (1 - k * Real.exp (ξ * v) * (lapD ξ D0 k a)⁻¹)) := by
    rw [InteractingSLE.Ito.partialFst_apply]
    have e : ((Real.exp (ξ * v), (0 : ℝ)) : ℝ × ℝ) = Real.exp (ξ * v) • ((1 : ℝ), (0 : ℝ)) := by
      simp
    rw [e, ContinuousLinearMap.map_smul, smul_eq_mul,
      fderiv_apply_one_zero (differentiableAt_lapPhi hp) (hasDerivAt_lapPhi_fst hp)]
  -- second-order part
  have hC : ContDiffAt ℝ 3 (lapPhi ξ D0 k) (a, v) := contDiffOn_lapPhi.contDiffAt (isOpen_lapU.mem_nhds hp)
  have hc : DifferentiableAt ℝ (fderiv ℝ (lapPhi ξ D0 k)) (a, v) :=
    (hC.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hev : HasFDerivAt (fun q => fderiv ℝ (lapPhi ξ D0 k) q ((0 : ℝ), (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ (lapPhi ξ D0 k)) (a, v)))
      (a, v) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (a, v) hc.hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ => ((a, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v a).prodMk (hasDerivAt_id v)
  have h2a := hev.comp_hasDerivAt v hcurve
  have hfun : ((fun q => fderiv ℝ (lapPhi ξ D0 k) q ((0 : ℝ), (1 : ℝ))) ∘ fun t : ℝ => ((a, t) : ℝ × ℝ)) =
      fun t => -(k * ξ * Real.exp (ξ * t) * (lapD ξ D0 k a)⁻¹ ^ 2 *
        Real.exp (-(k * Real.exp (ξ * t) * (lapD ξ D0 k a)⁻¹))) := by
    funext t
    exact fderiv_apply_zero_one (differentiableAt_lapPhi (hU t)) (hasDerivAt_lapPhi_snd a t)
  rw [hfun] at h2a
  have h2 := h2a.unique (hasDerivAt_lapPhi_snd_snd a v)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply] at h2
  unfold InteractingSLE.Ito.itoGen InteractingSLE.Ito.partialSndSnd
  rw [h1, h2]
  ring

/-- On `[0, x] × ℝ` with `D(x) ≥ 1` (and `k, β ≥ 0`): `0 ≤ Φ ≤ 1`. -/
theorem lapPhi_mem_Icc {p : ℝ × ℝ} (hk : 0 ≤ k) (hD : 1 ≤ lapD ξ D0 k p.1) :
    lapPhi ξ D0 k p ∈ Icc (0 : ℝ) 1 := by
  have hpos : 0 < lapD ξ D0 k p.1 := lt_of_lt_of_le one_pos hD
  have hu0 : 0 < (lapD ξ D0 k p.1)⁻¹ := inv_pos.2 hpos
  have hu1 : (lapD ξ D0 k p.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
  have hg1 : Real.exp (-(k * Real.exp (ξ * p.2) * (lapD ξ D0 k p.1)⁻¹)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (mul_nonneg hk (Real.exp_pos _).le) hu0.le
  refine ⟨mul_nonneg hu0.le (Real.exp_pos _).le, ?_⟩
  calc lapPhi ξ D0 k p ≤ 1 * 1 :=
        mul_le_mul hu1 hg1 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

end TestFunction

/-! ### Parameters -/

/-- `D₀ = 1 + θ σ_ℓ`. -/
def lapD0 (ξ θ ℓ : ℝ) : ℝ := 1 + θ * sigmaU ξ ℓ

/-- `k = θ e^{−ξℓ} y`. -/
def lapK (ξ y θ ℓ : ℝ) : ℝ := θ * Real.exp (-(ξ * ℓ)) * y

/-- The level `x_ℓ = (e^{ξℓ} − 1)/(ξ² y)` of `A` at `τ(ℓ)`. -/
def lapX (ξ y ℓ : ℝ) : ℝ := (Real.exp (ξ * ℓ) - 1) / (ξ ^ 2 * y)

section Params

variable {ξ y θ ℓ : ℝ}

theorem lapK_nonneg (hy : 0 < y) (hθ : 0 ≤ θ) : 0 ≤ lapK ξ y θ ℓ :=
  mul_nonneg (mul_nonneg hθ (Real.exp_pos _).le) hy.le

/-- `D(x_ℓ) = 1`. -/
theorem lapD_lapX (hξ : 0 < ξ) (hy : 0 < y) :
    lapD ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ) (lapX ξ y ℓ) = 1 := by
  have hE : Real.exp (-(ξ * ℓ)) * Real.exp (ξ * ℓ) = 1 := by rw [← Real.exp_add]; simp
  unfold lapD lapD0 lapK lapX sigmaU
  have hξy : ξ ^ 2 * y ≠ 0 := by positivity
  field_simp
  linear_combination (-θ) * hE

/-- `D(a) ≥ 1` for `a ≤ x_ℓ`. -/
theorem one_le_lapD (hξ : 0 < ξ) (hy : 0 < y) (hθ : 0 ≤ θ) {a : ℝ} (ha : a ≤ lapX ξ y ℓ) :
    1 ≤ lapD ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ) a := by
  have h1 := lapD_lapX (θ := θ) (ℓ := ℓ) hξ hy
  unfold lapD at h1 ⊢
  have hk : 0 ≤ lapK ξ y θ ℓ * ξ ^ 2 / 2 := by have := lapK_nonneg (ξ := ξ) (ℓ := ℓ) hy hθ; positivity
  have := mul_le_mul_of_nonneg_left ha hk
  linarith

/-- `Φ(0, 0)` is the right-hand side of the Laplace transform. -/
theorem lapPhi_zero (ξ y θ ℓ : ℝ) :
    lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ) (0, 0) =
      (1 + θ * sigmaU ξ ℓ)⁻¹ * Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * sigmaU ξ ℓ)) := by
  simp only [lapPhi, lapD, lapD0, lapK, mul_zero, sub_zero, Real.exp_zero, mul_one]
  rw [neg_div, div_eq_mul_inv]

end Params

/-! ### The localizing stopping time -/

/-- The localizing path `u ↦ min(n − |w_u − w_0|, (e^{ξℓ} − 1) − ξ² y A_u(w − w_0))`. -/
def locPath (ξ y ℓ : ℝ) (n : ℕ) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => min ((n : ℝ) - |zpath w u|) (Real.exp (ξ * ℓ) - 1 - ξ ^ 2 * y * fwdA ξ (zpath w) u),
    (continuous_const.sub (continuous_abs.comp (zpath w).continuous)).min
      (continuous_const.sub (continuous_const.mul
        ((continuous_fwdA ξ (zpath w)).comp NNReal.continuous_coe)))⟩

@[simp] theorem locPath_apply (ξ y ℓ : ℝ) (n : ℕ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    locPath ξ y ℓ n w u =
      min ((n : ℝ) - |zpath w u|) (Real.exp (ξ * ℓ) - 1 - ξ ^ 2 * y * fwdA ξ (zpath w) u) := rfl

/-- The first time the localizing path is `≤ 0`. -/
def locHit (ξ y ℓ : ℝ) (n : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  hitLeAfter (locPath ξ y ℓ n) 0 (fun _ => ((0 : ℝ≥0) : ℝ≥0∞)) w

/-- `σ_n = n ∧ locHit` (finite). -/
def locStop (ξ y ℓ : ℝ) (n : ℕ) (w : C(ℝ≥0, ℝ)) : ℝ≥0 := (min (n : ℝ≥0∞) (locHit ξ y ℓ n w)).toNNReal

section Stop

variable {ξ y ℓ : ℝ} {n : ℕ}

theorem coe_locStop (w : C(ℝ≥0, ℝ)) :
    ((locStop ξ y ℓ n w : ℝ≥0) : ℝ≥0∞) = min (n : ℝ≥0∞) (locHit ξ y ℓ n w) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_left _ _))

theorem locStop_le (w : C(ℝ≥0, ℝ)) : locStop ξ y ℓ n w ≤ n := by
  have h := coe_locStop (ξ := ξ) (y := y) (ℓ := ℓ) (n := n) w
  have h2 : ((locStop ξ y ℓ n w : ℝ≥0) : ℝ≥0∞) ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
    rw [h]; exact (min_le_left _ _).trans (by simp)
  exact_mod_cast h2

theorem locStop_le_locHit (w : C(ℝ≥0, ℝ)) : ((locStop ξ y ℓ n w : ℝ≥0) : ℝ≥0∞) ≤ locHit ξ y ℓ n w := by
  rw [coe_locStop]; exact min_le_right _ _

theorem isAdaptedPath_locPath : IsAdaptedPath (locPath ξ y ℓ n) := fun u => by
  have hz : Measurable[realFilt u] fun w : C(ℝ≥0, ℝ) => zpath w u :=
    (measurable_eval_realFilt le_rfl).comp (measurable_zpath_realFilt u)
  have hA : Measurable[realFilt u] fun w : C(ℝ≥0, ℝ) => fwdA ξ (zpath w) u :=
    (measurable_fwdA_realFilt ξ u).comp (measurable_zpath_realFilt u)
  have hc : Continuous fun q : ℝ × ℝ =>
      min ((n : ℝ) - |q.1|) (Real.exp (ξ * ℓ) - 1 - ξ ^ 2 * y * q.2) := by fun_prop
  exact hc.measurable.comp (hz.prodMk hA)

theorem isStoppingTime_locStop :
    IsStoppingTime realFilt fun w => ((locStop ξ y ℓ n w : ℝ≥0) : WithTop ℝ≥0) := by
  have h1 := isStoppingTime_hitLeAfter (isAdaptedPath_locPath (ξ := ξ) (y := y) (ℓ := ℓ) (n := n)) 0
    (isStoppingTime_const realFilt (0 : ℝ≥0))
  have h2 := (isStoppingTime_const realFilt (n : ℝ≥0)).min h1
  convert h2 using 1
  funext w
  exact coe_locStop w

theorem locPath_zero (hℓ : 0 ≤ ℓ) (hξ : 0 ≤ ξ) (w : C(ℝ≥0, ℝ)) : 0 ≤ locPath ξ y ℓ n w 0 := by
  have h1 : (1 : ℝ) ≤ Real.exp (ξ * ℓ) := Real.one_le_exp (mul_nonneg hξ hℓ)
  simp only [locPath_apply, zpath_zero, abs_zero, sub_zero, NNReal.coe_zero, fwdA_zero, mul_zero]
  exact le_min (Nat.cast_nonneg n) (by linarith)

/-- Up to the first passage, the localizing path is nonnegative. -/
theorem locPath_nonneg (hℓ : 0 ≤ ℓ) (hξ : 0 ≤ ξ) {w : C(ℝ≥0, ℝ)} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ locHit ξ y ℓ n w) : 0 ≤ locPath ξ y ℓ n w t := by
  by_contra hneg
  rw [not_le] at hneg
  have h0 := locPath_zero (y := y) (n := n) hℓ hξ w
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t) ((locPath ξ y ℓ n w).continuous.continuousOn)
    ⟨hneg.le, h0⟩
  have hut : u ≠ t := fun h => by rw [h] at hu0; linarith
  have hlt : u < t := lt_of_le_of_ne hu.2 hut
  have hle : locHit ξ y ℓ n w ≤ u := hitLeAfter_le (by simp) hu0.le
  have : (t : ℝ≥0∞) ≤ u := ht.trans hle
  exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hlt)

theorem abs_zpath_le (hℓ : 0 ≤ ℓ) (hξ : 0 ≤ ξ) {w : C(ℝ≥0, ℝ)} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ locHit ξ y ℓ n w) : |zpath w t| ≤ n := by
  have h := locPath_nonneg hℓ hξ ht
  rw [locPath_apply] at h
  linarith [min_le_left ((n : ℝ) - |zpath w t|) (Real.exp (ξ * ℓ) - 1 - ξ ^ 2 * y * fwdA ξ (zpath w) t)]

theorem fwdA_zpath_le (hℓ : 0 ≤ ℓ) (hξ : 0 < ξ) (hy : 0 < y) {w : C(ℝ≥0, ℝ)} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ locHit ξ y ℓ n w) : fwdA ξ (zpath w) t ≤ lapX ξ y ℓ := by
  have h := locPath_nonneg hℓ hξ.le ht
  rw [locPath_apply] at h
  have h2 := h.trans (min_le_right ((n : ℝ) - |zpath w t|)
    (Real.exp (ξ * ℓ) - 1 - ξ ^ 2 * y * fwdA ξ (zpath w) t))
  rw [lapX, le_div_iff₀ (by positivity)]
  linarith

end Stop

/-! ### Optional stopping at `σ_n` (localized Itô formula) -/

section Stopped

variable {ξ y θ ℓ : ℝ}

/-- **Optional stopping at `σ_n`**: `Φ(A_{t∧σ_n}, V_{t∧σ_n})` is a martingale (InteractingSLE's localized Itô formula,
the generator vanishing on the stopped range), hence `E Φ(A_{σ_n}, V_{σ_n}) = Φ(0, 0)` (paths re-zeroed at `0`). -/
theorem integral_lapPhi_locStop (hξ : 0 < ξ) (hy : 0 < y) (hθ : 0 ≤ θ) (hℓ : 0 ≤ ℓ) (n : ℕ) :
    Integrable (fun w => lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ)
        (fwdA ξ (zpath w) (locStop ξ y ℓ n w), zpath w (locStop ξ y ℓ n w)))
        BouRabeeGwynne.realWienerLaw ∧
    ∫ w, lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ)
        (fwdA ξ (zpath w) (locStop ξ y ℓ n w), zpath w (locStop ξ y ℓ n w)) ∂BouRabeeGwynne.realWienerLaw =
      lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ) (0, 0) := by
  set D0 := lapD0 ξ θ ℓ with hD0
  set k := lapK ξ y θ ℓ with hk
  set Φ := lapPhi ξ D0 k with hΦ
  set σ : C(ℝ≥0, ℝ) → ℝ≥0 := locStop ξ y ℓ n with hσdef
  set Λ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t w => fwdA ξ (zpath w) t with hΛdef
  set lam : ℝ → C(ℝ≥0, ℝ) → ℝ := fun s w => Real.exp (ξ * zpath w s.toNNReal) with hlamdef
  set Kc : Set (ℝ × ℝ) := Icc 0 (lapX ξ y ℓ) ×ˢ Icc (-(n : ℝ)) n with hKcdef
  have hKc : IsCompact Kc := isCompact_Icc.prod isCompact_Icc
  have hKmem : ∀ p ∈ Kc, 1 ≤ lapD ξ D0 k p.1 := fun p hp => one_le_lapD hξ hy hθ hp.1.2
  have hKU : Kc ⊆ lapU ξ D0 k := fun p hp => lt_of_lt_of_le one_pos (hKmem p hp)
  have hσle : ∀ w (t : ℝ≥0), t ≤ σ w → (t : ℝ≥0∞) ≤ locHit ξ y ℓ n w := fun w t ht =>
    (ENNReal.coe_le_coe.2 ht).trans (locStop_le_locHit w)
  have hK : ∀ w (t : ℝ≥0), t ≤ σ w → (Λ t w, zeroBM t w) ∈ Kc := by
    intro w t ht
    refine ⟨⟨fwdA_nonneg ξ _ t.2, fwdA_zpath_le hℓ hξ hy (hσle w t ht)⟩, ?_⟩
    exact abs_le.1 (abs_zpath_le hℓ hξ.le (hσle w t ht))
  have hσ := isStoppingTime_locStop (ξ := ξ) (y := y) (ℓ := ℓ) (n := n)
  have hΛm : ∀ t, Measurable[realFilt t] fun w => Λ (min t (σ w)) w := by
    intro t
    have hu : StronglyAdapted realFilt Λ := fun t =>
      ((measurable_fwdA_realFilt ξ t).comp (measurable_zpath_realFilt t)).stronglyMeasurable
    have hcont : ∀ w, Continuous fun t : ℝ≥0 => Λ t w := fun w =>
      (continuous_fwdA ξ (zpath w)).comp NNReal.continuous_coe
    have h := ((hu.stoppedProcess hcont hσ) t).measurable
    convert h using 1
    funext w
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  have hlam : ∀ w, IntervalIntegrable (lam · w) volume 0 (σ w) := fun w =>
    (continuous_expFwd ξ (zpath w)).intervalIntegrable _ _
  have hΛ : ∀ w (t : ℝ≥0), t ≤ σ w → Λ t w = Λ 0 w + ∫ s in (0 : ℝ)..t, lam s w := by
    intro w t _
    simp only [hΛdef, hlamdef, NNReal.coe_zero, fwdA_zero, zero_add]
    rfl
  have hKb : ∀ w, ∫ s in (0 : ℝ)..(σ w), ‖lam s w‖ ≤ n * Real.exp (ξ * n) := by
    intro w
    have hb : ∀ s ∈ Icc (0 : ℝ) (σ w), ‖lam s w‖ ≤ Real.exp (ξ * n) := by
      intro s hs
      have hs' : s.toNNReal ≤ σ w := Real.toNNReal_le_iff_le_coe.2 hs.2
      have h1 := abs_zpath_le hℓ hξ.le (hσle w _ hs')
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hξ.le)
    calc ∫ s in (0 : ℝ)..(σ w), ‖lam s w‖ ≤ ∫ s in (0 : ℝ)..(σ w), Real.exp (ξ * n) :=
          intervalIntegral.integral_mono_on (σ w).2 (hlam w).norm intervalIntegrable_const hb
      _ = (σ w) * Real.exp (ξ * n) := by simp
      _ ≤ n * Real.exp (ξ * n) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast locStop_le w
  have hM : Martingale (fun t w => Φ (Λ (min t (σ w)) w, zeroBM (min t (σ w)) w) -
      ∫ s in (0 : ℝ)..(min t (σ w) : ℝ≥0), InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal w, zeroBM s.toNNReal w)
        (lam s w)) realFilt BouRabeeGwynne.realWienerLaw :=
    InteractingSLE.Ito.martingale_itoLocalized isFilteredBrownianReal_zeroBM
      (fun w => (zpath w).continuous) isOpen_lapU contDiffOn_lapPhi hKc hKU hσ hΛm hlam hΛ hKb hK
  -- the generator term vanishes on the stopped range
  have hgen : ∀ w, ∫ s in (0 : ℝ)..(σ w : ℝ), InteractingSLE.Ito.itoGen Φ
      (Λ s.toNNReal w, zeroBM s.toNNReal w) (lam s w) = 0 := by
    intro w
    have h0 : ∀ s ∈ uIcc (0 : ℝ) (σ w), InteractingSLE.Ito.itoGen Φ
        (Λ s.toNNReal w, zeroBM s.toNNReal w) (lam s w) = 0 := by
      intro s hs
      rw [uIcc_of_le (NNReal.coe_nonneg (σ w))] at hs
      have hs' : s.toNNReal ≤ σ w := Real.toNNReal_le_iff_le_coe.2 hs.2
      exact itoGen_lapPhi (hKU (hK w _ hs'))
    rw [intervalIntegral.integral_congr h0]
    simp
  have hFn : ∀ w, (Φ (Λ (min (n : ℝ≥0) (σ w)) w, zeroBM (min (n : ℝ≥0) (σ w)) w) -
      ∫ s in (0 : ℝ)..(min (n : ℝ≥0) (σ w) : ℝ≥0), InteractingSLE.Ito.itoGen Φ
        (Λ s.toNNReal w, zeroBM s.toNNReal w) (lam s w)) =
      Φ (fwdA ξ (zpath w) (σ w), zpath w (σ w)) := by
    intro w
    rw [min_eq_right (locStop_le w), hgen w, sub_zero]
    rfl
  have hF0 : ∀ w, (Φ (Λ (min (0 : ℝ≥0) (σ w)) w, zeroBM (min (0 : ℝ≥0) (σ w)) w) -
      ∫ s in (0 : ℝ)..(min (0 : ℝ≥0) (σ w) : ℝ≥0), InteractingSLE.Ito.itoGen Φ
        (Λ s.toNNReal w, zeroBM s.toNNReal w) (lam s w)) = Φ (0, 0) := by
    intro w
    simp only [zero_le, min_eq_left, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, hΛdef,
      fwdA_zero, zeroBM, zpath_zero]
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hint
  have hInt := hM.integrable (n : ℝ≥0)
  refine ⟨hInt.congr (Eventually.of_forall hFn), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall hFn), ← hint, integral_congr_ae (Eventually.of_forall hF0)]
  simp

end Stopped

/-! ### The limit `n → ∞` and the Laplace transform -/

section Limit

variable {ξ y θ ℓ : ℝ}

/-- At the hitting time: `Φ(A_{τ(ℓ)}, V_{τ(ℓ)}) = e^{−θ Y_ℓ}` (`D(x_ℓ) = 1`). -/
theorem lapPhi_fwdTau (hξ : 0 < ξ) (hy : 0 < y) (hℓ : 0 ≤ ℓ) {w : C(ℝ≥0, ℝ)} (hhit : HitsLevel ξ y w ℓ) :
    lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ)
        (fwdA ξ w ((fwdTau ξ y w ℓ).toNNReal : ℝ), w (fwdTau ξ y w ℓ).toNNReal) =
      Real.exp (-(θ * fwdY ξ y w ℓ)) := by
  have hτ0 : 0 ≤ fwdTau ξ y w ℓ := fwdTau_nonneg
  have hA : fwdA ξ w ((fwdTau ξ y w ℓ).toNNReal : ℝ) = lapX ξ y ℓ := by
    rw [Real.coe_toNNReal _ hτ0, lapX, eq_div_iff (by positivity)]
    have := fwdTau_eq hξ hhit hℓ
    linarith [mul_comm (fwdA ξ w (fwdTau ξ y w ℓ)) (ξ ^ 2 * y)]
  simp only [lapPhi]
  rw [hA, lapD_lapX hξ hy, inv_one, one_mul, mul_one, fwdY, lapK]
  congr 1
  rw [show ξ * (w (fwdTau ξ y w ℓ).toNNReal - ℓ) = ξ * w (fwdTau ξ y w ℓ).toNNReal + -(ξ * ℓ) by ring,
    Real.exp_add]
  ring

/-- For a path started at `0` that reaches the level, `σ_n = τ(ℓ)` for all large `n`. -/
theorem eventually_locStop_eq (hξ : 0 < ξ) (hℓ : 0 ≤ ℓ) {w : C(ℝ≥0, ℝ)} (hw0 : w 0 = 0)
    (hhit : HitsLevel ξ y w ℓ) :
    ∀ᶠ n : ℕ in atTop, locStop ξ y ℓ n w = (fwdTau ξ y w ℓ).toNNReal := by
  set τ := fwdTau ξ y w ℓ with hτ
  have hτ0 : 0 ≤ τ := fwdTau_nonneg
  set τ' : ℝ≥0 := τ.toNNReal with hτ'
  have hτ'coe : (τ' : ℝ) = τ := Real.coe_toNNReal _ hτ0
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := τ')).exists_bound_of_continuousOn
    w.continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (max R τ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : R < n := lt_of_le_of_lt (le_max_left _ _) (hN.trans_le hNn)
  have hnτ : τ < n := lt_of_le_of_lt (le_max_right _ _) (hN.trans_le hNn)
  have hz : zpath w = w := zpath_of_zero hw0
  have hhit_eq : locHit ξ y ℓ n w = τ' := by
    apply le_antisymm
    · refine hitLeAfter_le (by simp) ?_
      rw [locPath_apply, hz, hτ'coe]
      have := fwdTau_eq hξ hhit hℓ
      exact min_le_of_right_le (by rw [← hτ] at this; linarith)
    · by_contra hlt
      rw [not_le] at hlt
      have hne : locHit ξ y ℓ n w ≠ ⊤ := ne_top_of_lt hlt
      obtain ⟨-, hle⟩ := hitLeAfter_spec hne
      set u := (locHit ξ y ℓ n w).toNNReal with hu
      have hlt' : (u : ℝ≥0∞) < τ' := by rw [hu, ENNReal.coe_toNNReal hne]; exact hlt
      have hu' : u < τ' := ENNReal.coe_lt_coe.1 hlt'
      have h1 : ‖w u‖ ≤ R := hR u ⟨zero_le, hu'.le⟩
      rw [Real.norm_eq_abs] at h1
      have hut : (u : ℝ) < τ := by rw [← hτ'coe]; exact_mod_cast hu'
      have h2 := fwdA_lt_of_lt_fwdTau (ξ := ξ) (y := y) (ℓ := ℓ) (V := w) (NNReal.coe_nonneg u) hut
      change locPath ξ y ℓ n w u ≤ 0 at hle
      rw [locPath_apply, hz] at hle
      have h3 : 0 < min ((n : ℝ) - |w u|) (Real.exp (ξ * ℓ) - 1 - ξ ^ 2 * y * fwdA ξ w u) :=
        lt_min (by linarith) (by linarith)
      linarith
  have hτn : (τ' : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast]
    exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe, hτ'coe, NNReal.coe_natCast]; exact hnτ.le)
  rw [locStop, hhit_eq, min_eq_right hτn, ENNReal.toNNReal_coe]

/-- **R2a, soft-start form** (CD-R Lemma R2.1 from the recurrence hypothesis R1.3; closes no node): the u-time
Laplace transform of the fresh-start process,
`E_W e^{−θ Y_ℓ} = (1 + θσ_ℓ)^{−1} exp(−θ e^{−ξℓ} y / (1 + θσ_ℓ))`. -/
theorem lintegral_exp_neg_fwdY_of_recurrence {ξ y θ ℓ : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hθ : 0 ≤ θ) (hℓ : 0 ≤ ℓ)
    (hrec : ∀ᵐ V ∂BouRabeeGwynne.realWienerLaw, Tendsto (ConformalDimension.Radial.fwdA ξ V) atTop atTop) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
        ∂BouRabeeGwynne.realWienerLaw =
      ENNReal.ofReal ((1 + θ * sigmaU ξ ℓ)⁻¹ *
        Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * sigmaU ξ ℓ))) := by
  set W := BouRabeeGwynne.realWienerLaw with hW
  set F : ℕ → C(ℝ≥0, ℝ) → ℝ := fun n w => lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ)
    (fwdA ξ (zpath w) (locStop ξ y ℓ n w), zpath w (locStop ξ y ℓ n w)) with hF
  set f : C(ℝ≥0, ℝ) → ℝ := fun w => Real.exp (-(θ * fwdY ξ y w ℓ)) with hf
  have hpos : 0 < ξ ^ 2 * y := by positivity
  have hlim : ∀ᵐ w ∂W, Tendsto (fun n => F n w) atTop (𝓝 (f w)) := by
    filter_upwards [hrec, ae_realWiener_zero] with w hw hw0
    have hhit : HitsLevel ξ y w ℓ := by
      obtain ⟨t, ht1, ht2⟩ := ((hw.eventually_ge_atTop (lapX ξ y ℓ)).and (eventually_ge_atTop 0)).exists
      refine ⟨t, ht2, ?_⟩
      have h := (div_le_iff₀ hpos).1 ht1
      linarith [mul_comm (fwdA ξ w t) (ξ ^ 2 * y)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_locStop_eq hξ hℓ hw0 hhit] with n hn
    simp only [hF, hn, zpath_of_zero hw0]
    exact (lapPhi_fwdTau hξ hy hℓ hhit).symm
  have hbound : ∀ n, ∀ᵐ w ∂W, ‖F n w‖ ≤ 1 := fun n => Eventually.of_forall fun w => by
    have hmem := lapPhi_mem_Icc (ξ := ξ) (D0 := lapD0 ξ θ ℓ)
      (p := (fwdA ξ (zpath w) (locStop ξ y ℓ n w), zpath w (locStop ξ y ℓ n w))) (lapK_nonneg hy hθ)
      (one_le_lapD hξ hy hθ (fwdA_zpath_le hℓ hξ hy (locStop_le_locHit w)))
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  have hmeas : ∀ n, AEStronglyMeasurable (F n) W := fun n =>
    (integral_lapPhi_locStop hξ hy hθ hℓ n).1.aestronglyMeasurable
  have hT := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hmeas (integrable_const 1) hbound hlim
  have hconst : (fun n => ∫ w, F n w ∂W) = fun _ => lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ) (0, 0) :=
    funext fun n => (integral_lapPhi_locStop hξ hy hθ hℓ n).2
  rw [hconst] at hT
  have hval : ∫ w, f w ∂W = lapPhi ξ (lapD0 ξ θ ℓ) (lapK ξ y θ ℓ) (0, 0) :=
    tendsto_nhds_unique hT tendsto_const_nhds
  have hfm : Measurable f :=
    Real.measurable_exp.comp ((measurable_fwdY ξ y ℓ).const_mul θ).neg
  have hfi : Integrable f W := by
    refine (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hθ (mul_nonneg hy.le (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun w => (Real.exp_pos _).le), hval,
    lapPhi_zero]

/-- **R2a headline** (CD-R Lemma R2.1, the u-time Laplace transform of the fresh-start process): for `ξ, y > 0`,
`θ, ℓ ≥ 0`, under the Wiener law, `E e^{−θ Y_ℓ} = (1 + θσ_ℓ)^{−1} exp(−θ e^{−ξℓ} y / (1 + θσ_ℓ))` with
`Y_ℓ = fwdY ξ y V ℓ` and `σ_ℓ = sigmaU ξ ℓ = (1 − e^{−ξℓ})/2`. The soft-start form
`lintegral_exp_neg_fwdY_of_recurrence` with R1's recurrence `ae_fwdA_tendsto_top` (R1.3). -/
theorem lintegral_exp_neg_fwdY {ξ y θ ℓ : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hθ : 0 ≤ θ) (hℓ : 0 ≤ ℓ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (-(θ * ConformalDimension.Radial.fwdY ξ y V ℓ)))
        ∂BouRabeeGwynne.realWienerLaw =
      ENNReal.ofReal ((1 + θ * sigmaU ξ ℓ)⁻¹ *
        Real.exp (-(θ * Real.exp (-(ξ * ℓ)) * y) / (1 + θ * sigmaU ξ ℓ))) :=
  lintegral_exp_neg_fwdY_of_recurrence hξ hy hθ hℓ (ae_fwdA_tendsto_top hξ)

end Limit

end CriticalCase.Prob
