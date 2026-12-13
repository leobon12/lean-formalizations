import CriticalCase.CD.Radial.CritLaw
import LBMHigherDim.DMS.LastExit
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.CDF

/-!
# R2c: the u-time Markov property and the two-sided stationarity of `Y` (packet P-CD-R2c; blueprint CD-R R2.7–R2.10)

Source: CD-R R2.7–R2.10 (`blueprint/CD-R.md`), replacing CD l. 1136–1138 ("reversibility of the stationary CIR diffusion").

* **R2.7** (`CriticalCase.Prob.lintegral_fwdY_shift`): the strong Markov property of the Wiener law at the u-time
  `τ(s) = fwdTau ξ y V s`: `(Y_s, V(τ(s) + ·) − V(τ(s)))` has law `law(Y_s) ⊗ W`; with the pathwise cocycle
  `Y_{s+u}(y, V) = Y_u(Y_s, ϑ_{τ(s)} V)` (`fwdY_add_eq`).
* **R2.8** (`lintegral_qProd_fwdY`): finite-dimensional laws of the fresh-start process are the iterated kernel chains
  `chainE` (`K_g φ (y) = E_W φ(Y_g(y, ·))`).
* **R2.9** (`lintegral_chain_moveAll_of`): time reversal of the stationary chain, from the detailed balance
  `π₀(dx) K_g(x, dy) = π₀(dy) K_g(y, dx)` (R2b's headline `fwdY_reversible`, as hypothesis).
* **R2.10** (`map_yProc_shift_critLaw_of`): the law of `(Y_{c+u})_{u ∈ ℝ}` under `P_* = critLaw` does not depend on
  `c ≥ 0` (conditional on the predecessor headlines R1 and R2b, plan rule D-6; closes no graph node). Route: the
  stationary finite-dimensional laws of the two-sided fresh-start process (`lintegral_qProd_yTwo_of`,
  `lintegral_prod_yTwo_of`), R1's mirror identities on `critInput` (`Markov.yGood_critGlue`), the version `yGood` of
  `Y` that is measurable for the product σ-algebra on `ℝ → ℝ` (`Markov.measurable_yGood`), and uniqueness of a law on
  `ℝ → ℝ` from its finite products (`map_eq_of_lintegral_prod_eq`, via `IsProjectiveLimit.unique`). Neither `hG` nor
  `0 ≤ c` is used (`map_yProc_shift_critLaw_any_of`: every `c ∈ ℝ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.Prob

open ConformalDimension.Radial LBMHigherDim.DMS

/-! ### The fresh-start cocycle (CD-R R2.7, pathwise part) -/

/-- `A_r(ϑ_σ V) = e^{−ξ V_σ} (A_{σ+r}(V) − A_σ(V))`. -/
theorem fwdA_realShift (ξ : ℝ) (σ : ℝ≥0) (V : C(ℝ≥0, ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    fwdA ξ (realShift σ V) r = Real.exp (-(ξ * V σ)) * (fwdA ξ V (σ + r) - fwdA ξ V σ) := by
  rw [fwdA_sub]
  have e1 := intervalIntegral.integral_comp_add_right (fun s : ℝ => Real.exp (ξ * V s.toNNReal)) (σ : ℝ)
    (a := 0) (b := r)
  simp only [zero_add] at e1
  rw [show (σ : ℝ) + r = r + σ from add_comm _ _, ← e1, fwdA, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hr] at hx
  have hx0 : 0 ≤ x := hx.1
  have e2 : (x + (σ : ℝ)).toNNReal = σ + x.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_add, Real.coe_toNNReal _ hx0]
    ring
  simp only [e2, realShift_apply, ← Real.exp_add]
  congr 1
  ring

theorem hitsLevel_mono {ξ y : ℝ} (hξ : 0 < ξ) {V : C(ℝ≥0, ℝ)} {ℓ ℓ' : ℝ} (hℓ : ℓ ≤ ℓ')
    (h : HitsLevel ξ y V ℓ') : HitsLevel ξ y V ℓ := by
  obtain ⟨t, ht, hC⟩ := h
  refine ⟨t, ht, le_trans ?_ hC⟩
  have : Real.exp (ξ * ℓ) ≤ Real.exp (ξ * ℓ') := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hℓ hξ.le)
  linarith

theorem fwdTau_mono {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) {V : C(ℝ≥0, ℝ)} {ℓ ℓ' : ℝ} (hℓ : ℓ ≤ ℓ')
    (h : HitsLevel ξ y V ℓ') : fwdTau ξ y V ℓ ≤ fwdTau ξ y V ℓ' := by
  rw [fwdTau_le_iff hξ hy (hitsLevel_mono hξ hℓ h) fwdTau_nonneg]
  refine le_trans ?_ (fwdTau_mem h)
  have : Real.exp (ξ * ℓ) ≤ Real.exp (ξ * ℓ') := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hℓ hξ.le)
  linarith

theorem fwdY_pos {ξ y : ℝ} (hy : 0 < y) (V : C(ℝ≥0, ℝ)) (ℓ : ℝ) : 0 < fwdY ξ y V ℓ :=
  mul_pos hy (Real.exp_pos _)

/-- The level scaling under the shift: `ξ² Y_s A_r(ϑ_{τ(s)} V) = e^{−ξs} (ξ² y A_{τ(s)+r}(V) − (e^{ξs} − 1))`. -/
theorem sq_mul_fwdY_fwdA_realShift {ξ y : ℝ} (hξ : 0 < ξ) {V : C(ℝ≥0, ℝ)} {s : ℝ} (hs : 0 ≤ s)
    (h : HitsLevel ξ y V s) {r : ℝ} (hr : 0 ≤ r) :
    ξ ^ 2 * fwdY ξ y V s * fwdA ξ (realShift (fwdTau ξ y V s).toNNReal V) r =
      Real.exp (-(ξ * s)) * (ξ ^ 2 * y * fwdA ξ V (fwdTau ξ y V s + r) - (Real.exp (ξ * s) - 1)) := by
  set σ := fwdTau ξ y V s
  have hσ0 : 0 ≤ σ := fwdTau_nonneg
  have hσ := fwdTau_eq hξ h hs
  rw [fwdA_realShift ξ σ.toNNReal V hr, Real.coe_toNNReal _ hσ0, fwdY, ← hσ]
  have e : Real.exp (ξ * (V σ.toNNReal - s)) * Real.exp (-(ξ * V σ.toNNReal)) = Real.exp (-(ξ * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ξ ^ 2 * (y * Real.exp (ξ * (V σ.toNNReal - s))) *
        (Real.exp (-(ξ * V σ.toNNReal)) * (fwdA ξ V (σ + r) - fwdA ξ V σ))
      = (Real.exp (ξ * (V σ.toNNReal - s)) * Real.exp (-(ξ * V σ.toNNReal))) *
          (ξ ^ 2 * y * fwdA ξ V (σ + r) - ξ ^ 2 * y * fwdA ξ V σ) := by ring
    _ = _ := by rw [e]

/-- **Cocycle of the fresh-start times** (CD-R R2.7): `τ(s + u)(y, V) = τ(s)(y, V) + τ(u)(Y_s, ϑ_{τ(s)} V)`. -/
theorem fwdTau_add_eq {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) {V : C(ℝ≥0, ℝ)} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : HitsLevel ξ y V (s + u)) :
    fwdTau ξ (fwdY ξ y V s) (realShift (fwdTau ξ y V s).toNNReal V) u = fwdTau ξ y V (s + u) - fwdTau ξ y V s := by
  set σ := fwdTau ξ y V s
  set V' := realShift σ.toNNReal V
  set y' := fwdY ξ y V s
  have hs' : HitsLevel ξ y V s := hitsLevel_mono hξ (by linarith) h
  have hy' : 0 < y' := fwdY_pos hy V s
  have hσle : σ ≤ fwdTau ξ y V (s + u) := fwdTau_mono hξ hy (by linarith) h
  have hes : 0 < Real.exp (-(ξ * s)) := Real.exp_pos _
  -- the level condition after the shift
  have hiff : ∀ r : ℝ, 0 ≤ r → (Real.exp (ξ * u) - 1 ≤ ξ ^ 2 * y' * fwdA ξ V' r ↔
      Real.exp (ξ * (s + u)) - 1 ≤ ξ ^ 2 * y * fwdA ξ V (σ + r)) := by
    intro r hr
    rw [sq_mul_fwdY_fwdA_realShift hξ hs hs' hr]
    have e1 : Real.exp (ξ * (s + u)) = Real.exp (ξ * s) * Real.exp (ξ * u) := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(ξ * s)) * Real.exp (ξ * s) = 1 := by rw [← Real.exp_add]; simp
    constructor
    · intro hle
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (ξ * s)).le
      have e3 : Real.exp (ξ * s) * (Real.exp (-(ξ * s)) *
          (ξ ^ 2 * y * fwdA ξ V (σ + r) - (Real.exp (ξ * s) - 1))) =
          ξ ^ 2 * y * fwdA ξ V (σ + r) - (Real.exp (ξ * s) - 1) := by
        rw [← mul_assoc, mul_comm (Real.exp (ξ * s)), e2, one_mul]
      rw [e3] at this
      rw [e1]; nlinarith
    · intro hle
      have e3 : Real.exp (ξ * u) - 1 = Real.exp (-(ξ * s)) * (Real.exp (ξ * (s + u)) - Real.exp (ξ * s)) := by
        rw [e1, mul_sub, ← mul_assoc, e2, one_mul]
      rw [e3]
      exact mul_le_mul_of_nonneg_left (by linarith) hes.le
  have hhit' : HitsLevel ξ y' V' u := by
    refine ⟨fwdTau ξ y V (s + u) - σ, by linarith, (hiff _ (by linarith)).2 ?_⟩
    rw [add_sub_cancel]; exact fwdTau_mem h
  apply le_antisymm
  · exact (fwdTau_le_iff hξ hy' hhit' (by linarith)).2 ((hiff _ (by linarith)).2 (by
      rw [add_sub_cancel]; exact fwdTau_mem h))
  · have h1 := (hiff _ fwdTau_nonneg).1 (fwdTau_mem hhit')
    have h2 := (fwdTau_le_iff hξ hy h (add_nonneg fwdTau_nonneg fwdTau_nonneg)).2 h1
    linarith

/-- **Cocycle of the fresh-start process** (CD-R R2.7): `Y_{s+u}(y, V) = Y_u(Y_s(y, V), ϑ_{τ(s)} V)`. -/
theorem fwdY_add_eq {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) {V : C(ℝ≥0, ℝ)} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : HitsLevel ξ y V (s + u)) :
    fwdY ξ (fwdY ξ y V s) (realShift (fwdTau ξ y V s).toNNReal V) u = fwdY ξ y V (s + u) := by
  have hτ := fwdTau_add_eq hξ hy hs hu h
  set σ := fwdTau ξ y V s with hσdef
  set y' := fwdY ξ y V s with hy'
  set τ' := fwdTau ξ y' (realShift σ.toNNReal V) u with hτ'
  have hσ0 : 0 ≤ σ := fwdTau_nonneg
  have hσle : σ ≤ fwdTau ξ y V (s + u) := fwdTau_mono hξ hy (by linarith) h
  have e : σ.toNNReal + τ'.toNNReal = (fwdTau ξ y V (s + u)).toNNReal := by
    apply NNReal.eq
    rw [hτ, NNReal.coe_add, Real.coe_toNNReal _ hσ0, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ (by linarith)]
    ring
  show y' * Real.exp (ξ * (realShift σ.toNNReal V τ'.toNNReal - u)) = fwdY ξ y V (s + u)
  rw [realShift_apply, e, hy', fwdY, fwdY, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### The strong Markov property at `τ(s)` (CD-R R2.7) -/

/-- `Y_s` read off the path stopped at the stopping time `τ(s)` (it equals `fwdY ξ y V s` when the level is hit). -/
def fwdYStop (ξ y s : ℝ) (V : C(ℝ≥0, ℝ)) : ℝ :=
  y * Real.exp (ξ * (stopR (fwdTauE ξ y s V) V (fwdTauE ξ y s V).toNNReal - s))

theorem fwdYStop_eq {ξ y s : ℝ} {V : C(ℝ≥0, ℝ)} (h : HitsLevel ξ y V s) : fwdYStop ξ y s V = fwdY ξ y V s := by
  have e : stopTime (fwdTauE ξ y s V) (fwdTauE ξ y s V).toNNReal = (fwdTauE ξ y s V).toNNReal := by
    rw [stopTime, ENNReal.coe_toNNReal (fwdTauE_ne_top h), min_self]
  rw [fwdYStop, fwdY, stopR_apply, e, fwdTauE_toNNReal h]

theorem measurable_fwdYStop_stopping {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (s : ℝ) :
    Measurable[(isStoppingTime_fwdTauE hξ hy s).measurableSpace] (fwdYStop ξ y s) := by
  have hτ := isStoppingTime_fwdTauE hξ hy s
  have h1 : Measurable[hτ.measurableSpace] fun V => (stopR (fwdTauE ξ y s V) V, (fwdTauE ξ y s V).toNNReal) :=
    (measurable_stopR hτ).prodMk (ENNReal.measurable_toNNReal.comp hτ.measurable)
  have h2 : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 => y * Real.exp (ξ * (p.1 p.2 - s)) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      (measurable_eval_uncurry.sub measurable_const)))
  exact h2.comp h1

/-- Under the Wiener law every level is reached (from the recurrence R1.3, `CriticalCase.Prob.ae_fwdA_tendsto_top`). -/
theorem ae_forall_hitsLevel {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) :
    ∀ᵐ V ∂BouRabeeGwynne.realWienerLaw, ∀ ℓ, HitsLevel ξ y V ℓ := by
  filter_upwards [ae_fwdA_tendsto_top hξ] with V hV ℓ
  exact CriticalCase.CD.Radial.hitsLevel_of_tendsto hξ.ne' hy hV ℓ

/-- **The u-time strong Markov property under the Wiener law** (CD-R Lemma R2.7, `W` form): at the stopping time
`τ(s)`, the pair `(Y_s, ϑ_{τ(s)} V)` has law `law(Y_s) ⊗ W`. -/
theorem lintegral_fwdY_shift {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (s : ℝ) {Γ : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞}
    (hΓ : Measurable Γ) :
    ∫⁻ V, Γ (fwdY ξ y V s, realShift (fwdTau ξ y V s).toNNReal V) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ V, ∫⁻ V', Γ (fwdY ξ y V s, V') ∂BouRabeeGwynne.realWienerLaw ∂BouRabeeGwynne.realWienerLaw := by
  set W := BouRabeeGwynne.realWienerLaw
  have hτ := isStoppingTime_fwdTauE hξ hy s
  have hτm : Measurable (fwdTauE ξ y s) := hτ.measurable'
  have hhist := measurable_fwdYStop_stopping hξ hy s
  have hhm : Measurable (fwdYStop ξ y s) := hhist.mono hτ.measurableSpace_le le_rfl
  have key := realWiener_map_hist_shift hτ hhist
  have hhits := ae_forall_hitsLevel hξ hy
  have hae : ∀ᵐ V ∂W, V ∈ {V | fwdTauE ξ y s V < ⊤} := by
    filter_upwards [hhits] with V hV using lt_top_iff_ne_top.2 (fwdTauE_ne_top (hV s))
  rw [Measure.restrict_eq_self_of_ae_mem hae] at key
  have hshift : Measurable fun V => realShift (fwdTauE ξ y s V).toNNReal V := measurable_realShift_toNNReal hτm
  have hpair : Measurable fun V => (fwdYStop ξ y s V, realShift (fwdTauE ξ y s V).toNNReal V) :=
    hhm.prodMk hshift
  have h1 : ∀ᵐ V ∂W, Γ (fwdY ξ y V s, realShift (fwdTau ξ y V s).toNNReal V) =
      Γ (fwdYStop ξ y s V, realShift (fwdTauE ξ y s V).toNNReal V) := by
    filter_upwards [hhits] with V hV
    rw [fwdYStop_eq (hV s), fwdTauE_toNNReal (hV s)]
  have h2 : ∀ᵐ V ∂W, ∫⁻ V', Γ (fwdY ξ y V s, V') ∂W = ∫⁻ V', Γ (fwdYStop ξ y s V, V') ∂W := by
    filter_upwards [hhits] with V hV
    rw [fwdYStop_eq (hV s)]
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2, ← lintegral_map hΓ hpair, key,
    lintegral_prod _ hΓ.aemeasurable, lintegral_map hΓ.lintegral_prod_right' hhm]

/-! ### Kernel chains and the finite-dimensional laws of the fresh-start process (CD-R R2.8) -/

/-- The u-time Markov operator `K_g φ (y) = E_W φ(Y_g(y, V))` (CD-R R2.2: `K_g(y, ·) = W.map (fwdY ξ y · g)`). -/
def kOp (ξ g : ℝ) (φ : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ V, φ (fwdY ξ y V g) ∂BouRabeeGwynne.realWienerLaw

/-- The iterated kernel chain along a list of (gap, test function) pairs:
`chainE [(g₁, f₁), …, (gₙ, fₙ)] = K_{g₁}(f₁ · K_{g₂}(f₂ ⋯ K_{gₙ} fₙ))`. -/
def chainE (ξ : ℝ) : List (ℝ × (ℝ → ℝ≥0∞)) → ℝ → ℝ≥0∞
  | [], _ => 1
  | p :: G, y => kOp ξ p.1 (fun z => p.2 z * chainE ξ G z) y

/-- Gaps of a list of (time, test function) pairs, measured from the start time `s`. -/
def toGaps : ℝ → List (ℝ × (ℝ → ℝ≥0∞)) → List (ℝ × (ℝ → ℝ≥0∞))
  | _, [] => []
  | s, p :: Q => (p.1 - s, p.2) :: toGaps p.1 Q

/-- The product `∏ f_i(Y_{t_i})` over a list of (time, test function) pairs. -/
def qProd (Y : ℝ → ℝ) (Q : List (ℝ × (ℝ → ℝ≥0∞))) : ℝ≥0∞ := (Q.map fun p => p.2 (Y p.1)).prod

@[simp] theorem chainE_nil (ξ y : ℝ) : chainE ξ [] y = 1 := rfl

theorem chainE_cons (ξ : ℝ) (p : ℝ × (ℝ → ℝ≥0∞)) (G : List (ℝ × (ℝ → ℝ≥0∞))) (y : ℝ) :
    chainE ξ (p :: G) y = kOp ξ p.1 (fun z => p.2 z * chainE ξ G z) y := rfl

@[simp] theorem toGaps_nil (s : ℝ) : toGaps s [] = [] := rfl

theorem toGaps_cons (s : ℝ) (p : ℝ × (ℝ → ℝ≥0∞)) (Q : List (ℝ × (ℝ → ℝ≥0∞))) :
    toGaps s (p :: Q) = (p.1 - s, p.2) :: toGaps p.1 Q := rfl

@[simp] theorem qProd_nil (Y : ℝ → ℝ) : qProd Y [] = 1 := rfl

theorem qProd_cons (Y : ℝ → ℝ) (p : ℝ × (ℝ → ℝ≥0∞)) (Q : List (ℝ × (ℝ → ℝ≥0∞))) :
    qProd Y (p :: Q) = p.2 (Y p.1) * qProd Y Q := by
  simp [qProd]

theorem qProd_append (Y : ℝ → ℝ) (Q Q' : List (ℝ × (ℝ → ℝ≥0∞))) :
    qProd Y (Q ++ Q') = qProd Y Q * qProd Y Q' := by
  simp [qProd]

theorem qProd_congr {Y Y' : ℝ → ℝ} {Q : List (ℝ × (ℝ → ℝ≥0∞))} (h : ∀ p ∈ Q, Y p.1 = Y' p.1) :
    qProd Y Q = qProd Y' Q := by
  unfold qProd
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

theorem qProd_reverse (Y : ℝ → ℝ) (Q : List (ℝ × (ℝ → ℝ≥0∞))) : qProd Y Q.reverse = qProd Y Q := by
  unfold qProd
  rw [List.map_reverse]
  exact (List.reverse_perm _).prod_eq

theorem measurable_kOp (ξ g : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable (kOp ξ g φ) := by
  have h : Measurable fun p : ℝ × C(ℝ≥0, ℝ) => φ (fwdY ξ p.1 p.2 g) :=
    hφ.comp ((measurable_fwdY_uncurry ξ).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  exact h.lintegral_prod_right'

theorem measurable_chainE (ξ : ℝ) :
    ∀ G : List (ℝ × (ℝ → ℝ≥0∞)), (∀ p ∈ G, Measurable p.2) → Measurable (chainE ξ G)
  | [], _ => measurable_const
  | p :: G, hG => by
    have h1 := measurable_chainE ξ G fun q hq => hG q (List.mem_cons_of_mem _ hq)
    exact measurable_kOp ξ p.1 ((hG p List.mem_cons_self).mul h1)

theorem measurable_qProd {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ} (hF : ∀ t, Measurable fun a => F a t) :
    ∀ Q : List (ℝ × (ℝ → ℝ≥0∞)), (∀ p ∈ Q, Measurable p.2) → Measurable fun a => qProd (F a) Q
  | [], _ => measurable_const
  | p :: Q, hQ => by
    simp only [qProd_cons]
    exact ((hQ p List.mem_cons_self).comp (hF p.1)).mul
      (measurable_qProd hF Q fun q hq => hQ q (List.mem_cons_of_mem _ hq))

theorem lintegral_one_realWienerLaw : ∫⁻ _V, (1 : ℝ≥0∞) ∂BouRabeeGwynne.realWienerLaw = 1 := by
  simp

/-- **Finite-dimensional laws of the fresh-start process** (CD-R R2.8): for a sorted list of times `≥ s`,
`E_W ∏ f_i(Y_{t_i − s}(y, V)) = K_{t₁−s}(f₁ K_{t₂−t₁}(f₂ ⋯))(y)`. -/
theorem lintegral_qProd_fwdY {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ (Q : List (ℝ × (ℝ → ℝ≥0∞))) (s y : ℝ), 0 < y → (∀ p ∈ Q, Measurable p.2) →
      Q.Pairwise (fun p q => p.1 ≤ q.1) → (∀ p ∈ Q, s ≤ p.1) →
      ∫⁻ V, qProd (fun t => fwdY ξ y V (t - s)) Q ∂BouRabeeGwynne.realWienerLaw = chainE ξ (toGaps s Q) y
  | [], s, y, _, _, _, _ => by simp
  | p :: Q, s, y, hy, hm, hQ, hs => by
    set W := BouRabeeGwynne.realWienerLaw
    obtain ⟨t, f⟩ := p
    rw [List.pairwise_cons] at hQ
    have hts : s ≤ t := hs (t, f) List.mem_cons_self
    have hQt : ∀ q ∈ Q, t ≤ q.1 := hQ.1
    have hmQ : ∀ q ∈ Q, Measurable q.2 := fun q hq => hm q (List.mem_cons_of_mem _ hq)
    have hf : Measurable f := hm (t, f) List.mem_cons_self
    set Γ : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun z => f z.1 * qProd (fun t' => fwdY ξ z.1 z.2 (t' - t)) Q
    have hΓ : Measurable Γ := by
      refine (hf.comp measurable_fst).mul (measurable_qProd (F := fun z : ℝ × C(ℝ≥0, ℝ) => fun t' =>
        fwdY ξ z.1 z.2 (t' - t)) (fun t' => (measurable_fwdY_uncurry ξ).comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) Q hmQ)
    have hpath : ∀ᵐ V ∂W, qProd (fun t' => fwdY ξ y V (t' - s)) ((t, f) :: Q) =
        Γ (fwdY ξ y V (t - s), realShift (fwdTau ξ y V (t - s)).toNNReal V) := by
      filter_upwards [ae_forall_hitsLevel hξ hy] with V hV
      rw [qProd_cons]
      congr 1
      refine qProd_congr fun q hq => ?_
      have hq := hQt q hq
      have e : q.1 - s = (t - s) + (q.1 - t) := by ring
      simp only
      rw [e, fwdY_add_eq hξ hy (by linarith) (by linarith) (hV _)]
    rw [lintegral_congr_ae hpath, lintegral_fwdY_shift hξ hy (t - s) hΓ, toGaps_cons, chainE_cons, kOp]
    refine lintegral_congr_ae ?_
    filter_upwards with V
    have hmV : Measurable fun V' => qProd (fun t' => fwdY ξ (fwdY ξ y V (t - s)) V' (t' - t)) Q :=
      measurable_qProd (F := fun V' : C(ℝ≥0, ℝ) => fun t' => fwdY ξ (fwdY ξ y V (t - s)) V' (t' - t))
        (fun t' => measurable_fwdY ξ _ _) Q hmQ
    simp only [Γ]
    rw [lintegral_const_mul _ hmV,
      lintegral_qProd_fwdY hξ Q t _ (fwdY_pos hy V _) hmQ hQ.2 hQt]

/-! ### Detailed balance in kernel form (from R2b's headline) -/

/-- The joint law of `(Y₀, Y_g)` under `π₀ ⊗ W`, `π₀ = Exp(2)`. -/
def jointLaw (ξ g : ℝ) : Measure (ℝ × ℝ) :=
  ((expMeasure 2).prod BouRabeeGwynne.realWienerLaw).map fun p => (p.1, fwdY ξ p.1 p.2 g)

theorem measurable_jointMap (ξ g : ℝ) : Measurable fun p : ℝ × C(ℝ≥0, ℝ) => (p.1, fwdY ξ p.1 p.2 g) :=
  measurable_fst.prodMk ((measurable_fwdY_uncurry ξ).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

private theorem isProbabilityMeasure_expMeasure_two : IsProbabilityMeasure (expMeasure 2) :=
  isProbabilityMeasure_expMeasure (by norm_num)

theorem isFiniteMeasure_jointLaw (ξ g : ℝ) : IsFiniteMeasure (jointLaw ξ g) := by
  have := isProbabilityMeasure_expMeasure_two
  unfold jointLaw; infer_instance

theorem lintegral_jointLaw (ξ g : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(jointLaw ξ g) =
      ∫⁻ y, ∫⁻ V, F (y, fwdY ξ y V g) ∂BouRabeeGwynne.realWienerLaw ∂(expMeasure 2) := by
  rw [jointLaw, lintegral_map hF (measurable_jointMap ξ g)]
  exact lintegral_prod (fun z : ℝ × C(ℝ≥0, ℝ) => F (z.1, fwdY ξ z.1 z.2 g))
    (hF.comp (measurable_jointMap ξ g)).aemeasurable

theorem jointLaw_apply_prod (ξ g : ℝ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    jointLaw ξ g (A ×ˢ B) =
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | fwdY ξ y V g ∈ B} ∂(expMeasure 2) := by
  rw [← lintegral_indicator_one (hA.prod hB), lintegral_jointLaw ξ g (measurable_one.indicator (hA.prod hB)),
    ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  have hmB : MeasurableSet {V : C(ℝ≥0, ℝ) | fwdY ξ y V g ∈ B} := measurable_fwdY ξ y g hB
  have e : ∀ V, (A ×ˢ B).indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, fwdY ξ y V g) =
      A.indicator 1 y * {V : C(ℝ≥0, ℝ) | fwdY ξ y V g ∈ B}.indicator 1 V := by
    intro V
    rw [indicator_prod_one]
    rfl
  simp_rw [e]
  rw [lintegral_const_mul _ (measurable_one.indicator hmB), lintegral_indicator_one hmB]
  by_cases hy : y ∈ A
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy]

/-- R2b's headline (`fwdY_reversible`) makes the joint law of `(Y₀, Y_g)` exchangeable. -/
theorem jointLaw_map_swap_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ g : ℝ} (hξ : 0 < ξ) (hg : 0 ≤ g) : (jointLaw ξ g).map Prod.swap = jointLaw ξ g := by
  have := isFiniteMeasure_jointLaw ξ g
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, (hA : MeasurableSet A), B, (hB : MeasurableSet B), rfl⟩
    rw [Measure.map_apply measurable_swap (MeasurableSet.prod hA hB), preimage_swap_prod,
      jointLaw_apply_prod ξ g hB hA, jointLaw_apply_prod ξ g hA hB]
    exact (hR2b hξ hg hA hB).symm
  · rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]

/-- **Detailed balance, kernel form** (CD-R R2.3): `∫ a · K_g b dπ₀ = ∫ b · K_g a dπ₀` (from R2b's headline). -/
theorem lintegral_mul_kOp_comm_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ g : ℝ} (hξ : 0 < ξ) (hg : 0 ≤ g) {a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ y, a y * kOp ξ g b y ∂(expMeasure 2) = ∫⁻ y, b y * kOp ξ g a y ∂(expMeasure 2) := by
  have key : ∀ {a b : ℝ → ℝ≥0∞}, Measurable a → Measurable b →
      ∫⁻ y, a y * kOp ξ g b y ∂(expMeasure 2) = ∫⁻ x, a x.1 * b x.2 ∂(jointLaw ξ g) := by
    intro a b ha hb
    rw [lintegral_jointLaw ξ g (F := fun x => a x.1 * b x.2) ((ha.comp measurable_fst).mul (hb.comp measurable_snd))]
    refine lintegral_congr fun y => ?_
    rw [kOp]
    exact (lintegral_const_mul _ (hb.comp (measurable_fwdY ξ y g))).symm
  calc ∫⁻ y, a y * kOp ξ g b y ∂(expMeasure 2) = ∫⁻ x, a x.1 * b x.2 ∂(jointLaw ξ g) := key ha hb
    _ = ∫⁻ x, a x.1 * b x.2 ∂((jointLaw ξ g).map Prod.swap) := by rw [jointLaw_map_swap_of hR2b hξ hg]
    _ = ∫⁻ x, b x.1 * a x.2 ∂(jointLaw ξ g) := by
        rw [lintegral_map (f := fun x : ℝ × ℝ => a x.1 * b x.2)
          ((ha.comp measurable_fst).mul (hb.comp measurable_snd)) measurable_swap]
        refine lintegral_congr fun x => ?_
        simp only [Prod.fst_swap, Prod.snd_swap]
        ring
    _ = ∫⁻ y, b y * kOp ξ g a y ∂(expMeasure 2) := (key hb ha).symm

/-! ### Time reversal of the stationary chain (CD-R R2.9) -/

/-- Move the backward chain across the origin, one step at a time (each step is one use of detailed balance). -/
def moveAll : (ℝ → ℝ≥0∞) → List (ℝ × (ℝ → ℝ≥0∞)) → List (ℝ × (ℝ → ℝ≥0∞)) →
    (ℝ → ℝ≥0∞) × List (ℝ × (ℝ → ℝ≥0∞))
  | h, [], P => (h, P)
  | h, p :: N, P => moveAll p.2 N ((p.1, h) :: P)

/-- **Time reversal of the stationary chain** (CD-R Lemma R2.9, kernel form): with a test function `h` at time `0`,
a backward chain `N` and a forward chain `P`, `∫ h · chain(N) · chain(P) dπ₀` equals the forward chain started from
the far end of `N` (conditional on R2b's headline). -/
theorem lintegral_chain_moveAll_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ (N P : List (ℝ × (ℝ → ℝ≥0∞))) (h : ℝ → ℝ≥0∞), Measurable h → (∀ p ∈ N, Measurable p.2 ∧ 0 ≤ p.1) →
      (∀ p ∈ P, Measurable p.2) →
      ∫⁻ y, h y * chainE ξ N y * chainE ξ P y ∂(expMeasure 2) =
        ∫⁻ y, (moveAll h N P).1 y * chainE ξ (moveAll h N P).2 y ∂(expMeasure 2)
  | [], P, h, _, _, _ => by simp [moveAll]
  | p :: N, P, h, hh, hN, hP => by
    obtain ⟨hpm, hp0⟩ := hN p List.mem_cons_self
    have hN' : ∀ q ∈ N, Measurable q.2 ∧ 0 ≤ q.1 := fun q hq => hN q (List.mem_cons_of_mem _ hq)
    have hmN := measurable_chainE ξ N fun q hq => (hN' q hq).1
    have hmP := measurable_chainE ξ P hP
    have hDB := lintegral_mul_kOp_comm_of hR2b hξ hp0 (a := fun z => h z * chainE ξ P z)
      (b := fun z => p.2 z * chainE ξ N z) (hh.mul hmP) (hpm.mul hmN)
    have step : ∫⁻ y, h y * chainE ξ (p :: N) y * chainE ξ P y ∂(expMeasure 2) =
        ∫⁻ y, p.2 y * chainE ξ N y * chainE ξ ((p.1, h) :: P) y ∂(expMeasure 2) := by
      simp only [chainE_cons]
      calc ∫⁻ y, h y * kOp ξ p.1 (fun z => p.2 z * chainE ξ N z) y * chainE ξ P y ∂(expMeasure 2)
          = ∫⁻ y, (h y * chainE ξ P y) * kOp ξ p.1 (fun z => p.2 z * chainE ξ N z) y ∂(expMeasure 2) := by
            refine lintegral_congr fun y => ?_; ring
        _ = ∫⁻ y, (p.2 y * chainE ξ N y) * kOp ξ p.1 (fun z => h z * chainE ξ P z) y ∂(expMeasure 2) := hDB
        _ = _ := by refine lintegral_congr fun y => ?_; ring
    rw [step]
    refine lintegral_chain_moveAll_of hR2b hξ N ((p.1, h) :: P) p.2 hpm hN' ?_
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hh
    · exact hP q hq

/-- The first test function and the gap list of a (time, test function) list. -/
def headTail : List (ℝ × (ℝ → ℝ≥0∞)) → (ℝ → ℝ≥0∞) × List (ℝ × (ℝ → ℝ≥0∞))
  | [] => (1, [])
  | p :: Q => (p.2, toGaps p.1 Q)

/-- Negate the times of a list. -/
def negTimes (R : List (ℝ × (ℝ → ℝ≥0∞))) : List (ℝ × (ℝ → ℝ≥0∞)) := R.map fun p => (-p.1, p.2)

theorem qProd_negTimes (Y : ℝ → ℝ) (R : List (ℝ × (ℝ → ℝ≥0∞))) :
    qProd Y (negTimes R) = qProd (fun t => Y (-t)) R := by
  simp [qProd, negTimes, Function.comp_def]

/-- Reversal bookkeeping: moving the backward gaps of `R` (read from `s` outwards) across `s` yields the gap list of
`R.reverse ++ (s, h) :: Qp`. -/
theorem moveAll_toGaps : ∀ (R Qp : List (ℝ × (ℝ → ℝ≥0∞))) (s : ℝ) (h : ℝ → ℝ≥0∞),
    moveAll h (toGaps (-s) (negTimes R)) (toGaps s Qp) = headTail (R.reverse ++ (s, h) :: Qp)
  | [], Qp, s, h => rfl
  | p :: R, Qp, s, h => by
    have e : toGaps (-s) (negTimes (p :: R)) = (s - p.1, p.2) :: toGaps (-p.1) (negTimes R) := by
      simp only [negTimes, List.map_cons, toGaps_cons]
      congr 2
      ring
    rw [e, moveAll]
    have ih := moveAll_toGaps R ((s, h) :: Qp) p.1 p.2
    rw [toGaps_cons] at ih
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem toGaps_prop : ∀ (Q : List (ℝ × (ℝ → ℝ≥0∞))) (s : ℝ), (∀ p ∈ Q, Measurable p.2) →
    Q.Pairwise (fun p q => p.1 ≤ q.1) → (∀ p ∈ Q, s ≤ p.1) → ∀ p ∈ toGaps s Q, Measurable p.2 ∧ 0 ≤ p.1
  | [], _, _, _, _ => by simp
  | q :: Q, s, hm, hQ, hs => by
    rw [List.pairwise_cons] at hQ
    intro p hp
    rw [toGaps_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hm q List.mem_cons_self, by have := hs q List.mem_cons_self; simp only; linarith⟩
    · exact toGaps_prop Q q.1 (fun r hr => hm r (List.mem_cons_of_mem _ hr)) hQ.2 hQ.1 p hp

theorem toGaps_measurable : ∀ (Q : List (ℝ × (ℝ → ℝ≥0∞))) (s : ℝ), (∀ p ∈ Q, Measurable p.2) →
    ∀ p ∈ toGaps s Q, Measurable p.2
  | [], _, _ => by simp
  | q :: Q, s, hm => by
    intro p hp
    rw [toGaps_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hm q List.mem_cons_self
    · exact toGaps_measurable Q q.1 (fun r hr => hm r (List.mem_cons_of_mem _ hr)) p hp

theorem toGaps_shift (c : ℝ) : ∀ (Q : List (ℝ × (ℝ → ℝ≥0∞))) (a : ℝ),
    toGaps (c + a) (Q.map fun p => (c + p.1, p.2)) = toGaps a Q
  | [], _ => rfl
  | q :: Q, a => by
    simp only [List.map_cons, toGaps_cons]
    rw [toGaps_shift c Q q.1]
    congr 2
    ring

/-! ### The two-sided fresh-start process and its stationary finite-dimensional laws (CD-R R2.10) -/

/-- `Y_t = Y_t(y, B₁)` for `t ≥ 0` and `Y_t = Y_{−t}(y, B₂)` for `t < 0` (the mirror form CD-R R1.2 (b), (c)). -/
def yTwo (ξ y : ℝ) (B₁ B₂ : C(ℝ≥0, ℝ)) (t : ℝ) : ℝ := if 0 ≤ t then fwdY ξ y B₁ t else fwdY ξ y B₂ (-t)

theorem measurable_yTwo (ξ t : ℝ) : Measurable fun z : ℝ × C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => yTwo ξ z.1 z.2.1 z.2.2 t := by
  unfold yTwo
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    exact (measurable_fwdY_uncurry ξ).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_const))
  · simp only [ht, ↓reduceIte]
    exact (measurable_fwdY_uncurry ξ).comp (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_const))

theorem fwdTau_zero (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) : fwdTau ξ y V 0 = 0 := by
  refine le_antisymm (fwdTau_le_of_hit le_rfl ?_) fwdTau_nonneg
  simp [fwdA_zero]

theorem fwdY_zero (ξ y : ℝ) {V : C(ℝ≥0, ℝ)} (hV : V 0 = 0) : fwdY ξ y V 0 = y := by
  rw [fwdY, fwdTau_zero, Real.toNNReal_zero, hV]
  simp

/-- **Stationary finite-dimensional laws of the two-sided process** (CD-R R2.10, kernel form; conditional on R2b's
headline): for a strictly increasing list of times containing `0`, `E ∏ f_i(Y_{t_i})` under `π₀ ⊗ W ⊗ W` is the
stationary chain `∫ f₁ · K_{t₂−t₁}(f₂ ⋯) dπ₀`, which depends only on the gaps. -/
theorem lintegral_qProd_yTwo_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ : ℝ} (hξ : 0 < ξ) (Q : List (ℝ × (ℝ → ℝ≥0∞))) (hm : ∀ p ∈ Q, Measurable p.2)
    (hQ : Q.Pairwise (fun p q => p.1 < q.1)) (h0 : ∃ p ∈ Q, p.1 = 0) :
    ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, qProd (yTwo ξ y B₁ B₂) Q ∂BouRabeeGwynne.realWienerLaw ∂BouRabeeGwynne.realWienerLaw
        ∂(expMeasure 2) =
      ∫⁻ y, (headTail Q).1 y * chainE ξ (headTail Q).2 y ∂(expMeasure 2) := by
  set W := BouRabeeGwynne.realWienerLaw
  obtain ⟨p₀, hp₀, hp₀0⟩ := h0
  obtain ⟨Qn, Qp, rfl⟩ := List.append_of_mem hp₀
  obtain ⟨t₀, h₀⟩ := p₀
  simp only at hp₀0
  subst hp₀0
  rw [List.pairwise_append, List.pairwise_cons] at hQ
  obtain ⟨hQn, ⟨hQp0, hQp⟩, hcross⟩ := hQ
  have hneg : ∀ q ∈ Qn, q.1 < 0 := fun q hq => hcross q hq _ List.mem_cons_self
  have hpos : ∀ q ∈ Qp, 0 < q.1 := hQp0
  have hmn : ∀ q ∈ Qn, Measurable q.2 := fun q hq => hm q (List.mem_append_left _ hq)
  have hm0 : Measurable h₀ := hm _ (List.mem_append_right _ List.mem_cons_self)
  have hmp : ∀ q ∈ Qp, Measurable q.2 := fun q hq =>
    hm q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
  set R := Qn.reverse with hR
  have hQnR : Qn = R.reverse := by rw [hR, List.reverse_reverse]
  -- the backward list `negTimes R` is sorted, with positive times
  have hRm : ∀ q ∈ negTimes R, Measurable q.2 := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact hmn r (List.mem_reverse.1 hr)
  have hRs : (negTimes R).Pairwise (fun p q => p.1 ≤ q.1) := by
    rw [negTimes, List.pairwise_map, hR, List.pairwise_reverse]
    exact hQn.imp fun h => by simp only; linarith
  have hR0 : ∀ q ∈ negTimes R, (0 : ℝ) ≤ q.1 := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    have := hneg r (List.mem_reverse.1 hr)
    simp only; linarith
  have hQps : Qp.Pairwise (fun p q => p.1 ≤ q.1) := hQp.imp fun h => le_of_lt h
  -- the inner integral, for `y > 0`
  have hinner : ∀ᵐ y ∂(expMeasure 2), ∫⁻ B₁, ∫⁻ B₂, qProd (yTwo ξ y B₁ B₂) (Qn ++ (0, h₀) :: Qp) ∂W ∂W =
      h₀ y * chainE ξ (toGaps 0 (negTimes R)) y * chainE ξ (toGaps 0 Qp) y := by
    have hpos2 : ∀ᵐ y ∂(expMeasure 2), 0 < y := by
      have h2 : (expMeasure 2) (Iic 0) = 0 := by
        have := isProbabilityMeasure_expMeasure_two
        rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
        simp
      rw [ae_iff]
      refine measure_mono_null (fun y (hy : ¬ 0 < y) => ?_) h2
      exact not_lt.1 hy
    filter_upwards [hpos2] with y hy
    have hB : ∀ᵐ B₁ ∂W, ∫⁻ B₂, qProd (yTwo ξ y B₁ B₂) (Qn ++ (0, h₀) :: Qp) ∂W =
        (h₀ y * qProd (fun t => fwdY ξ y B₁ (t - 0)) Qp) *
          ∫⁻ B₂, qProd (fun t => fwdY ξ y B₂ (t - 0)) (negTimes R) ∂W := by
      filter_upwards [ae_realWiener_zero] with B₁ hB₁
      rw [← lintegral_const_mul _ (measurable_qProd (fun t => measurable_fwdY ξ y _) _ hRm)]
      refine lintegral_congr fun B₂ => ?_
      rw [qProd_append, qProd_cons]
      have e1 : qProd (yTwo ξ y B₁ B₂) Qn = qProd (fun t => fwdY ξ y B₂ (t - 0)) (negTimes R) := by
        rw [qProd_negTimes, hQnR, qProd_reverse]
        refine qProd_congr fun q hq => ?_
        have hq0 := hneg q (by rw [hQnR]; exact List.mem_reverse.2 hq)
        simp only [yTwo, not_le.2 hq0, ↓reduceIte, sub_zero]
      have e2 : yTwo ξ y B₁ B₂ 0 = y := by
        simp only [yTwo, le_refl, ↓reduceIte]
        exact fwdY_zero ξ y hB₁
      have e3 : qProd (yTwo ξ y B₁ B₂) Qp = qProd (fun t => fwdY ξ y B₁ (t - 0)) Qp := by
        refine qProd_congr fun q hq => ?_
        simp only [yTwo, (hpos q hq).le, ↓reduceIte, sub_zero]
      simp only
      rw [e1, e2, e3]
      ring
    rw [lintegral_congr_ae hB, lintegral_mul_const _ ((measurable_qProd
        (fun t => measurable_fwdY ξ y _) _ hmp).const_mul _),
      lintegral_const_mul _ (measurable_qProd (fun t => measurable_fwdY ξ y _) _ hmp),
      lintegral_qProd_fwdY hξ Qp 0 y hy hmp hQps fun q hq => (hpos q hq).le,
      lintegral_qProd_fwdY hξ (negTimes R) 0 y hy hRm hRs hR0]
    ring
  rw [lintegral_congr_ae hinner]
  have hNm : ∀ p ∈ toGaps 0 (negTimes R), Measurable p.2 ∧ 0 ≤ p.1 := toGaps_prop _ 0 hRm hRs hR0
  rw [lintegral_chain_moveAll_of hR2b hξ _ _ h₀ hm0 hNm (toGaps_measurable Qp 0 hmp)]
  have e := moveAll_toGaps R Qp 0 h₀
  rw [neg_zero] at e
  rw [e, hQnR]

/-! ### Finite sets of times -/

theorem headTail_shift (c : ℝ) : ∀ Q : List (ℝ × (ℝ → ℝ≥0∞)),
    headTail (Q.map fun p => (c + p.1, p.2)) = headTail Q
  | [] => rfl
  | q :: Q => by simp only [List.map_cons, headTail, toGaps_shift]

/-- A product over a finite set of times is the list product over its sorted list. -/
theorem prod_eq_qProd (Y : ℝ → ℝ) (S : Finset ℝ) (g : ℝ → ℝ → ℝ≥0∞) (c : ℝ) :
    ∏ j ∈ S, g j (Y (c + j)) = qProd Y (S.sort.map fun j => (c + j, g j)) := by
  rw [qProd, List.map_map, ← Finset.prod_map_toList]
  exact (((Finset.sort_perm_toList S (· ≤ ·)).map _).prod_eq).symm

/-- **Stationarity of the two-sided fresh-start process** (CD-R R2.10, product form; conditional on R2b's
headline): if `-c ∈ S`, then `E ∏_{j ∈ S} g_j(Y_{c+j})` under `π₀ ⊗ W ⊗ W` is a stationary chain expression that
does not depend on `c`. -/
theorem lintegral_prod_yTwo_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ : ℝ} (hξ : 0 < ξ) (S : Finset ℝ) (g : ℝ → ℝ → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) {c : ℝ}
    (hc : -c ∈ S) :
    ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, ∏ j ∈ S, g j (yTwo ξ y B₁ B₂ (c + j)) ∂BouRabeeGwynne.realWienerLaw
        ∂BouRabeeGwynne.realWienerLaw ∂(expMeasure 2) =
      ∫⁻ y, (headTail (S.sort.map fun j => (j, g j))).1 y *
        chainE ξ (headTail (S.sort.map fun j => (j, g j))).2 y ∂(expMeasure 2) := by
  simp only [prod_eq_qProd _ S g c]
  rw [lintegral_qProd_yTwo_of hR2b hξ _ ?_ ?_ ?_]
  · have e : (S.sort.map fun j => (c + j, g j)) = (S.sort.map fun j => (j, g j)).map fun p => (c + p.1, p.2) := by
      simp [List.map_map, Function.comp_def]
    rw [e, headTail_shift]
  · intro p hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact hg j
  · rw [List.pairwise_map]
    exact (List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort S)).imp fun {a b} h =>
      show c + a < c + b by linarith
  · exact ⟨(c + -c, g (-c)), List.mem_map.2 ⟨-c, (Finset.mem_sort _).2 hc, rfl⟩, by simp⟩

/-- Laws of processes `Ω → (ℝ → ℝ)` (product σ-algebra) are determined by the finite product moments
`E ∏_{j ∈ S} g_j(X_j)` (via `IsProjectiveLimit.unique`). -/
theorem map_eq_of_lintegral_prod_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : Ω → ℝ → ℝ} (hF : ∀ t, Measurable fun ω => F ω t) (hG : ∀ t, Measurable fun ω => G ω t)
    (h : ∀ (S : Finset ℝ) (g : ℝ → ℝ → ℝ≥0∞), (∀ j, Measurable (g j)) →
      ∫⁻ ω, ∏ j ∈ S, g j (F ω j) ∂μ = ∫⁻ ω, ∏ j ∈ S, g j (G ω j) ∂μ) :
    μ.map F = μ.map G := by
  have hFm : Measurable F := Measurable.of_eval hF
  have hGm : Measurable G := Measurable.of_eval hG
  have hbox : ∀ (H : Ω → ℝ → ℝ), Measurable H → ∀ (I : Finset ℝ) (B : I → Set ℝ), (∀ j, MeasurableSet (B j)) →
      (μ.map H).map I.restrict (Set.pi univ B) =
        ∫⁻ ω, ∏ j ∈ I, (fun (j t : ℝ) => if hj : j ∈ I then (B ⟨j, hj⟩).indicator (1 : ℝ → ℝ≥0∞) t else 1) j
          (H ω j) ∂μ := by
    intro H hH I B hB
    have hs : MeasurableSet (Set.pi univ B) := MeasurableSet.univ_pi hB
    rw [Measure.map_map (Finset.measurable_restrict I) hH, ← lintegral_indicator_one hs,
      lintegral_map (measurable_one.indicator hs) ((Finset.measurable_restrict I).comp hH)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : (I.restrict ∘ H) ω ∈ Set.pi univ B
    · rw [indicator_of_mem hω, Pi.one_apply]
      refine (Finset.prod_eq_one fun j hj => ?_).symm
      have hj' := hω ⟨j, hj⟩ (mem_univ _)
      simp only [hj, ↓reduceDIte]
      exact indicator_of_mem hj' 1
    · rw [indicator_of_notMem hω]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hω
      obtain ⟨⟨j, hj⟩, hj'⟩ := hω
      refine (Finset.prod_eq_zero hj ?_).symm
      simp only [hj, ↓reduceDIte]
      exact indicator_of_notMem hj' 1
  have hP : ∀ I : Finset ℝ, (μ.map F).map I.restrict = (μ.map G).map I.restrict := by
    intro I
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩
      have hB' : ∀ j, MeasurableSet (B j) := fun j => hB j (mem_univ j)
      rw [hbox F hFm I B hB', hbox G hGm I B hB']
      refine h I (fun (j t : ℝ) => if hj : j ∈ I then (B ⟨j, hj⟩).indicator (1 : ℝ → ℝ≥0∞) t else 1) fun j => ?_
      by_cases hj : j ∈ I
      · simp only [hj, ↓reduceDIte]
        exact measurable_one.indicator (hB' _)
      · simp only [hj, ↓reduceDIte]
        exact measurable_const
    · rw [Measure.map_apply (Finset.measurable_restrict I) MeasurableSet.univ, preimage_univ,
        Measure.map_apply hFm MeasurableSet.univ, preimage_univ,
        Measure.map_apply (Finset.measurable_restrict I) MeasurableSet.univ, preimage_univ,
        Measure.map_apply hGm MeasurableSet.univ, preimage_univ]
  exact IsProjectiveLimit.unique (P := fun I => (μ.map G).map I.restrict) hP (fun I => rfl)

end CriticalCase.Prob

/-! ### Transfer to `P_* = critLaw` (CD-R R2.10) -/

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric CriticalCase.Prob

variable {d : ℕ}

namespace Markov

section Clock

variable {ξ : ℝ} {ω : envSpace d}

/-! Local twins (at `a = 0`, on `critGood`) of the clock facts needed for measurability of `Y_u` in `ω`. -/

theorem continuous_jInt (hω : ω ∈ critGood d ξ) : Continuous (jInt ξ ω) := by
  have e : jInt ξ ω = fun s => jInt ξ ω 0 + ∫ v in (0 : ℝ)..s, Real.exp (ξ * ω.1 v) :=
    funext fun s => jInt_eq_add_crit hω 0 s
  rw [e]
  exact continuous_iff_continuousAt.2 fun t =>
    ((continuous_expPath ξ ω).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt.const_add _

theorem tendsto_jInt_atBot (ξ : ℝ) (ω : envSpace d) : Tendsto (jInt ξ ω) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero (f := fun v => Real.exp (ξ * ω.1 v)) (μ := volume) tendsto_id

theorem tendsto_jInt_atTop (hω : ω ∈ critGood d ξ) : Tendsto (jInt ξ ω) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone ((strictMono_jInt_crit hω).monotone) fun b => ?_
  by_contra! hb
  refine hω.2 ((integrableOn_Ici_iff_integrableOn_Ioi).2 ?_)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b - jInt ξ ω 0) 0
    (fun i => (continuous_expPath ξ ω).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_id (Eventually.of_forall fun t => ?_)
  have e : ∫ x in (0 : ℝ)..id t, ‖Real.exp (ξ * ω.1 x)‖ = ∫ x in (0 : ℝ)..t, Real.exp (ξ * ω.1 x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [e]
  have := jInt_eq_add_crit hω 0 t
  linarith [hb t]

theorem continuous_uClock (hω : ω ∈ critGood d ξ) : Continuous (uClock ξ 0 ω) := by
  have e : uClock ξ 0 ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω.1.1)
  rw [e]
  exact continuous_const.mul (((continuous_jInt hω).div_const _).log fun t =>
    (div_pos (jInt_pos_crit hω t) (jInt_pos_crit hω 0)).ne')

theorem tendsto_uClock_atTop (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    Tendsto (uClock ξ 0 ω) atTop atTop := by
  have e : uClock ξ 0 ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω.1.1)
  rw [e]
  refine Tendsto.const_mul_atTop (inv_pos.2 hξ) (Real.tendsto_log_atTop.comp ?_)
  exact (tendsto_jInt_atTop hω).atTop_div_const (jInt_pos_crit hω 0)

theorem tendsto_uClock_atBot (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    Tendsto (uClock ξ 0 ω) atBot atBot := by
  have e : uClock ξ 0 ω = fun s => ξ⁻¹ * Real.log (jInt ξ ω s / jInt ξ ω 0) := funext (uClock_of_mem hω.1.1)
  rw [e]
  refine Tendsto.const_mul_atBot (inv_pos.2 hξ) (Real.tendsto_log_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
  · simpa using (tendsto_jInt_atBot ξ ω).div_const (jInt ξ ω 0)
  · exact div_pos (jInt_pos_crit hω t) (jInt_pos_crit hω 0)

theorem tClock_le_iff (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {u t : ℝ} :
    tClock ξ 0 ω u ≤ t ↔ u ≤ uClock ξ 0 ω t := by
  obtain ⟨t₀, ht₀⟩ :=
    (continuous_uClock hω).surjective (tendsto_uClock_atTop hξ hω) (tendsto_uClock_atBot hξ hω) u
  have hm := strictMono_uClock_crit hξ hω
  have e : {s | u ≤ uClock ξ 0 ω s} = Ici t₀ := by
    ext s
    rw [mem_ofPred_eq, mem_Ici, ← ht₀, hm.le_iff_le]
  rw [tClock, e, csInf_Ici, ← ht₀, hm.le_iff_le]

end Clock

section Good

variable {ξ : ℝ}

open Classical in
/-- `t(u)` on `critGood`, `0` elsewhere. -/
def tGood (ξ u : ℝ) (ω : envSpace d) : ℝ := if ω ∈ critGood d ξ then tClock ξ 0 ω u else 0

theorem measurable_tGood (hξ : 0 < ξ) (u : ℝ) : Measurable (tGood (d := d) ξ u) := by
  classical
  refine measurable_of_Iic fun x => ?_
  have e : tGood (d := d) ξ u ⁻¹' Iic x =
      (critGood d ξ ∩ {ω | u ≤ uClock ξ 0 ω x}) ∪ ((critGood d ξ)ᶜ ∩ {_ω | (0 : ℝ) ≤ x}) := by
    ext ω
    by_cases hω : ω ∈ critGood d ξ
    · simp [tGood, hω, tClock_le_iff hξ hω]
    · simp [tGood, hω]
  rw [e]
  exact ((measurableSet_critGood ξ).inter (measurableSet_le measurable_const (measurable_uClock ξ 0 x))).union
    ((measurableSet_critGood ξ).compl.inter (MeasurableSet.const _))

open Classical in
/-- `Y_u` on `critGood`, `0` elsewhere: a version of `ω ↦ (Y_u(ω))_u` measurable for the product σ-algebra. -/
def yGood (ξ : ℝ) (ω : envSpace d) (u : ℝ) : ℝ :=
  if ω ∈ critGood d ξ then qProc ξ ω (tGood ξ u ω) / ξ ^ 2 else 0

theorem yGood_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) (u : ℝ) : yGood ξ ω u = yProc ξ 0 ω u := by
  simp [yGood, tGood, hω, yProc]

theorem measurable_yGood (hξ : 0 < ξ) (u : ℝ) : Measurable fun ω : envSpace d => yGood ξ ω u := by
  classical
  unfold yGood
  exact Measurable.ite (measurableSet_critGood ξ)
    (((measurable_qProc_uncurry ξ).comp ((measurable_tGood hξ u).prodMk measurable_id)).div_const _)
    measurable_const

/-- On the inputs of `critLaw`, `Y` is the two-sided fresh-start process `yTwo` started at `q/ξ²` (CD-R R1.2). -/
theorem yGood_critGlue (hξ : 0 < ξ) {p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)}
    (hp : 0 < p.1.2.1 ∧ IsGoodPath ξ p.1.1 ∧ IsGoodPath ξ p.1.2.2) (t : ℝ) :
    yGood ξ (critGlue d ξ p) t = yTwo ξ (p.1.2.1 / ξ ^ 2) p.1.1 p.1.2.2 t := by
  have hmem : critGlue d ξ p ∈ critGood d ξ := glue_mem_critGood hξ hp.1 hp.2.1 hp.2.2 p.2
  rw [yGood_of_mem hmem]
  by_cases ht : 0 ≤ t
  · simp only [yTwo, ht, ↓reduceIte]
    exact yProc_glue_eq_fwdY hξ hp.1 hp.2.1 hp.2.2 p.2 ht
  · simp only [yTwo, ht, ↓reduceIte]
    have h := yProc_neg_eq_fwdY hξ hp.1 hp.2.1 hp.2.2 p.2 (u := -t) (by linarith)
    rw [neg_neg] at h
    exact h

end Good

/-- Integrating out the environment coordinates and rescaling `y = q/ξ²` (R1's `map_div_qLaw`). -/
theorem lintegral_critInput_yB {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG]
    {Φ : ℝ × C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (p.1.2.1 / ξ ^ 2, p.1.1, p.1.2.2) ∂(critInput d ξ μG) =
      ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, Φ (y, B₁, B₂) ∂BouRabeeGwynne.realWienerLaw ∂BouRabeeGwynne.realWienerLaw
        ∂(expMeasure 2) := by
  have := isProbabilityMeasure_qLaw hξ
  set W := BouRabeeGwynne.realWienerLaw
  have hf : Measurable fun a : C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ) => Φ (a.2.1 / ξ ^ 2, a.1, a.2.2) :=
    hΦ.comp (((measurable_fst.comp measurable_snd).div_const _).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hF1 : Measurable fun x : ℝ × C(ℝ≥0, ℝ) => ∫⁻ B₂, Φ (x.1, x.2, B₂) ∂W :=
    Measurable.lintegral_prod_right' (f := fun z : (ℝ × C(ℝ≥0, ℝ)) × C(ℝ≥0, ℝ) => Φ (z.1.1, z.1.2, z.2))
      (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hF : Measurable fun y : ℝ => ∫⁻ B₁, ∫⁻ B₂, Φ (y, B₁, B₂) ∂W ∂W :=
    Measurable.lintegral_prod_right' (f := fun x : ℝ × C(ℝ≥0, ℝ) => ∫⁻ B₂, Φ (x.1, x.2, B₂) ∂W) hF1
  have hswap : AEMeasurable (Function.uncurry fun (B₁ : C(ℝ≥0, ℝ)) (q : ℝ) => ∫⁻ B₂, Φ (q / ξ ^ 2, B₁, B₂) ∂W)
      (W.prod (qLaw ξ)) :=
    (Measurable.lintegral_prod_right'
      (f := fun z : (C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ) => Φ (z.1.2 / ξ ^ 2, z.1.1, z.2))
      (hΦ.comp (((measurable_snd.comp measurable_fst).div_const _).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).aemeasurable
  have e1 : ∫⁻ p, Φ (p.1.2.1 / ξ ^ 2, p.1.1, p.1.2.2) ∂(critInput d ξ μG) =
      ∫⁻ a, Φ (a.2.1 / ξ ^ 2, a.1, a.2.2) ∂(W.prod ((qLaw ξ).prod W)) := by
    rw [critInput]
    refine (lintegral_prod (fun p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) =>
      Φ (p.1.2.1 / ξ ^ 2, p.1.1, p.1.2.2)) (hf.comp measurable_fst).aemeasurable).trans ?_
    simp only [lintegral_const, measure_univ, mul_one]
    rfl
  calc ∫⁻ p, Φ (p.1.2.1 / ξ ^ 2, p.1.1, p.1.2.2) ∂(critInput d ξ μG)
      = ∫⁻ a, Φ (a.2.1 / ξ ^ 2, a.1, a.2.2) ∂(W.prod ((qLaw ξ).prod W)) := e1
    _ = ∫⁻ B₁, ∫⁻ z, Φ (z.1 / ξ ^ 2, B₁, z.2) ∂((qLaw ξ).prod W) ∂W := lintegral_prod _ hf.aemeasurable
    _ = ∫⁻ B₁, ∫⁻ q, ∫⁻ B₂, Φ (q / ξ ^ 2, B₁, B₂) ∂W ∂(qLaw ξ) ∂W :=
        lintegral_congr fun B₁ => lintegral_prod (fun z : ℝ × C(ℝ≥0, ℝ) => Φ (z.1 / ξ ^ 2, B₁, z.2))
          (hΦ.comp ((measurable_fst.div_const _).prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
    _ = ∫⁻ q, ∫⁻ B₁, ∫⁻ B₂, Φ (q / ξ ^ 2, B₁, B₂) ∂W ∂W ∂(qLaw ξ) := lintegral_lintegral_swap hswap
    _ = ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, Φ (y, B₁, B₂) ∂W ∂W ∂((qLaw ξ).map fun q => q / ξ ^ 2) :=
        (lintegral_map hF (measurable_id.div_const _)).symm
    _ = ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, Φ (y, B₁, B₂) ∂W ∂W ∂(expMeasure 2) := by rw [map_div_qLaw hξ]

/-- Finite products of `Y` under `P_*`, for a finite set of times `c + S` containing `0`, are the stationary chain
expression of `lintegral_prod_yTwo_of` (conditional on R2b's headline). -/
theorem lintegral_prod_yGood_critLaw_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] (S : Finset ℝ)
    (g : ℝ → ℝ → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) {c : ℝ} (hc : -c ∈ S) :
    ∫⁻ ω, ∏ j ∈ S, g j (yGood ξ ω (c + j)) ∂(critLaw d ξ μG) =
      ∫⁻ y, (headTail (S.sort.map fun j => (j, g j))).1 y *
        chainE ξ (headTail (S.sort.map fun j => (j, g j))).2 y ∂(expMeasure 2) := by
  set W := BouRabeeGwynne.realWienerLaw
  have hmeasF : Measurable fun ω : envSpace d => ∏ j ∈ S, g j (yGood ξ ω (c + j)) :=
    Finset.measurable_prod S fun j _ => (hg j).comp (measurable_yGood hξ (c + j))
  have hΦ : Measurable fun z : ℝ × C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => ∏ j ∈ S, g j (yTwo ξ z.1 z.2.1 z.2.2 (c + j)) :=
    Finset.measurable_prod S fun j _ => (hg j).comp (measurable_yTwo ξ (c + j))
  calc ∫⁻ ω, ∏ j ∈ S, g j (yGood ξ ω (c + j)) ∂(critLaw d ξ μG)
      = ∫⁻ p, ∏ j ∈ S, g j (yGood ξ (critGlue d ξ p) (c + j)) ∂(critInput d ξ μG) := by
        rw [critLaw_eq_map hξ μG]
        exact lintegral_map hmeasF (measurable_critGlue ξ)
    _ = ∫⁻ p, ∏ j ∈ S, g j (yTwo ξ (p.1.2.1 / ξ ^ 2) p.1.1 p.1.2.2 (c + j)) ∂(critInput d ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_critInput hξ μG] with p hp
        exact Finset.prod_congr rfl fun j _ => by rw [yGood_critGlue hξ hp]
    _ = ∫⁻ y, ∫⁻ B₁, ∫⁻ B₂, ∏ j ∈ S, g j (yTwo ξ y B₁ B₂ (c + j)) ∂W ∂W ∂(expMeasure 2) :=
        lintegral_critInput_yB hξ μG hΦ
    _ = _ := lintegral_prod_yTwo_of hR2b hξ S g hg hc

end Markov

open Markov in
/-- **Two-sided stationarity of `Y` under `P_*`, any shift** (CD-R R2.10; conditional on the headlines of R1 and R2b):
the law of `(Y_{c+u})_{u ∈ ℝ}` under `P_* = critLaw` is the same for every `c ∈ ℝ`. -/
theorem map_yProc_shift_critLaw_any_of
    (hR1 : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsProbabilityMeasure (critLaw d ξ μG) ∧ ∀ᵐ ω ∂(critLaw d ξ μG), ω ∈ critGood d ξ)
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ : ℝ} {μG : Measure (DistRd d)} (hξ : 0 < ξ) [IsProbabilityMeasure μG] (c : ℝ) :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) := by
  classical
  obtain ⟨hP, hgood⟩ := hR1 (d := d) (μG := μG) hξ
  have key : ∀ c' : ℝ, (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c' + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yGood ξ ω (c' + u)) := fun c' =>
    Measure.map_congr (hgood.mono fun ω hω => funext fun u => (yGood_of_mem hω (c' + u)).symm)
  have hfd : (critLaw d ξ μG).map (fun ω (u : ℝ) => yGood ξ ω (c + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yGood ξ ω (0 + u)) := by
    refine map_eq_of_lintegral_prod_eq (fun t => measurable_yGood hξ (c + t))
      (fun t => measurable_yGood hξ (0 + t)) fun S g hg => ?_
    set S' : Finset ℝ := insert 0 (insert (-c) S) with hS'
    set g' : ℝ → ℝ → ℝ≥0∞ := fun j => if j ∈ S then g j else 1 with hg'
    have hg'm : ∀ j, Measurable (g' j) := by
      intro j
      by_cases hj : j ∈ S
      · rw [hg']
        simp only [hj, ↓reduceIte]
        exact hg j
      · rw [hg']
        simp only [hj, ↓reduceIte]
        exact measurable_one
    have hS : ∀ (c' : ℝ) (ω : envSpace d),
        ∏ j ∈ S, g j (yGood ξ ω (c' + j)) = ∏ j ∈ S', g' j (yGood ξ ω (c' + j)) := by
      intro c' ω
      calc ∏ j ∈ S, g j (yGood ξ ω (c' + j)) = ∏ j ∈ S, g' j (yGood ξ ω (c' + j)) :=
            Finset.prod_congr rfl fun j hj => by rw [hg']; simp only [hj, ↓reduceIte]
        _ = ∏ j ∈ S', g' j (yGood ξ ω (c' + j)) :=
            Finset.prod_subset (fun j hj => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
              fun j _ hj => by rw [hg']; simp only [hj, ↓reduceIte, Pi.one_apply]
    simp only [hS]
    rw [lintegral_prod_yGood_critLaw_of hR2b hξ μG S' g' hg'm
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      lintegral_prod_yGood_critLaw_of hR2b hξ μG S' g' hg'm (by rw [neg_zero]; exact Finset.mem_insert_self _ _)]
  calc (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u))
      = (critLaw d ξ μG).map (fun ω (u : ℝ) => yGood ξ ω (c + u)) := key c
    _ = (critLaw d ξ μG).map (fun ω (u : ℝ) => yGood ξ ω (0 + u)) := hfd
    _ = (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) := by
        rw [← key 0]
        simp only [zero_add]

set_option linter.unusedVariables false in
/-- **R2c headline, conditional form** (CD-R R2.10; plan rule D-6, ruling CR16): the law of `(Y_{c+u})_{u ∈ ℝ}`
under `P_* = critLaw` does not depend on `c ≥ 0`. The extra hypotheses `hR1`, `hR2b` are exactly the headlines of the
predecessors R1 (`ae_critGood_critLaw`) and R2b (`fwdY_reversible`). (`hG` and `hc` are not needed:
`map_yProc_shift_critLaw_any_of`.) -/
theorem map_yProc_shift_critLaw_of
    (hR1 : ∀ {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsProbabilityMeasure (critLaw d ξ μG) ∧ ∀ᵐ ω ∂(critLaw d ξ μG), ω ∈ critGood d ξ)
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    {ξ : ℝ} {μG : Measure (DistRd d)} (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {c : ℝ} (hc : 0 ≤ c) :
    (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω (c + u)) =
      (critLaw d ξ μG).map (fun ω (u : ℝ) => yProc ξ 0 ω u) := by
  exact map_yProc_shift_critLaw_any_of hR1 hR2b hξ c

end CriticalCase.CD.Radial
