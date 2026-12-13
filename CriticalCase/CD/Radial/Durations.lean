import CriticalCase.CD.Radial.CritLaw
import CriticalCase.Prob.ReversiblePlug
import ConformalDimension.Radial.DecayProduct

/-!
# R5: physical durations, (4.1) at `a = 0` (packet P-CD-R5 of `planning/PACKETS-CD.md`; blueprint CD-R §R5)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Lemma 4.1, (4.1) (l. 476–481) and its proof at `a = 0`
(l. 494–511). The paper's route (ground state of (3.9), the Ornstein–Uhlenbeck representation and the Gaussian product
inequality (3.4)) is replaced by the blueprint's fresh-start induction (CD-R R5.1–R5.3; route GCR-B6, contract GCR-C2′).

* **R5.1 (duration tail)** `Durations.measure_lt_fwdTau_le`: under the Wiener law, for `T > 1`, `K > 0` and `h ≥ 0`
  with `x(ℓ) ≤ e^{ξh}`: `W(τ(ℓ) > T) ≤ 2(h + K)/√(2π(T−1)) + e^{−K²/2}`. Route: reflection (R1's
  `measure_lt_killTime_le`) for the hitting time `σ` of `m = h + K`; strong Markov at `σ` (LBMHigherDim
  `realWiener_map_hist_shift`) with `A_{σ+1} ≥ e^{ξm} A_1(V(σ+·) − V(σ))` (R1's `fwdA_hitUp_add_one_ge`); the weak Doob
  bound `P(min_{[0,1]} V ≤ −K) ≤ e^{−K²/2}` (CDL `driftBMLaw_exists_le_neg_le`, B3.2).
* **R5.2 (fractional moment)** `Durations.lintegral_one_add_fwdTau_rpow_le`: for `0 < b < 1/2`,
  `E_W (1 + τ(ℓ))^b ≤ C_b (1 + h)^{2b}` (layer cake), hence `E_y (1 + τ(ℓ))^b ≤ C (1 + ℓ)^{2b} (1 + y^{−1/2})`
  (`Durations.lintegral_one_add_fwdTau_rpow_le_wt`).
* **Smoothing** `Durations.lintegral_wt_fwdY_le`: `sup_y E_y (1 + Y_g^{−1/2}) ≤ K_w` for `g ≥ g₀ > 0` (R2b's R2.4,
  `CriticalCase.Prob.lintegral_fwdY_rpow_neg_le`).
* **R5.3 (chain under `P_* = critLaw`)**, namespace `CriticalCase.CD.Radial.Durations`: clock twins at `a = 0` on
  `critGood` (duplicated from R4's and R2d's in-progress modules, which have not landed); the forward path is a Wiener
  path independent of the past under `critLaw` (`map_fwd_past_critLaw`, by construction); the transfer lemma
  `lintegral_uShift_fresh_crit` (needs `Ψ_u`-invariance, the R2d headline); the interval step (fresh-start moment) and
  the gap step (smoothing) with past weights `pastProd` read off the line extension of the past; the chain
  `lintegral_durProd_le` over any finite family with gaps `≥ g₀` (induction on the interval with the largest start).

## Results

* `lintegral_prod_duration_rpow_le_crit_of` — the R5 headline under the R2d headline `hR2d` (early start, CR16).
* `lintegral_duration_rpow_le_crit` — node `cd.lem.4.1#duration-moment`, moment part, **unconditional**
  (`E_* T_U^b ≤ C_b (1 + U)^{2b}`, explicit `C_b` depending only on `b, ξ`); the Laplace lower bound of that contract
  is not proved (GCR-C2′).
* `eq41_crit_of` — node `cd.lem.4.1#eq4.1` (CD (4.1)) under `hR2d`.

The R4 headline (`decay_product_crit`) is not used, so it is not a hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Generic probability under the Wiener law (CD-R R5.1, R5.2) -/

namespace CriticalCase.Prob

namespace Durations

open LBMHigherDim.DMS MinkowskiContent.Killed ConformalDimension.Radial

/-- Reflection for the hitting time of a positive level: `W(σ_m > t) ≤ 2m/√(2πt)`. -/
theorem measure_lt_hitUp_le {m : ℝ} (hm : 0 < m) {t : ℝ≥0} (ht : 0 < t) :
    BouRabeeGwynne.realWienerLaw {w | (t : ℝ≥0∞) < hitUp m w} ≤
      ENNReal.ofReal ((√(2 * Real.pi * t))⁻¹ * (2 * m)) := by
  have hmeas : MeasurableSet {w : C(ℝ≥0, ℝ) | (t : ℝ≥0∞) < killTime m w} :=
    measurableSet_lt measurable_const (measurable_killTime m)
  have h := measure_lt_killTime_le hm ht
  rw [← map_negPath_realWienerLaw, Measure.map_apply measurable_negPath hmeas] at h
  exact h

/-- `W(A_1 < e^{−ξK}) ≤ e^{−K²/2}` (`K ≥ 0`): a small `A_1` forces `min_{[0,1]} V < −K`; weak Doob (B3.2). -/
theorem measure_fwdA_one_lt_le {ξ K : ℝ} (hξ : 0 < ξ) (hK : 0 ≤ K) :
    BouRabeeGwynne.realWienerLaw {V | fwdA ξ V 1 < Real.exp (-(ξ * K))} ≤
      ENNReal.ofReal (Real.exp (-(K ^ 2 / 2))) := by
  have hsub : {V : C(ℝ≥0, ℝ) | fwdA ξ V 1 < Real.exp (-(ξ * K))} ⊆ {V | ∃ r ≤ (1 : ℝ≥0), V r ≤ -K} := by
    intro V hV
    obtain ⟨s, -, hs1, hsV⟩ := exists_lt_of_fwdA_lt hξ V le_rfl (Real.exp_pos _) hV
    refine ⟨s, ?_, ?_⟩
    · exact_mod_cast hs1
    · rw [Real.log_exp] at hsV
      have e : ξ⁻¹ * -(ξ * K) = -K := by field_simp
      rw [e] at hsV
      exact hsV.le
  have h := driftBMLaw_exists_le_neg_le (a := 0) le_rfl hK 1 K
  rw [driftBMLaw_zero_zero] at h
  refine (measure_mono hsub).trans (h.trans (le_of_eq ?_))
  congr 2
  push_cast
  ring

/-- **R5.1 (duration tail)**: for `T > 1`, `K > 0`, `h ≥ 0` with `x(ℓ) ≤ e^{ξh}`,
`W(τ(ℓ) > T) ≤ 2(h + K)/√(2π(T−1)) + e^{−K²/2}`. -/
theorem measure_lt_fwdTau_le {ξ y ℓ h K T : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hh : 0 ≤ h)
    (hx : levelX ξ y ℓ ≤ Real.exp (ξ * h)) (hK : 0 < K) (hT : 1 < T) :
    BouRabeeGwynne.realWienerLaw {V | T < fwdTau ξ y V ℓ} ≤
      ENNReal.ofReal ((√(2 * Real.pi * (T - 1)))⁻¹ * (2 * (h + K))) +
        ENNReal.ofReal (Real.exp (-(K ^ 2 / 2))) := by
  set W := BouRabeeGwynne.realWienerLaw
  set m := h + K
  have hm : 0 < m := by positivity
  set σ := hitUp m
  have hσ : IsStoppingTime realFilt σ := isStoppingTime_hitUp m
  have hσm : Measurable σ := hσ.measurable'
  set Ω₀ : Set C(ℝ≥0, ℝ) := {w | σ w < ⊤}
  have hΩ₀ : MeasurableSet Ω₀ := measurableSet_lt hσm measurable_const
  set S : Set C(ℝ≥0, ℝ) := {V | fwdA ξ V 1 < Real.exp (-(ξ * K))}
  have hS : MeasurableSet S := measurableSet_lt (measurable_fwdA ξ 1) measurable_const
  have hsh : Measurable fun w => realShift (σ w).toNNReal w := measurable_realShift_toNNReal hσm
  set t₁ : ℝ≥0 := ⟨T - 1, by linarith⟩
  have ht₁ : 0 < t₁ := by
    show (0 : ℝ) < T - 1
    linarith
  have hsub : {V | T < fwdTau ξ y V ℓ} ⊆
      {w | (t₁ : ℝ≥0∞) < σ w} ∪ {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} ∪
        (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S) := by
    intro w hw
    by_cases hlt : (t₁ : ℝ≥0∞) < σ w
    · exact Or.inl (Or.inl hlt)
    by_cases h0 : w 0 = 0
    swap
    · exact Or.inl (Or.inr h0)
    push Not at hlt
    have hne : σ w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hlt
    refine Or.inr ⟨lt_top_iff_ne_top.2 hne, ?_⟩
    show fwdA ξ (realShift (σ w).toNNReal w) 1 < Real.exp (-(ξ * K))
    have hA : fwdA ξ w T < levelX ξ y ℓ := by
      have hnot : ¬ (Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ w T) := fun hC =>
        (fwdTau_le_of_hit (by linarith) hC).not_gt hw
      push Not at hnot
      unfold levelX
      rw [lt_div_iff₀ (by positivity)]
      linarith [mul_comm (fwdA ξ w T) (ξ ^ 2 * y)]
    have h1 := fwdA_hitUp_add_one_ge (ξ := ξ) hm h0 hne
    have hσle : ((σ w).toNNReal : ℝ) + 1 ≤ T := by
      have h2 : (σ w).toNNReal ≤ t₁ := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
        exact hlt
      have h3 : ((σ w).toNNReal : ℝ) ≤ T - 1 := by exact_mod_cast h2
      linarith
    have h2 : fwdA ξ w (((σ w).toNNReal : ℝ) + 1) ≤ fwdA ξ w T := (fwdA_strictMono ξ w).monotone hσle
    set Z := fwdA ξ (realShift (σ w).toNNReal w) 1
    have h3 : Real.exp (ξ * m) * Z < Real.exp (ξ * h) := by linarith
    have e : Real.exp (ξ * m) = Real.exp (ξ * h) * Real.exp (ξ * K) := by
      rw [← Real.exp_add, show ξ * m = ξ * h + ξ * K by simp only [m]; ring]
    rw [e, mul_assoc] at h3
    have h4 : Real.exp (ξ * K) * Z < 1 := by
      have hp := Real.exp_pos (ξ * h)
      by_contra hc
      push Not at hc
      nlinarith
    have e2 : Z = Real.exp (-(ξ * K)) * (Real.exp (ξ * K) * Z) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [e2]
    calc Real.exp (-(ξ * K)) * (Real.exp (ξ * K) * Z) < Real.exp (-(ξ * K)) * 1 :=
          mul_lt_mul_of_pos_left h4 (Real.exp_pos _)
      _ = Real.exp (-(ξ * K)) := mul_one _
  -- the strong Markov property: the shifted path has the Wiener law on `{σ < ∞}`
  have hmark := realWiener_map_hist_shift hσ (hist := fun _ => ()) measurable_const
  have hmap : (W.restrict Ω₀).map (fun w => realShift (σ w).toNNReal w) = W Ω₀ • W := by
    have e := congrArg (fun μ : Measure (Unit × C(ℝ≥0, ℝ)) => μ.map Prod.snd) hmark
    rw [Measure.map_map measurable_snd (measurable_const.prodMk hsh), Measure.map_snd_prod] at e
    calc (W.restrict Ω₀).map (fun w => realShift (σ w).toNNReal w) = _ := e
      _ = W Ω₀ • W := by
          rw [Measure.map_apply measurable_const MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hC : W (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S) ≤ W S := by
    rw [inter_comm, ← Measure.restrict_apply (hsh hS), ← Measure.map_apply hsh hS, hmap]
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le prob_le_one
  have hB : W {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} = 0 := by
    have := ae_realWiener_zero
    rwa [ae_iff] at this
  have hA : W {w | (t₁ : ℝ≥0∞) < σ w} ≤ ENNReal.ofReal ((√(2 * Real.pi * (T - 1)))⁻¹ * (2 * (h + K))) :=
    measure_lt_hitUp_le hm ht₁
  calc W {V | T < fwdTau ξ y V ℓ}
      ≤ W ({w | (t₁ : ℝ≥0∞) < σ w} ∪ {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} ∪
          (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S)) := measure_mono hsub
    _ ≤ W {w | (t₁ : ℝ≥0∞) < σ w} + W {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} +
          W (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((√(2 * Real.pi * (T - 1)))⁻¹ * (2 * (h + K))) + 0 +
          ENNReal.ofReal (Real.exp (-(K ^ 2 / 2))) := by
        rw [hB]
        gcongr
        exact hC.trans (measure_fwdA_one_lt_le hξ hK.le)
    _ = _ := by rw [add_zero]

/-- Tail in power form (`T ≥ 2`, `ε > 0`, `K = √(log T)` in R5.1):
`W(τ(ℓ) > T) ≤ (2h + 1) T^{−1/2} + 2 (2ε)^{−1/2} T^{ε − 1/2}`. -/
theorem measure_lt_fwdTau_le_rpow {ξ y ℓ h ε T : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hh : 0 ≤ h)
    (hx : levelX ξ y ℓ ≤ Real.exp (ξ * h)) (hε : 0 < ε) (hT : 2 ≤ T) :
    BouRabeeGwynne.realWienerLaw {V | T < fwdTau ξ y V ℓ} ≤
      ENNReal.ofReal ((2 * h + 1) * T ^ (-(1 / 2 : ℝ)) + 2 / √(2 * ε) * T ^ (ε - 1 / 2)) := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  set K := √(Real.log T) with hKdef
  have hK : 0 < K := Real.sqrt_pos.2 hlog
  have h1 := measure_lt_fwdTau_le hξ hy hh hx hK (by linarith : 1 < T)
  refine h1.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hTh : T ^ (-(1 / 2 : ℝ)) = (√T)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hT0.le]
  have hexp : Real.exp (-(K ^ 2 / 2)) = T ^ (-(1 / 2 : ℝ)) := by
    rw [hKdef, Real.sq_sqrt hlog.le, Real.rpow_def_of_pos hT0]
    congr 1
    ring
  have hsq : (√(2 * Real.pi * (T - 1)))⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [hTh]
    refine inv_anti₀ (Real.sqrt_pos.2 hT0) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_gt_three]
  have hKle : K ≤ T ^ ε / √(2 * ε) := by
    have h2 : Real.log T ≤ T ^ (2 * ε) / (2 * ε) := Real.log_le_rpow_div hT0.le (by positivity)
    have h3 : T ^ (2 * ε) = (T ^ ε) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      ring_nf
    rw [h3] at h2
    calc K = √(Real.log T) := hKdef
      _ ≤ √((T ^ ε) ^ 2 / (2 * ε)) := Real.sqrt_le_sqrt h2
      _ = T ^ ε / √(2 * ε) := by
          rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * ε), Real.sqrt_sq (Real.rpow_nonneg hT0.le _)]
  have hprod : T ^ ε * T ^ (-(1 / 2 : ℝ)) = T ^ (ε - 1 / 2) := by
    rw [← Real.rpow_add hT0]
    ring_nf
  have hTpos : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT0.le _
  rw [hexp]
  calc (√(2 * Real.pi * (T - 1)))⁻¹ * (2 * (h + K)) + T ^ (-(1 / 2 : ℝ))
      ≤ T ^ (-(1 / 2 : ℝ)) * (2 * (h + K)) + T ^ (-(1 / 2 : ℝ)) := by
        gcongr
    _ = (2 * h + 1) * T ^ (-(1 / 2 : ℝ)) + 2 * K * T ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ (2 * h + 1) * T ^ (-(1 / 2 : ℝ)) + 2 * (T ^ ε / √(2 * ε)) * T ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = (2 * h + 1) * T ^ (-(1 / 2 : ℝ)) + 2 / √(2 * ε) * T ^ (ε - 1 / 2) := by
        rw [← hprod]
        ring

/-- The exponent gap `ε_b = (1/2 − b)/2` of the layer cake. -/
def epsB (b : ℝ) : ℝ := (1 / 2 - b) / 2

/-- The constant of R5.2: `C_b = 3 + 2b/(1/2 − b) + b · 2(2ε_b)^{−1/2}/ε_b`. -/
def durC (b : ℝ) : ℝ := 3 + 2 * b / (1 / 2 - b) + b * (2 / √(2 * epsB b)) / epsB b

theorem durC_nonneg {b : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) : 0 ≤ durC b := by
  have hε : 0 < epsB b := by unfold epsB; linarith
  have h1 : 0 < 1 / 2 - b := by linarith
  unfold durC
  positivity

/-- **R5.2 (fractional moment of the duration)**: for `0 < b < 1/2`, `h ≥ 0` with `x(ℓ) ≤ e^{ξh}`,
`E_W (1 + τ(ℓ))^b ≤ C_b (1 + h)^{2b}` (layer cake against the tail of `measure_lt_fwdTau_le_rpow`). -/
theorem lintegral_one_add_fwdTau_rpow_le {ξ y ℓ h b : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hh : 0 ≤ h)
    (hx : levelX ξ y ℓ ≤ Real.exp (ξ * h)) (hb : 0 < b) (hb2 : b < 1 / 2) :
    ∫⁻ V, ENNReal.ofReal ((1 + fwdTau ξ y V ℓ) ^ b) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (durC b * (1 + h) ^ (2 * b)) := by
  set W := BouRabeeGwynne.realWienerLaw
  set ε := epsB b with hεdef
  have hε : 0 < ε := by simp only [ε, epsB]; linarith
  have hεb : b - 1 + (ε - 1 / 2) = -ε - 1 := by simp only [ε, epsB]; ring
  set c := 2 / √(2 * ε) with hcdef
  have hc : 0 ≤ c := by positivity
  set T₀ := 2 * (1 + h) ^ 2 with hT₀def
  have hT₀ : 2 ≤ T₀ := by nlinarith
  have hT₀pos : 0 < T₀ := by linarith
  -- step 1: `(1 + τ)^b ≤ 1 + τ^b`
  have hstep1 : ∫⁻ V, ENNReal.ofReal ((1 + fwdTau ξ y V ℓ) ^ b) ∂W ≤
      1 + ∫⁻ V, ENNReal.ofReal (fwdTau ξ y V ℓ ^ b) ∂W := by
    calc ∫⁻ V, ENNReal.ofReal ((1 + fwdTau ξ y V ℓ) ^ b) ∂W
        ≤ ∫⁻ V, (1 + ENNReal.ofReal (fwdTau ξ y V ℓ ^ b)) ∂W := by
          refine lintegral_mono fun V => ?_
          have h0 : 0 ≤ fwdTau ξ y V ℓ := fwdTau_nonneg
          have := Real.rpow_add_le_add_rpow zero_le_one h0 hb.le (by linarith)
          rw [Real.one_rpow] at this
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg h0 _)]
          exact ENNReal.ofReal_le_ofReal this
      _ = 1 + ∫⁻ V, ENNReal.ofReal (fwdTau ξ y V ℓ ^ b) ∂W := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  -- step 2: layer cake with `g(t) = b t^{b−1}`
  have hg : ∀ x : ℝ, 0 ≤ x → ∫ t in (0 : ℝ)..x, b * t ^ (b - 1) = x ^ b := by
    intro x _
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hb.ne', sub_zero]
    field_simp
  have hgi : ∀ x : ℝ, IntervalIntegrable (fun t : ℝ => b * t ^ (b - 1)) volume 0 x := fun x =>
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul b
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul W (f := fun V => fwdTau ξ y V ℓ)
    (g := fun t => b * t ^ (b - 1)) (ae_of_all _ fun V => fwdTau_nonneg)
    (measurable_fwdTau ξ y ℓ).aemeasurable (fun t _ => hgi t)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => by positivity))
  have hstep2 : ∫⁻ V, ENNReal.ofReal (fwdTau ξ y V ℓ ^ b) ∂W =
      ∫⁻ t in Ioi 0, W {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (b * t ^ (b - 1)) := by
    rw [← hlc]
    refine lintegral_congr fun V => ?_
    rw [hg _ fwdTau_nonneg]
  rw [← Ioc_union_Ioi_eq_Ioi hT₀pos.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    at hstep2
  -- the part `(0, T₀]`
  have hI1 : ∫⁻ t in Ioc 0 T₀, W {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (b * t ^ (b - 1)) ≤
      ENNReal.ofReal (T₀ ^ b) := by
    calc ∫⁻ t in Ioc 0 T₀, W {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (b * t ^ (b - 1))
        ≤ ∫⁻ t in Ioc 0 T₀, ENNReal.ofReal (b * t ^ (b - 1)) := by
          refine lintegral_mono fun t => ?_
          calc W {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (b * t ^ (b - 1))
              ≤ 1 * ENNReal.ofReal (b * t ^ (b - 1)) := by gcongr; exact prob_le_one
            _ = _ := one_mul _
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..T₀, b * t ^ (b - 1)) := by
          rw [intervalIntegral.integral_of_le hT₀pos.le, ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀pos.le).1 (hgi T₀))
            ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t (ht : t ∈ Ioc 0 T₀) => by
              have := ht.1
              positivity))]
      _ = ENNReal.ofReal (T₀ ^ b) := by rw [hg _ hT₀pos.le]
  -- the part `(T₀, ∞)`
  have hI2 : ∫⁻ t in Ioi T₀, W {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (b * t ^ (b - 1)) ≤
      ENNReal.ofReal (b * (2 * h + 1) * (T₀ ^ (b - 1 / 2) / (1 / 2 - b)) + b * c * (T₀ ^ (-ε) / ε)) := by
    have hpt : ∀ t ∈ Ioi T₀, W {V | t < fwdTau ξ y V ℓ} * ENNReal.ofReal (b * t ^ (b - 1)) ≤
        ENNReal.ofReal (b * (2 * h + 1) * t ^ (b - 3 / 2) + b * c * t ^ (-ε - 1)) := by
      intro t ht
      have ht2 : 2 ≤ t := hT₀.trans (le_of_lt ht)
      have ht0 : 0 < t := by linarith
      refine (mul_le_mul' (measure_lt_fwdTau_le_rpow hξ hy hh hx hε ht2) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have e1 : t ^ (-(1 / 2 : ℝ)) * t ^ (b - 1) = t ^ (b - 3 / 2) := by
        rw [← Real.rpow_add ht0]
        ring_nf
      have e2 : t ^ (ε - 1 / 2) * t ^ (b - 1) = t ^ (-ε - 1) := by
        rw [← Real.rpow_add ht0, ← hεb]
        ring_nf
      calc ((2 * h + 1) * t ^ (-(1 / 2 : ℝ)) + c * t ^ (ε - 1 / 2)) * (b * t ^ (b - 1))
          = b * (2 * h + 1) * (t ^ (-(1 / 2 : ℝ)) * t ^ (b - 1)) +
              b * c * (t ^ (ε - 1 / 2) * t ^ (b - 1)) := by ring
        _ = b * (2 * h + 1) * t ^ (b - 3 / 2) + b * c * t ^ (-ε - 1) := by rw [e1, e2]
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans (le_of_eq ?_)
    have hi1 : IntegrableOn (fun t : ℝ => t ^ (b - 3 / 2)) (Ioi T₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hT₀pos
    have hi2 : IntegrableOn (fun t : ℝ => t ^ (-ε - 1)) (Ioi T₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hT₀pos
    have hint : Integrable (fun t : ℝ => b * (2 * h + 1) * t ^ (b - 3 / 2) + b * c * t ^ (-ε - 1))
        (volume.restrict (Ioi T₀)) := (hi1.const_mul _).add (hi2.const_mul _)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi T₀)]
        (fun t : ℝ => b * (2 * h + 1) * t ^ (b - 3 / 2) + b * c * t ^ (-ε - 1)) :=
      (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : T₀ < t) => by
        have : 0 < t := by linarith
        show 0 ≤ b * (2 * h + 1) * t ^ (b - 3 / 2) + b * c * t ^ (-ε - 1)
        positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hT₀pos, integral_Ioi_rpow_of_lt (by linarith) hT₀pos]
    have e3 : b - 3 / 2 + 1 = b - 1 / 2 := by ring
    have e4 : -ε - 1 + 1 = -ε := by ring
    rw [e3, e4]
    have e5 : -T₀ ^ (b - 1 / 2) / (b - 1 / 2) = T₀ ^ (b - 1 / 2) / (1 / 2 - b) := by
      rw [neg_div, ← div_neg, neg_sub]
    have e6 : -T₀ ^ (-ε) / (-ε) = T₀ ^ (-ε) / ε := neg_div_neg_eq _ _
    rw [e5, e6]
  -- step 4: the algebra
  set P := (1 + h) ^ (2 * b) with hPdef
  have h1h : 0 < 1 + h := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (by linarith)
  have hT₀b : T₀ ^ b ≤ 2 * P := by
    have e : T₀ ^ b = 2 ^ b * P := by
      rw [hT₀def, Real.mul_rpow (by norm_num) (by positivity), hPdef, ← Real.rpow_natCast,
        ← Real.rpow_mul h1h.le]
      norm_num
    rw [e]
    have : (2 : ℝ) ^ b ≤ 2 := by
      calc (2 : ℝ) ^ b ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hP0 : 0 ≤ P := by linarith
    nlinarith
  have hT₀m : (2 * h + 1) * T₀ ^ (b - 1 / 2) ≤ 2 * P := by
    have e : T₀ ^ (b - 1 / 2) = 2 ^ (b - 1 / 2) * (1 + h) ^ (2 * b - 1) := by
      rw [hT₀def, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul h1h.le]
      norm_num
      left
      ring_nf
    have h2 : (2 : ℝ) ^ (b - 1 / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h3 : (1 + h) * (1 + h) ^ (2 * b - 1) = P := by
      have := Real.rpow_add h1h 1 (2 * b - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (2 * b - 1) = 2 * b by ring] at this
      rw [hPdef, this]
    have h4 : 0 ≤ (1 + h) ^ (2 * b - 1) := Real.rpow_nonneg h1h.le _
    have h5 : 0 ≤ (2 : ℝ) ^ (b - 1 / 2) := Real.rpow_nonneg (by norm_num) _
    rw [e]
    calc (2 * h + 1) * (2 ^ (b - 1 / 2) * (1 + h) ^ (2 * b - 1))
        ≤ (2 * (1 + h)) * (1 * (1 + h) ^ (2 * b - 1)) := by
          gcongr
          linarith
      _ = 2 * P := by rw [← h3]; ring
  have hT₀e : T₀ ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hb' : 0 < 1 / 2 - b := by linarith
  have hfin : 1 + T₀ ^ b + (b * (2 * h + 1) * (T₀ ^ (b - 1 / 2) / (1 / 2 - b)) + b * c * (T₀ ^ (-ε) / ε)) ≤
      durC b * P := by
    have k1 : b * (2 * h + 1) * (T₀ ^ (b - 1 / 2) / (1 / 2 - b)) ≤ 2 * b / (1 / 2 - b) * P := by
      have : b * (2 * h + 1) * (T₀ ^ (b - 1 / 2) / (1 / 2 - b)) =
          b / (1 / 2 - b) * ((2 * h + 1) * T₀ ^ (b - 1 / 2)) := by
        field_simp
      rw [this]
      calc b / (1 / 2 - b) * ((2 * h + 1) * T₀ ^ (b - 1 / 2)) ≤ b / (1 / 2 - b) * (2 * P) := by gcongr
        _ = 2 * b / (1 / 2 - b) * P := by ring
    have k2 : b * c * (T₀ ^ (-ε) / ε) ≤ b * c / ε * P := by
      have hbc : 0 ≤ b * c / ε := by positivity
      calc b * c * (T₀ ^ (-ε) / ε) = b * c / ε * T₀ ^ (-ε) := by ring
        _ ≤ b * c / ε * 1 := by gcongr
        _ ≤ b * c / ε * P := by gcongr
    have k3 : durC b * P = 3 * P + 2 * b / (1 / 2 - b) * P + b * c / ε * P := by
      simp only [durC, ← hεdef, ← hcdef]
      ring
    rw [k3]
    linarith
  calc ∫⁻ V, ENNReal.ofReal ((1 + fwdTau ξ y V ℓ) ^ b) ∂W
      ≤ 1 + ∫⁻ V, ENNReal.ofReal (fwdTau ξ y V ℓ ^ b) ∂W := hstep1
    _ ≤ 1 + (ENNReal.ofReal (T₀ ^ b) +
          ENNReal.ofReal (b * (2 * h + 1) * (T₀ ^ (b - 1 / 2) / (1 / 2 - b)) + b * c * (T₀ ^ (-ε) / ε))) := by
        rw [hstep2]
        gcongr
    _ = ENNReal.ofReal (1 + T₀ ^ b +
          (b * (2 * h + 1) * (T₀ ^ (b - 1 / 2) / (1 / 2 - b)) + b * c * (T₀ ^ (-ε) / ε))) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.rpow_nonneg hT₀pos.le _) (by positivity),
          ← ENNReal.ofReal_add zero_le_one (by positivity), add_assoc]
    _ ≤ ENNReal.ofReal (durC b * P) := ENNReal.ofReal_le_ofReal hfin

/-- `log (1 + z) ≤ 2 √z` for `z ≥ 0`. -/
theorem log_one_add_le_two_sqrt {z : ℝ} (hz : 0 ≤ z) : Real.log (1 + z) ≤ 2 * √z := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hs := Real.sqrt_nonneg z
  have h1 : 1 + z ≤ (1 + √z) ^ 2 := by nlinarith [Real.sq_sqrt hz]
  have h2 : 1 + √z ≤ Real.exp (√z) := by linarith [Real.add_one_le_exp (√z)]
  calc 1 + z ≤ (1 + √z) ^ 2 := h1
    _ ≤ Real.exp (√z) ^ 2 := by gcongr
    _ = Real.exp (2 * √z) := by rw [sq, ← Real.exp_add]; ring_nf

/-- The weight `w(y) = 1 + y^{−1/2}` of the chain. -/
def wt (y : ℝ) : ℝ := 1 + y ^ (-(1 / 2 : ℝ))

theorem one_le_wt {y : ℝ} (hy : 0 ≤ y) : 1 ≤ wt y := by
  unfold wt
  linarith [Real.rpow_nonneg hy (-(1 / 2 : ℝ))]

theorem measurable_wt : Measurable wt :=
  measurable_const.add (measurable_id.pow_const _)

/-- The constant of the weighted moment bound. -/
def durCw (ξ b : ℝ) : ℝ := durC b * max 1 (2 / ξ ^ 2)

theorem durCw_nonneg {ξ b : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) : 0 ≤ durCw ξ b :=
  mul_nonneg (durC_nonneg hb hb2) (le_trans zero_le_one (le_max_left _ _))

/-- **R5.2, weighted form**: for `y > 0`, `ℓ ≥ 0`, `0 < b < 1/2`,
`E_y (1 + τ(ℓ))^b ≤ C (1 + ℓ)^{2b} (1 + y^{−1/2})`. -/
theorem lintegral_one_add_fwdTau_rpow_le_wt {ξ y ℓ b : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hℓ : 0 ≤ ℓ)
    (hb : 0 < b) (hb2 : b < 1 / 2) :
    ∫⁻ V, ENNReal.ofReal ((1 + fwdTau ξ y V ℓ) ^ b) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal (durCw ξ b * (1 + ℓ) ^ (2 * b) * wt y) := by
  set z := 1 / (ξ ^ 2 * y) with hzdef
  have hq : 0 < ξ ^ 2 * y := by positivity
  have hz : 0 < z := by positivity
  set L := ξ⁻¹ * Real.log (1 + z) with hLdef
  have hL : 0 ≤ L := mul_nonneg (inv_nonneg.2 hξ.le) (Real.log_nonneg (by linarith))
  set h := ℓ + L with hhdef
  have hh : 0 ≤ h := by positivity
  have hx : levelX ξ y ℓ ≤ Real.exp (ξ * h) := by
    have e : Real.exp (ξ * h) = Real.exp (ξ * ℓ) * (1 + z) := by
      have e1 : ξ * h = ξ * ℓ + Real.log (1 + z) := by
        rw [hhdef, hLdef]
        field_simp
      rw [e1, Real.exp_add, Real.exp_log (by linarith)]
    rw [e]
    unfold levelX
    rw [div_le_iff₀ hq]
    have hE := Real.exp_pos (ξ * ℓ)
    have e2 : (1 + z) * (ξ ^ 2 * y) = ξ ^ 2 * y + 1 := by
      rw [hzdef]
      field_simp
    nlinarith
  refine (lintegral_one_add_fwdTau_rpow_le hξ hy hh hx hb hb2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hyh : y ^ (-(1 / 2 : ℝ)) = (√y)⁻¹ := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hy.le]
  have hsz : √z = ξ⁻¹ * y ^ (-(1 / 2 : ℝ)) := by
    rw [hyh, hzdef, one_div, Real.sqrt_inv, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ.le, mul_inv]
  have hLle : L ≤ 2 / ξ ^ 2 * y ^ (-(1 / 2 : ℝ)) := by
    have h1 := log_one_add_le_two_sqrt hz.le
    calc L = ξ⁻¹ * Real.log (1 + z) := hLdef
      _ ≤ ξ⁻¹ * (2 * √z) := by gcongr
      _ = 2 / ξ ^ 2 * y ^ (-(1 / 2 : ℝ)) := by
          rw [hsz]
          field_simp
  set M := max 1 (2 / ξ ^ 2)
  have hy0 : 0 ≤ y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy.le _
  have h1L : 1 + L ≤ M * wt y := by
    unfold wt
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : 2 / ξ ^ 2 ≤ M := le_max_right _ _
    nlinarith
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hprod : (1 + h) ^ (2 * b) ≤ (1 + ℓ) ^ (2 * b) * (1 + L) := by
    have k1 : 1 + h ≤ (1 + ℓ) * (1 + L) := by nlinarith
    calc (1 + h) ^ (2 * b) ≤ ((1 + ℓ) * (1 + L)) ^ (2 * b) :=
          Real.rpow_le_rpow (by linarith) k1 (by linarith)
      _ = (1 + ℓ) ^ (2 * b) * (1 + L) ^ (2 * b) := Real.mul_rpow h1ℓ.le (by linarith)
      _ ≤ (1 + ℓ) ^ (2 * b) * (1 + L) := by
          gcongr
          calc (1 + L) ^ (2 * b) ≤ (1 + L) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = 1 + L := Real.rpow_one _
  have hC := durC_nonneg hb hb2
  have hpow : 0 ≤ (1 + ℓ) ^ (2 * b) := Real.rpow_nonneg h1ℓ.le _
  calc durC b * (1 + h) ^ (2 * b) ≤ durC b * ((1 + ℓ) ^ (2 * b) * (1 + L)) := by gcongr
    _ ≤ durC b * ((1 + ℓ) ^ (2 * b) * (M * wt y)) := by gcongr
    _ = durCw ξ b * (1 + ℓ) ^ (2 * b) * wt y := by unfold durCw; ring

/-- The smoothing constant `K_w = 1 + Γ(1/2)⁻¹ (2 + 2) σ_{g₀}^{−1/2}`. -/
def wtK (ξ g₀ : ℝ) : ℝ :=
  1 + (Real.Gamma (1 / 2))⁻¹ * (1 / (1 / 2) + 1 / (1 - 1 / 2)) * ((1 - Real.exp (-(ξ * g₀))) / 2) ^ (-(1 / 2 : ℝ))

theorem one_le_wtK {ξ g₀ : ℝ} (hξ : 0 < ξ) (hg₀ : 0 < g₀) : 1 ≤ wtK ξ g₀ := by
  unfold wtK
  have hΓ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hσ0 : 0 < (1 - Real.exp (-(ξ * g₀))) / 2 := by
    have : Real.exp (-(ξ * g₀)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  have h1 : 0 ≤ ((1 - Real.exp (-(ξ * g₀))) / 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hσ0.le _
  have : 0 ≤ (Real.Gamma (1 / 2))⁻¹ * (1 / (1 / 2) + 1 / (1 - 1 / 2) : ℝ) := by positivity
  nlinarith

/-- **Smoothing (R2.4)**: for `y > 0` and `g ≥ g₀ > 0`, `E_y (1 + Y_g^{−1/2}) ≤ K_w`. -/
theorem lintegral_wt_fwdY_le {ξ y g g₀ : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (hg₀ : 0 < g₀) (hg : g₀ ≤ g) :
    ∫⁻ V, ENNReal.ofReal (wt (fwdY ξ y V g)) ∂BouRabeeGwynne.realWienerLaw ≤ ENNReal.ofReal (wtK ξ g₀) := by
  set W := BouRabeeGwynne.realWienerLaw
  have hg0 : 0 < g := lt_of_lt_of_le hg₀ hg
  have h := CriticalCase.Prob.lintegral_fwdY_rpow_neg_le hξ hy hg0 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hpos : ∀ V : C(ℝ≥0, ℝ), 0 < fwdY ξ y V g := fun V => mul_pos hy (Real.exp_pos _)
  have hsplit : ∫⁻ V, ENNReal.ofReal (wt (fwdY ξ y V g)) ∂W =
      1 + ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ (-(1 / 2 : ℝ))) ∂W := by
    have e : ∀ V : C(ℝ≥0, ℝ), ENNReal.ofReal (wt (fwdY ξ y V g)) =
        1 + ENNReal.ofReal (fwdY ξ y V g ^ (-(1 / 2 : ℝ))) := fun V => by
      rw [wt, ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (hpos V).le _), ENNReal.ofReal_one]
    simp_rw [e]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hσ0 : 0 < (1 - Real.exp (-(ξ * g₀))) / 2 := by
    have : Real.exp (-(ξ * g₀)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  have hσle : (1 - Real.exp (-(ξ * g₀))) / 2 ≤ (1 - Real.exp (-(ξ * g))) / 2 := by
    have : Real.exp (-(ξ * g)) ≤ Real.exp (-(ξ * g₀)) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hmono : ((1 - Real.exp (-(ξ * g))) / 2) ^ (-(1 / 2 : ℝ)) ≤
      ((1 - Real.exp (-(ξ * g₀))) / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hσ0 hσle (by norm_num)
  have hΓ : 0 ≤ (Real.Gamma (1 / 2))⁻¹ * (1 / (1 / 2) + 1 / (1 - 1 / 2) : ℝ) := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    positivity
  rw [hsplit]
  calc 1 + ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ (-(1 / 2 : ℝ))) ∂W
      ≤ 1 + ENNReal.ofReal ((Real.Gamma (1 / 2))⁻¹ * (1 / (1 / 2) + 1 / (1 - 1 / 2)) *
          ((1 - Real.exp (-(ξ * g))) / 2) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ ≤ 1 + ENNReal.ofReal ((Real.Gamma (1 / 2))⁻¹ * (1 / (1 / 2) + 1 / (1 - 1 / 2)) *
          ((1 - Real.exp (-(ξ * g₀))) / 2) ^ (-(1 / 2 : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (wtK ξ g₀) := by
        rw [wtK, ENNReal.ofReal_add zero_le_one (mul_nonneg hΓ (Real.rpow_nonneg hσ0.le _)), ENNReal.ofReal_one]

end Durations

end CriticalCase.Prob

/-! ## Part B: the environment chain under `critLaw` (CD-R R5.3) -/

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace Durations

open CriticalCase.Prob.Durations

variable {d : ℕ}

/-! ### Clock facts at `a = 0` on `critGood`

These duplicate (verbatim up to names) Part 2 of R4's in-progress `CriticalCase/CD/Radial/FreshStart.lean` and the
clock twins of R2d's in-progress `Stationary.lean`; neither module has landed, so they cannot be imported. -/

section CritGood

variable {ξ : ℝ} {ω : envSpace d}

theorem jInt_eq_fwdA_c (hω : ω ∈ critGood d ξ) {t : ℝ} (ht : 0 ≤ t) :
    jInt ξ ω t = jInt ξ ω 0 + fwdA ξ (fwdPath ω.1) t := by
  rw [jInt_eq_add_crit hω 0 t, ← aInt_eq_fwdA ξ ω ht]
  rfl

theorem continuous_jInt_c (hω : ω ∈ critGood d ξ) : Continuous (jInt ξ ω) := by
  have e : jInt ξ ω = fun t => jInt ξ ω 0 + ∫ v in (0 : ℝ)..t, Real.exp (ξ * ω.1 v) :=
    funext (jInt_eq_add_crit hω 0)
  rw [e]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => (continuous_expPath ξ ω).intervalIntegrable a b) 0)

theorem tendsto_fwdA_fwdPath_c (hω : ω ∈ critGood d ξ) : Tendsto (fwdA ξ (fwdPath ω.1)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fwdA_strictMono ξ _).monotone fun M => ?_
  by_contra! h
  apply hω.2
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M 0 (b := fun n : ℕ => (n : ℝ)) (l := atTop)
    (fun i => (continuous_expPath ξ ω).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => ?_)
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := aInt_eq_fwdA ξ ω (Nat.cast_nonneg n)
  rw [aInt] at h1
  rw [h1]
  exact (h n).le

theorem tendsto_jInt_atTop_c (hω : ω ∈ critGood d ξ) : Tendsto (jInt ξ ω) atTop atTop := by
  have h := tendsto_atTop_add_const_left atTop (jInt ξ ω 0) (tendsto_fwdA_fwdPath_c hω)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (jInt_eq_fwdA_c hω ht).symm

theorem tendsto_jInt_atBot_c (hω : ω ∈ critGood d ξ) : Tendsto (jInt ξ ω) atBot (𝓝 0) := by
  have hlim := intervalIntegral_tendsto_integral_Iic (f := fun v => Real.exp (ξ * ω.1 v)) (a := id) 0 hω.1.2
    tendsto_id
  have h2 : Tendsto (fun t => jInt ξ ω 0 - ∫ v in id t..0, Real.exp (ξ * ω.1 v)) atBot
      (𝓝 (jInt ξ ω 0 - jInt ξ ω 0)) := tendsto_const_nhds.sub hlim
  rw [sub_self] at h2
  refine h2.congr fun t => ?_
  have := jInt_eq_add_crit hω t 0
  simp only [id]
  linarith

theorem uClock_eq_c (hω : ω ∈ critGood d ξ) :
    uClock ξ 0 ω = fun t => ξ⁻¹ * Real.log (jInt ξ ω t / jInt ξ ω 0) :=
  funext (uClock_of_mem hω.1.1)

theorem surjective_uClock_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : Function.Surjective (uClock ξ 0 ω) := by
  have hJ0 := jInt_pos_crit hω 0
  have hcont : Continuous (uClock ξ 0 ω) := by
    rw [uClock_eq_c hω]
    exact continuous_const.mul (((continuous_jInt_c hω).div_const _).log fun t =>
      (div_pos (jInt_pos_crit hω t) hJ0).ne')
  refine hcont.surjective ?_ ?_
  · rw [uClock_eq_c hω]
    exact Tendsto.const_mul_atTop (inv_pos.2 hξ) (Real.tendsto_log_atTop.comp
      ((tendsto_jInt_atTop_c hω).atTop_div_const hJ0))
  · rw [uClock_eq_c hω]
    refine Tendsto.const_mul_atBot (inv_pos.2 hξ) (Real.tendsto_log_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · simpa using (tendsto_jInt_atBot_c hω).div_const (jInt ξ ω 0)
    · exact div_pos (jInt_pos_crit hω t) hJ0

theorem uClock_tClock_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u : ℝ) :
    uClock ξ 0 ω (tClock ξ 0 ω u) = u := by
  obtain ⟨t, ht⟩ := surjective_uClock_c hξ hω u
  rw [tClock_eq_of_uClock_eq_crit hξ hω ht, ht]

theorem tClock_le_iff_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {u t : ℝ} :
    tClock ξ 0 ω u ≤ t ↔ u ≤ uClock ξ 0 ω t := by
  rw [← (strictMono_uClock_crit hξ hω).le_iff_le, uClock_tClock_c hξ hω]

theorem uClock_envFlow_c (hω : ω ∈ critGood d ξ) (s t : ℝ) :
    uClock ξ 0 (envFlow s ω) t = uClock ξ 0 ω (s + t) - uClock ξ 0 ω s := by
  rw [uClock_of_mem (envFlow_mem_goodSet hω.1.1 s), uClock_of_mem hω.1.1, uClock_of_mem hω.1.1, jInt_envFlow,
    jInt_envFlow, add_zero, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have h0 := (jInt_pos_crit hω 0).ne'
  have hs := (jInt_pos_crit hω s).ne'
  have hst := (jInt_pos_crit hω (s + t)).ne'
  rw [Real.log_div hst hs, Real.log_div hst h0, Real.log_div hs h0]
  ring

theorem tClock_envFlow_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (s v : ℝ) :
    tClock ξ 0 (envFlow s ω) v = tClock ξ 0 ω (uClock ξ 0 ω s + v) - s := by
  refine tClock_eq_of_uClock_eq_crit hξ (envFlow_mem_critGood hω s) ?_
  rw [uClock_envFlow_c hω, add_sub_cancel, uClock_tClock_c hξ hω]
  ring

theorem uShift_mem_critGood (hω : ω ∈ critGood d ξ) (u : ℝ) : uShift ξ 0 u ω ∈ critGood d ξ :=
  envFlow_mem_critGood hω _

/-- `t(v)(Ψ_{u₀} ω) = t(u₀ + v)(ω) − t(u₀)(ω)` on `critGood`. -/
theorem tClock_uShift_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u₀ v : ℝ) :
    tClock ξ 0 (uShift ξ 0 u₀ ω) v = tClock ξ 0 ω (u₀ + v) - tClock ξ 0 ω u₀ := by
  rw [uShift, tClock_envFlow_c hξ hω, uClock_tClock_c hξ hω]

/-- `Y_v(Ψ_{u₀} ω) = Y_{u₀+v}(ω)` on `critGood`. -/
theorem yProc_uShift_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) (u₀ v : ℝ) :
    yProc ξ 0 (uShift ξ 0 u₀ ω) v = yProc ξ 0 ω (u₀ + v) := by
  rw [yProc, yProc, tClock_uShift_c hξ hω, uShift, qProc_envFlow]
  congr 2
  ring

theorem yProc_zero_pos_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : 0 < yProc ξ 0 ω 0 := by
  rw [yProc_zero_crit hξ hω, qProc_zero_eq hω.1.1]
  have := jInt_pos_crit hω 0
  positivity

theorem sq_mul_yProc_zero_mul_jInt_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) :
    ξ ^ 2 * yProc ξ 0 ω 0 * jInt ξ ω 0 = 1 := by
  rw [yProc_zero_crit hξ hω, qProc_zero_eq hω.1.1]
  have := (jInt_pos_crit hω 0).ne'
  field_simp

theorem jInt_fwdTau_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    jInt ξ ω (fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ) = Real.exp (ξ * ℓ) * jInt ξ ω 0 := by
  have hhit : HitsLevel ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ :=
    hitsLevel_of_tendsto hξ.ne' (yProc_zero_pos_c hξ hω) (tendsto_fwdA_fwdPath_c hω) ℓ
  have hτ := fwdTau_eq hξ hhit hℓ
  have h1 := sq_mul_yProc_zero_mul_jInt_c hξ hω
  rw [jInt_eq_fwdA_c hω fwdTau_nonneg]
  linear_combination (-fwdA ξ (fwdPath ω.1) (fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ)) * h1 +
    jInt ξ ω 0 * hτ

/-- **Fresh start, times** (twin of `tClock_eq_fwdTau`): on `critGood`, `t(ℓ) = τ_ℓ(Y₀, w⁺)` for `ℓ ≥ 0`. -/
theorem tClock_eq_fwdTau_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    tClock ξ 0 ω ℓ = fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := by
  refine tClock_eq_of_uClock_eq_crit hξ hω ?_
  have hJ0 := (jInt_pos_crit hω 0).ne'
  rw [uClock_of_mem hω.1.1, jInt_fwdTau_c hξ hω hℓ, mul_div_cancel_right₀ _ hJ0, Real.log_exp]
  field_simp

/-- **Fresh start, the process `Y`** (twin of `yProc_eq_fwdY`): on `critGood`, `Y_ℓ = Y_ℓ(Y₀, w⁺)` for `ℓ ≥ 0`. -/
theorem yProc_eq_fwdY_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    yProc ξ 0 ω ℓ = fwdY ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := by
  have h1 := sq_mul_yProc_zero_mul_jInt_c hξ hω
  have hJ0 := (jInt_pos_crit hω 0).ne'
  have hτ0 : 0 ≤ fwdTau ξ (yProc ξ 0 ω 0) (fwdPath ω.1) ℓ := fwdTau_nonneg
  rw [yProc, tClock_eq_fwdTau_c hξ hω hℓ, qProc, jInt_fwdTau_c hξ hω hℓ, fwdY, fwdPath_apply,
    Real.coe_toNNReal _ hτ0, mul_sub, Real.exp_sub]
  set y := yProc ξ 0 ω 0
  have hy : y = 1 / (ξ ^ 2 * jInt ξ ω 0) := by
    field_simp
    linear_combination h1
  rw [hy]
  field_simp

/-- The line extension of the past of a `critGood` environment is in `critGood`. -/
theorem pastExt_pastMap_mem_critGood (hω : ω ∈ critGood d ξ) : pastExt 0 (pastMap ω) ∈ critGood d ξ := by
  have hfun : ∀ v : ℝ, (pastExt 0 (pastMap ω)).1 v = ω.1 (min v 0) := fun v => by
    show ω.1 (min (min v 0) 0) + 0 * max v 0 = ω.1 (min v 0)
    rw [min_eq_left (min_le_right v 0), zero_mul, add_zero]
  refine ⟨⟨pastExt_pastMap_mem_goodSet hω.1.1, ?_⟩, ?_⟩
  · show IntegrableOn (fun v => Real.exp (ξ * (pastExt 0 (pastMap ω)).1 v)) (Iic 0)
    refine hω.1.2.congr_fun (fun v (hv : v ≤ 0) => ?_) measurableSet_Iic
    simp only [hfun, min_eq_left hv]
  · intro hint
    have e : EqOn (fun v => Real.exp (ξ * (pastExt 0 (pastMap ω)).1 v)) (fun _ => (1 : ℝ)) (Ici 0) := by
      intro v (hv : 0 ≤ v)
      simp only [hfun, min_eq_right hv, hω.1.1.1, mul_zero, Real.exp_zero]
    have h1 := hint.congr_fun e measurableSet_Ici
    rw [integrableOn_const_iff] at h1
    rcases h1 with h1 | h1
    · simp at h1
    · simp at h1

/-- On `(−∞, 0]` (in `u`-time) the line extension of the past has the same clock `t(·)`. -/
theorem tClock_pastExt_c (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {v : ℝ} (hv : v ≤ 0) :
    tClock ξ 0 (pastExt 0 (pastMap ω)) v = tClock ξ 0 ω v := by
  have hη := pastExt_pastMap_mem_critGood hω
  have ht0 : tClock ξ 0 ω v ≤ 0 := (tClock_le_iff_c hξ hω).2 (by rw [uClock_zero]; exact hv)
  refine tClock_eq_of_uClock_eq_crit hξ hη ?_
  rw [uClock_of_mem hη.1.1, jInt_pastExt_pastMap ξ ω ht0, jInt_pastExt_pastMap ξ ω le_rfl,
    ← uClock_of_mem hω.1.1, uClock_tClock_c hξ hω]

end CritGood

/-! ### Measurable versions off `critGood` -/

section Regular

variable {ξ : ℝ}

open Classical in
/-- `t(u)` on `critGood`, `0` elsewhere (jointly measurable). -/
def tR (ξ : ℝ) (ω : envSpace d) (u : ℝ) : ℝ := if ω ∈ critGood d ξ then tClock ξ 0 ω u else 0

/-- `Ψ_u` built from `tR`. -/
def uShiftR (ξ u : ℝ) (ω : envSpace d) : envSpace d := envFlow (tR ξ ω u) ω

theorem tR_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) (u : ℝ) : tR ξ ω u = tClock ξ 0 ω u := by
  simp [tR, hω]

theorem uShiftR_of_mem {ω : envSpace d} (hω : ω ∈ critGood d ξ) (u : ℝ) : uShiftR ξ u ω = uShift ξ 0 u ω := by
  rw [uShiftR, tR_of_mem hω]; rfl

theorem measurable_tR_uncurry (hξ : 0 < ξ) : Measurable fun p : ℝ × envSpace d => tR ξ p.2 p.1 := by
  classical
  refine measurable_of_Iic fun x => ?_
  have e : (fun p : ℝ × envSpace d => tR ξ p.2 p.1) ⁻¹' Iic x =
      ({p | p.2 ∈ critGood d ξ} ∩ {p | p.1 ≤ uClock ξ 0 p.2 x}) ∪
        ({p | p.2 ∈ critGood d ξ}ᶜ ∩ {_p | (0 : ℝ) ≤ x}) := by
    ext p
    by_cases hp : p.2 ∈ critGood d ξ
    · simp [tR, hp, tClock_le_iff_c hξ hp]
    · simp [tR, hp]
  rw [e]
  have hG : MeasurableSet {p : ℝ × envSpace d | p.2 ∈ critGood d ξ} := measurable_snd (measurableSet_critGood ξ)
  exact (hG.inter (measurableSet_le measurable_fst ((measurable_uClock ξ 0 x).comp measurable_snd))).union
    (hG.compl.inter (MeasurableSet.const _))

theorem measurable_tR (hξ : 0 < ξ) (u : ℝ) : Measurable fun ω : envSpace d => tR ξ ω u :=
  (measurable_tR_uncurry hξ).comp (measurable_const.prodMk measurable_id)

theorem measurable_uShiftR (hξ : 0 < ξ) (u : ℝ) : Measurable (uShiftR (d := d) ξ u) :=
  measurable_envFlow.comp ((measurable_tR hξ u).prodMk measurable_id)

/-- `Ŷ(η) = q(0)(η)/ξ²`: the value `Y₀` read off the past data. -/
def yHat (ξ : ℝ) (η : envSpace d) : ℝ := qProc ξ η 0 / ξ ^ 2

theorem measurable_yHat (ξ : ℝ) : Measurable (yHat (d := d) ξ) := (measurable_qProc ξ 0).div_const _

theorem yHat_pastMap (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) :
    yHat ξ (pastMap ω) = yProc ξ 0 ω 0 := by
  rw [yHat, qProc_pastMap, yProc_zero_crit hξ hω]

end Regular

/-! ### Forward path and past under `critLaw` (by construction) -/

section Product

/-- The forward path of `twoSidedPath (B, X)`: `t ↦ B t − B 0`. -/
def fwdOfC (B : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun t => B t - B 0, by fun_prop⟩

theorem measurable_fwdOfC : Measurable fwdOfC :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (continuous_eval_const t).measurable.sub (continuous_eval_const 0).measurable

/-- The stopped past of `twoSidedPath (B, X)`, a function of `X` only. -/
def pastOfC (X : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) := ⟨fun t => X (-min t 0).toNNReal - X 0, by fun_prop⟩

theorem measurable_pastOfC : Measurable pastOfC :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    (continuous_eval_const _).measurable.sub (continuous_eval_const 0).measurable

theorem fwdPath_glueEnv (p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) :
    fwdPath (glueEnv p).1 = fwdOfC p.1.1 := by
  ext t
  have h := twoSidedPath_of_nonneg p.1 (NNReal.coe_nonneg t)
  rw [Real.toNNReal_coe] at h
  exact h

theorem pastMap_glueEnv (p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) :
    pastMap (glueEnv p) = ((pastOfC p.1.2, p.2) : envSpace d) := by
  have h : pastStop (glueEnv p).1 = pastOfC p.1.2 := by
    ext t
    exact twoSidedPath_of_nonpos p.1 (min_le_right t 0)
  show ((pastStop (glueEnv p).1, (glueEnv p).2) : envSpace d) = _
  rw [h]
  rfl

/-- Under `critLaw` the forward path is a Wiener path independent of the past data (by construction of `critLaw`). -/
theorem map_fwd_past_critLaw {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => (fwdPath ω.1, pastMap ω)) =
      BouRabeeGwynne.realWienerLaw.prod ((critLaw d ξ μG).map pastMap) := by
  set W := BouRabeeGwynne.realWienerLaw
  set Q := critPastLaw ξ
  set ν := μG.prod circleLaw
  have := isProbabilityMeasure_critPastLaw hξ
  have hT : ((W.prod Q).prod ν) = (W.prod (Q.prod ν)).map MeasurableEquiv.prodAssoc.symm := by
    rw [← Measure.prodAssoc_prod (μ := W) (ν := Q) (τ := ν), Measure.map_map
      MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hg := measurable_glueEnv (d := d)
  have hpast : (critLaw d ξ μG).map pastMap = (Q.prod ν).map (Prod.map pastOfC id) := by
    rw [critLaw, hT, Measure.map_map hg MeasurableEquiv.prodAssoc.symm.measurable,
      Measure.map_map measurable_pastMap (hg.comp MeasurableEquiv.prodAssoc.symm.measurable)]
    have e : pastMap (d := d) ∘ glueEnv ∘ MeasurableEquiv.prodAssoc.symm =
        Prod.map pastOfC id ∘ Prod.snd := by
      funext p
      rcases p with ⟨w₁, w₂, y⟩
      exact pastMap_glueEnv ((w₁, w₂), y)
    rw [e, ← Measure.map_map (measurable_pastOfC.prodMap measurable_id) measurable_snd,
      Measure.map_snd_prod]
    simp
  rw [hpast, critLaw, hT, Measure.map_map hg MeasurableEquiv.prodAssoc.symm.measurable,
    Measure.map_map hΞ (hg.comp MeasurableEquiv.prodAssoc.symm.measurable)]
  have e : (fun ω : envSpace d => (fwdPath ω.1, pastMap ω)) ∘ glueEnv ∘ MeasurableEquiv.prodAssoc.symm =
      Prod.map fwdOfC (Prod.map pastOfC id) := by
    funext p
    rcases p with ⟨w₁, w₂, y⟩
    show (fwdPath (glueEnv ((w₁, w₂), y)).1, pastMap (glueEnv ((w₁, w₂), y))) =
      (fwdOfC w₁, ((pastOfC w₂, y) : envSpace d))
    rw [fwdPath_glueEnv, pastMap_glueEnv]
  rw [e, ← Measure.map_prod_map _ _ measurable_fwdOfC (measurable_pastOfC.prodMap measurable_id)]
  have hW : W.map fwdOfC = W := by
    have h : fwdOfC =ᵐ[W] id := by
      filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw
      ext t
      simp [fwdOfC, hw]
    rw [Measure.map_congr h, Measure.map_id]
  rw [hW]

/-- Integral form: `E_*[H(w⁺, pastMap)] = E_*[∫ H(V, pastMap) dW(V)]`. -/
theorem lintegral_fwd_past_critLaw {ξ : ℝ} (hξ : 0 < ξ) {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]
    {H : C(ℝ≥0, ℝ) × envSpace d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H (fwdPath ω.1, pastMap ω) ∂(critLaw d ξ μG) =
      ∫⁻ ω, ∫⁻ V, H (V, pastMap ω) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) := by
  have := isProbabilityMeasure_critLaw hξ μG
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  rw [← lintegral_map hH hΞ, map_fwd_past_critLaw hξ μG, lintegral_prod_symm _ hH.aemeasurable,
    lintegral_map hH.lintegral_prod_left' measurable_pastMap]

end Product

/-! ### Transfer at deterministic `u`-times (B2.3 (b) twin at `a = 0`) -/

section Transfer

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- **Transfer**: if `Ψ_u` preserves `critLaw` for every `u` (the R2d headline) and `G = F(Y₀ ∘ Ψ_{u₀}, w⁺ ∘ Ψ_{u₀})`
on `critGood`, then `E_*[X(pastMap ∘ Ψ_{u₀}) · G] = E_*[X(pastMap) · f(Y₀)]`, `f(y) = E_W F(y, ·)`. -/
theorem lintegral_uShift_fresh_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (hΨ : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) (u₀ : ℝ)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) {F : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞} (hF : Measurable F)
    {G : envSpace d → ℝ≥0∞}
    (hGF : ∀ ω ∈ critGood d ξ, G ω = F (yProc ξ 0 (uShift ξ 0 u₀ ω) 0, fwdPath (uShift ξ 0 u₀ ω).1)) :
    ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) * G ω ∂(critLaw d ξ μG) =
      ∫⁻ ω, X (pastMap ω) * ∫⁻ V, F (yProc ξ 0 ω 0, V) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) := by
  have := isProbabilityMeasure_critLaw hξ μG
  have hae := (ae_critGood_critLaw (μG := μG) hξ).2
  set H : C(ℝ≥0, ℝ) × envSpace d → ℝ≥0∞ := fun p => X p.2 * F (yHat ξ p.2, p.1) with hHdef
  have hH : Measurable H :=
    (hX.comp measurable_snd).mul (hF.comp (((measurable_yHat ξ).comp measurable_snd).prodMk measurable_fst))
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hm : Measurable fun ω : envSpace d => H (fwdPath ω.1, pastMap ω) := hH.comp hΞ
  have hmapR : (critLaw d ξ μG).map (uShiftR ξ u₀) = critLaw d ξ μG := by
    have h : uShiftR ξ u₀ =ᵐ[critLaw d ξ μG] uShift ξ 0 u₀ := by
      filter_upwards [hae] with ω hω using uShiftR_of_mem hω u₀
    rw [Measure.map_congr h]
    exact hΨ u₀
  calc ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) * G ω ∂(critLaw d ξ μG)
      = ∫⁻ ω, H (fwdPath (uShiftR ξ u₀ ω).1, pastMap (uShiftR ξ u₀ ω)) ∂(critLaw d ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hGF ω hω, uShiftR_of_mem hω u₀, hHdef]
        simp only [yHat_pastMap hξ (uShift_mem_critGood hω u₀)]
    _ = ∫⁻ ω, H (fwdPath ω.1, pastMap ω) ∂(critLaw d ξ μG) := by
        conv_rhs => rw [← hmapR]
        rw [lintegral_map hm (measurable_uShiftR hξ u₀)]
    _ = ∫⁻ ω, ∫⁻ V, H (V, pastMap ω) ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) :=
        lintegral_fwd_past_critLaw hξ hH
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hHdef]
        simp only
        rw [lintegral_const_mul (X (pastMap ω)) (f := fun V => F (yHat ξ (pastMap ω), V))
          (hF.comp (measurable_const.prodMk measurable_id)), yHat_pastMap hξ hω]

/-- Invariance: `E_*[X(pastMap ∘ Ψ_{u₀}) φ(Y_{u₀})] = E_*[X(pastMap) φ(Y₀)]`. -/
theorem lintegral_past_yProc_eq (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (hΨ : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) (u₀ : ℝ)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, X (pastMap (uShift ξ 0 u₀ ω)) * φ (yProc ξ 0 ω u₀) ∂(critLaw d ξ μG) =
      ∫⁻ ω, X (pastMap ω) * φ (yProc ξ 0 ω 0) ∂(critLaw d ξ μG) := by
  have h := lintegral_uShift_fresh_crit hξ hΨ u₀ hX (F := fun q => φ q.1) (hφ.comp measurable_fst)
    (G := fun ω => φ (yProc ξ 0 ω u₀)) (fun ω hω => by
      show φ (yProc ξ 0 ω u₀) = φ (yProc ξ 0 (uShift ξ 0 u₀ ω) 0)
      rw [yProc_uShift_c hξ hω, add_zero])
  refine h.trans ?_
  congr 1
  funext ω
  simp only [lintegral_const, measure_univ, mul_one]

end Transfer

/-! ### The interval and gap steps -/

section Chain

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- `∏_{i∈S} (1 + t(c_i) − t(b_i))^β`. -/
def durProd {ι : Type*} (ξ β : ℝ) (S : Finset ι) (bi ci : ι → ℝ) (ω : envSpace d) : ℝ≥0∞ :=
  ∏ i ∈ S, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ β)

/-- The same product read off the line extension of the past data `η`, at times shifted by `u₀`. -/
def pastProd {ι : Type*} (ξ β : ℝ) (S : Finset ι) (bi ci : ι → ℝ) (u₀ : ℝ) (η : envSpace d) : ℝ≥0∞ :=
  ∏ i ∈ S, ENNReal.ofReal ((1 + (tR ξ (pastExt 0 η) (ci i - u₀) - tR ξ (pastExt 0 η) (bi i - u₀))) ^ β)

theorem measurable_pastProd (hξ : 0 < ξ) {ι : Type*} (β : ℝ) (S : Finset ι) (bi ci : ι → ℝ) (u₀ : ℝ) :
    Measurable (pastProd (d := d) ξ β S bi ci u₀) :=
  Finset.measurable_prod S fun _ _ => ENNReal.measurable_ofReal.comp
    ((measurable_const.add (((measurable_tR hξ _).comp (measurable_pastExt 0)).sub
      ((measurable_tR hξ _).comp (measurable_pastExt 0)))).pow_const β)

theorem pastProd_pastMap_uShift (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {ι : Type*} {β : ℝ}
    {S : Finset ι} {bi ci : ι → ℝ} {u₀ : ℝ} (hb : ∀ i ∈ S, bi i ≤ u₀) (hc : ∀ i ∈ S, ci i ≤ u₀) :
    pastProd ξ β S bi ci u₀ (pastMap (uShift ξ 0 u₀ ω)) = durProd ξ β S bi ci ω := by
  have hΨ := uShift_mem_critGood (ξ := ξ) hω u₀
  have hη := pastExt_pastMap_mem_critGood hΨ
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [tR_of_mem hη, tR_of_mem hη, tClock_pastExt_c hξ hΨ (by linarith [hc i hi]),
    tClock_pastExt_c hξ hΨ (by linarith [hb i hi]), tClock_uShift_c hξ hω, tClock_uShift_c hξ hω,
    add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right]

/-- **Interval step** (R5.3): for `i₀ ∉ S` with `b_i, c_i ≤ b_{i₀}` (`i ∈ S`),
`E_*[Π_{S∪{i₀}}] ≤ C_w (1 + |I_{i₀}|)^{2β} E_*[Π_S (1 + Y_{b_{i₀}}^{−1/2})]`. -/
theorem lintegral_interval_step (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (hΨ : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) {β : ℝ} (hβ : 0 < β) (hβ2 : β < 1 / 2)
    {ι : Type*} [DecidableEq ι] {S : Finset ι} {bi ci : ι → ℝ} {i₀ : ι} (hi₀ : i₀ ∉ S) (hlen : bi i₀ ≤ ci i₀)
    (hbS : ∀ i ∈ S, bi i ≤ bi i₀) (hcS : ∀ i ∈ S, ci i ≤ bi i₀) :
    ∫⁻ ω, durProd ξ β (insert i₀ S) bi ci ω ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (durCw ξ β * (1 + (ci i₀ - bi i₀)) ^ (2 * β)) *
        ∫⁻ ω, durProd ξ β S bi ci ω * ENNReal.ofReal (wt (yProc ξ 0 ω (bi i₀))) ∂(critLaw d ξ μG) := by
  have hae := (ae_critGood_critLaw (μG := μG) hξ).2
  have hℓ : 0 ≤ ci i₀ - bi i₀ := sub_nonneg.2 hlen
  have hu : bi i₀ + (ci i₀ - bi i₀) = ci i₀ := by ring
  have hX : Measurable (pastProd (d := d) ξ β S bi ci (bi i₀)) := measurable_pastProd hξ β S bi ci (bi i₀)
  have hF : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ENNReal.ofReal ((1 + fwdTau ξ q.1 q.2 (ci i₀ - bi i₀)) ^ β) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_fwdTau_snd ξ _)).pow_const β)
  have hXeq : ∀ ω ∈ critGood d ξ, pastProd ξ β S bi ci (bi i₀) (pastMap (uShift ξ 0 (bi i₀) ω)) =
      durProd ξ β S bi ci ω := fun ω hω => pastProd_pastMap_uShift hξ hω hbS hcS
  have h1 := lintegral_uShift_fresh_crit hξ hΨ (bi i₀) hX hF
    (G := fun ω => ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i₀) - tClock ξ 0 ω (bi i₀))) ^ β)) (fun ω hω => by
      have hΨω := uShift_mem_critGood (ξ := ξ) hω (bi i₀)
      show ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i₀) - tClock ξ 0 ω (bi i₀))) ^ β) =
        ENNReal.ofReal ((1 + fwdTau ξ (yProc ξ 0 (uShift ξ 0 (bi i₀) ω) 0) (fwdPath (uShift ξ 0 (bi i₀) ω).1)
          (ci i₀ - bi i₀)) ^ β)
      rw [← tClock_eq_fwdTau_c hξ hΨω hℓ, tClock_uShift_c hξ hω, hu])
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal (wt y) := ENNReal.measurable_ofReal.comp measurable_wt
  have h2 : ∫⁻ ω, pastProd ξ β S bi ci (bi i₀) (pastMap (uShift ξ 0 (bi i₀) ω)) *
        ENNReal.ofReal (wt (yProc ξ 0 ω (bi i₀))) ∂(critLaw d ξ μG) =
      ∫⁻ ω, pastProd ξ β S bi ci (bi i₀) (pastMap ω) * ENNReal.ofReal (wt (yProc ξ 0 ω 0)) ∂(critLaw d ξ μG) :=
    lintegral_past_yProc_eq hξ hΨ (bi i₀) hX hφ
  have hC : 0 ≤ durCw ξ β * (1 + (ci i₀ - bi i₀)) ^ (2 * β) :=
    mul_nonneg (durCw_nonneg hβ hβ2) (Real.rpow_nonneg (by linarith) _)
  calc ∫⁻ ω, durProd ξ β (insert i₀ S) bi ci ω ∂(critLaw d ξ μG)
      = ∫⁻ ω, pastProd ξ β S bi ci (bi i₀) (pastMap (uShift ξ 0 (bi i₀) ω)) *
          ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i₀) - tClock ξ 0 ω (bi i₀))) ^ β) ∂(critLaw d ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hXeq ω hω, durProd, durProd, Finset.prod_insert hi₀, mul_comm]
    _ = ∫⁻ ω, pastProd ξ β S bi ci (bi i₀) (pastMap ω) *
          ∫⁻ V, ENNReal.ofReal ((1 + fwdTau ξ (yProc ξ 0 ω 0) V (ci i₀ - bi i₀)) ^ β)
            ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) := h1
    _ ≤ ∫⁻ ω, pastProd ξ β S bi ci (bi i₀) (pastMap ω) *
          (ENNReal.ofReal (durCw ξ β * (1 + (ci i₀ - bi i₀)) ^ (2 * β)) *
            ENNReal.ofReal (wt (yProc ξ 0 ω 0))) ∂(critLaw d ξ μG) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        gcongr
        rw [← ENNReal.ofReal_mul hC]
        exact lintegral_one_add_fwdTau_rpow_le_wt hξ (yProc_zero_pos_c hξ hω) hℓ hβ hβ2
    _ = ENNReal.ofReal (durCw ξ β * (1 + (ci i₀ - bi i₀)) ^ (2 * β)) *
          ∫⁻ ω, pastProd ξ β S bi ci (bi i₀) (pastMap ω) * ENNReal.ofReal (wt (yProc ξ 0 ω 0))
            ∂(critLaw d ξ μG) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext ω
        ring
    _ = _ := by
        rw [← h2]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hXeq ω hω]

/-- **Gap step** (R5.3): if `b_i, c_i ≤ u₀` (`i ∈ S`) and `v ≥ u₀ + g₀`, `g₀ > 0`, then
`E_*[Π_S (1 + Y_v^{−1/2})] ≤ K_w E_*[Π_S]`. -/
theorem lintegral_gap_step (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (hΨ : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) (β : ℝ) {g₀ : ℝ} (hg₀ : 0 < g₀)
    {ι : Type*} (S : Finset ι) (bi ci : ι → ℝ) {u₀ v : ℝ} (huv : u₀ + g₀ ≤ v) (hb : ∀ i ∈ S, bi i ≤ u₀)
    (hc : ∀ i ∈ S, ci i ≤ u₀) :
    ∫⁻ ω, durProd ξ β S bi ci ω * ENNReal.ofReal (wt (yProc ξ 0 ω v)) ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (wtK ξ g₀) * ∫⁻ ω, durProd ξ β S bi ci ω ∂(critLaw d ξ μG) := by
  have hae := (ae_critGood_critLaw (μG := μG) hξ).2
  have hg : g₀ ≤ v - u₀ := by linarith
  have hg0 : 0 ≤ v - u₀ := by linarith
  have huvg : u₀ + (v - u₀) = v := by ring
  have hX : Measurable (pastProd (d := d) ξ β S bi ci u₀) := measurable_pastProd hξ β S bi ci u₀
  have hF : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ENNReal.ofReal (wt (fwdY ξ q.1 q.2 (v - u₀))) :=
    ENNReal.measurable_ofReal.comp (measurable_wt.comp (measurable_fwdY_snd ξ _))
  have hXeq : ∀ ω ∈ critGood d ξ, pastProd ξ β S bi ci u₀ (pastMap (uShift ξ 0 u₀ ω)) =
      durProd ξ β S bi ci ω := fun ω hω => pastProd_pastMap_uShift hξ hω hb hc
  have h1 := lintegral_uShift_fresh_crit hξ hΨ u₀ hX hF
    (G := fun ω => ENNReal.ofReal (wt (yProc ξ 0 ω v))) (fun ω hω => by
      have hΨω := uShift_mem_critGood (ξ := ξ) hω u₀
      show ENNReal.ofReal (wt (yProc ξ 0 ω v)) =
        ENNReal.ofReal (wt (fwdY ξ (yProc ξ 0 (uShift ξ 0 u₀ ω) 0) (fwdPath (uShift ξ 0 u₀ ω).1) (v - u₀)))
      rw [← yProc_eq_fwdY_c hξ hΨω hg0, yProc_uShift_c hξ hω, huvg])
  have h2 : ∫⁻ ω, pastProd ξ β S bi ci u₀ (pastMap (uShift ξ 0 u₀ ω)) * 1 ∂(critLaw d ξ μG) =
      ∫⁻ ω, pastProd ξ β S bi ci u₀ (pastMap ω) * 1 ∂(critLaw d ξ μG) :=
    lintegral_past_yProc_eq hξ hΨ u₀ hX (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one] at h2
  calc ∫⁻ ω, durProd ξ β S bi ci ω * ENNReal.ofReal (wt (yProc ξ 0 ω v)) ∂(critLaw d ξ μG)
      = ∫⁻ ω, pastProd ξ β S bi ci u₀ (pastMap (uShift ξ 0 u₀ ω)) * ENNReal.ofReal (wt (yProc ξ 0 ω v))
          ∂(critLaw d ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hXeq ω hω]
    _ = ∫⁻ ω, pastProd ξ β S bi ci u₀ (pastMap ω) *
          ∫⁻ V, ENNReal.ofReal (wt (fwdY ξ (yProc ξ 0 ω 0) V (v - u₀))) ∂BouRabeeGwynne.realWienerLaw
            ∂(critLaw d ξ μG) := h1
    _ ≤ ∫⁻ ω, pastProd ξ β S bi ci u₀ (pastMap ω) * ENNReal.ofReal (wtK ξ g₀) ∂(critLaw d ξ μG) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        gcongr
        exact lintegral_wt_fwdY_le hξ (yProc_zero_pos_c hξ hω) hg₀ hg
    _ = ENNReal.ofReal (wtK ξ g₀) * ∫⁻ ω, pastProd ξ β S bi ci u₀ (pastMap ω) ∂(critLaw d ξ μG) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext ω
        ring
    _ = _ := by
        rw [← h2]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hXeq ω hω]

/-- **The chain** (R5.3): for a finite family of intervals `[b_i, c_i]` with pairwise gaps `≥ g₀ > 0`,
`E_* ∏_{i∈S} (1 + t(c_i) − t(b_i))^β ≤ ∏_{i∈S} C_w K_w (1 + (c_i − b_i))^{2β}`. -/
theorem lintegral_durProd_le (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (hΨ : ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG) {β g₀ : ℝ} (hβ : 0 < β)
    (hβ2 : β < 1 / 2) (hg₀ : 0 < g₀) {ι : Type*} [DecidableEq ι] (S : Finset ι) (bi ci : ι → ℝ)
    (hbc : ∀ i ∈ S, bi i ≤ ci i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ci i + g₀ ≤ bi j ∨ ci j + g₀ ≤ bi i) :
    ∫⁻ ω, durProd ξ β S bi ci ω ∂(critLaw d ξ μG) ≤
      ∏ i ∈ S, ENNReal.ofReal (durCw ξ β * wtK ξ g₀ * (1 + (ci i - bi i)) ^ (2 * β)) := by
  have := isProbabilityMeasure_critLaw hξ μG
  revert hbc hdisj
  refine Finset.induction_on_max_value bi S ?_ ?_
  · intro _ _
    simp [durProd]
  · intro i₀ S hi₀ hmax ih hbc hdisj
    have hlen : bi i₀ ≤ ci i₀ := hbc i₀ (Finset.mem_insert_self _ _)
    have hbS' : ∀ i ∈ S, bi i ≤ ci i := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hcS : ∀ i ∈ S, ci i + g₀ ≤ bi i₀ := fun i hi => by
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      rcases hdisj i (Finset.mem_insert_of_mem hi) i₀ (Finset.mem_insert_self _ _) hne with h | h
      · exact h
      · have := hmax i hi
        have := hbS' i hi
        linarith
    have hint := lintegral_interval_step hξ hΨ hβ hβ2 hi₀ hlen
      (fun i hi => by linarith [hbS' i hi, hcS i hi]) (fun i hi => by linarith [hcS i hi])
    have hgap := lintegral_gap_step hξ hΨ β hg₀ S bi ci (u₀ := bi i₀ - g₀) (v := bi i₀) (by linarith)
      (fun i hi => by linarith [hbS' i hi, hcS i hi]) (fun i hi => by linarith [hcS i hi])
    have hih := ih hbS'
      (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hC : 0 ≤ durCw ξ β * (1 + (ci i₀ - bi i₀)) ^ (2 * β) :=
      mul_nonneg (durCw_nonneg hβ hβ2) (Real.rpow_nonneg (by linarith) _)
    rw [Finset.prod_insert hi₀]
    calc ∫⁻ ω, durProd ξ β (insert i₀ S) bi ci ω ∂(critLaw d ξ μG)
        ≤ ENNReal.ofReal (durCw ξ β * (1 + (ci i₀ - bi i₀)) ^ (2 * β)) *
            (ENNReal.ofReal (wtK ξ g₀) * ∫⁻ ω, durProd ξ β S bi ci ω ∂(critLaw d ξ μG)) :=
          hint.trans (mul_le_mul' le_rfl hgap)
      _ ≤ ENNReal.ofReal (durCw ξ β * (1 + (ci i₀ - bi i₀)) ^ (2 * β)) *
            (ENNReal.ofReal (wtK ξ g₀) *
              ∏ i ∈ S, ENNReal.ofReal (durCw ξ β * wtK ξ g₀ * (1 + (ci i - bi i)) ^ (2 * β))) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
          congr 2
          ring

end Chain

/-- Consecutive gaps give all gaps: if `b_i ≤ c_i` and `c_i + g₀ ≤ b_{i+1}` (`g₀ ≥ 0`), then `c_i + g₀ ≤ b_j` for
`i < j < n`. -/
theorem ci_add_le_bi {n : ℕ} {bi ci : ℕ → ℝ} {g₀ : ℝ} (hg₀ : 0 ≤ g₀) (hbc : ∀ i < n, bi i ≤ ci i)
    (hgap : ∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) : ∀ j < n, ∀ i < j, ci i + g₀ ≤ bi j := by
  intro j
  induction j with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have h1 := ih (by omega) i h
      have h2 := hbc j (by omega)
      have h3 := hgap j hj
      linarith
    · subst h
      exact hgap i hj

/-! ### The duration moment at `u₀ = 0` (no stationarity needed) -/

section Moment

variable {ξ : ℝ} {μG : Measure (DistRd d)}

/-- `E_* (1 + Y₀^{−1/2}) ≤ K_w(1)`: `Y₀ ∼ π₀ = Exp(2)` under `critLaw` (R1) and `π₀` is invariant for the fresh-start
kernel (R2b), so `E_{π₀} w = E_{π₀} E_y w(Y_1) ≤ K_w(1)` by smoothing. -/
theorem lintegral_wt_yProc_zero_le (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    ∫⁻ ω, ENNReal.ofReal (wt (yProc ξ 0 ω 0)) ∂(critLaw d ξ μG) ≤ ENNReal.ofReal (wtK ξ 1) := by
  have := isProbabilityMeasure_critLaw hξ μG
  have hae := (ae_critGood_critLaw (μG := μG) hξ).2
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal (wt y) := ENNReal.measurable_ofReal.comp measurable_wt
  have hq : Measurable fun ω : envSpace d => qProc ξ ω 0 / ξ ^ 2 := (measurable_qProc ξ 0).div_const _
  have hlaw : (critLaw d ξ μG).map (fun ω => qProc ξ ω 0 / ξ ^ 2) = expMeasure 2 := by
    rw [← map_yProc_zero_critLaw (μG := μG) hξ]
    refine Measure.map_congr ?_
    filter_upwards [hae] with ω hω
    exact (yProc_zero_crit hξ hω).symm
  have hπ : IsProbabilityMeasure (expMeasure (2 : ℝ)) := isProbabilityMeasure_expMeasure (by norm_num)
  have hpos : ∀ᵐ y ∂(expMeasure (2 : ℝ)), 0 < y := by
    have h : expMeasure (2 : ℝ) (Iic 0) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with y hy
    simpa using hy
  have hinv : (expMeasure (2 : ℝ)).bind (CriticalCase.Prob.fwdKernel ξ 1) = expMeasure 2 :=
    CriticalCase.Prob.invariant_fwdKernel hξ zero_le_one
  calc ∫⁻ ω, ENNReal.ofReal (wt (yProc ξ 0 ω 0)) ∂(critLaw d ξ μG)
      = ∫⁻ ω, ENNReal.ofReal (wt (qProc ξ ω 0 / ξ ^ 2)) ∂(critLaw d ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [yProc_zero_crit hξ hω]
    _ = ∫⁻ y, ENNReal.ofReal (wt y) ∂(expMeasure 2) := by
        rw [← hlaw, lintegral_map hφ hq]
    _ = ∫⁻ y, ∫⁻ V, ENNReal.ofReal (wt (fwdY ξ y V 1)) ∂BouRabeeGwynne.realWienerLaw ∂(expMeasure 2) := by
        conv_lhs => rw [← hinv]
        rw [Measure.lintegral_bind (CriticalCase.Prob.fwdKernel ξ 1).measurable.aemeasurable hφ.aemeasurable]
        refine lintegral_congr fun y => ?_
        show ∫⁻ x, ENNReal.ofReal (wt x) ∂(BouRabeeGwynne.realWienerLaw.map fun V => fwdY ξ y V 1) = _
        rw [lintegral_map hφ (measurable_fwdY ξ y 1)]
    _ ≤ ∫⁻ _y, ENNReal.ofReal (wtK ξ 1) ∂(expMeasure 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpos] with y hy
        exact lintegral_wt_fwdY_le hξ hy one_pos le_rfl
    _ = ENNReal.ofReal (wtK ξ 1) := by rw [lintegral_const, measure_univ, mul_one]

/-- `E_* (1 + T_U)^b ≤ C_w K_w(1) (1 + U)^{2b}` for `T_U = t(U) − t(0)`, `U ≥ 0`, `0 < b < 1/2` (fresh start at
`u = 0`: `T_U = τ_U(Y₀, w⁺)` with `w⁺` a Wiener path independent of `Y₀`). -/
theorem lintegral_one_add_duration_rpow_le_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] {b : ℝ} (hb : 0 < b)
    (hb2 : b < 1 / 2) {U : ℝ} (hU : 0 ≤ U) :
    ∫⁻ ω, ENNReal.ofReal ((1 + (tClock ξ 0 ω U - tClock ξ 0 ω 0)) ^ b) ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (durCw ξ b * wtK ξ 1 * (1 + U) ^ (2 * b)) := by
  have := isProbabilityMeasure_critLaw hξ μG
  have hae := (ae_critGood_critLaw (μG := μG) hξ).2
  have hF : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => ENNReal.ofReal ((1 + fwdTau ξ q.1 q.2 U) ^ b) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_fwdTau_snd ξ U)).pow_const b)
  have hH : Measurable fun p : C(ℝ≥0, ℝ) × envSpace d =>
      ENNReal.ofReal ((1 + fwdTau ξ (yHat ξ p.2) p.1 U) ^ b) :=
    hF.comp (f := fun p : C(ℝ≥0, ℝ) × envSpace d => (yHat ξ p.2, p.1))
      (((measurable_yHat ξ).comp measurable_snd).prodMk measurable_fst)
  have hC : 0 ≤ durCw ξ b * (1 + U) ^ (2 * b) :=
    mul_nonneg (durCw_nonneg hb hb2) (Real.rpow_nonneg (by linarith) _)
  calc ∫⁻ ω, ENNReal.ofReal ((1 + (tClock ξ 0 ω U - tClock ξ 0 ω 0)) ^ b) ∂(critLaw d ξ μG)
      = ∫⁻ ω, ENNReal.ofReal ((1 + fwdTau ξ (yHat ξ (pastMap ω)) (fwdPath ω.1) U) ^ b) ∂(critLaw d ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [yHat_pastMap hξ hω, tClock_zero_crit hξ hω, sub_zero, tClock_eq_fwdTau_c hξ hω hU]
    _ = ∫⁻ ω, ∫⁻ V, ENNReal.ofReal ((1 + fwdTau ξ (yHat ξ (pastMap ω)) V U) ^ b)
          ∂BouRabeeGwynne.realWienerLaw ∂(critLaw d ξ μG) :=
        lintegral_fwd_past_critLaw hξ
          (H := fun p : C(ℝ≥0, ℝ) × envSpace d => ENNReal.ofReal ((1 + fwdTau ξ (yHat ξ p.2) p.1 U) ^ b)) hH
    _ ≤ ∫⁻ ω, ENNReal.ofReal (durCw ξ b * (1 + U) ^ (2 * b)) * ENNReal.ofReal (wt (yProc ξ 0 ω 0))
          ∂(critLaw d ξ μG) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω hω
        rw [yHat_pastMap hξ hω, ← ENNReal.ofReal_mul hC]
        exact lintegral_one_add_fwdTau_rpow_le_wt hξ (yProc_zero_pos_c hξ hω) hU hb hb2
    _ = ENNReal.ofReal (durCw ξ b * (1 + U) ^ (2 * b)) *
          ∫⁻ ω, ENNReal.ofReal (wt (yProc ξ 0 ω 0)) ∂(critLaw d ξ μG) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (durCw ξ b * (1 + U) ^ (2 * b)) * ENNReal.ofReal (wtK ξ 1) := by
        gcongr
        exact lintegral_wt_yProc_zero_le hξ
    _ = ENNReal.ofReal (durCw ξ b * wtK ξ 1 * (1 + U) ^ (2 * b)) := by
        rw [← ENNReal.ofReal_mul hC]
        congr 1
        ring

end Moment

end Durations

/-! ## Node theorems and the headline -/

section Nodes

variable {d : ℕ} {ξ : ℝ} {μG : Measure (DistRd d)}

open Durations CriticalCase.Prob.Durations

/-- **Node `cd.lem.4.1#duration-moment` (contract `crit-1`), moment part** (CD l. 494–507; blueprint CD-R R5.2):
at `a = 0`, for `0 < b < 1/2` and `U ≥ 0`, `E_* T_U^b ≤ C_b (1 + U)^{2b}` with `T_U = t(U) − t(0)` and the explicit
constant `C_b = durCw ξ b · wtK ξ 1`, which depends only on `b` and `ξ`. Unconditional: no stationarity of `P_*` is
used (fresh start at `u = 0`, `Y₀ ∼ π₀`, `π₀`-invariance of the fresh-start kernel). The Laplace lower bound of the
same contract is not proved here (request GCR-C2′, report P-CD-R5); the node is not closed. -/
theorem lintegral_duration_rpow_le_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] {b : ℝ} (hb : 0 < b)
    (hb2 : b < 1 / 2) {U : ℝ} (hU : 0 ≤ U) :
    ∫⁻ ω, ENNReal.ofReal ((tClock ξ 0 ω U - tClock ξ 0 ω 0) ^ b) ∂(critLaw d ξ μG) ≤
      ENNReal.ofReal (durCw ξ b * wtK ξ 1 * (1 + U) ^ (2 * b)) := by
  have hae := (ae_critGood_critLaw (μG := μG) hξ).2
  refine le_trans (lintegral_mono_ae ?_) (lintegral_one_add_duration_rpow_le_crit hξ hb hb2 hU)
  filter_upwards [hae] with ω hω
  have hT : 0 ≤ tClock ξ 0 ω U - tClock ξ 0 ω 0 := by
    rw [tClock_zero_crit hξ hω, sub_zero, tClock_eq_fwdTau_c hξ hω hU]
    exact fwdTau_nonneg
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hT (by linarith) hb.le)

/-- `∃`-form of `lintegral_duration_rpow_le_crit` (constant chosen before `U`). -/
theorem exists_lintegral_duration_rpow_le_crit (hξ : 0 < ξ) [IsProbabilityMeasure μG] {b : ℝ} (hb : 0 < b)
    (hb2 : b < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 0 ≤ U →
      ∫⁻ ω, ENNReal.ofReal ((tClock ξ 0 ω U - tClock ξ 0 ω 0) ^ b) ∂(critLaw d ξ μG) ≤
        ENNReal.ofReal (C * (1 + U) ^ (2 * b)) :=
  ⟨durCw ξ b * wtK ξ 1, mul_nonneg (durCw_nonneg hb hb2) (le_trans zero_le_one (one_le_wtK hξ one_pos)),
    fun _ hU => lintegral_duration_rpow_le_crit hξ hb hb2 hU⟩

variable [NeZero d]

/-- **Headline of packet R5, conditional form** (plan rule D-6, ruling CR16): the plan headline
`lintegral_prod_duration_rpow_le_crit` under the R2d headline `map_uShift_critLaw` (copied verbatim as the
`Prop`-valued binder `hR2d`). For `0 < b < 1/2` and `g₀ > 0` there is `C ≥ 0` (here `C = C_w K_w(g₀)`) such that for
ordered intervals `[b_i, c_i]` (`i < n`) with gaps `≥ g₀`,
`E_* ∏_{i<n} (1 + t(c_i) − t(b_i))^b ≤ ∏_{i<n} C (1 + (c_i − b_i))^{2b}`.
Serves nodes `cd.lem.4.1#duration-moment` and `cd.lem.4.1#eq4.1` (CD l. 476–481, 494–511); closes no node yet. -/
theorem lintegral_prod_duration_rpow_le_crit_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG)
    {b g₀ : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hg₀ : 0 < g₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (bi ci : ℕ → ℝ), (∀ i < n, bi i ≤ ci i) →
      (∀ i, i + 1 < n → ci i + g₀ ≤ bi (i + 1)) →
      ∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + (tClock ξ 0 ω (ci i) - tClock ξ 0 ω (bi i))) ^ b)
          ∂(critLaw d ξ μG) ≤
        ∏ i ∈ Finset.range n, ENNReal.ofReal (C * (1 + (ci i - bi i)) ^ (2 * b)) := by
  refine ⟨durCw ξ b * wtK ξ g₀, mul_nonneg (durCw_nonneg hb hb2) (le_trans zero_le_one (one_le_wtK hξ hg₀)), ?_⟩
  intro n bi ci hbc hgap
  have hord := ci_add_le_bi hg₀.le hbc hgap
  exact lintegral_durProd_le hξ (fun u => hR2d hξ hG u) hb hb2 hg₀ (Finset.range n) bi ci
    (fun i hi => hbc i (Finset.mem_range.1 hi))
    (fun i hi j hj hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl (hord j (Finset.mem_range.1 hj) i h)
      · exact Or.inr (hord i (Finset.mem_range.1 hi) j h))

/-- Disjoint nonempty open intervals are ordered. -/
theorem le_or_le_of_disjoint_Ioo {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (h : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂)) : b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra hc
  push Not at hc
  have hm : max a₁ a₂ < min b₁ b₂ := max_lt (lt_min h₁ hc.2) (lt_min hc.1 h₂)
  set z := (max a₁ a₂ + min b₁ b₂) / 2
  have hz1 : max a₁ a₂ < z := by simp only [z]; linarith
  have hz2 : z < min b₁ b₂ := by simp only [z]; linarith
  exact Set.disjoint_left.1 h
    (show z ∈ Ioo a₁ b₁ from ⟨lt_of_le_of_lt (le_max_left _ _) hz1, lt_of_lt_of_le hz2 (min_le_left _ _)⟩)
    (show z ∈ Ioo a₂ b₂ from ⟨lt_of_le_of_lt (le_max_right _ _) hz1, lt_of_lt_of_le hz2 (min_le_right _ _)⟩)

/-- **Node `cd.lem.4.1#eq4.1` (contract `crit-1`), conditional form** (CD (4.1), l. 476–481; proof at `a = 0`,
l. 508–511, replaced by the fresh-start chain of CD-R R5.3, route GCR-B6): under the R2d headline `hR2d`, there is
`b > 0` (here `b = 1/4`, independent of everything) such that for all `c₀, c₁ > 0` there are `A₀ > 0` (here `A₀ = 1`)
and `C ≥ 0` (depending on `ξ, b, c₀, c₁`) with: for every `m ≥ 1` and intervals `I_i = [x_i, y_i]` (`i < m`) with
`|I_i| ≤ c₀ A_i`, `A_i ≥ A₀`, whose enlargements `(x_i − c₁A_i, y_i + c₁A_i)` are pairwise disjoint (open
enlargements: the weakest reading of the hypothesis),
`E_* ∏_i (1 + t(sup I_i) − t(inf I_i))^b ≤ C^m ∏_i (1 + A_i)^{2b}`. Closes no node yet (early start). -/
theorem eq41_crit_of
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧ ∀ c₀ c₁ : ℝ, 0 < c₀ → 0 < c₁ → ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
      ∀ (m : ℕ) (x y A : Fin m → ℝ), 1 ≤ m → (∀ i, x i ≤ y i) → (∀ i, y i - x i ≤ c₀ * A i) →
        (∀ i, A₀ ≤ A i) →
        (Pairwise fun i j => Disjoint (Ioo (x i - c₁ * A i) (y i + c₁ * A i))
          (Ioo (x j - c₁ * A j) (y j + c₁ * A j))) →
        ∫⁻ ω, ∏ i, ENNReal.ofReal ((1 + (tClock ξ 0 ω (y i) - tClock ξ 0 ω (x i))) ^ b) ∂(critLaw d ξ μG) ≤
          ENNReal.ofReal (C ^ m * ∏ i, (1 + A i) ^ (2 * b)) := by
  refine ⟨1 / 4, by norm_num, by norm_num, fun c₀ c₁ hc₀ hc₁ => ?_⟩
  set b : ℝ := 1 / 4 with hbdef
  have hb : 0 < b := by norm_num [hbdef]
  have hb2 : b < 1 / 2 := by norm_num [hbdef]
  set g₀ := 2 * c₁ with hg₀def
  have hg₀ : 0 < g₀ := by positivity
  set M := max 1 c₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMc : c₀ ≤ M := le_max_right _ _
  have hK0 : 0 ≤ durCw ξ b * wtK ξ g₀ :=
    mul_nonneg (durCw_nonneg hb hb2) (le_trans zero_le_one (one_le_wtK hξ hg₀))
  refine ⟨1, durCw ξ b * wtK ξ g₀ * M ^ (2 * b), one_pos, mul_nonneg hK0 (Real.rpow_nonneg (by linarith) _), ?_⟩
  intro m x y A _ hxy hlen hA hdisj
  have hA0 : ∀ i, 0 < A i := fun i => lt_of_lt_of_le one_pos (hA i)
  have hgap : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)), i ≠ j →
      y i + g₀ ≤ x j ∨ y j + g₀ ≤ x i := by
    intro i _ j _ hij
    have h1 : x i - c₁ * A i < y i + c₁ * A i := by nlinarith [hxy i, hA0 i]
    have h2 : x j - c₁ * A j < y j + c₁ * A j := by nlinarith [hxy j, hA0 j]
    have hAi : c₁ ≤ c₁ * A i := by nlinarith [hA i]
    have hAj : c₁ ≤ c₁ * A j := by nlinarith [hA j]
    rcases le_or_le_of_disjoint_Ioo h1 h2 (hdisj hij) with h | h
    · left; linarith
    · right; linarith
  have hchain := lintegral_durProd_le hξ (fun u => hR2d hξ hG u) hb hb2 hg₀ (Finset.univ : Finset (Fin m)) x y
    (fun i _ => hxy i) hgap
  refine hchain.trans ?_
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ durCw ξ b * wtK ξ g₀ * M ^ (2 * b) * (1 + A i) ^ (2 * b) := fun i _ =>
    mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith [hA0 i]) _)
  calc ∏ i, ENNReal.ofReal (durCw ξ b * wtK ξ g₀ * (1 + (y i - x i)) ^ (2 * b))
      ≤ ∏ i, ENNReal.ofReal (durCw ξ b * wtK ξ g₀ * M ^ (2 * b) * (1 + A i) ^ (2 * b)) := by
        refine Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 + (y i - x i) ≤ M * (1 + A i) := by nlinarith [hlen i, hA0 i]
        have h2 : (1 + (y i - x i)) ^ (2 * b) ≤ (M * (1 + A i)) ^ (2 * b) :=
          Real.rpow_le_rpow (by linarith [hxy i]) h1 (by linarith)
        rw [Real.mul_rpow (by linarith) (by linarith [hA0 i])] at h2
        rw [mul_assoc (durCw ξ b * wtK ξ g₀)]
        exact mul_le_mul_of_nonneg_left h2 hK0
    _ = ENNReal.ofReal (∏ i, (durCw ξ b * wtK ξ g₀ * M ^ (2 * b) * (1 + A i) ^ (2 * b))) :=
        (ENNReal.ofReal_prod_of_nonneg hnn).symm
    _ = ENNReal.ofReal ((durCw ξ b * wtK ξ g₀ * M ^ (2 * b)) ^ m * ∏ i, (1 + A i) ^ (2 * b)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Nodes

end CriticalCase.CD.Radial
