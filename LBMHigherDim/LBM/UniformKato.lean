import LBMHigherDim.LBM.Potential

/-!
# Uniform Kato control from uniform ball bounds (Lemma L2.5 with explicit constants)

LBM-PCAF's `PCAF.lintegral_ball_greenProfile_le` hides its constant behind `IsLocalPowerBound`; here the same argument is
run with the constant explicit in the decay constant `A`, so that a uniform ball bound over a sequence gives uniform Kato
control (`hasUniformKato_of_uniformBound`), as in Proposition 5.10 (G1) and Theorem 5.12 (B2) of blueprint L2.
Also: measures with continuous densities are in `𝒦_pb` (exponent `d`; `isKatoPB_withDensity_of_continuous`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- `PCAF.hasDecayBound_restrict` with explicit constants. -/
theorem hasDecayBound_restrict_of_le {ν : Measure (Euc d)} {a C M R : ℝ} (ha : 0 ≤ a)
    (hC : ∀ x ∈ closedBall (0 : Euc d) R, ∀ r ∈ Ioc (0 : ℝ) 1, ν (ball x r) ≤ ENNReal.ofReal (C * r ^ a))
    (hM : ν (closedBall (0 : Euc d) R) ≤ ENNReal.ofReal M) :
    HasDecayBound (ν.restrict (closedBall 0 R)) ((d : ℝ) - a) (2 ^ a * max C (max M 0)) := by
  set A : ℝ := 2 ^ a * max C (max M 0) with hA
  intro z r hr
  have hexp : (d : ℝ) - ((d : ℝ) - a) = a := by ring
  rw [hexp, Measure.restrict_apply measurableSet_ball]
  rcases (ball z r ∩ closedBall (0 : Euc d) R).eq_empty_or_nonempty with he | ⟨y, hyB, hyS⟩
  · rw [he, measure_empty]; exact bot_le
  have hsub : ball z r ⊆ ball y (2 * r) := by
    intro w hw
    rw [mem_ball] at hw hyB ⊢
    calc dist w y ≤ dist w z + dist y z := dist_triangle_right w y z
      _ < r + r := add_lt_add hw hyB
      _ = 2 * r := by ring
  have hpow : (2 * r) ^ a = 2 ^ a * r ^ a := Real.mul_rpow (by norm_num) hr.le
  have h2a : 0 ≤ (2 : ℝ) ^ a := by positivity
  have hra : 0 ≤ r ^ a := by positivity
  have hmax0 : 0 ≤ max C (max M 0) := le_max_of_le_right (le_max_right _ _)
  rcases le_or_gt (2 * r) 1 with h1 | h1
  · calc ν (ball z r ∩ closedBall 0 R) ≤ ν (ball y (2 * r)) := measure_mono (inter_subset_left.trans hsub)
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ a) := hC y hyS (2 * r) ⟨by positivity, h1⟩
      _ ≤ ENNReal.ofReal (A * r ^ a) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hpow, hA]
          have : C ≤ max C (max M 0) := le_max_left _ _
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h2a hra)]
  · calc ν (ball z r ∩ closedBall 0 R) ≤ ν (closedBall 0 R) := measure_mono inter_subset_right
      _ ≤ ENNReal.ofReal M := hM
      _ ≤ ENNReal.ofReal (A * r ^ a) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2ra : 1 ≤ (2 * r) ^ a := Real.one_le_rpow h1.le ha
          rw [hpow] at h2ra
          have hm : M ≤ max C (max M 0) := le_max_of_le_right (le_max_left _ _)
          rw [hA]
          nlinarith [mul_le_mul_of_nonneg_left h2ra hmax0]

/-- The constant of Lemma L2.5 in terms of the decay constant `A` (exponent `a`, radius bound `r₀`). -/
noncomputable def katoConst (d : ℕ) (a A r₀ : ℝ) : ℝ :=
  (1 + 1 / PCAF.katoExp d a) * (2 ^ ((d : ℝ) - 2 + PCAF.katoExp d a) * A / (1 - 2 ^ (-PCAF.katoExp d a))) +
    A * r₀ ^ ((d : ℝ) - 2 + PCAF.katoExp d a)

/-- **Lemma L2.5** with an explicit constant (the proof of `PCAF.lintegral_ball_greenProfile_le`). -/
theorem lintegral_ball_greenProfile_le_of_decay (hd : 2 ≤ d) {ν : Measure (Euc d)} {a A R' r₀ : ℝ}
    (hda : (d : ℝ) - 2 < a) (hA0 : 0 ≤ A) (hr₀ : 0 < r₀)
    (hdec : HasDecayBound (ν.restrict (closedBall 0 (R' + r₀))) ((d : ℝ) - a) A) :
    ∀ x ∈ closedBall (0 : Euc d) R', ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∫⁻ y in ball x r, ENNReal.ofReal (greenProfile d ‖x - y‖) ∂ν ≤
        ENNReal.ofReal (katoConst d a A r₀ * r ^ PCAF.katoExp d a) := by
  intro x hx r hr hrr
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set η := PCAF.katoExp d a with hηdef
  have hη : 0 < η := PCAF.katoExp_pos hda
  set α : ℝ := (d : ℝ) - 2 + η with hαdef
  have hα0 : 0 ≤ α := by linarith
  set σ := ν.restrict (closedBall (0 : Euc d) (R' + r₀)) with hσ
  have hexp : (d : ℝ) - ((d : ℝ) - a) - α = η := by
    rw [hαdef, hηdef, PCAF.katoExp]; ring
  have hαlt : α < (d : ℝ) - ((d : ℝ) - a) := by linarith
  set CP : ℝ := 2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - ((d : ℝ) - a) - α))) with hCP
  have hq : (2 : ℝ) ^ (-((d : ℝ) - ((d : ℝ) - a) - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCP0 : 0 ≤ CP := div_nonneg (by positivity) (by linarith)
  have hR' : 0 ≤ R' := by
    have := mem_closedBall.1 hx
    exact le_trans dist_nonneg this
  have hsub : ball x r ⊆ closedBall (0 : Euc d) (R' + r₀) := by
    intro y hy
    rw [mem_ball] at hy
    rw [mem_closedBall] at hx ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ r₀ + R' := by linarith
      _ = R' + r₀ := by ring
  have hres : ν.restrict (ball x r) = σ.restrict (ball x r) := by
    rw [hσ, Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hsub]
  have hmeas : Measurable fun y : Euc d => ENNReal.ofReal (‖x - y‖ ^ (-α)) :=
    (measurable_norm_sub_rpow x α).ennreal_ofReal
  have hK : katoConst d a A r₀ = (1 + 1 / η) * CP + A * r₀ ^ α := by
    rw [katoConst, hCP, hexp]
  rw [hK]
  calc ∫⁻ y in ball x r, ENNReal.ofReal (greenProfile d ‖x - y‖) ∂ν
      = ∫⁻ y in ball x r, ENNReal.ofReal (greenProfile d ‖x - y‖) ∂σ := by rw [hres]
    _ ≤ ∫⁻ y in ball x r, (ENNReal.ofReal (1 + 1 / η) * ENNReal.ofReal (‖x - y‖ ^ (-α)) + 1) ∂σ := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by positivity) zero_le_one]
        exact ENNReal.ofReal_le_ofReal (PCAF.greenProfile_le hd hη (norm_nonneg _))
    _ = ENNReal.ofReal (1 + 1 / η) * ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ + σ (ball x r) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas, setLIntegral_const, one_mul]
    _ ≤ ENNReal.ofReal (1 + 1 / η) * ENNReal.ofReal (CP * r ^ η) + ENNReal.ofReal (A * r ^ a) := by
        gcongr
        · have := hdec.lintegral_ball_rpow_le hA0 hα0 hαlt x hr
          rw [hexp] at this
          rwa [hCP, hexp]
        · have := hdec x r hr
          rwa [show (d : ℝ) - ((d : ℝ) - a) = a by ring] at this
    _ ≤ ENNReal.ofReal (((1 + 1 / η) * CP + A * r₀ ^ α) * r ^ η) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hra : r ^ a = r ^ η * r ^ α := by
          rw [← Real.rpow_add hr]; congr 1; rw [hαdef, hηdef, PCAF.katoExp]; ring
        have hrα : r ^ α ≤ r₀ ^ α := Real.rpow_le_rpow hr.le hrr hα0
        have hrη : 0 ≤ r ^ η := by positivity
        rw [hra]
        nlinarith [mul_le_mul_of_nonneg_left hrα (mul_nonneg hA0 hrη)]

/-- **Uniform Kato control** from a uniform local power ball bound (exponent `a > d − 2`) and uniform masses of balls. -/
theorem hasUniformKato_of_uniformBound (hd : 2 ≤ d) {νs : ℕ → Measure (Euc d)} {a : ℝ} (hda : (d : ℝ) - 2 < a)
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ k, ∀ x ∈ closedBall (0 : Euc d) R, ∀ r ∈ Ioc (0 : ℝ) 1,
      νs k (ball x r) ≤ ENNReal.ofReal (C * r ^ a))
    (hm : ∀ R : ℝ, ∃ M : ℝ, ∀ k, νs k (closedBall (0 : Euc d) R) ≤ ENNReal.ofReal M) : HasUniformKato νs := by
  intro R hR
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by linarith
  obtain ⟨C, hC⟩ := hb (R + 1) (by linarith)
  obtain ⟨M, hM⟩ := hm (R + 1)
  set A : ℝ := 2 ^ a * max C (max M 0) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (le_max_of_le_right (le_max_right _ _))
  have hη : 0 < PCAF.katoExp d a := PCAF.katoExp_pos hda
  set K := katoConst d a A 1
  have hbound : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (⨆ k, katoMod R (νs k) δ) ≤ ENNReal.ofReal (K * δ ^ PCAF.katoExp d a) := by
    intro δ hδ hδ1
    refine iSup_le fun k => iSup₂_le fun x hx => ?_
    exact lintegral_ball_greenProfile_le_of_decay hd hda hA0 one_pos
      (hasDecayBound_restrict_of_le ha (hC k) (hM k)) x hx δ hδ hδ1
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (K * δ ^ PCAF.katoExp d a)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => δ ^ PCAF.katoExp d a) (𝓝 0) (𝓝 (0 ^ PCAF.katoExp d a)) :=
      (Real.continuous_rpow_const hη.le).tendsto 0
    rw [Real.zero_rpow hη.ne'] at h1
    have h2 := (h1.const_mul K).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  exact hbound δ hδ.1 hδ.2

/-- A measure with a continuous density has a local power ball bound with exponent `d`, uniformly over a family of
densities bounded on compacts. -/
theorem withDensity_ball_le (hd : 2 ≤ d) {ϱ : Euc d → ℝ} {R S : ℝ} (hS : ∀ y ∈ closedBall (0 : Euc d) (R + 1), ϱ y ≤ S)
    {x : Euc d} (hx : x ∈ closedBall (0 : Euc d) R) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    volume.withDensity (fun y => ENNReal.ofReal (ϱ y)) (ball x r) ≤
      ENNReal.ofReal (max S 0 * (volume (ball (0 : Euc d) 1)).toReal * r ^ (d : ℝ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  rw [withDensity_apply _ measurableSet_ball]
  have hsub : ball x r ⊆ closedBall (0 : Euc d) (R + 1) := by
    intro y hy
    rw [mem_ball] at hy
    rw [mem_closedBall] at hx ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ 1 + R := by linarith [hr.2]
      _ = R + 1 := by ring
  have hvol : volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Euc d) 1) := by
    rw [Measure.addHaar_ball _ _ hr.1.le, finrank_euclideanSpace_fin]
  have hfin : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫⁻ y in ball x r, ENNReal.ofReal (ϱ y) ≤ ∫⁻ _ in ball x r, ENNReal.ofReal (max S 0) := by
        refine setLIntegral_mono measurable_const fun y hy => ?_
        exact ENNReal.ofReal_le_ofReal ((hS y (hsub hy)).trans (le_max_left _ _))
    _ = ENNReal.ofReal (max S 0) * (ENNReal.ofReal (r ^ d) * volume (ball (0 : Euc d) 1)) := by
        rw [setLIntegral_const, hvol]
    _ = ENNReal.ofReal (max S 0) * (ENNReal.ofReal (r ^ d) *
          ENNReal.ofReal (volume (ball (0 : Euc d) 1)).toReal) := by rw [ENNReal.ofReal_toReal hfin]
    _ = ENNReal.ofReal (max S 0 * (volume (ball (0 : Euc d) 1)).toReal * r ^ (d : ℝ)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hr.1.le _), ← ENNReal.ofReal_mul (le_max_right _ _), Real.rpow_natCast]
        congr 1; ring

/-- A continuous density gives a measure in `𝒦_pb` (exponent `d > d − 2`). -/
theorem isKatoPB_withDensity_of_continuous (hd : 2 ≤ d) {ϱ : Euc d → ℝ} (hϱ : Continuous ϱ) :
    IsKatoPB (volume.withDensity fun y => ENNReal.ofReal (ϱ y)) := by
  refine ⟨IsLocallyFiniteMeasure.withDensity_ofReal hϱ, d, by linarith, fun R _ => ?_⟩
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : Euc d) (R + 1)).exists_bound_of_continuousOn hϱ.continuousOn
  exact ⟨_, fun x hx r hr => withDensity_ball_le hd (fun y hy => (le_abs_self _).trans (hS y hy)) hx hr⟩

end LBMHigherDim
