import LBMHigherDim.PCAF.Paths
import ParameterizedWalk.Analysis.DecayIntegral

/-!
# Local power ball bounds and the Kato modulus (blueprint L2, Definition L2.4, Lemma L2.5)

* `hasDecayBound_restrict`: a local power ball bound with exponent `a ≥ 0` gives ParameterizedWalk's global decay bound
  (9.1) for the restriction to a closed ball (exponent `d − δ = a`);
* `greenProfile_le`: `φ_d(r) ≤ (1 + 1/η) r^{−(d−2+η)} + 1` for every `r ≥ 0` (`η > 0`);
* `lintegral_ball_greenProfile_le` (**Lemma L2.5**, with modulus): `∫_{B(x,r)} φ_d(|x−y|) ν(dy) ≤ C r^η`, `η = (a−d+2)/2`,
  uniformly in `x ∈ B̄(0,R')`, `r ∈ (0, r₀]`; hence `katoMod_le` and the absence of atoms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Local power bound ⇒ global decay bound of the restriction** (as ParameterizedWalk's Lemma 9.1). -/
theorem hasDecayBound_restrict {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {a : ℝ} (ha : 0 ≤ a)
    (hν : IsLocalPowerBound ν a) {R : ℝ} (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ HasDecayBound (ν.restrict (closedBall 0 R)) ((d : ℝ) - a) A := by
  obtain ⟨C, hC⟩ := hν R hR
  have hfin : ν (closedBall (0 : Euc d) R) ≠ ⊤ := (isCompact_closedBall 0 R).measure_lt_top.ne
  set A : ℝ := 2 ^ a * max C (ν (closedBall (0 : Euc d) R)).toReal with hA
  refine ⟨A, by positivity, fun z r hr => ?_⟩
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
  rcases le_or_gt (2 * r) 1 with h1 | h1
  · calc ν (ball z r ∩ closedBall 0 R) ≤ ν (ball y (2 * r)) := measure_mono (inter_subset_left.trans hsub)
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ a) := hC y hyS (2 * r) ⟨by positivity, h1⟩
      _ ≤ ENNReal.ofReal (A * r ^ a) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hpow, hA]
          have : C ≤ max C (ν (closedBall (0 : Euc d) R)).toReal := le_max_left _ _
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h2a hra)]
  · calc ν (ball z r ∩ closedBall 0 R) ≤ ν (closedBall 0 R) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (ν (closedBall (0 : Euc d) R)).toReal := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (A * r ^ a) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2ra : 1 ≤ (2 * r) ^ a := Real.one_le_rpow h1.le ha
          rw [hpow] at h2ra
          have hm : (ν (closedBall (0 : Euc d) R)).toReal ≤ max C (ν (closedBall (0 : Euc d) R)).toReal := le_max_right _ _
          have h0 : 0 ≤ (ν (closedBall (0 : Euc d) R)).toReal := ENNReal.toReal_nonneg
          rw [hA]
          nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg h2a hra)]

theorem greenProfile_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ greenProfile d r := by
  unfold greenProfile
  split_ifs
  · positivity
  · exact Real.rpow_nonneg hr _

/-- `φ_d(r) ≤ (1 + 1/η) r^{−(d−2+η)} + 1` for `r ≥ 0` (Real-power junk at `r = 0`: both sides are consistent). -/
theorem greenProfile_le (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : 0 ≤ r) :
    greenProfile d r ≤ (1 + 1 / η) * r ^ (-((d : ℝ) - 2 + η)) + 1 := by
  have hα : 0 < (d : ℝ) - 2 + η := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow0 : 0 ≤ r ^ (-((d : ℝ) - 2 + η)) := Real.rpow_nonneg hr _
  have hc : 0 ≤ 1 + 1 / η := by positivity
  unfold greenProfile
  split_ifs with h2
  · -- `d = 2`
    subst h2
    rcases hr.eq_or_lt with h0 | h0
    · subst h0; simp; positivity
    rcases le_or_gt 1 r with h1 | h1
    · have : Real.log (1 / r) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one h0]; exact h1)
      rw [max_eq_left this]
      linarith [mul_nonneg hc hpow0]
    · have hlog : Real.log (1 / r) ≤ (1 / r) ^ η / η := Real.log_le_rpow_div (by positivity) hη
      have he : (1 / r) ^ η = r ^ (-((2 : ℕ) - 2 + η : ℝ)) := by
        rw [Real.div_rpow zero_le_one h0.le, Real.one_rpow, Real.rpow_neg h0.le]
        push_cast; ring_nf
      have h1' : 1 ≤ r ^ (-((2 : ℕ) - 2 + η : ℝ)) := by
        rw [← he]
        exact Real.one_le_rpow (by rw [le_div_iff₀ h0]; linarith) hη.le
      have : max 0 (Real.log (1 / r)) ≤ (1 / η) * r ^ (-((2 : ℕ) - 2 + η : ℝ)) + r ^ (-((2 : ℕ) - 2 + η : ℝ)) := by
        refine max_le (by positivity) ?_
        rw [← he]
        have : (1 / r) ^ η / η = 1 / η * (1 / r) ^ η := by ring
        linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / r) η]
      push_cast at this ⊢
      nlinarith
  · -- `d ≥ 3`
    rcases hr.eq_or_lt with h0 | h0
    · subst h0
      rw [Real.zero_rpow]
      · linarith [mul_nonneg hc hpow0]
      · have : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
        linarith
    rcases le_or_gt 1 r with h1 | h1
    · have : r ^ (2 - (d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
      linarith [mul_nonneg hc hpow0]
    · have hle : r ^ (2 - (d : ℝ)) ≤ r ^ (-((d : ℝ) - 2 + η)) :=
        Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith)
      have : r ^ (-((d : ℝ) - 2 + η)) ≤ (1 + 1 / η) * r ^ (-((d : ℝ) - 2 + η)) := by
        have : (1 : ℝ) ≤ 1 + 1 / η := by have := (by positivity : 0 ≤ 1 / η); linarith
        nlinarith
      linarith

theorem measurable_greenProfile : Measurable (greenProfile d) := by
  unfold greenProfile
  split_ifs
  · exact measurable_const.add (measurable_const.max (Real.measurable_log.comp (measurable_const.div measurable_id)))
  · exact measurable_id.pow_const _

/-- The Kato exponent `η = (a − d + 2)/2 > 0` used for every rate in this block. -/
noncomputable def katoExp (d : ℕ) (a : ℝ) : ℝ := (a - d + 2) / 2

theorem katoExp_pos {a : ℝ} (hda : (d : ℝ) - 2 < a) : 0 < katoExp d a := by
  unfold katoExp; linarith

/-- **Lemma L2.5 with modulus**: `∫_{B(x,r)} φ_d(|x−y|) ν(dy) ≤ C r^η` (`η = katoExp d a`), for `x ∈ B̄(0,R')`, `0 < r ≤ r₀`. -/
theorem lintegral_ball_greenProfile_le (hd : 2 ≤ d) {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {a : ℝ}
    (hda : (d : ℝ) - 2 < a) (hν : IsLocalPowerBound ν a) {R' r₀ : ℝ} (hR' : 0 ≤ R') (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : Euc d) R', ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∫⁻ y in ball x r, ENNReal.ofReal (greenProfile d ‖x - y‖) ∂ν ≤ ENNReal.ofReal (C * r ^ katoExp d a) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by linarith
  set η := katoExp d a with hηdef
  have hη : 0 < η := katoExp_pos hda
  set α : ℝ := (d : ℝ) - 2 + η with hαdef
  have hα0 : 0 ≤ α := by linarith
  have haα : a - α = η := by rw [hαdef, hηdef, katoExp]; ring
  obtain ⟨A, hA0, hdec⟩ := hasDecayBound_restrict ha hν (R := R' + r₀) (by linarith)
  set σ := ν.restrict (closedBall (0 : Euc d) (R' + r₀)) with hσ
  have hexp : (d : ℝ) - ((d : ℝ) - a) - α = η := by linarith
  have hαlt : α < (d : ℝ) - ((d : ℝ) - a) := by linarith
  set CP : ℝ := 2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - ((d : ℝ) - a) - α))) with hCP
  have hq : (2 : ℝ) ^ (-((d : ℝ) - ((d : ℝ) - a) - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCP0 : 0 ≤ CP := div_nonneg (by positivity) (by linarith)
  refine ⟨(1 + 1 / η) * CP + A * r₀ ^ α, by positivity, fun x hx r hr hrr => ?_⟩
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
  calc ∫⁻ y in ball x r, ENNReal.ofReal (greenProfile d ‖x - y‖) ∂ν
      = ∫⁻ y in ball x r, ENNReal.ofReal (greenProfile d ‖x - y‖) ∂σ := by rw [hres]
    _ ≤ ∫⁻ y in ball x r, (ENNReal.ofReal (1 + 1 / η) * ENNReal.ofReal (‖x - y‖ ^ (-α)) + 1) ∂σ := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by positivity) zero_le_one]
        exact ENNReal.ofReal_le_ofReal (greenProfile_le hd hη (norm_nonneg _))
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
          rw [← Real.rpow_add hr]; congr 1; linarith
        have hrα : r ^ α ≤ r₀ ^ α := Real.rpow_le_rpow hr.le hrr hα0
        have hrη : 0 ≤ r ^ η := by positivity
        rw [hra]
        nlinarith [mul_le_mul_of_nonneg_left hrα (mul_nonneg hA0 hrη)]

/-- No atoms (Lemma L2.5): a local power bound with exponent `a > 0` forbids atoms. -/
theorem measure_singleton_eq_zero {ν : Measure (Euc d)} {a : ℝ} (ha : 0 < a) (hν : IsLocalPowerBound ν a)
    (x : Euc d) : ν {x} = 0 := by
  obtain ⟨C, hC⟩ := hν (‖x‖ + 1) (by positivity)
  have hx : x ∈ closedBall (0 : Euc d) (‖x‖ + 1) := by rw [mem_closedBall, dist_zero_right]; linarith
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r ^ a)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (C * 0 ^ a))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.const_mul C ?_)
    exact ((Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).tendsto).mono_left nhdsWithin_le_nhds
  rw [Real.zero_rpow ha.ne', mul_zero, ENNReal.ofReal_zero] at hlim
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact (measure_mono (singleton_subset_iff.2 (mem_ball_self hr.1))).trans (hC x hx r ⟨hr.1, hr.2.le⟩)

end LBMHigherDim.PCAF
