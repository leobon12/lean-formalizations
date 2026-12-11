import LBMHigherDim.LBM.MollBase
import LBMHigherDim.LBM.UniformKato
import LBMHigherDim.GMC.Moments.UniformBall
import LBMHigherDim.GMC.Moments.FieldFacts

/-!
# Theorem L2.B, part 1: the regularized measures `µ_ε = ε^{α²/2} e^{α h_ε(y)} dy`

`mollMeasure α ε g`; joint measurability of its density; from a ball bound at radii `≤ 1/2` on `B̄(0, R+1)` (Lemma L1.20's event):
masses of balls (`measure_closedBall_le_of_ballBound`, the covering number depends only on `R`, `d`), the local power bound
on `B̄(0,R)` for radii `≤ 1` (`ballBound_le_one_of_half`), and the Kato modulus `κ_R(·, δ) ≤ K δ^{(a−d+2)/2}`
(`katoMod_le_of_ballBound`), all with constants depending only on `(C, a, R, d)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `µ_ε(g) = ε^{α²/2} e^{α g_ε(y)} dy`. -/
noncomputable def mollMeasure (α ε : ℝ) (g : DistRd d) : Measure (Euc d) :=
  volume.withDensity fun y => ENNReal.ofReal (mollDensity α ε g y)

theorem measurable_mollDensity_uncurry (α ε : ℝ) :
    Measurable fun p : DistRd d × Euc d => mollDensity α ε p.1 p.2 := by
  have h : Measurable fun p : DistRd d × Euc d => sphereAvg p.1 ε p.2 :=
    Measurable.comp (g := fun p : DistRd d × ℝ × Rd d => sphereAvg (id p.1) p.2.1 p.2.2)
      (f := fun p : DistRd d × Euc d => (p.1, ε, p.2)) (measurable_sphereAvg_uncurry measurable_id)
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  unfold mollDensity
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul h))

theorem mollDensity_nonneg (α ε : ℝ) {g : DistRd d} (hε : 0 ≤ ε) (y : Euc d) : 0 ≤ mollDensity α ε g y := by
  unfold mollDensity; positivity

/-- **Covering**: a ball bound at radii `≤ 1/2` on `B̄(0,R)` bounds the mass of `B̄(0,R)`, with a covering number depending only
on `R` (and `d`). -/
theorem exists_card_cover (R : ℝ) :
    ∃ N : ℕ, ∀ (ν : Measure (Euc d)) (C a : ℝ),
      (∀ x ∈ closedBall (0 : Euc d) R, ν (ball x (1 / 2)) ≤ ENNReal.ofReal (C * (1 / 2) ^ a)) →
      ν (closedBall (0 : Euc d) R) ≤ N * ENNReal.ofReal (C * (1 / 2) ^ a) := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Euc d) R)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨htf.toFinset.card, fun ν C a hb => ?_⟩
  calc ν (closedBall (0 : Euc d) R) ≤ ν (⋃ x ∈ t, ball x (1 / 2)) := measure_mono hcov
    _ ≤ ∑ x ∈ htf.toFinset, ν (ball x (1 / 2)) := by
        have e : (⋃ x ∈ t, ball x (1 / 2 : ℝ)) = ⋃ x ∈ htf.toFinset, ball x (1 / 2 : ℝ) := by
          simp only [Set.Finite.mem_toFinset]
        rw [e]
        exact measure_biUnion_finset_le (μ := ν) htf.toFinset fun x => ball x (1 / 2 : ℝ)
    _ ≤ ∑ _x ∈ htf.toFinset, ENNReal.ofReal (C * (1 / 2) ^ a) :=
        Finset.sum_le_sum fun x hx => hb x (hts ((htf.mem_toFinset).1 hx))
    _ = htf.toFinset.card * ENNReal.ofReal (C * (1 / 2) ^ a) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The half-radius ball bound of Lemma L1.20 on `B̄(0,R)`. -/
def HalfBound (ν : Measure (Euc d)) (R C a : ℝ) : Prop :=
  ∀ x ∈ closedBall (0 : Euc d) R, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ν (ball x r) ≤ ENNReal.ofReal (C * r ^ a)

/-- **Kato modulus from the half-radius bound**, with a constant depending only on `(R, C, a, d)`. -/
theorem exists_katoMod_le_of_halfBound (hd : 2 ≤ d) {a : ℝ} (hda : (d : ℝ) - 2 < a) {R : ℝ} (hR : 0 < R) {C : ℝ}
    (hC : 0 ≤ C) : ∃ K : ℝ, ∀ ν : Measure (Euc d), HalfBound ν (R + 2) C a →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → katoMod R ν δ ≤ ENNReal.ofReal (K * δ ^ PCAF.katoExp d a) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by linarith
  obtain ⟨N, hN⟩ := exists_card_cover (d := d) (R + 2)
  set M : ℝ := N * (C * (1 / 2) ^ a) with hM
  have hM0 : 0 ≤ M := by positivity
  set C' : ℝ := max C (N * C) with hC'
  have hC'0 : 0 ≤ C' := le_max_of_le_left hC
  set A : ℝ := 2 ^ a * max C' (max M 0) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (le_max_of_le_right (le_max_right _ _))
  refine ⟨katoConst d a A 1, fun ν hb δ hδ hδ1 => ?_⟩
  have hmass : ν (closedBall (0 : Euc d) (R + 2)) ≤ ENNReal.ofReal M := by
    refine (hN ν C a fun x hx => hb x hx _ ⟨by norm_num, le_rfl⟩).trans (le_of_eq ?_)
    rw [hM, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hb1 : ∀ x ∈ closedBall (0 : Euc d) (R + 1), ∀ r ∈ Ioc (0 : ℝ) 1,
      ν (ball x r) ≤ ENNReal.ofReal (C' * r ^ a) := by
    intro x hx r hr
    have hra : 0 ≤ r ^ a := by have := hr.1.le; positivity
    rcases le_or_gt r (1 / 2) with h1 | h1
    · refine (hb x (closedBall_subset_closedBall (by linarith) hx) r ⟨hr.1, h1⟩).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hra
    · have hsub : ball x r ⊆ closedBall (0 : Euc d) (R + 2) := by
        intro v hv
        rw [mem_ball] at hv
        rw [mem_closedBall] at hx ⊢
        linarith [dist_triangle v x 0, hr.2]
      refine (measure_mono hsub).trans (hmass.trans (ENNReal.ofReal_le_ofReal ?_))
      have h2 : (1 / 2 : ℝ) ^ a ≤ r ^ a := Real.rpow_le_rpow (by norm_num) h1.le ha
      have hNC : 0 ≤ (N : ℝ) * C := by positivity
      calc M = N * C * (1 / 2) ^ a := by rw [hM]; ring
        _ ≤ N * C * r ^ a := mul_le_mul_of_nonneg_left h2 hNC
        _ ≤ C' * r ^ a := mul_le_mul_of_nonneg_right (le_max_right _ _) hra
  have hmass1 : ν (closedBall (0 : Euc d) (R + 1)) ≤ ENNReal.ofReal M :=
    (measure_mono (closedBall_subset_closedBall (by linarith))).trans hmass
  have hdec := hasDecayBound_restrict_of_le ha hb1 hmass1
  refine iSup₂_le fun x hx => ?_
  exact lintegral_ball_greenProfile_le_of_decay hd hda hA0 one_pos hdec x hx δ hδ hδ1

/-- **Potentials close** from a small far part and small Kato moduli (the splitting of Lemma L2.7). -/
theorem greenPot_close_of_split (hd : 2 ≤ d) {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν]
    [IsLocallyFiniteMeasure ν'] (hat : ∀ x, ν {x} = 0) (hat' : ∀ x, ν' {x} = 0) {R : ℝ} (hR : 0 < R) {δ : ℝ}
    (hδ : 0 < δ) {CG : ℝ} (hCG : ∀ x y : Euc d, x ≠ y → greenBall d R x y ≤ ENNReal.ofReal (CG * greenProfile d ‖x - y‖))
    {η : ℝ} (hfar : ∀ y, |∫ z, PCAF.farKernel R δ y z ∂ν' - ∫ z, PCAF.farKernel R δ y z ∂ν| ≤ η / 3)
    (hk : ENNReal.ofReal (max CG 0) * katoMod R ν (2 * δ) ≤ ENNReal.ofReal (η / 3))
    (hk' : ENNReal.ofReal (max CG 0) * katoMod R ν' (2 * δ) ≤ ENNReal.ofReal (η / 3)) (y : Euc d) :
    greenPot R ν' y ≤ greenPot R ν y + ENNReal.ofReal η ∧ greenPot R ν y ≤ greenPot R ν' y + ENNReal.ofReal η := by
  have hG := greenBallFacts hd
  have hη : 0 ≤ η := by have := hfar y; linarith [abs_nonneg (∫ z, PCAF.farKernel R δ y z ∂ν' - ∫ z, PCAF.farKernel R δ y z ∂ν)]
  rw [PCAF.greenPot_split hG hR hδ ν' y, PCAF.greenPot_split hG hR hδ ν y]
  have hN := PCAF.lintegral_near_le hδ hCG hat y
  have hN' := PCAF.lintegral_near_le hδ hCG hat' y
  set D := ∫ z, PCAF.farKernel R δ y z ∂ν
  set D' := ∫ z, PCAF.farKernel R δ y z ∂ν'
  have hD0 : 0 ≤ D := integral_nonneg fun z => PCAF.farKernel_nonneg _ _ _ _
  have hD0' : 0 ≤ D' := integral_nonneg fun z => PCAF.farKernel_nonneg _ _ _ _
  have hf := abs_le.1 (hfar y)
  have e3 : ENNReal.ofReal η = ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  constructor
  · calc _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (D + η / 3) := add_le_add (hN'.trans hk') (ENNReal.ofReal_le_ofReal
          (by linarith [hf.2]))
      _ ≤ (ENNReal.ofReal (D) + ENNReal.ofReal η) := by
          rw [ENNReal.ofReal_add hD0 (by positivity), e3]
          calc ENNReal.ofReal (η / 3) + (ENNReal.ofReal D + ENNReal.ofReal (η / 3))
              ≤ ENNReal.ofReal D + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) := by
                rw [add_comm (ENNReal.ofReal D)]
                calc ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal D)
                    = ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal D := by ring
                  _ ≤ _ := by rw [add_comm (ENNReal.ofReal D)]; exact add_le_add le_add_self le_rfl |>.trans_eq (by ring)
            _ = _ := rfl
      _ ≤ _ := by gcongr; exact le_add_self
  · calc _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (D' + η / 3) := add_le_add (hN.trans hk) (ENNReal.ofReal_le_ofReal
          (by linarith [hf.1]))
      _ ≤ (ENNReal.ofReal (D') + ENNReal.ofReal η) := by
          rw [ENNReal.ofReal_add hD0' (by positivity), e3]
          calc ENNReal.ofReal (η / 3) + (ENNReal.ofReal D' + ENNReal.ofReal (η / 3))
              ≤ ENNReal.ofReal D' + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) := by
                rw [add_comm (ENNReal.ofReal D')]
                calc ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal D')
                    = ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal D' := by ring
                  _ ≤ _ := by rw [add_comm (ENNReal.ofReal D')]; exact add_le_add le_add_self le_rfl |>.trans_eq (by ring)
            _ = _ := rfl
      _ ≤ _ := by gcongr; exact le_add_self

end LBMHigherDim
