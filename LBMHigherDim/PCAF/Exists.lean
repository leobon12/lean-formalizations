import LBMHigherDim.PCAF.Killed

/-!
# Existence of the clock (blueprint L2, Theorem L2.10(a), (b))

Under `P_x`, `x ∈ B(0,R)`, the killed mollified clocks `A^ε_{·∧τ_R}` satisfy the hypotheses of the energy inequality
(`isEnergyPair_killedClock`) with potential process `g_R[ν * ρ_ε](B_t) 1{t < τ_R}`; with Lemma L2.9(c) this gives the Cauchy
estimate `E_x sup_t |A^ε_{t∧τ} − A^{ε'}_{t∧τ}|² ≤ C (ε^c + ε'^c)` (`lintegral_iSup_sq_killedClock_sub_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

instance isProbabilityMeasure_bm (x : Euc d) : IsProbabilityMeasure (bm x) := by
  unfold bm
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pathFrom x).aemeasurable).mpr inferInstance

theorem lintegral_bm_eq (x : Euc d) {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(bm x) = ∫⁻ ω, F (pathFrom x ω) ∂(euclideanWienerLaw d) :=
  lintegral_map hF (measurable_pathFrom x)

theorem measurable_lintegral_bm {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x : Euc d => ∫⁻ ω, F ω ∂(bm x) := by
  simp_rw [lintegral_bm_eq _ hF]
  exact (hF.comp measurable_pathFrom_uncurry).lintegral_prod_right'

/-- Lebesgue measure is in the Kato class (`d ≥ 2`): exponent `d > d − 2`. -/
theorem isKatoPB_volume (hd : 2 ≤ d) : IsKatoPB (volume : Measure (Euc d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  refine ⟨inferInstance, d, by linarith, fun R _ => ⟨(volume (ball (0 : Euc d) 1)).toReal, fun x _ r hr => ?_⟩⟩
  have hfin : volume (ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [Measure.addHaar_ball _ x hr.1.le, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hfin, mul_comm, Real.rpow_natCast]

theorem lintegral_ite_lt (τ : ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), (if ENNReal.ofReal s < τ then (1 : ℝ≥0∞) else 0) = τ := by
  have e : (fun s : ℝ => if ENNReal.ofReal s < τ then (1 : ℝ≥0∞) else 0) = {s : ℝ | ENNReal.ofReal s < τ}.indicator 1 := by
    funext s; by_cases h : ENNReal.ofReal s < τ <;> simp [h]
  have hm : MeasurableSet {s : ℝ | ENNReal.ofReal s < τ} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [e, setLIntegral_indicator hm, inter_comm]
  simp only [Pi.one_apply]
  rw [setLIntegral_one]
  by_cases hτ : τ = ⊤
  · subst hτ
    have : Ioi (0 : ℝ) ∩ {s : ℝ | ENNReal.ofReal s < ⊤} = Ioi 0 := by
      ext s; simp
    rw [this, Real.volume_Ioi]
  · have : Ioi (0 : ℝ) ∩ {s : ℝ | ENNReal.ofReal s < τ} = Ioo 0 τ.toReal := by
      ext s
      simp only [mem_inter_iff, mem_Ioi, Set.mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le hτ).mp h1⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le hτ).mpr h1⟩
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hτ]

variable {ν : Measure (Euc d)} {ε R : ℝ}

/-- **`τ_R < ∞` a.s.** under `P_x`, `x ∈ B(0,R)` (from the occupation formula with `f ≡ 1`). -/
theorem ae_exitBall_ne_top (hd : 2 ≤ d) (hOcc : BMOccupation d) (hG : GreenBallFacts d) (hR : 0 < R) {x : Euc d}
    (hx : x ∈ ball (0 : Euc d) R) : ∀ᵐ ω ∂(bm x), exitBall R ω ≠ ⊤ := by
  have h := hOcc R hR x hx (fun _ => 1) measurable_const
  simp only [lintegral_ite_lt, mul_one] at h
  obtain ⟨M, hM, -⟩ := exists_greenPot_le hd hG (isKatoPB_volume hd) hR
  have hfin : ∫⁻ ω, exitBall R ω ∂(bm x) ≠ ⊤ := by
    rw [h]; exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hM x)
  filter_upwards [ae_lt_top (measurable_exitBall R) hfin] with ω hω using hω.ne

theorem measurable_greenPot {μ : Measure (Euc d)} [SFinite μ] (R : ℝ) : Measurable (greenPot R μ) :=
  (measurable_greenBall R).lintegral_prod_right'

instance sFinite_mollMeas (ν : Measure (Euc d)) (ε : ℝ) : SFinite (mollMeas ν ε) := by
  unfold mollMeas; infer_instance

theorem measurable_totalMass_killedClock [IsLocallyFiniteMeasure ν] (hε : 0 < ε) :
    Measurable fun ω => totalMass (killedClock ν ε R ω) :=
  Measurable.iSup fun n => measurable_killedClock hε n

/-- `E_y A^ε_{τ_R} = g_R[ν * ρ_ε](y)` for `y ∈ B(0,R)` (occupation formula). -/
theorem lintegral_totalMass_killedClock [IsLocallyFiniteMeasure ν] (hOcc : BMOccupation d) (hε : 0 < ε) (hR : 0 < R)
    {y : Euc d} (hy : y ∈ ball (0 : Euc d) R) :
    ∫⁻ ω, totalMass (killedClock ν ε R ω) ∂(bm y) = greenPot R (mollMeas ν ε) y := by
  have hm : Measurable fun z : Euc d => ENNReal.ofReal (mollDens ν ε z) :=
    (continuous_mollDens ν hε).measurable.ennreal_ofReal
  have h := hOcc R hR y hy _ hm
  simp_rw [totalMass_killedClock_eq hε]
  rw [h]
  unfold greenPot mollMeas
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (measurable_greenBall_right R y)]
  simp_rw [Pi.mul_apply, mul_comm]

/-- The potential process `g_R[ν * ρ_ε](B_t) 1{t < τ_R}`. -/
noncomputable def killedPot (ν : Measure (Euc d)) (ε R : ℝ) (t : ℝ≥0) (ω : BrownianPath d) : ℝ≥0∞ :=
  if (t : ℝ≥0∞) < exitBall R ω then greenPot R (mollMeas ν ε) (ω t) else 0

theorem measurable_killedPot (t : ℝ≥0) :
    Measurable[pathSigma d t] (killedPot ν ε R t) := by
  unfold killedPot
  refine Measurable.ite (measurableSet_lt_exitBall R t) ?_ measurable_const
  exact (measurable_greenPot R).comp (measurable_eval_pathSigma le_rfl)

/-- **The Markov identity for the killed clock**: `E_x[Z (A_∞ − A_t)] = E_x[Z g_R[ν*ρ_ε](B_t) 1{t<τ}]`, `Z ∈ 𝓕⁺_t`. -/
theorem lintegral_mul_killedClock_sub [IsLocallyFiniteMeasure ν] (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hε : 0 < ε) (hR : 0 < R) (x : Euc d) (t : ℝ≥0) {Z : BrownianPath d → ℝ≥0∞} (hZ : Measurable[pathSigmaPlus d t] Z) :
    ∫⁻ ω, Z ω * (totalMass (killedClock ν ε R ω) - killedClock ν ε R ω t) ∂(bm x) =
      ∫⁻ ω, Z ω * killedPot ν ε R t ω ∂(bm x) := by
  set g : BrownianPath d → ℝ≥0∞ := fun ω => Z ω * (if (t : ℝ≥0∞) < exitBall R ω then 1 else 0) with hgdef
  have hS : MeasurableSet[pathSigmaPlus d t] {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω} :=
    pathSigma_le_pathSigmaPlus t _ (measurableSet_lt_exitBall R t)
  have hg : Measurable[pathSigmaPlus d t] g := hZ.mul (Measurable.ite hS measurable_const measurable_const)
  have h := hMk x t g hg _ (measurable_totalMass_killedClock (ν := ν) (R := R) hε)
  have e1 : ∀ ω, Z ω * (totalMass (killedClock ν ε R ω) - killedClock ν ε R ω t) =
      g ω * totalMass (killedClock ν ε R (shiftPath t ω)) := by
    intro ω
    rw [totalMass_killedClock_sub hε t ω]
    by_cases ht : (t : ℝ≥0∞) < exitBall R ω <;> simp [hgdef, ht]
  have e2 : ∀ ω, Z ω * killedPot ν ε R t ω =
      g ω * ∫⁻ ω', totalMass (killedClock ν ε R ω') ∂(bm (ω t)) := by
    intro ω
    unfold killedPot
    by_cases ht : (t : ℝ≥0∞) < exitBall R ω
    · simp only [hgdef, ht, ite_true, mul_one]
      rw [lintegral_totalMass_killedClock hOcc hε hR (mem_ball_of_lt_exitBall ht)]
    · simp [hgdef, ht]
  simp_rw [e1, e2]
  exact h

/-- **The killed mollified clocks satisfy the hypotheses of Lemma L2.8** under `P_x`, `x ∈ B(0,R)`, `ε ∈ (0,1]`, with one
bound `M` on the potentials. -/
theorem isEnergyPair_killedClock (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    (hν : IsKatoPB ν) (hR : 0 < R) :
    ∃ M : ℝ≥0, ∀ ε, 0 < ε → ε ≤ 1 → ∀ x ∈ ball (0 : Euc d) R,
      IsEnergyPair (plusFiltration d) (bm x) (killedClock ν ε R) (killedPot ν ε R) M := by
  have := hν.1
  obtain ⟨M, -, hM⟩ := exists_greenPot_le hd hG hν hR
  refine ⟨M, fun ε hε hε1 x hx => ⟨fun t => ?_, ?_, fun t => ?_, fun t ω => ?_, fun t Z hZ => ?_⟩⟩
  · exact (measurable_killedClock_pathSigma hε t).mono (pathSigma_le_pathSigmaPlus t) le_rfl
  · filter_upwards [ae_exitBall_ne_top hd hOcc hG hR hx] with ω hω
    refine ⟨killedClock_zero ω, monotone_killedClock hε ω, continuous_killedClock hε ω, ?_⟩
    rw [totalMass_killedClock_of_le hε (t := (exitBall R ω).toNNReal) (ENNReal.coe_toNNReal hω).ge]
    exact killedClock_ne_top _ _
  · exact (measurable_killedPot t).mono (pathSigma_le_pathSigmaPlus t) le_rfl
  · unfold killedPot
    split_ifs
    · exact hM ε hε hε1 _
    · exact bot_le
  · exact lintegral_mul_killedClock_sub hMk hOcc hε hR x t hZ

/-- **The Cauchy estimate** (proof of Theorem L2.10(a)): `E_x sup_t |A^ε_{t∧τ} − A^{ε'}_{t∧τ}|² ≤ C (ε^c + ε'^c)`. -/
theorem exists_lintegral_iSup_sq_killedClock_sub_le (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) (hR : 0 < R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ε ε' : ℝ, 0 < ε → ε ≤ 1 → 0 < ε' → ε' ≤ 1 → ∀ x ∈ ball (0 : Euc d) R,
      ∫⁻ ω, ⨆ t, ENNReal.ofReal (((killedClock ν ε R ω t).toReal - (killedClock ν ε' R ω t).toReal) ^ 2) ∂(bm x) ≤
        ENNReal.ofReal (C * (ε ^ c + ε' ^ c)) := by
  obtain ⟨M, hM⟩ := isEnergyPair_killedClock hd hMk hOcc hG hν hR
  obtain ⟨C₀, c, hC₀, hc, hrate⟩ := exists_greenPot_moll_rate hd hG hν hR
  refine ⟨(32 * M + 4 * C₀) * C₀, c, by positivity, hc, fun ε ε' hε hε1 hε' hε'1 x hx => ?_⟩
  set X : ℝ := C₀ * ε ^ c + C₀ * ε' ^ c with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ≤ 2 * C₀ := by
    have h1 : ε ^ c ≤ 1 := Real.rpow_le_one hε.le hε1 hc.le
    have h2 : ε' ^ c ≤ 1 := Real.rpow_le_one hε'.le hε'1 hc.le
    nlinarith
  set cD : ℝ≥0 := X.toNNReal with hcD
  have hcDe : (cD : ℝ≥0∞) = ENNReal.ofReal X := rfl
  have hD : ∀ (ε₁ ε₂ : ℝ), 0 < ε₁ → ε₁ ≤ 1 → 0 < ε₂ → ε₂ ≤ 1 → X = C₀ * ε₁ ^ c + C₀ * ε₂ ^ c →
      ∀ t ω, killedPot ν ε₁ R t ω ≤ killedPot ν ε₂ R t ω + cD := by
    intro ε₁ ε₂ h1 h1' h2 h2' hXe t ω
    unfold killedPot
    split_ifs
    · rw [hcDe, hXe, ENNReal.ofReal_add (by positivity) (by positivity)]
      calc greenPot R (mollMeas ν ε₁) (ω t) ≤ greenPot R ν (ω t) + ENNReal.ofReal (C₀ * ε₁ ^ c) :=
            (hrate ε₁ h1 h1' (ω t)).1
        _ ≤ greenPot R (mollMeas ν ε₂) (ω t) + ENNReal.ofReal (C₀ * ε₂ ^ c) + ENNReal.ofReal (C₀ * ε₁ ^ c) := by
            gcongr; exact (hrate ε₂ h2 h2' (ω t)).2
        _ = _ := by ring
    · exact bot_le
  have h := (hM ε hε hε1 x hx).lintegral_iSup_sq_sub_le (hM ε' hε' hε'1 x hx) (cD := cD)
    (hD ε ε' hε hε1 hε' hε'1 rfl) (hD ε' ε hε' hε'1 hε hε1 (by rw [hX]; ring))
  refine h.trans ?_
  rw [hcDe, show ((M : ℝ≥0∞)) = ENNReal.ofReal M from (ENNReal.ofReal_coe_nnreal).symm,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow hX0,
    ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM0 : (0 : ℝ) ≤ M := M.2
  have : (32 * (M : ℝ) + 4 * C₀) * C₀ * (ε ^ c + ε' ^ c) = (32 * M + 4 * C₀) * X := by rw [hX]; ring
  rw [this]
  norm_num
  nlinarith

end LBMHigherDim.PCAF
