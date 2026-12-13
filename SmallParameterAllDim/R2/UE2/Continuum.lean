import SmallParameterAllDim.R2.UE2.Hyp
import HigherDimLQGContinuity.Continuum.Log
import HigherDimLQGContinuity.Continuum.DiamGeneral
import HigherDimLQGContinuity.Continuum.LowerHolder
import HigherDimLQGContinuity.Continuum.Escape

/-!
# HDLC's `Continuum/` estimates on a window (packet RB-UE2: the `d = 2` fork, generated)

Every `3 ≤ d` declaration of HigherDimLQGContinuity's `Continuum/` on the path to Lemma 2.1, restated with
`(hd : 2 ≤ d)` and the window inputs `(hW : WinHyp d b μ W)` (`R2/UE2/Hyp.lean`) in place of
`(hd : 3 ≤ d) {κ} (hκ) (hC1) (hC2)` and `UHyp d κ b μ ξ`. Names: HDLC's name with suffix `₂`.

The text is generated from HDLC's files by `planning/drafts/RB-UE2/gen.py` (purely syntactic rewrites, listed there and
in the report); the proofs are HDLC's, verbatim up to these rewrites. In HDLC every use of `hd` in these proofs is
`show 2 ≤ d by omega` or a call of another forked declaration, and every use of the convolution inputs is through
`continuum_fatou` / `continuum_invCross`, now the window fields.

Forked: `continuum_scaled_invCross` (`Moments.lean:125`), `continuum_point_upper`, `continuum_point_invMoment`
(`Point.lean:94,154`), `continuum_logPt` (`Log.lean:96`), `continuum_unitDiam` (`Diam.lean:111`), `continuum_diam`
(`DiamGeneral.lean:148`), `continuum_smallCross_moment`, `continuum_weightedCross_moment` (`LowerMoment.lean:80,166`),
`continuum_gridMoment` (`LowerGrid.lean:48`), `continuum_lowerEnergy_moment` (`LowerEnergy.lean:48`),
`continuum_holderLower_raw`, `continuum_holderLower` (`LowerHolder.lean:36,137`), `continuum_largeCross_moment`,
`continuum_unit_escape_large`, `continuum_unit_escape`, `continuum_escape_rho` (`Escape.lean:56,233,366,470`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.UE2

open HigherDimLQGContinuity HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- The unit inverse moment of packet L1 gives one constant for all parameters in the window. -/
theorem continuum_scaled_invCross₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ (z : Rd d) (r : ℝ), 0 < r →
          (∫⁻ g, (acrossDist (rho D g) z r (2 * r))⁻¹ ^ q
            ∂(normLGFLaw d)) ≤
          (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q *
            (ENNReal.ofReal
              (Real.exp (Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] *
                (-2 * q * ξ) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := continuum_invCross₂ hd hb hμ hμ1 hW
    (0 : Rd d) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (by linarith : 0 < 2 * q)
  refine ⟨C, fun ξ hξ D hD z r hr => ?_⟩
  exact (l2_cross_scaled_moment (show 2 ≤ d by omega) (hW.pos hξ) hD hr z hq).trans (by
    gcongr
    exact hC ξ hξ D hD)

/-- Uniform positive moments of each fixed point distance from the local Fatou envelope. -/
theorem continuum_point_upper₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ σ p : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hσ : 0 < σ) (hσμ : σ < μ) (hp : 0 < p)
    (hpb : 32 * p * b ≤ Real.sqrt (2 * d)) (x y : Rd d) :
    ∃ C : ℝ, ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, ENNReal.ofReal ((rho D g).1 (x, y)) ^ p ∂(normLGFLaw d) ≤
          ENNReal.ofReal C := by
  obtain ⟨C₀, A, hfatou⟩ := continuum_fatou₂ hd hb hμ hμ1 hW hσ hσμ hp hpb
  let R : ℝ := ‖x‖ + ‖y - x‖ + 1
  have hR : 1 ≤ R := by
    dsimp [R]
    have hx := norm_nonneg x
    have hxy := norm_nonneg (y - x)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y - x‖
  have hn0 : 0 < n := by
    have hnorm := norm_nonneg (y - x)
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  let C : ℝ := (n : ℝ) ^ p * (C₀ * (1 + R) ^ A)
  refine ⟨C, fun ξ hξ D hD => ?_⟩
  obtain ⟨H, hHm, hH1, hHmom, hHpt⟩ :=
    (hfatou ξ hξ D hD).2 R hR
  have hpoint : ∀ᵐ g ∂(normLGFLaw d),
      (rho D g).1 (x, y) ≤ (n : ℝ) * H g := by
    filter_upwards [hHpt] with g hg
    apply l2_point_le_local (rho D g) x y n hn0 hn (le_trans zero_le_one (hH1 g))
    intro z hz
    simpa only [mul_one, Real.one_rpow] using
      hg z hz 1 ⟨by norm_num, le_rfl⟩
  have hbound : ∀ᵐ g ∂(normLGFLaw d),
      ENNReal.ofReal ((rho D g).1 (x, y)) ^ p ≤
        ENNReal.ofReal ((n : ℝ) ^ p) * ENNReal.ofReal (H g ^ p) := by
    filter_upwards [hpoint] with g hg
    have hnp : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hHg : 0 ≤ H g := (hH1 g).trans' zero_le_one
    calc
      ENNReal.ofReal ((rho D g).1 (x, y)) ^ p ≤
          ENNReal.ofReal ((n : ℝ) * H g) ^ p := by gcongr
      _ = ENNReal.ofReal ((n : ℝ) ^ p) * ENNReal.ofReal (H g ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hnp hHg) hp.le,
          Real.mul_rpow hnp hHg,
          ENNReal.ofReal_mul (Real.rpow_nonneg hnp _)]
  calc
    (∫⁻ g, ENNReal.ofReal ((rho D g).1 (x, y)) ^ p ∂(normLGFLaw d)) ≤
        ∫⁻ g, ENNReal.ofReal ((n : ℝ) ^ p) * ENNReal.ofReal (H g ^ p)
          ∂(normLGFLaw d) := lintegral_mono_ae hbound
    _ = ENNReal.ofReal ((n : ℝ) ^ p) *
        (∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw d)) := by
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hHm.pow_const p))
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ p) * ENNReal.ofReal (C₀ * (1 + R) ^ A) := by
      gcongr
    _ = ENNReal.ofReal C := by
      rw [show C = (n : ℝ) ^ p * (C₀ * (1 + R) ^ A) from rfl,
        ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- The inverse annular crossing moment bounds the inverse distance of a fixed pair. -/
theorem continuum_point_invMoment₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (x y : Rd d) (hxy : x ≠ y) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        (∫⁻ g, (ENNReal.ofReal ((rho D g).1 (x, y)))⁻¹ ^ q
          ∂(normLGFLaw d)) ≤ ENNReal.ofReal C := by
  let t : ℝ := ‖y - x‖
  have ht : 0 < t := by
    dsimp [t]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have ha : 0 < t / 4 := by positivity
  have hac : t / 4 < t / 2 := by linarith
  obtain ⟨C, hC⟩ := continuum_invCross₂ hd hb hμ hμ1 hW
    x ha hac hq
  refine ⟨C, fun ξ hξ D hD => ?_⟩
  letI := l9b_normLGFLaw_prob (show 2 ≤ d by omega)
  have hlgf := l9b_normLGFLaw_normalized (show 2 ≤ d by omega)
  have hlen : ∀ᵐ g ∂(normLGFLaw d), (rho D g).IsLength := by
    filter_upwards [hD.length (normLGFLaw d) id hlgf.1.isLGFPlusCont] with g hg
    exact ContMetric.isLength_smul (Real.exp_pos _) hg
  have hle : ∀ᵐ g ∂(normLGFLaw d),
      (ENNReal.ofReal ((rho D g).1 (x, y)))⁻¹ ^ q ≤
        (acrossDist (rho D g) x (t / 4) (t / 2))⁻¹ ^ q := by
    filter_upwards [hlen] with g hg
    have hcross : acrossDist (rho D g) x (t / 4) (t / 2) ≤
        ENNReal.ofReal ((rho D g).1 (x, y)) := by
      have hx : ‖x - x‖ < (t / 2) / 2 := by simp; linarith
      have hy : t / 2 ≤ ‖y - x‖ := by dsimp [t]; linarith
      have h := l9b_acrossDist_le_internal (rho D g) univ hx hy
      rw [(rho D g).internal_univ_of_isLength hg] at h
      have hr : (t / 2) / 2 = t / 4 := by ring
      simpa only [hr] using h
    exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr hcross) hq.le
  exact (lintegral_mono_ae hle).trans (hC ξ hξ D hD)

/-- Uniform logarithmic moments of every fixed pair, for every real order at least one. -/
theorem continuum_logPt₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (x y : Rd d) (hxy : x ≠ y) {m : ℝ} (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        (∫⁻ g, ENNReal.ofReal (|Real.log ((rho D g).1 (x, y))|) ^ m
          ∂(normLGFLaw d)) ≤ ENNReal.ofReal C := by
  let p : ℝ := Real.sqrt (2 * d) / (64 * b)
  let σ : ℝ := μ / 2
  have hsqrt : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by positivity)
  have hp : 0 < p := by dsimp [p]; positivity
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσμ : σ < μ := by dsimp [σ]; linarith
  have hpb : 32 * p * b ≤ Real.sqrt (2 * d) := by
    dsimp [p]
    have hb0 : b ≠ 0 := ne_of_gt hb
    field_simp
    nlinarith [le_of_lt hsqrt]
  obtain ⟨Cu, hu⟩ := continuum_point_upper₂ hd hb hμ hμ1 hW
    hσ hσμ hp hpb x y
  obtain ⟨Cl, hl⟩ := continuum_point_invMoment₂ hd hb hμ hμ1 hW
    x y hxy hp
  let c : ℝ≥0∞ := ENNReal.ofReal (p / m)⁻¹ ^ m * (2 : ℝ≥0∞) ^ (m - 1)
  let C : ℝ≥0∞ := c * (ENNReal.ofReal Cu + ENNReal.ofReal Cl)
  have hCtop : C ≠ ⊤ := by
    dsimp [C, c]
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  refine ⟨C.toReal, fun ξ hξ D hD => ?_⟩
  have hM : Measurable (fun g => ENNReal.ofReal ((rho D g).1 (x, y))) :=
    ENNReal.measurable_ofReal.comp
      (p2_measurable_contMetric_apply (measurable_rho hD.measurable) (x, y))
  have hF : Measurable (fun g => ENNReal.ofReal ((rho D g).1 (x, y)) ^ p) :=
    hM.pow_const p
  have hG : Measurable (fun g => (ENNReal.ofReal ((rho D g).1 (x, y)))⁻¹ ^ p) :=
    (hM.inv).pow_const p
  have hpoint (g : DistRd d) :
      ENNReal.ofReal |Real.log ((rho D g).1 (x, y))| ^ m ≤
        c * (ENNReal.ofReal ((rho D g).1 (x, y)) ^ p +
          (ENNReal.ofReal ((rho D g).1 (x, y)))⁻¹ ^ p) :=
    l2_abs_log_bound ((rho D g).apply_pos hxy) hp hm
  calc
    (∫⁻ g, ENNReal.ofReal |Real.log ((rho D g).1 (x, y))| ^ m
        ∂(normLGFLaw d)) ≤
        ∫⁻ g, c * (ENNReal.ofReal ((rho D g).1 (x, y)) ^ p +
          (ENNReal.ofReal ((rho D g).1 (x, y)))⁻¹ ^ p)
          ∂(normLGFLaw d) := lintegral_mono hpoint
    _ = c * ((∫⁻ g, ENNReal.ofReal ((rho D g).1 (x, y)) ^ p
          ∂(normLGFLaw d)) +
        (∫⁻ g, (ENNReal.ofReal ((rho D g).1 (x, y)))⁻¹ ^ p
          ∂(normLGFLaw d))) := by
      calc
        _ = c * (∫⁻ g, ENNReal.ofReal ((rho D g).1 (x, y)) ^ p +
            (ENNReal.ofReal ((rho D g).1 (x, y)))⁻¹ ^ p
            ∂(normLGFLaw d)) := by
          simpa only [Pi.add_apply] using (lintegral_const_mul c (hF.add hG))
        _ = _ := by rw [lintegral_add_left hF]
    _ ≤ C := by
      dsimp [C]
      gcongr
      · exact hu ξ hξ D hD
      · exact hl ξ hξ D hD
    _ = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCtop).symm

/-- A uniform positive moment of the buffered diameter of the unit ball. -/
theorem continuum_unitDiam₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ σ p : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hσ : 0 < σ) (hσμ : σ < μ) (hp : 0 < p)
    (hpb : 32 * p * b ≤ Real.sqrt (2 * d)) :
    ∃ C : ℝ, ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        (∫⁻ g, (internalDiamRd (rho D g)
          (closedBall (0 : Rd d) 1) (ball 0 2)) ^ p ∂(normLGFLaw d)) ≤
          ENNReal.ofReal C := by
  obtain ⟨C₀, A, hfatou⟩ := continuum_fatou₂ hd hb hμ hμ1 hW hσ hσμ hp hpb
  refine ⟨16 ^ p * (C₀ * (1 + 1) ^ A), fun ξ hξ D hD => ?_⟩
  obtain ⟨H, hHm, hH1, hHmom, hHpt⟩ := (hfatou ξ hξ D hD).2 1 le_rfl
  have hsmall : (1 / 4 : ℝ) ^ σ ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) hσ.le
  have hpt : ∀ᵐ g ∂(normLGFLaw d),
      internalDiamRd (rho D g) (closedBall (0 : Rd d) 1) (ball 0 2) ≤
        ENNReal.ofReal (16 * H g) := by
    filter_upwards [hHpt] with g hg
    apply l2_unit_internalDiam_le (rho D g) (by linarith [hH1 g])
    intro z hz
    have hloc := hg z hz (1 / 4) ⟨by norm_num, by norm_num⟩
    have hm : H g * (1 / 4 : ℝ) ^ σ ≤ H g := by
      nlinarith [hH1 g]
    simpa only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using
      hloc.trans (ENNReal.ofReal_le_ofReal hm)
  have hpow : ∀ᵐ g ∂(normLGFLaw d),
      (internalDiamRd (rho D g) (closedBall (0 : Rd d) 1) (ball 0 2)) ^ p ≤
        ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) := by
    filter_upwards [hpt] with g hg
    calc
      (internalDiamRd (rho D g) (closedBall (0 : Rd d) 1) (ball 0 2)) ^ p ≤
          ENNReal.ofReal (16 * H g) ^ p := ENNReal.rpow_le_rpow hg hp.le
      _ = ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by nlinarith [hH1 g]) hp.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by linarith [hH1 g]),
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) _)]
  calc
    (∫⁻ g, (internalDiamRd (rho D g) (closedBall (0 : Rd d) 1) (ball 0 2)) ^ p
        ∂(normLGFLaw d)) ≤
        ∫⁻ g, ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p)
          ∂(normLGFLaw d) := lintegral_mono_ae hpow
    _ = ENNReal.ofReal (16 ^ p) *
        (∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw d)) :=
      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hHm.pow_const p))
    _ ≤ ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (C₀ * (1 + 1) ^ A) := by
      gcongr
    _ = ENNReal.ofReal (16 ^ p * (C₀ * (1 + 1) ^ A)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) _)]

/-- Uniform positive moments of buffered diameters on every compact subset of a
bounded connected open set. -/
theorem continuum_diam₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ σ p : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hσ : 0 < σ) (hσμ : σ < μ) (hp : 0 < p)
    (hpb : 32 * p * b ≤ Real.sqrt (2 * d))
    (U K : Set (Rd d)) (hU : IsOpen U) (_hUb : Bornology.IsBounded U)
    (hUc : IsConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        (∫⁻ g, (internalDiamRd (rho D g) K U) ^ p ∂(normLGFLaw d)) ≤
          ENNReal.ofReal C := by
  obtain ⟨N, s, R, hs, hs1, hR, hchain⟩ := internalDiamRd_le_chain hU hUc hK hKU
  obtain ⟨C₀, A, hfatou⟩ := continuum_fatou₂ hd hb hμ hμ1 hW hσ hσμ hp hpb
  refine ⟨(N : ℝ) ^ p * (C₀ * (1 + R) ^ A), fun ξ hξ D hD => ?_⟩
  obtain ⟨H, hHm, hH1, hHmom, hHpt⟩ := (hfatou ξ hξ D hD).2 R hR
  have hsmall : s ^ σ ≤ 1 := Real.rpow_le_one hs.le hs1 hσ.le
  have hpt : ∀ᵐ g ∂(normLGFLaw d),
      internalDiamRd (rho D g) K U ≤ ENNReal.ofReal ((N : ℝ) * H g) := by
    filter_upwards [hHpt] with g hg
    have hloc : ∀ z ∈ closedBall (0 : Rd d) R,
        internalDiamRd (rho D g) (ball z s) (ball z (2 * s)) ≤
          ENNReal.ofReal (H g) := by
      intro z hz
      have hsI : s ∈ Ioc (0 : ℝ) 1 := ⟨hs, hs1⟩
      have hbound := hg z hz s hsI
      have hm : H g * s ^ σ ≤ H g := by
        have hH0 : 0 ≤ H g := by linarith [hH1 g]
        nlinarith
      exact hbound.trans (ENNReal.ofReal_le_ofReal hm)
    have hh := hchain (rho D g) (ENNReal.ofReal (H g)) hloc
    calc
      internalDiamRd (rho D g) K U ≤ (N : ℝ≥0∞) * ENNReal.ofReal (H g) := hh
      _ = ENNReal.ofReal ((N : ℝ) * H g) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)), ENNReal.ofReal_natCast]
  have hpow : ∀ᵐ g ∂(normLGFLaw d),
      (internalDiamRd (rho D g) K U) ^ p ≤
        ENNReal.ofReal ((N : ℝ) ^ p) * ENNReal.ofReal (H g ^ p) := by
    filter_upwards [hpt] with g hg
    calc
      (internalDiamRd (rho D g) K U) ^ p ≤
          ENNReal.ofReal ((N : ℝ) * H g) ^ p := ENNReal.rpow_le_rpow hg hp.le
      _ = ENNReal.ofReal ((N : ℝ) ^ p) * ENNReal.ofReal (H g ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (by linarith [hH1 g])) hp.le,
          Real.mul_rpow (by positivity : 0 ≤ (N : ℝ)) (by linarith [hH1 g]),
          ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ (N : ℝ)) _)]
  calc
    (∫⁻ g, (internalDiamRd (rho D g) K U) ^ p ∂(normLGFLaw d)) ≤
        ∫⁻ g, ENNReal.ofReal ((N : ℝ) ^ p) * ENNReal.ofReal (H g ^ p)
          ∂(normLGFLaw d) := lintegral_mono_ae hpow
    _ = ENNReal.ofReal ((N : ℝ) ^ p) *
        (∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw d)) :=
      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hHm.pow_const p))
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ p) * ENNReal.ofReal (C₀ * (1 + R) ^ A) := by
      gcongr
    _ = ENNReal.ofReal ((N : ℝ) ^ p * (C₀ * (1 + R) ^ A)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ (N : ℝ)) _)]

/-- Uniform inverse-crossing moments at small radii and bounded centers. -/
theorem continuum_smallCross_moment₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ q : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ (R : ℝ), 1 ≤ R → ∀ (z : Rd d), ‖z‖ ≤ R + 2 →
          ∀ (r : ℝ), 0 < r → r ≤ 1 →
            (∫⁻ g, (acrossDist (rho D g) z r (2 * r))⁻¹ ^ q
              ∂(normLGFLaw d)) ≤
              ENNReal.ofReal (C * r ^ (-(q * (1 + Real.sqrt (2 * d) * b) + q ^ 2 * b ^ 2)) *
                (R + 3) ^ (2 * q ^ 2 * b ^ 2)) := by
  obtain ⟨C₀, hC₀⟩ := continuum_scaled_invCross₂ hd hb hμ hμ1 hW hq
  obtain ⟨K₀, hK₀⟩ := exists_variance_sphereAvg_pinLaw_le (show 2 ≤ d by omega)
  let B : ℝ := max 1 C₀
  let E : ℝ := Real.exp (q ^ 2 * b ^ 2 * max 0 K₀)
  let C : ℝ := E * B ^ (1 / 2 : ℝ)
  have hB : 0 ≤ B := (zero_le_one.trans (le_max_left _ _))
  have hC₀B : C₀ ≤ B := le_max_right _ _
  have hC : 0 ≤ C := by dsimp [C, E]; positivity
  refine ⟨C, hC, fun ξ hξ D hD R hR z hz r hr hr1 => ?_⟩
  have hξpos : 0 < ξ := (hW.pos hξ)
  let a : ℝ := 1 + Real.sqrt (2 * d) * b
  let e : ℝ := q ^ 2 * b ^ 2
  let f : ℝ := 2 * q ^ 2 * b ^ 2
  have hphi : ξ * distExp d ξ ≤ a := by
    have hh := phiXi_le_one_add_sqrt_mul (show 2 ≤ d by omega) hξpos.le
    rw [phiXi_of_pos hξpos] at hh
    dsimp [a]
    have hroot : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
    nlinarith [(hW.le_b hξ)]
  have hvar : Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] ≤
      Real.log (1 / r) + 2 * Real.log (R + 3) + K₀ := by
    have hh := (hK₀ one_pos hr z).1 hr1
    rw [pinLaw_one (show 2 ≤ d by omega)] at hh
    have hnorm := l2_log_norm_le hR hz
    simp only [div_one] at hh
    linarith
  have hgauss := l2_gauss_small (q := q) (R := R) (K := K₀)
    hb hξpos.le (hW.le_b hξ) hr hr1 hR hvar
  have hinv : (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q ≤
      (ENNReal.ofReal (r ^ a))⁻¹ ^ q := by
    have hpow : r ^ a ≤ r ^ (ξ * distExp d ξ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 hphi
    exact ENNReal.rpow_le_rpow
      (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hpow)) hq.le
  have hCpow : (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by
    calc
      (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) ≤
          (ENNReal.ofReal B) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have hmain := hC₀ ξ hξ D hD z r hr
  calc
    (∫⁻ g, (acrossDist (rho D g) z r (2 * r))⁻¹ ^ q ∂(normLGFLaw d)) ≤
        (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q *
          (ENNReal.ofReal
            (Real.exp (Var[fun g : DistRd d => sphereAvg g r z; normLGFLaw d] *
              (-2 * q * ξ) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) := hmain
    _ ≤ (ENNReal.ofReal (r ^ a))⁻¹ ^ q *
        ENNReal.ofReal (E * (1 / r) ^ e * (R + 3) ^ f) *
        ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by gcongr
    _ = ENNReal.ofReal (C * r ^ (-(a * q + e)) * (R + 3) ^ f) := by
      rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr a),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr.le a)) hq.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr.le a)) _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr
          (Real.rpow_nonneg hr.le a)) _) (by positivity : 0 ≤ E * (1 / r) ^ e * (R + 3) ^ f))]
      congr 1
      have hrearrange : ((r ^ a)⁻¹) ^ q * (E * (1 / r) ^ e * (R + 3) ^ f) *
          B ^ (1 / 2 : ℝ) = C * (((r ^ a)⁻¹) ^ q * (1 / r) ^ e) * (R + 3) ^ f := by
        dsimp [C]
        ring
      rw [hrearrange]
      rw [l2_small_power hr]
    _ = ENNReal.ofReal (C * r ^ (-(q * (1 + Real.sqrt (2 * d) * b) + q ^ 2 * b ^ 2)) *
          (R + 3) ^ (2 * q ^ 2 * b ^ 2)) := by
      dsimp [a, e, f]
      congr 2
      ring_nf

/-- Each weighted shell contributes at most order `r^(d+1)` to the inverse envelope. -/
theorem continuum_weightedCross_moment₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ q β : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hq : 0 < q)
    (hβ : 1 ≤ q * (β - 1 - Real.sqrt (2 * d) * b) - q ^ 2 * b ^ 2 - d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ (R : ℝ), 1 ≤ R → ∀ (z : Rd d), ‖z‖ ≤ R + 2 →
          ∀ (r : ℝ), 0 < r → r ≤ 1 →
            (∫⁻ g, (ENNReal.ofReal (r ^ β) *
              (acrossDist (rho D g) z r (2 * r))⁻¹) ^ q
              ∂(normLGFLaw d)) ≤
              ENNReal.ofReal (C * (R + 3) ^ (2 * q ^ 2 * b ^ 2) *
                r ^ ((d : ℝ) + 1)) := by
  obtain ⟨C, hC0, hC⟩ := continuum_smallCross_moment₂ hd hb hμ hμ1 hW hq
  refine ⟨C, hC0, fun ξ hξ D hD R hR z hz r hr hr1 => ?_⟩
  let a : ℝ := q * (1 + Real.sqrt (2 * d) * b) + q ^ 2 * b ^ 2
  let f : ℝ := 2 * q ^ 2 * b ^ 2
  let lam : ℝ := β * q - a
  have hlam : (d : ℝ) + 1 ≤ lam := by
    dsimp [lam, a]
    linarith
  have hpow : r ^ (β * q) * r ^ (-a) ≤ r ^ ((d : ℝ) + 1) := by
    have heq : r ^ (β * q) * r ^ (-a) = r ^ lam := by
      rw [← Real.rpow_add hr]
      congr 1
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hlam
  have hsmall := hC ξ hξ D hD R hR z hz r hr hr1
  have hmeas := l2_measurable_invCrossPow hD.measurable z r (2 * r) q
  have heq (g : DistRd d) :
      (ENNReal.ofReal (r ^ β) *
        (acrossDist (rho D g) z r (2 * r))⁻¹) ^ q =
      ENNReal.ofReal (r ^ (β * q)) *
        (acrossDist (rho D g) z r (2 * r))⁻¹ ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le β) hq.le,
      ← Real.rpow_mul hr.le]
  simp_rw [heq]
  calc
    (∫⁻ g, ENNReal.ofReal (r ^ (β * q)) *
      (acrossDist (rho D g) z r (2 * r))⁻¹ ^ q ∂(normLGFLaw d)) =
        ENNReal.ofReal (r ^ (β * q)) *
          (∫⁻ g, (acrossDist (rho D g) z r (2 * r))⁻¹ ^ q ∂(normLGFLaw d)) :=
      lintegral_const_mul _ hmeas
    _ ≤ ENNReal.ofReal (r ^ (β * q)) *
        ENNReal.ofReal (C * r ^ (-a) * (R + 3) ^ f) := by
      gcongr
    _ ≤ ENNReal.ofReal (C * (R + 3) ^ f * r ^ ((d : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      apply ENNReal.ofReal_le_ofReal
      have hCR : 0 ≤ C * (R + 3) ^ f := by positivity
      calc
        r ^ (β * q) * (C * r ^ (-a) * (R + 3) ^ f) =
            (C * (R + 3) ^ f) * (r ^ (β * q) * r ^ (-a)) := by ring
        _ ≤ (C * (R + 3) ^ f) * r ^ ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hpow hCR

/-- One grid's expected weighted crossing sum is bounded by its spacing. -/
theorem continuum_gridMoment₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ q β : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hq : 0 < q)
    (hβ : 1 ≤ q * (β - 1 - Real.sqrt (2 * d) * b) - q ^ 2 * b ^ 2 - d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ R : ℝ, 1 ≤ R → ∀ k : ℕ,
          (∫⁻ g, l2_lowerGridSum D R β q k g ∂(normLGFLaw d)) ≤
            ENNReal.ofReal (C * (16 * d * (R + 2) + 5) ^ d *
              (R + 3) ^ (2 * q ^ 2 * b ^ 2) * l2_lowerRadius k) := by
  obtain ⟨C, hC0, hC⟩ := continuum_weightedCross_moment₂ hd
    hb hμ hμ1 hW hq hβ
  refine ⟨C, hC0, fun ξ hξ D hD R hR k => ?_⟩
  let r : ℝ := l2_lowerRadius k
  have hr : 0 < r := l2_lowerRadius_pos k
  have hr1 : r ≤ 1 := l2_lowerRadius_le_one k
  let A : ℝ := 16 * d * (R + 2) + 5
  let F : ℝ := (R + 3) ^ (2 * q ^ 2 * b ^ 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hAcard : ((l2_lowerGrid d R k).card : ℝ) ≤ A ^ d / r ^ d := by
    simpa only [l2_lowerGrid, r, A, show (R + 1) + 1 = R + 2 by ring] using
      w3b_card_grid_le (d := d) (show 1 ≤ d by omega)
        (show 0 < R + 1 by linarith) one_pos hr hr1
  have hterm (z : Rd d) (hz : z ∈ l2_lowerGrid d R k) :
      (∫⁻ g, l2_lowerTerm D β q k z g ∂(normLGFLaw d)) ≤
        ENNReal.ofReal (C * F * r ^ ((d : ℝ) + 1)) := by
    have hzn : ‖z‖ ≤ R + 2 := by
      have hh := w3b_norm_lt_of_mem_grid (d := d) (show z ∈ w3bGrid d (R + 1) 1 r by
        simpa only [l2_lowerGrid, r] using hz)
      nlinarith
    simpa only [l2_lowerTerm, r, F] using
      hC ξ hξ D hD R hR z hzn r hr hr1
  have hmeas (z : Rd d) (_hz : z ∈ l2_lowerGrid d R k) :
      Measurable (l2_lowerTerm D β q k z) :=
    l2_measurable_lowerTerm hD.measurable β q k z
  calc
    (∫⁻ g, l2_lowerGridSum D R β q k g ∂(normLGFLaw d)) =
        ∑ z ∈ l2_lowerGrid d R k,
          ∫⁻ g, l2_lowerTerm D β q k z g ∂(normLGFLaw d) := by
      exact lintegral_finsetSum (l2_lowerGrid d R k) hmeas
    _ ≤ ∑ _z ∈ l2_lowerGrid d R k,
        ENNReal.ofReal (C * F * r ^ ((d : ℝ) + 1)) :=
      Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((l2_lowerGrid d R k).card *
        (C * F * r ^ ((d : ℝ) + 1))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C * A ^ d * F * r) := by
      apply ENNReal.ofReal_le_ofReal
      have hcoef : 0 ≤ C * F * r ^ ((d : ℝ) + 1) := by positivity
      calc
        ((l2_lowerGrid d R k).card : ℝ) * (C * F * r ^ ((d : ℝ) + 1)) ≤
            (A ^ d / r ^ d) * (C * F * r ^ ((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hAcard hcoef
        _ = C * A ^ d * F * r := by
          have hrpow : 0 < r ^ d := pow_pos hr d
          rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_one]
          field_simp
    _ = ENNReal.ofReal (C * (16 * d * (R + 2) + 5) ^ d *
      (R + 3) ^ (2 * q ^ 2 * b ^ 2) * l2_lowerRadius k) := by rfl

/-- The energy of all dyadic grids has one uniform first moment. -/
theorem continuum_lowerEnergy_moment₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ q β : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hq : 0 < q)
    (hβ : 1 ≤ q * (β - 1 - Real.sqrt (2 * d) * b) - q ^ 2 * b ^ 2 - d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ R : ℝ, 1 ≤ R →
          (∫⁻ g, l2_lowerEnergy D R β q g ∂(normLGFLaw d)) ≤
            ENNReal.ofReal (1 + C * (16 * d * (R + 2) + 5) ^ d *
              (R + 3) ^ (2 * q ^ 2 * b ^ 2) / 4) := by
  obtain ⟨C, hC0, hgrid⟩ := continuum_gridMoment₂ hd
    hb hμ hμ1 hW hq hβ
  refine ⟨C, hC0, fun ξ hξ D hD R hR => ?_⟩
  let M : ℝ := C * (16 * d * (R + 2) + 5) ^ d *
    (R + 3) ^ (2 * q ^ 2 * b ^ 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  letI := l9b_normLGFLaw_prob (show 2 ≤ d by omega)
  have hsum : (∫⁻ g, (∑' k : ℕ, l2_lowerGridSum D R β q k g)
      ∂(normLGFLaw d)) ≤ ENNReal.ofReal (M / 4) := by
    calc
      (∫⁻ g, (∑' k : ℕ, l2_lowerGridSum D R β q k g)
        ∂(normLGFLaw d)) =
          ∑' k : ℕ, ∫⁻ g, l2_lowerGridSum D R β q k g ∂(normLGFLaw d) := by
        exact lintegral_tsum fun k =>
          (l2_measurable_lowerGridSum hD.measurable R β q k).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (M * l2_lowerRadius k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        simpa only [M] using hgrid ξ hξ D hD R hR k
      _ = ENNReal.ofReal M *
          (∑' k : ℕ, ENNReal.ofReal (l2_lowerRadius k)) := by
        simp_rw [ENNReal.ofReal_mul hM]
        exact ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (M / 4) := by
        rw [l2_lowerRadius_tsum,
          show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) by
            norm_num [ENNReal.ofReal_div_of_pos],
          ← ENNReal.ofReal_mul hM]
        congr 1
        ring
  calc
    (∫⁻ g, l2_lowerEnergy D R β q g ∂(normLGFLaw d)) =
        1 + ∫⁻ g, (∑' k : ℕ, l2_lowerGridSum D R β q k g)
          ∂(normLGFLaw d) := by
      unfold l2_lowerEnergy
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ 1 + ENNReal.ofReal (M / 4) := add_le_add_right hsum _
    _ = ENNReal.ofReal (1 + M / 4) := by
      rw [← ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_add (by norm_num) (div_nonneg hM (by norm_num))]
    _ = ENNReal.ofReal (1 + C * (16 * d * (R + 2) + 5) ^ d *
      (R + 3) ^ (2 * q ^ 2 * b ^ 2) / 4) := by rfl

/-- Raw lower-modulus envelope; its explicit moment bound is before the polynomial-in-`R`
simplification in the blueprint. -/
theorem continuum_holderLower_raw₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ q β : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hq : 0 < q)
    (hβ : 1 ≤ q * (β - 1 - Real.sqrt (2 * d) * b) - q ^ 2 * b ^ 2 - d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ R : ℝ, 1 ≤ R →
          ∃ H : DistRd d → ℝ, Measurable H ∧ (∀ g, 1 ≤ H g) ∧
            (∀ p' : ℝ, 0 < p' → p' < q →
              (∫⁻ g, ENNReal.ofReal (H g ^ p') ∂(normLGFLaw d)) ≤
                ENNReal.ofReal ((16 * R) ^ (β * p') *
                  (1 + C * (16 * d * (R + 2) + 5) ^ d *
                    (R + 3) ^ (2 * q ^ 2 * b ^ 2) / 4))) ∧
            ∀ᵐ g ∂(normLGFLaw d), ∀ x ∈ closedBall (0 : Rd d) R,
              ∀ y ∈ closedBall (0 : Rd d) R,
                ‖x - y‖ ^ β / H g ≤ (rho D g).1 (x, y) := by
  obtain ⟨C, hC0, henergy⟩ := continuum_lowerEnergy_moment₂ hd
    hb hμ hμ1 hW hq hβ
  refine ⟨C, hC0, fun ξ hξ D hD R hR => ?_⟩
  let X : DistRd d → ℝ≥0∞ := l2_lowerEnergy D R β q
  let H₀ : DistRd d → ℝ := l2_lowerEnvelope X q
  let H : DistRd d → ℝ := fun g => (16 * R) ^ β * H₀ g
  have hβpos : 0 < β := l2_lower_beta_pos hb hq hβ
  have hR16 : 1 ≤ 16 * R := by nlinarith
  have hfac : 1 ≤ (16 * R) ^ β := Real.one_le_rpow hR16 hβpos.le
  have hfac0 : 0 ≤ (16 * R) ^ β := by linarith
  have hXmeas : Measurable X := l2_measurable_lowerEnergy hD.measurable R β q
  have hH₀meas : Measurable H₀ := l2_measurable_lowerEnvelope hXmeas hq
  have hHmeas : Measurable H := measurable_const.mul hH₀meas
  have hH1 (g : DistRd d) : 1 ≤ H g := by
    have h₀ := l2_lowerEnvelope_one_le X q g
    dsimp [H, H₀]
    nlinarith
  refine ⟨H, hHmeas, hH1, ?_, ?_⟩
  · intro p' hp' hp'q
    have hX1 (g : DistRd d) : 1 ≤ X g := by
      dsimp [X, l2_lowerEnergy]
      exact le_add_of_nonneg_right bot_le
    have hpoint (g : DistRd d) :
        ENNReal.ofReal (H₀ g ^ p') ≤ X g :=
      l2_lowerEnvelope_moment_pointwise hq hp'q g (hX1 g)
    have heq (g : DistRd d) : ENNReal.ofReal (H g ^ p') =
        ENNReal.ofReal ((16 * R) ^ (β * p')) *
          ENNReal.ofReal (H₀ g ^ p') := by
      dsimp [H]
      rw [Real.mul_rpow hfac0 (by linarith [l2_lowerEnvelope_one_le X q g] : 0 ≤ H₀ g),
        ← Real.rpow_mul (by linarith : 0 ≤ 16 * R),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith : 0 ≤ 16 * R) _)]
    have hXmom := henergy ξ hξ D hD R hR
    calc
      (∫⁻ g, ENNReal.ofReal (H g ^ p') ∂(normLGFLaw d)) =
          ∫⁻ g, ENNReal.ofReal ((16 * R) ^ (β * p')) *
            ENNReal.ofReal (H₀ g ^ p') ∂(normLGFLaw d) := by
        simp_rw [heq]
      _ = ENNReal.ofReal ((16 * R) ^ (β * p')) *
          (∫⁻ g, ENNReal.ofReal (H₀ g ^ p') ∂(normLGFLaw d)) := by
        exact lintegral_const_mul _
          (ENNReal.measurable_ofReal.comp
            ((Real.continuous_rpow_const hp'.le).measurable.comp hH₀meas))
      _ ≤ ENNReal.ofReal ((16 * R) ^ (β * p')) *
          (∫⁻ g, X g ∂(normLGFLaw d)) := by
        gcongr
        exact hpoint _
      _ ≤ ENNReal.ofReal ((16 * R) ^ (β * p')) *
          ENNReal.ofReal (1 + C * (16 * d * (R + 2) + 5) ^ d *
            (R + 3) ^ (2 * q ^ 2 * b ^ 2) / 4) := by gcongr
      _ = ENNReal.ofReal ((16 * R) ^ (β * p') *
          (1 + C * (16 * d * (R + 2) + 5) ^ d *
            (R + 3) ^ (2 * q ^ 2 * b ^ 2) / 4)) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith : 0 ≤ 16 * R) _)]
  · have hXmom := henergy ξ hξ D hD R hR
    have hfinite : ∀ᵐ g ∂(normLGFLaw d), X g ≠ ⊤ := by
      have hint : (∫⁻ g, X g ∂(normLGFLaw d)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hXmom
      filter_upwards [ae_lt_top hXmeas hint] with g hg
      exact hg.ne
    have hlen : ∀ᵐ g ∂(normLGFLaw d), (rho D g).IsLength := by
      letI := l9b_normLGFLaw_prob (show 2 ≤ d by omega)
      filter_upwards [hD.length (normLGFLaw d) id
        (l9b_normLGFLaw_normalized (show 2 ≤ d by omega)).1.isLGFPlusCont] with g hg
      exact ContMetric.isLength_smul (Real.exp_pos _) hg
    filter_upwards [hfinite, hlen] with g hfin hlen x hx y hy
    have hHpos : 0 < H g := by linarith [hH1 g]
    have hgrid : ∀ k : ℕ, ∀ z ∈ w3bGrid d (R + 1) 1 (l2_lowerRadius k),
        ENNReal.ofReal ((l2_lowerRadius k) ^ β / H₀ g) ≤
          acrossDist (rho D g) z (l2_lowerRadius k) (2 * l2_lowerRadius k) := by
      simpa only [l2_lowerGrid, H₀, X] using
        l2_lowerEnvelope_grid_barrier (D := D) (R := R) (β := β) hq hfin
    have hdet := l2_lower_of_grid (show 1 ≤ d by omega) (rho D g) hlen
      hR hβpos (by linarith [l2_lowerEnvelope_one_le X q g] : 0 < H₀ g)
      hgrid hx hy
    have hnum : 0 ≤ ‖x - y‖ ^ β / H g := by positivity
    have hdet' : ENNReal.ofReal (‖x - y‖ ^ β / H g) ≤
        ENNReal.ofReal ((rho D g).1 (x, y)) := by
      simpa only [H] using hdet
    exact (ENNReal.ofReal_le_ofReal_iff ((rho D g).nonneg x y)).1 hdet'

/-- The continuum lower modulus with the polynomial radius moment stated in the blueprint. -/
theorem continuum_holderLower₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ q β : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hq : 0 < q)
    (hβ : 1 ≤ q * (β - 1 - Real.sqrt (2 * d) * b) - q ^ 2 * b ^ 2 - d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ R : ℝ, 1 ≤ R →
          ∃ H : DistRd d → ℝ, Measurable H ∧ (∀ g, 1 ≤ H g) ∧
            (∀ p' : ℝ, 0 < p' → p' < q →
              (∫⁻ g, ENNReal.ofReal (H g ^ p') ∂(normLGFLaw d)) ≤
                ENNReal.ofReal (C * (q / (q - p')) *
                  (16 * R) ^ (p' * β) *
                    (1 + R) ^ ((d : ℝ) + 2 * q ^ 2 * b ^ 2))) ∧
            ∀ᵐ g ∂(normLGFLaw d), ∀ x ∈ closedBall (0 : Rd d) R,
              ∀ y ∈ closedBall (0 : Rd d) R,
                ‖x - y‖ ^ β / H g ≤ (rho D g).1 (x, y) := by
  obtain ⟨C₀, hC₀0, hraw⟩ := continuum_holderLower_raw₂ hd
    hb hμ hμ1 hW hq hβ
  let B : ℝ := 32 * d + 5
  let f : ℝ := 2 * q ^ 2 * b ^ 2
  let A : ℝ := (d : ℝ) + f
  let C : ℝ := 1 + C₀ * B ^ d * 2 ^ f / 4
  have hC : 0 ≤ C := by dsimp [C, B, f]; positivity
  refine ⟨C, hC, fun ξ hξ D hD R hR => ?_⟩
  obtain ⟨H, hHm, hH1, hHmom, hHpt⟩ := hraw ξ hξ D hD R hR
  refine ⟨H, hHm, hH1, ?_, hHpt⟩
  intro p' hp' hp'q
  have hR1 : 1 ≤ 1 + R := by linarith
  have hR0 : 0 < 16 * R := by positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hf0 : 0 ≤ f := by dsimp [f]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hAd : (16 * d * (R + 2) + 5) ^ d ≤
      B ^ d * (1 + R) ^ d := by
    have hbase : 16 * d * (R + 2) + 5 ≤ B * (1 + R) := by
      dsimp [B]
      have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hd0 (sub_nonneg.mpr (by linarith : 1 ≤ R))]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 16 * d * (R + 2) + 5)
      hbase d
    rw [mul_pow] at hh
    exact hh
  have hFr : (R + 3) ^ f ≤ 2 ^ f * (1 + R) ^ f := by
    have hbase : R + 3 ≤ 2 * (1 + R) := by linarith
    have hh := Real.rpow_le_rpow (by linarith : 0 ≤ R + 3) hbase hf0
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ 1 + R)] at hh
    exact hh
  have hP : 1 ≤ (1 + R) ^ A := Real.one_le_rpow hR1 hA0
  have hpoly : 1 + C₀ * (16 * d * (R + 2) + 5) ^ d * (R + 3) ^ f / 4 ≤
      C * (1 + R) ^ A := by
    have hprod : (16 * d * (R + 2) + 5) ^ d * (R + 3) ^ f ≤
        (B ^ d * 2 ^ f) * (1 + R) ^ A := by
      calc
        (16 * d * (R + 2) + 5) ^ d * (R + 3) ^ f ≤
            (B ^ d * (1 + R) ^ d) * (2 ^ f * (1 + R) ^ f) := by
          exact mul_le_mul hAd hFr (Real.rpow_nonneg (by linarith : 0 ≤ R + 3) _)
            (mul_nonneg (pow_nonneg hB0 _) (pow_nonneg (by linarith : 0 ≤ 1 + R) _))
        _ = (B ^ d * 2 ^ f) * (1 + R) ^ A := by
          rw [show A = (d : ℝ) + f from rfl, Real.rpow_add (by linarith : 0 < 1 + R),
            Real.rpow_natCast]
          ring
    have hcoef : 0 ≤ C₀ / 4 := div_nonneg hC₀0 (by norm_num)
    have hterm := mul_le_mul_of_nonneg_left hprod hcoef
    have hbase : 0 ≤ C₀ * B ^ d * 2 ^ f / 4 := by positivity
    dsimp [C]
    nlinarith [mul_nonneg hbase (sub_nonneg.mpr hP)]
  have hfactor : 1 ≤ q / (q - p') := by
    have hden : 0 < q - p' := by linarith
    rw [le_div_iff₀ hden]
    linarith
  have hnum : 0 ≤ (16 * R) ^ (β * p') := Real.rpow_nonneg hR0.le _
  have hpoly' : (16 * R) ^ (β * p') *
      (1 + C₀ * (16 * d * (R + 2) + 5) ^ d * (R + 3) ^ f / 4) ≤
      C * (q / (q - p')) * (16 * R) ^ (p' * β) * (1 + R) ^ A := by
    have h1 := mul_le_mul_of_nonneg_left hpoly hnum
    have h2 : C * (1 + R) ^ A ≤ C * (q / (q - p')) * (1 + R) ^ A := by
      have hc0 : 0 ≤ C * (1 + R) ^ A := by positivity
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hfactor)]
    calc
      (16 * R) ^ (β * p') *
          (1 + C₀ * (16 * d * (R + 2) + 5) ^ d * (R + 3) ^ f / 4) ≤
          (16 * R) ^ (β * p') * (C * (1 + R) ^ A) := h1
      _ ≤ (16 * R) ^ (β * p') * (C * (q / (q - p')) * (1 + R) ^ A) := by
        nlinarith [mul_nonneg hnum (sub_nonneg.mpr h2)]
      _ = C * (q / (q - p')) * (16 * R) ^ (p' * β) * (1 + R) ^ A := by
        rw [show β * p' = p' * β by ring]
        ring
  exact (hHmom p' hp' hp'q).trans (ENNReal.ofReal_le_ofReal (by
    simpa only [f, A] using hpoly'))

/-- A far annular crossing has a uniform decaying inverse moment. -/
theorem continuum_largeCross_moment₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ q : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hq : 0 < q) (hqb : q ^ 2 * b ^ 2 ≤ q * μ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ r : ℝ, 1 ≤ r →
          (∫⁻ g, (acrossDist (rho D g) 0 r (2 * r))⁻¹ ^ q
            ∂(normLGFLaw d)) ≤ ENNReal.ofReal (C * r ^ (-(q * μ / 2))) := by
  obtain ⟨C₀, hC₀⟩ := continuum_scaled_invCross₂ hd hb hμ hμ1 hW hq
  obtain ⟨K₀, hK₀⟩ := exists_variance_sphereAvg_pinLaw_le (show 2 ≤ d by omega)
  let B : ℝ := max 1 C₀
  let C : ℝ := Real.exp (q ^ 2 * b ^ 2 * max 0 K₀) * B ^ (1 / 2 : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  have hC₀B : C₀ ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ξ hξ D hD r hr => ?_⟩
  have hrpos : 0 < r := by linarith
  have hξpos : 0 < ξ := (hW.pos hξ)
  have hφ : μ ≤ ξ * distExp d ξ := by
    have hsqrt : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
    nlinarith [(hW.gap hξ), mul_nonneg hξpos.le hsqrt]
  have hvar : Var[fun g : DistRd d => sphereAvg g r 0; normLGFLaw d] ≤
      Real.log r + K₀ := by
    have hh := (hK₀ one_pos hrpos (0 : Rd d)).2 hr
    rw [pinLaw_one (show 2 ≤ d by omega)] at hh
    simpa only [div_one, norm_zero, zero_div, Real.log_zero, max_self,
      mul_zero, add_zero] using hh
  have hgauss := l2_gauss_large (q := q) hb hξpos.le (hW.le_b hξ) hr K₀ hvar
  have hpow : ((r ^ (ξ * distExp d ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) ≤
      r ^ (-(q * μ / 2)) := by
    have he : -q * (ξ * distExp d ξ) + q ^ 2 * b ^ 2 ≤ -(q * μ / 2) := by
      nlinarith [hqb, mul_nonneg hq.le (sub_nonneg.mpr hφ)]
    calc
      ((r ^ (ξ * distExp d ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) =
          r ^ (-q * (ξ * distExp d ξ) + q ^ 2 * b ^ 2) := by
        rw [← Real.rpow_neg hrpos.le (ξ * distExp d ξ),
          ← Real.rpow_mul hrpos.le, ← Real.rpow_add hrpos]
        congr 1
        ring
      _ ≤ r ^ (-(q * μ / 2)) := Real.rpow_le_rpow_of_exponent_le hr he
  have hCpow : (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by
    calc
      (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) ≤
          (ENNReal.ofReal B) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have hmain := hC₀ ξ hξ D hD 0 r hrpos
  calc
    (∫⁻ g, (acrossDist (rho D g) 0 r (2 * r))⁻¹ ^ q ∂(normLGFLaw d)) ≤
        (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q *
          (ENNReal.ofReal
            (Real.exp (Var[fun g : DistRd d => sphereAvg g r 0; normLGFLaw d] *
              (-2 * q * ξ) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) := hmain
    _ ≤ (ENNReal.ofReal (r ^ (ξ * distExp d ξ)))⁻¹ ^ q *
        ENNReal.ofReal (Real.exp (q ^ 2 * b ^ 2 * max 0 K₀) * r ^ (q ^ 2 * b ^ 2)) *
        ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by gcongr
    _ = ENNReal.ofReal
        (((r ^ (ξ * distExp d ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) * C) := by
      rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hrpos _),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hrpos.le _)) hq.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hrpos.le _)) _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr
          (Real.rpow_nonneg hrpos.le _)) _) (by positivity : 0 ≤
            Real.exp (q ^ 2 * b ^ 2 * max 0 K₀) * r ^ (q ^ 2 * b ^ 2)))]
      congr 1
      dsimp [C]
      ring
    _ ≤ ENNReal.ofReal (C * r ^ (-(q * μ / 2))) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        ((r ^ (ξ * distExp d ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) * C ≤
            r ^ (-(q * μ / 2)) * C := mul_le_mul_of_nonneg_right hpow hC
        _ = C * r ^ (-(q * μ / 2)) := mul_comm _ _

/-- Unit-scale relative escape at large outer radius. -/
theorem continuum_unit_escape_large₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ σ p q : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hσ : 0 < σ) (hσμ : σ < μ) (hp : 0 < p)
    (hpb : 32 * p * b ≤ Real.sqrt (2 * d))
    (hq : 0 < q) (hqb : q ^ 2 * b ^ 2 ≤ q * μ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ (K S : ℝ), 1 ≤ K → 8 ≤ S →
          (normLGFLaw d) {g | acrossDist (rho D g) 0 2 S ≤
            ENNReal.ofReal K * internalDiamRd (rho D g)
              (closedBall (0 : Rd d) 1) (ball 0 2)} ≤
            ENNReal.ofReal (C * (K ^ q + 1) * S ^ (-(μ / 4 * min q p))) := by
  obtain ⟨Cz, hCz0, hCz⟩ := continuum_largeCross_moment₂ hd hb hμ hμ1 hW hq hqb
  obtain ⟨Cv, hCv⟩ := continuum_unitDiam₂ hd hb hμ hμ1 hW hσ hσμ hp hpb
  let Cv' : ℝ := max 1 Cv
  have hCv' : Cv ≤ Cv' := le_max_right _ _
  have hCv'0 : 0 ≤ Cv' := (zero_le_one.trans (le_max_left _ _))
  let pesc : ℝ := μ / 4 * min q p
  have hpesc : 0 < pesc := by dsimp [pesc]; positivity
  let C : ℝ := 2 ^ (q * μ / 2) * Cz + Cv'
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ξ hξ D hD K S hK hS => ?_⟩
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hK0 : 0 < K := by linarith
  let Z : DistRd d → ℝ≥0∞ := fun g => acrossDist (rho D g) 0 (S / 2) S
  let V : DistRd d → ℝ≥0∞ := fun g => internalDiamRd (rho D g)
    (closedBall (0 : Rd d) 1) (ball 0 2)
  let t : ℝ := S ^ (μ / 4)
  have ht : 0 < t := by dsimp [t]; positivity
  have hlen : ∀ᵐ g ∂(normLGFLaw d), (rho D g).IsLength := by
    letI := l9b_normLGFLaw_prob (show 2 ≤ d by omega)
    filter_upwards [hD.length (normLGFLaw d) id
      (l9b_normLGFLaw_normalized (show 2 ≤ d by omega)).1.isLGFPlusCont] with g hg
    exact ContMetric.isLength_smul (Real.exp_pos _) hg
  have hbar : ∀ᵐ g ∂(normLGFLaw d), Z g ≤ acrossDist (rho D g) 0 2 S := by
    filter_upwards [hlen] with g hg
    exact l2_unit_barrier (rho D g) hg (by linarith : 4 < S)
  have hsub : {g | acrossDist (rho D g) 0 2 S ≤ ENNReal.ofReal K * V g} ≤ᵐ[normLGFLaw d]
      {g | Z g ≤ ENNReal.ofReal (K * t)} ∪ {g | ENNReal.ofReal t < V g} := by
    filter_upwards [hbar] with g hg hE
    by_cases hV : ENNReal.ofReal t < V g
    · exact Or.inr hV
    · apply Or.inl
      calc
        Z g ≤ acrossDist (rho D g) 0 2 S := hg
        _ ≤ ENNReal.ofReal K * V g := hE
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal t := by
          gcongr
          exact le_of_not_gt hV
        _ = ENNReal.ofReal (K * t) := (ENNReal.ofReal_mul hK0.le).symm
  have hZmom : ∫⁻ g, (Z g)⁻¹ ^ q ∂(normLGFLaw d) ≤
      ENNReal.ofReal (Cz * (S / 2) ^ (-(q * μ / 2))) := by
    have hh := hCz ξ hξ D hD (S / 2) (by linarith : 1 ≤ S / 2)
    simpa only [show (2 : ℝ) * (S / 2) = S by ring, Z] using hh
  have hZtail : (normLGFLaw d) {g | Z g ≤ ENNReal.ofReal (K * t)} ≤
      ENNReal.ofReal (Cz * (S / 2) ^ (-(q * μ / 2)) * (K * t) ^ q) :=
    l2_cross_small_markov hD.measurable 0 (S / 2) S hq
      (mul_nonneg hCz0 (Real.rpow_nonneg (by linarith : 0 ≤ S / 2) _))
      (mul_pos hK0 ht) hZmom
  have hVtail : (normLGFLaw d) {g | ENNReal.ofReal t < V g} ≤
      ENNReal.ofReal (Cv' / t ^ p) := by
    apply l2_diam_large_markov (show 2 ≤ d by omega) hD hp ht
    exact (hCv ξ hξ D hD).trans (ENNReal.ofReal_le_ofReal hCv')
  have hfirst : Cz * (S / 2) ^ (-(q * μ / 2)) * (K * t) ^ q ≤
      (2 ^ (q * μ / 2) * Cz) * K ^ q * S ^ (-pesc) := by
    have hpow : (S / 2) ^ (-(q * μ / 2)) * t ^ q =
        2 ^ (q * μ / 2) * S ^ (-(q * μ / 4)) := by
      dsimp [t]
      have htq : (S ^ (μ / 4)) ^ q = S ^ ((μ / 4) * q) :=
        (Real.rpow_mul hS0.le (μ / 4) q).symm
      rw [Real.div_rpow hS0.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        htq, div_eq_mul_inv, inv_inv]
      calc
        S ^ (-(q * μ / 2)) * 2 ^ (q * μ / 2) * S ^ ((μ / 4) * q) =
            2 ^ (q * μ / 2) * S ^ (-(q * μ / 2) + (μ / 4) * q) := by
          rw [Real.rpow_add hS0]
          ring
        _ = 2 ^ (q * μ / 2) * S ^ (-(q * μ / 4)) := by
          congr 1
          ring_nf
    rw [Real.mul_rpow hK0.le ht.le]
    have he : -(q * μ / 4) ≤ -pesc := by
      dsimp [pesc]
      nlinarith [min_le_left q p, mul_nonneg (div_nonneg hμ.le (by norm_num : (0 : ℝ) ≤ 4))
        (sub_nonneg.mpr (min_le_left q p))]
    have hpowers := Real.rpow_le_rpow_of_exponent_le hS1 he
    calc
      Cz * (S / 2) ^ (-(q * μ / 2)) * (K ^ q * t ^ q) =
          (2 ^ (q * μ / 2) * Cz) * K ^ q * S ^ (-(q * μ / 4)) := by
        calc
          _ = Cz * K ^ q * ((S / 2) ^ (-(q * μ / 2)) * t ^ q) := by ring
          _ = _ := by rw [hpow]; ring
      _ ≤ (2 ^ (q * μ / 2) * Cz) * K ^ q * S ^ (-pesc) := by
        gcongr
  have hsecond : Cv' / t ^ p ≤ Cv' * S ^ (-pesc) := by
    have hbase : Cv' / t ^ p = Cv' * S ^ (-(p * μ / 4)) := by
      dsimp [t]
      have htp : (S ^ (μ / 4)) ^ p = S ^ ((μ / 4) * p) :=
        (Real.rpow_mul hS0.le (μ / 4) p).symm
      rw [htp, div_eq_mul_inv, ← Real.rpow_neg hS0.le]
      congr 1
      ring_nf
    rw [hbase]
    gcongr
    dsimp [pesc]
    nlinarith [min_le_right q p, mul_nonneg (div_nonneg hμ.le (by norm_num : (0 : ℝ) ≤ 4))
      (sub_nonneg.mpr (min_le_right q p))]
  calc
    (normLGFLaw d) {g | acrossDist (rho D g) 0 2 S ≤ ENNReal.ofReal K * V g} ≤
        (normLGFLaw d) ({g | Z g ≤ ENNReal.ofReal (K * t)} ∪
          {g | ENNReal.ofReal t < V g}) := measure_mono_ae hsub
    _ ≤ (normLGFLaw d) {g | Z g ≤ ENNReal.ofReal (K * t)} +
        (normLGFLaw d) {g | ENNReal.ofReal t < V g} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cz * (S / 2) ^ (-(q * μ / 2)) * (K * t) ^ q) +
        ENNReal.ofReal (Cv' / t ^ p) := add_le_add hZtail hVtail
    _ ≤ ENNReal.ofReal ((2 ^ (q * μ / 2) * Cz) * K ^ q * S ^ (-pesc)) +
        ENNReal.ofReal (Cv' * S ^ (-pesc)) := by gcongr
    _ ≤ ENNReal.ofReal (C * (K ^ q + 1) * S ^ (-pesc)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hKq : 0 ≤ K ^ q := Real.rpow_nonneg hK0.le _
      have hSp : 0 ≤ S ^ (-pesc) := Real.rpow_nonneg hS0.le _
      have hA : 0 ≤ 2 ^ (q * μ / 2) * Cz := by positivity
      dsimp [C]
      nlinarith [mul_nonneg hA hSp,
        mul_nonneg (mul_nonneg hCv'0 hKq) hSp]

/-- The unit-radius relative escape estimate, including the bounded outer-radius range. -/
theorem continuum_unit_escape₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ σ p q : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hσ : 0 < σ) (hσμ : σ < μ) (hp : 0 < p)
    (hpb : 32 * p * b ≤ Real.sqrt (2 * d))
    (hq : 0 < q) (hqb : q ^ 2 * b ^ 2 ≤ q * μ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ (K S : ℝ), 1 ≤ K → 4 ≤ S →
          (normLGFLaw d) {g | acrossDist (rho D g) 0 2 S ≤
            ENNReal.ofReal K * internalDiamRd (rho D g)
              (closedBall (0 : Rd d) 1) (ball 0 2)} ≤
            ENNReal.ofReal (C * (K ^ q + 1) * S ^ (-(μ / 4 * min q p))) := by
  obtain ⟨C₀, hC₀0, hlarge⟩ := continuum_unit_escape_large₂ hd
    hb hμ hμ1 hW hσ hσμ hp hpb hq hqb
  let pesc : ℝ := μ / 4 * min q p
  have hpesc : 0 < pesc := by dsimp [pesc]; positivity
  let C : ℝ := max 1 C₀ * 8 ^ pesc
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, fun ξ hξ D hD K S hK hS => ?_⟩
  have hK0 : 0 < K := by linarith
  have hS0 : 0 < S := by linarith
  by_cases hS8 : 8 ≤ S
  · have hh := hlarge ξ hξ D hD K S hK hS8
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : 0 ≤ (K ^ q + 1) * S ^ (-pesc) := by positivity
    have hC₀C : C₀ ≤ C := by
      dsimp [C]
      have hp8 : 1 ≤ (8 : ℝ) ^ pesc := Real.one_le_rpow (by norm_num) hpesc.le
      nlinarith [le_max_right (1 : ℝ) C₀]
    nlinarith [mul_nonneg (sub_nonneg.mpr hC₀C) hpow]
  · haveI := l9b_normLGFLaw_prob (show 2 ≤ d by omega)
    have hmeasure : (normLGFLaw d) {g | acrossDist (rho D g) 0 2 S ≤
          ENNReal.ofReal K * internalDiamRd (rho D g)
            (closedBall (0 : Rd d) 1) (ball 0 2)} ≤ 1 := by
      calc
        (normLGFLaw d) _ ≤ (normLGFLaw d) Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    refine hmeasure.trans ?_
    have hSle : S ≤ 8 := le_of_lt (lt_of_not_ge hS8)
    have hSpow : (8 : ℝ) ^ (-pesc) ≤ S ^ (-pesc) :=
      Real.rpow_le_rpow_of_nonpos hS0 hSle (by linarith)
    have hmul : 1 ≤ C * (K ^ q + 1) * S ^ (-pesc) := by
      have hC1 : (8 : ℝ) ^ pesc ≤ C := by
        dsimp [C]
        have hm : 1 ≤ max (1 : ℝ) C₀ := le_max_left _ _
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) pesc]
      have hKq : 1 ≤ K ^ q + 1 := by
        have hh : 0 ≤ K ^ q := Real.rpow_nonneg hK0.le _
        linarith
      have h8pos : 0 < (8 : ℝ) ^ pesc := Real.rpow_pos_of_pos (by norm_num) _
      have hSp0 : 0 ≤ S ^ (-pesc) := Real.rpow_nonneg hS0.le _
      have hEq : (8 : ℝ) ^ pesc * (8 : ℝ) ^ (-pesc) = 1 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
        exact mul_inv_cancel₀ h8pos.ne'
      calc
        1 = (8 : ℝ) ^ pesc * 8 ^ (-pesc) := hEq.symm
        _ ≤ C * S ^ (-pesc) := by gcongr
        _ ≤ C * (K ^ q + 1) * S ^ (-pesc) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hKq hC0) hSp0
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hmul

/-- Uniform relative escape for the mean-log normalized strong metric at every base radius. -/
theorem continuum_escape_rho₂ {d : ℕ} (hd : 2 ≤ d) {W : ℝ → Prop}
    {b μ σ p q : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hW : WinHyp d b μ W)
    (hσ : 0 < σ) (hσμ : σ < μ) (hp : 0 < p)
    (hpb : 32 * p * b ≤ Real.sqrt (2 * d))
    (hq : 0 < q) (hqb : q ^ 2 * b ^ 2 ≤ q * μ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, W ξ →
      ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ (K R S : ℝ), 1 ≤ K → 1 ≤ R → 4 ≤ S →
          (normLGFLaw d) {g | acrossDist (rho D g) 0 (2 * R) (S * R) ≤
            ENNReal.ofReal K * internalDiamRd (rho D g)
              (closedBall (0 : Rd d) R) (ball 0 (2 * R))} ≤
            ENNReal.ofReal (C * (K ^ q + 1) * S ^ (-(μ / 4 * min q p))) := by
  obtain ⟨C, hC0, hunit⟩ := continuum_unit_escape₂ hd
    hb hμ hμ1 hW hσ hσμ hp hpb hq hqb
  refine ⟨C, hC0, fun ξ hξ D hD K R S hK hR hS => ?_⟩
  let E : Set (DistRd d) := {g | acrossDist (rho D g) 0 2 S ≤
    ENNReal.ofReal K * internalDiamRd (rho D g)
      (closedBall (0 : Rd d) 1) (ball 0 2)}
  have hscale := l2_escape_scale_event (show 2 ≤ d by omega) (hW.pos hξ) hD
    (by linarith : 0 < R) K S
  have hle : (normLGFLaw d) {g | acrossDist (rho D g) 0 (2 * R) (S * R) ≤
      ENNReal.ofReal K * internalDiamRd (rho D g)
        (closedBall (0 : Rd d) R) (ball 0 (2 * R))} ≤
      (normLGFLaw d) {g | recentre 1 R 0 g ∈ E} := by
    exact measure_mono_ae hscale
  have hlaw := pinLaw_preimage_recentre_le (show 2 ≤ d by omega)
    (s := 1) (s₀ := 1) one_pos one_pos (by linarith : 0 < R)
    (0 : Rd d) E
  rw [pinLaw_one (show 2 ≤ d by omega)] at hlaw
  exact hle.trans (hlaw.trans (hunit ξ hξ D hD K S hK hS))

end SmallParameterAllDim.R2.UE2
