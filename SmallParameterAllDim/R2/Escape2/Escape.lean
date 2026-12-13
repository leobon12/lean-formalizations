import SmallParameterAllDim.R2.Continuum.Fatou
import SmallParameterAllDim.R2.Continuum.InvCross
import SmallParameterAllDim.R2.Win.Defs
import HigherDimLQGContinuity.Continuum.Escape
import HigherDimLQGContinuity.Continuum.Moments
import HigherDimLQGContinuity.Lemma21.PinTransfer

/-!
# The planar escape clause (E5) of the small-window uniform estimates (packet RB-ESC2, route R2)

HigherDimLQGContinuity's (HDLC) producer of the escape clause (E5) of `UniformEstimates d ξ̄ s` is `l4_pin_escape` ←
`l4_unit_escape` ← `continuum_escape_rho` (`Continuum/Escape.lean:470`), which needs `3 ≤ d` and κ-LFPP only through two
moment inputs: the far annular crossing moment `continuum_largeCross_moment` and the unit diameter moment
`continuum_unitDiam`. Every other step is dimension-free. This file proves (E5) at `d = 2` on a small window from

* **one fixed order** of the unit inverse crossing moment (`R2.Continuum.invCross_two` at order `2`, annulus `A(0; 1, 2)`),
  turned into a decaying far-crossing moment by HDLC's dimension-free scaling bound `l2_cross_scaled_moment` and the
  variance bound `Var h_r(0) ≤ log r + K` (`exists_variance_sphereAvg_pinLaw_le`) — the factor `e^{ξ h_r(0)}` gives `r^{-1/4}`;
* **one fixed order** of the unit buffered diameter (`R2.Continuum.fatou_two` at `σ = 1/2`, `p = 1`, then HDLC's
  `l2_unit_internalDiam_le`);
* HDLC's dimension-free steps: `l2_unit_barrier`, `l2_cross_small_markov`, `l2_diam_large_markov`,
  `l2_escape_scale_event`, `pinLaw_preimage_recentre_le`, `l4_escape_event_sub`, `l4_pin_set_scaling`.

Main results:
* `escape_two_unif` — one window `(0, ξ₀]`, one exponent `pesc = 1/8`, constants `C_K` uniform in the pin `s > 0`;
* `escape_two` — exactly the (E5) field of `UniformEstimatesSmall 2 ξ₀ s` for `s ∈ [1, 10]` (every subcritical
  `ξ̄ ≤ ξ₀`), in the verbatim form of `HigherDimLQGContinuity.UniformEstimates.escape`.

The proofs of the generic steps are HDLC's (`Continuum/Escape.lean`, `Lemma21/Unit.lean`, `Lemma21/PinTransfer.lean`),
restated per parameter with the two moment bounds as hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.Escape2

open HigherDimLQGContinuity HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-! ### Step 1: the unit buffered diameter, one fixed moment order (from `fatou_two`) -/

/-- A uniform moment of order `p` of the buffered diameter `D(B̄₁; B₂)` of `ρ^D` on a small window (the `d = 2` form of
HDLC's `continuum_unitDiam`; proof as there, from `fatou_two`). -/
theorem unitDiam_two {σ p : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hp : 0 < p) :
    ∃ ξd : ℝ, 0 < ξd ∧ ∃ C : ℝ, ∀ ξ ∈ Ioc (0 : ℝ) ξd, ∀ D : DistRd 2 → ContMetric 2,
      IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        (∫⁻ g, (internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)) ^ p ∂(normLGFLaw 2)) ≤
          ENNReal.ofReal C := by
  obtain ⟨ξd, hξd, C₀, A, hfatou⟩ := R2.Continuum.fatou_two σ p hσ hσ1 hp
  refine ⟨ξd, hξd, 16 ^ p * (C₀ * (1 + 1) ^ A), fun ξ hξ D hD => ?_⟩
  obtain ⟨H, hHm, hH1, hHmom, hHpt⟩ := (hfatou ξ hξ D hD).2 1 le_rfl
  have hpt : ∀ᵐ g ∂(normLGFLaw 2),
      internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2) ≤
        ENNReal.ofReal (16 * H g) := by
    filter_upwards [hHpt] with g hg
    apply l2_unit_internalDiam_le (rho D g) (by linarith [hH1 g])
    intro z hz
    have hloc := hg z hz (1 / 4) ⟨by norm_num, by norm_num⟩
    have hsmall : (1 / 4 : ℝ) ^ σ ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hσ.le
    have hm : H g * (1 / 4 : ℝ) ^ σ ≤ H g := by
      nlinarith [hH1 g]
    simpa only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using
      hloc.trans (ENNReal.ofReal_le_ofReal hm)
  have hpow : ∀ᵐ g ∂(normLGFLaw 2),
      (internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)) ^ p ≤
        ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) := by
    filter_upwards [hpt] with g hg
    calc
      (internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)) ^ p ≤
          ENNReal.ofReal (16 * H g) ^ p := ENNReal.rpow_le_rpow hg hp.le
      _ = ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by nlinarith [hH1 g]) hp.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by linarith [hH1 g]),
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) _)]
  calc
    (∫⁻ g, (internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)) ^ p
        ∂(normLGFLaw 2)) ≤
        ∫⁻ g, ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) ∂(normLGFLaw 2) :=
      lintegral_mono_ae hpow
    _ = ENNReal.ofReal (16 ^ p) * (∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw 2)) :=
      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hHm.pow_const p))
    _ ≤ ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (C₀ * (1 + 1) ^ A) := by
      gcongr
    _ = ENNReal.ofReal (16 ^ p * (C₀ * (1 + 1) ^ A)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) _)]

/-! ### Step 2: the far annular crossing, from one unit crossing moment of order `2q` -/

/-- A unit inverse crossing moment of order `2q` (one parameter, one metric) gives the decaying far crossing moment
`E[ρ(A(0; r, 2r))^{-q}] ≤ C r^{-qμ/2}`, `r ≥ 1`, with `C` depending only on `(b, q, C₀)` (the `d = 2` form of HDLC's
`continuum_largeCross_moment`; proof as there, with the unit moment as a hypothesis). -/
theorem largeCross_of {b μ q C₀ : ℝ} (hb : 0 < b) (hq : 0 < q) (hqb : q ^ 2 * b ^ 2 ≤ q * μ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ b → μ ≤ ξ * distExp 2 ξ →
      ∀ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        (∫⁻ g, (acrossDist (rho D g) 0 1 2)⁻¹ ^ (2 * q) ∂(normLGFLaw 2)) ≤ ENNReal.ofReal C₀ →
        ∀ r : ℝ, 1 ≤ r →
          (∫⁻ g, (acrossDist (rho D g) 0 r (2 * r))⁻¹ ^ q ∂(normLGFLaw 2)) ≤
            ENNReal.ofReal (C * r ^ (-(q * μ / 2))) := by
  obtain ⟨K₀, hK₀⟩ := exists_variance_sphereAvg_pinLaw_le (d := 2) le_rfl
  let B : ℝ := max 1 C₀
  let C : ℝ := Real.exp (q ^ 2 * b ^ 2 * max 0 K₀) * B ^ (1 / 2 : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  have hC₀B : C₀ ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun ξ hξpos hξb hφ D hD hunit r hr => ?_⟩
  have hrpos : 0 < r := by linarith
  have hvar : Var[fun g : DistRd 2 => sphereAvg g r 0; normLGFLaw 2] ≤ Real.log r + K₀ := by
    have hh := (hK₀ one_pos hrpos (0 : Rd 2)).2 hr
    rw [pinLaw_one (le_rfl : 2 ≤ 2)] at hh
    simpa only [div_one, norm_zero, zero_div, Real.log_zero, max_self,
      mul_zero, add_zero] using hh
  have hgauss := l2_gauss_large (q := q) hb hξpos.le hξb hr K₀ hvar
  have hpow : ((r ^ (ξ * distExp 2 ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) ≤
      r ^ (-(q * μ / 2)) := by
    have he : -q * (ξ * distExp 2 ξ) + q ^ 2 * b ^ 2 ≤ -(q * μ / 2) := by
      nlinarith [hqb, mul_nonneg hq.le (sub_nonneg.mpr hφ)]
    calc
      ((r ^ (ξ * distExp 2 ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) =
          r ^ (-q * (ξ * distExp 2 ξ) + q ^ 2 * b ^ 2) := by
        rw [← Real.rpow_neg hrpos.le (ξ * distExp 2 ξ),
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
  have hmain : (∫⁻ g, (acrossDist (rho D g) 0 r (2 * r))⁻¹ ^ q ∂(normLGFLaw 2)) ≤
      (ENNReal.ofReal (r ^ (ξ * distExp 2 ξ)))⁻¹ ^ q *
        (ENNReal.ofReal
          (Real.exp (Var[fun g : DistRd 2 => sphereAvg g r 0; normLGFLaw 2] *
            (-2 * q * ξ) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) :=
    (l2_cross_scaled_moment (le_rfl : 2 ≤ 2) hξpos hD hrpos 0 hq).trans
      (by gcongr)
  calc
    (∫⁻ g, (acrossDist (rho D g) 0 r (2 * r))⁻¹ ^ q ∂(normLGFLaw 2)) ≤
        (ENNReal.ofReal (r ^ (ξ * distExp 2 ξ)))⁻¹ ^ q *
          (ENNReal.ofReal
            (Real.exp (Var[fun g : DistRd 2 => sphereAvg g r 0; normLGFLaw 2] *
              (-2 * q * ξ) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal C₀) ^ (1 / 2 : ℝ) := hmain
    _ ≤ (ENNReal.ofReal (r ^ (ξ * distExp 2 ξ)))⁻¹ ^ q *
        ENNReal.ofReal (Real.exp (q ^ 2 * b ^ 2 * max 0 K₀) * r ^ (q ^ 2 * b ^ 2)) *
        ENNReal.ofReal (B ^ (1 / 2 : ℝ)) := by gcongr
    _ = ENNReal.ofReal
        (((r ^ (ξ * distExp 2 ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) * C) := by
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
        ((r ^ (ξ * distExp 2 ξ))⁻¹) ^ q * r ^ (q ^ 2 * b ^ 2) * C ≤
            r ^ (-(q * μ / 2)) * C := mul_le_mul_of_nonneg_right hpow hC
        _ = C * r ^ (-(q * μ / 2)) := mul_comm _ _

/-! ### Step 3: unit-radius relative escape from the two moment bounds -/

/-- Unit-scale relative escape at large outer radius `S ≥ 8` for one metric, from the far crossing moment and the unit
diameter moment (HDLC's `continuum_unit_escape_large`, proof verbatim with the moments as hypotheses). -/
theorem unit_escape_large_of {ξ : ℝ} {D : DistRd 2 → ContMetric 2}
    (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D)
    {μ p q Cz Cv : ℝ} (hμ : 0 < μ) (hp : 0 < p) (hq : 0 < q) (hCz0 : 0 ≤ Cz)
    (hCz : ∀ r : ℝ, 1 ≤ r → (∫⁻ g, (acrossDist (rho D g) 0 r (2 * r))⁻¹ ^ q ∂(normLGFLaw 2)) ≤
      ENNReal.ofReal (Cz * r ^ (-(q * μ / 2))))
    (hCv : (∫⁻ g, (internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)) ^ p ∂(normLGFLaw 2)) ≤
      ENNReal.ofReal Cv)
    {K S : ℝ} (hK : 1 ≤ K) (hS : 8 ≤ S) :
    (normLGFLaw 2) {g | acrossDist (rho D g) 0 2 S ≤
      ENNReal.ofReal K * internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)} ≤
      ENNReal.ofReal ((2 ^ (q * μ / 2) * Cz + max 1 Cv) * (K ^ q + 1) * S ^ (-(μ / 4 * min q p))) := by
  let Cv' : ℝ := max 1 Cv
  have hCv' : Cv ≤ Cv' := le_max_right _ _
  have hCv'0 : 0 ≤ Cv' := (zero_le_one.trans (le_max_left _ _))
  let pesc : ℝ := μ / 4 * min q p
  let C : ℝ := 2 ^ (q * μ / 2) * Cz + Cv'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hK0 : 0 < K := by linarith
  let Z : DistRd 2 → ℝ≥0∞ := fun g => acrossDist (rho D g) 0 (S / 2) S
  let V : DistRd 2 → ℝ≥0∞ := fun g => internalDiamRd (rho D g)
    (closedBall (0 : Rd 2) 1) (ball 0 2)
  let t : ℝ := S ^ (μ / 4)
  have ht : 0 < t := by dsimp [t]; positivity
  have hlen : ∀ᵐ g ∂(normLGFLaw 2), (rho D g).IsLength := by
    letI := l9b_normLGFLaw_prob (le_rfl : 2 ≤ 2)
    filter_upwards [hD.length (normLGFLaw 2) id
      (l9b_normLGFLaw_normalized (le_rfl : 2 ≤ 2)).1.isLGFPlusCont] with g hg
    exact ContMetric.isLength_smul (Real.exp_pos _) hg
  have hbar : ∀ᵐ g ∂(normLGFLaw 2), Z g ≤ acrossDist (rho D g) 0 2 S := by
    filter_upwards [hlen] with g hg
    exact l2_unit_barrier (rho D g) hg (by linarith : 4 < S)
  have hsub : {g | acrossDist (rho D g) 0 2 S ≤ ENNReal.ofReal K * V g} ≤ᵐ[normLGFLaw 2]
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
  have hZmom : ∫⁻ g, (Z g)⁻¹ ^ q ∂(normLGFLaw 2) ≤
      ENNReal.ofReal (Cz * (S / 2) ^ (-(q * μ / 2))) := by
    have hh := hCz (S / 2) (by linarith : 1 ≤ S / 2)
    simpa only [show (2 : ℝ) * (S / 2) = S by ring, Z] using hh
  have hZtail : (normLGFLaw 2) {g | Z g ≤ ENNReal.ofReal (K * t)} ≤
      ENNReal.ofReal (Cz * (S / 2) ^ (-(q * μ / 2)) * (K * t) ^ q) :=
    l2_cross_small_markov hD.measurable 0 (S / 2) S hq
      (mul_nonneg hCz0 (Real.rpow_nonneg (by linarith : 0 ≤ S / 2) _))
      (mul_pos hK0 ht) hZmom
  have hVtail : (normLGFLaw 2) {g | ENNReal.ofReal t < V g} ≤
      ENNReal.ofReal (Cv' / t ^ p) := by
    apply l2_diam_large_markov (le_rfl : 2 ≤ 2) hD hp ht
    exact hCv.trans (ENNReal.ofReal_le_ofReal hCv')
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
    (normLGFLaw 2) {g | acrossDist (rho D g) 0 2 S ≤ ENNReal.ofReal K * V g} ≤
        (normLGFLaw 2) ({g | Z g ≤ ENNReal.ofReal (K * t)} ∪
          {g | ENNReal.ofReal t < V g}) := measure_mono_ae hsub
    _ ≤ (normLGFLaw 2) {g | Z g ≤ ENNReal.ofReal (K * t)} +
        (normLGFLaw 2) {g | ENNReal.ofReal t < V g} := measure_union_le _ _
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

/-- Unit-radius relative escape for every `S ≥ 4` (HDLC's `continuum_unit_escape`, proof verbatim: for `S < 8` the bound
exceeds `1`). Constant `C' = max 1 C · 8^pesc` with `C` the constant of `unit_escape_large_of`. -/
theorem unit_escape_of {ξ : ℝ} {D : DistRd 2 → ContMetric 2}
    (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D)
    {μ p q Cz Cv : ℝ} (hμ : 0 < μ) (hp : 0 < p) (hq : 0 < q) (hCz0 : 0 ≤ Cz)
    (hCz : ∀ r : ℝ, 1 ≤ r → (∫⁻ g, (acrossDist (rho D g) 0 r (2 * r))⁻¹ ^ q ∂(normLGFLaw 2)) ≤
      ENNReal.ofReal (Cz * r ^ (-(q * μ / 2))))
    (hCv : (∫⁻ g, (internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)) ^ p ∂(normLGFLaw 2)) ≤
      ENNReal.ofReal Cv)
    {K S : ℝ} (hK : 1 ≤ K) (hS : 4 ≤ S) :
    (normLGFLaw 2) {g | acrossDist (rho D g) 0 2 S ≤
      ENNReal.ofReal K * internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)} ≤
      ENNReal.ofReal (max 1 (2 ^ (q * μ / 2) * Cz + max 1 Cv) * 8 ^ (μ / 4 * min q p) *
        (K ^ q + 1) * S ^ (-(μ / 4 * min q p))) := by
  set C₀ : ℝ := 2 ^ (q * μ / 2) * Cz + max 1 Cv with hC₀def
  have hC₀0 : 0 ≤ C₀ := by
    have : (0 : ℝ) ≤ max 1 Cv := zero_le_one.trans (le_max_left _ _)
    positivity
  let pesc : ℝ := μ / 4 * min q p
  have hpesc : 0 < pesc := by dsimp [pesc]; exact mul_pos (by linarith) (lt_min hq hp)
  let C : ℝ := max 1 C₀ * 8 ^ pesc
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  show (normLGFLaw 2) _ ≤ ENNReal.ofReal (C * (K ^ q + 1) * S ^ (-pesc))
  have hK0 : 0 < K := by linarith
  have hS0 : 0 < S := by linarith
  by_cases hS8 : 8 ≤ S
  · have hh := unit_escape_large_of hD hμ hp hq hCz0 hCz hCv hK hS8
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : 0 ≤ (K ^ q + 1) * S ^ (-pesc) := by positivity
    have hC₀C : C₀ ≤ C := by
      dsimp [C]
      have hp8 : 1 ≤ (8 : ℝ) ^ pesc := Real.one_le_rpow (by norm_num) hpesc.le
      nlinarith [le_max_right (1 : ℝ) C₀]
    have e : C₀ * (K ^ q + 1) * S ^ (-pesc) = C₀ * ((K ^ q + 1) * S ^ (-pesc)) := by ring
    have e' : C * (K ^ q + 1) * S ^ (-pesc) = C * ((K ^ q + 1) * S ^ (-pesc)) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right hC₀C hpow
  · haveI := l9b_normLGFLaw_prob (le_rfl : 2 ≤ 2)
    have hmeasure : (normLGFLaw 2) {g | acrossDist (rho D g) 0 2 S ≤
          ENNReal.ofReal K * internalDiamRd (rho D g)
            (closedBall (0 : Rd 2) 1) (ball 0 2)} ≤ 1 := by
      calc
        (normLGFLaw 2) _ ≤ (normLGFLaw 2) Set.univ := measure_mono (subset_univ _)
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

/-! ### Step 4: every base radius `R ≥ 1`, then the (E5) event under every pin -/

/-- Relative escape at every base radius, unit pin, closed inner ball and annulus crossing (HDLC's
`continuum_escape_rho`, proof verbatim: scaling `l2_escape_scale_event` + the recentring law). -/
theorem escape_rho_of {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd 2 → ContMetric 2}
    (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D) {B : ℝ → ℝ → ℝ}
    (hunit : ∀ K S : ℝ, 1 ≤ K → 4 ≤ S →
      (normLGFLaw 2) {g | acrossDist (rho D g) 0 2 S ≤
        ENNReal.ofReal K * internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)} ≤
        ENNReal.ofReal (B K S))
    {K R S : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) (hS : 4 ≤ S) :
    (normLGFLaw 2) {g | acrossDist (rho D g) 0 (2 * R) (S * R) ≤
      ENNReal.ofReal K * internalDiamRd (rho D g) (closedBall (0 : Rd 2) R) (ball 0 (2 * R))} ≤
      ENNReal.ofReal (B K S) := by
  let E : Set (DistRd 2) := {g | acrossDist (rho D g) 0 2 S ≤
    ENNReal.ofReal K * internalDiamRd (rho D g)
      (closedBall (0 : Rd 2) 1) (ball 0 2)}
  have hscale := l2_escape_scale_event (le_rfl : 2 ≤ 2) hξ hD (by linarith : 0 < R) K S
  have hle : (normLGFLaw 2) {g | acrossDist (rho D g) 0 (2 * R) (S * R) ≤
      ENNReal.ofReal K * internalDiamRd (rho D g)
        (closedBall (0 : Rd 2) R) (ball 0 (2 * R))} ≤
      (normLGFLaw 2) {g | recentre 1 R 0 g ∈ E} := by
    exact measure_mono_ae hscale
  have hlaw := pinLaw_preimage_recentre_le (le_rfl : 2 ≤ 2)
    (s := 1) (s₀ := 1) one_pos one_pos (by linarith : 0 < R) (0 : Rd 2) E
  rw [pinLaw_one (le_rfl : 2 ≤ 2)] at hlaw
  exact hle.trans (hlaw.trans (hunit K S hK hS))

/-- The (E5) event under the unit pin (HDLC's `l4_unit_escape`: the event of (E5) is contained in the closed-inner-ball,
annulus-crossing event `l4_escape_event_sub`). -/
theorem unit_pin_escape_of {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd 2 → ContMetric 2}
    (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D) {B : ℝ → ℝ → ℝ}
    (hunit : ∀ K S : ℝ, 1 ≤ K → 4 ≤ S →
      (normLGFLaw 2) {g | acrossDist (rho D g) 0 2 S ≤
        ENNReal.ofReal K * internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)} ≤
        ENNReal.ofReal (B K S))
    {K R S : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) (hS : 4 ≤ S) :
    pinLaw 2 1 {g | ¬ (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
      setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} ≤ ENNReal.ofReal (B K S) := by
  rw [pinLaw_one (le_rfl : 2 ≤ 2)]
  calc
    normLGFLaw 2 {g | ¬ (ENNReal.ofReal K *
      diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
      setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} ≤
      normLGFLaw 2 {g | acrossDist (rho D g) 0 (2 * R) (S * R) ≤
        ENNReal.ofReal K * internalDiamRd (rho D g)
          (closedBall (0 : Rd 2) R) (ball 0 (2 * R))} := by
        apply measure_mono
        intro g hg
        exact l4_escape_event_sub (rho D g) K R S hg
    _ ≤ ENNReal.ofReal (B K S) := escape_rho_of hξ hD hunit hK hR hS

/-- The (E5) event has the same bound under every positive pin `s` (HDLC's `l4_pin_escape`, proof verbatim: the event
is invariant under the positive scalar factor of the pin change). -/
theorem pin_escape_of {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd 2 → ContMetric 2}
    (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D) {s : ℝ} (hs : 0 < s) {K R S : ℝ} {b : ℝ≥0∞}
    (h1 : pinLaw 2 1 {g | ¬ (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
      setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} ≤ b) :
    pinLaw 2 s {g | ¬ (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
      setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} ≤ b := by
  have hd2 : 2 ≤ 2 := le_rfl
  let bad : DistRd 2 → Prop := fun g =>
    ¬ (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
      setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))
  have hevent : {g | bad g} =ᵐ[pinLaw 2 s]
      {g | bad (recentre 1 1 (0 : Rd 2) g)} := by
    filter_upwards [l4_pin_set_scaling hd2 hξ hD hs] with g hg
    have ha0 : ENNReal.ofReal (Real.exp (ξ * sphereAvg g 1 0)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hatop : ENNReal.ofReal (Real.exp (ξ * sphereAvg g 1 0)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hiff :
        (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
          setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R))) ↔
        (ENNReal.ofReal K * diamIn (rho D (recentre 1 1 0 g))
          (ball 0 (2 * R)) (ball 0 R) <
          setDistIn (rho D (recentre 1 1 0 g)) univ
            (sphere 0 (2 * R)) (sphere 0 (S * R))) := by
      rw [hg.2 (ball 0 (2 * R)) (ball 0 R),
        hg.1 univ (sphere 0 (2 * R)) (sphere 0 (S * R))]
      rw [mul_left_comm (ENNReal.ofReal K)]
      constructor
      · intro h
        by_contra hn
        exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (not_lt.mp hn) bot_le)) h
      · intro h
        exact ENNReal.mul_lt_mul_right ha0 hatop h
    exact propext (not_congr hiff)
  calc
    pinLaw 2 s {g | ¬ (ENNReal.ofReal K *
      diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
      setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} =
        pinLaw 2 s {g | bad (recentre 1 1 (0 : Rd 2) g)} := measure_congr hevent
    _ ≤ pinLaw 2 1 {g | bad g} := by
      convert pinLaw_preimage_recentre_le hd2 one_pos hs one_pos 0 {g | bad g} using 1
      rfl
    _ ≤ b := h1

/-! ### Step 5: assembly at `d = 2` -/

/-- **Planar relative escape, uniform form.** There are a window `(0, ξ₀]` and an exponent `pesc > 0` such that for every
factor `K ≥ 1` one constant `C_K` bounds, for every pin `s > 0`, every `ξ ∈ (0, ξ₀]`, every strong `D` at `(ξ, Q(ξ))`,
every base radius `R ≥ 1` and every `S ≥ 4`, the probability that the `ρ^D`-crossing of `A(0; 2R, SR)` fails to exceed
`K` times the internal diameter of `B_R` in `B_{2R}` by `C_K S^{-pesc}`. (Here `ξ₀ = min(ξ_F, ξ_I, 1/4)`, `pesc = 1/8`.) -/
theorem escape_two_unif :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ pesc : ℝ, 0 < pesc ∧ ∀ K : ℝ, 1 ≤ K → ∃ CK : ℝ,
      ∀ s : ℝ, 0 < s → ∀ ξ ∈ Ioc (0 : ℝ) ξ₀, ∀ D : DistRd 2 → ContMetric 2,
        IsStrongExpMetric 2 ξ (distExp 2 ξ) D → ∀ R S : ℝ, 1 ≤ R → 4 ≤ S →
          pinLaw 2 s {g | ¬ (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
            setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} ≤
            ENNReal.ofReal (CK * S ^ (-pesc)) := by
  -- the two fixed-order inputs
  obtain ⟨ξd, hξd, Cv, hCv⟩ := unitDiam_two (σ := 1 / 2) (p := 1) (by norm_num) (by norm_num) one_pos
  obtain ⟨ξI, hξI, hI⟩ := R2.Continuum.invCross_two 2 two_pos
  obtain ⟨C₀, hC₀⟩ := hI 0 1 2 one_pos one_lt_two
  -- the far crossing at order `q = 1`, `b = 1/4`, `μ = 1/2`
  obtain ⟨Cz, hCz0, hCz⟩ := largeCross_of (b := 1 / 4) (μ := 1 / 2) (q := 1) (C₀ := C₀)
    (by norm_num) one_pos (by norm_num)
  set ξ₀ : ℝ := min ξd (min ξI (1 / 4)) with hξ₀def
  have hξ₀ : 0 < ξ₀ := lt_min hξd (lt_min hξI (by norm_num))
  refine ⟨ξ₀, hξ₀, 1 / 2 / 4 * min 1 1, by norm_num, fun K hK => ?_⟩
  refine ⟨max 1 (2 ^ (1 * (1 / 2 : ℝ) / 2) * Cz + max 1 Cv) * 8 ^ (1 / 2 / 4 * min 1 1 : ℝ) * (K ^ (1 : ℝ) + 1),
    fun s hs ξ hξ D hD R S hR hS => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hξd' : ξ ≤ ξd := hξ.2.trans (min_le_left _ _)
  have hξI' : ξ ≤ ξI := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξq : ξ ≤ 1 / 4 := hξ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hφ : (1 / 2 : ℝ) ≤ ξ * distExp 2 ξ := by
    have := (R2.Continuum.phiXi_two_bounds hξ0).1
    linarith
  have hunitC : (∫⁻ g, (acrossDist (rho D g) 0 1 2)⁻¹ ^ (2 * (1 : ℝ)) ∂(normLGFLaw 2)) ≤
      ENNReal.ofReal C₀ := by
    rw [mul_one]
    exact hC₀ ξ ⟨hξ0, hξI'⟩ D hD
  have hCzD := hCz ξ hξ0 hξq hφ D hD hunitC
  have hCvD := hCv ξ ⟨hξ0, hξd'⟩ D hD
  have hunit : ∀ K S : ℝ, 1 ≤ K → 4 ≤ S →
      (normLGFLaw 2) {g | acrossDist (rho D g) 0 2 S ≤
        ENNReal.ofReal K * internalDiamRd (rho D g) (closedBall (0 : Rd 2) 1) (ball 0 2)} ≤
        ENNReal.ofReal (max 1 (2 ^ (1 * (1 / 2 : ℝ) / 2) * Cz + max 1 Cv) * 8 ^ (1 / 2 / 4 * min 1 1 : ℝ) *
          (K ^ (1 : ℝ) + 1) * S ^ (-(1 / 2 / 4 * min 1 1 : ℝ))) :=
    fun K S hK hS => unit_escape_of hD (by norm_num) one_pos one_pos hCz0 hCzD hCvD hK hS
  exact pin_escape_of hξ0 hD hs (unit_pin_escape_of hξ0 hD hunit hK hR hS)

/-- **The planar escape clause (E5) on a small window** (packet RB-ESC2). There is `ξ₀ > 0` such that for every pin
`s ∈ [1, 10]` and every positive subcritical `ξ̄ ≤ ξ₀`, the field `escape` of `UniformEstimates 2 ξ̄ s` holds — i.e.
the (E5) clause of `UniformEstimatesSmall 2 ξ₀ s` (`R2/Win/Defs.lean`), verbatim. -/
theorem escape_two :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ s ∈ Icc (1 : ℝ) 10, ∀ ξbar ∈ subcritSet 2, ξbar ≤ ξ₀ →
      ∃ pesc : ℝ, 0 < pesc ∧ ∀ K : ℝ, 1 ≤ K → ∃ CK : ℝ,
        ∀ ξ ∈ Ioc (0 : ℝ) ξbar, ∀ D : DistRd 2 → ContMetric 2,
          IsStrongExpMetric 2 ξ (distExp 2 ξ) D → ∀ R S : ℝ, 1 ≤ R → 4 ≤ S →
            pinLaw 2 s {g | ¬ (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
              setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} ≤
              ENNReal.ofReal (CK * S ^ (-pesc)) := by
  obtain ⟨ξ₀, hξ₀, pesc, hpesc, H⟩ := escape_two_unif
  refine ⟨ξ₀, hξ₀, fun s hs ξbar _ hle => ⟨pesc, hpesc, fun K hK => ?_⟩⟩
  obtain ⟨CK, hCK⟩ := H K hK
  exact ⟨CK, fun ξ hξ D hD R S hR hS =>
    hCK s (by linarith [hs.1]) ξ ⟨hξ.1, hξ.2.trans hle⟩ D hD R S hR hS⟩

/-- Type check: the body of `escape_two` after `ξ̄ ≤ ξ₀ →` is, definitionally, the type of the `escape` field of
`UniformEstimates 2 ξ̄ s` (so the orchestrator can pass it as that field). -/
example (ξbar s : ℝ) (hU : UniformEstimates 2 ξbar s) :
    ∃ pesc : ℝ, 0 < pesc ∧ ∀ K : ℝ, 1 ≤ K → ∃ CK : ℝ,
      ∀ ξ ∈ Ioc (0 : ℝ) ξbar, ∀ D : DistRd 2 → ContMetric 2,
        IsStrongExpMetric 2 ξ (distExp 2 ξ) D → ∀ R S : ℝ, 1 ≤ R → 4 ≤ S →
          pinLaw 2 s {g | ¬ (ENNReal.ofReal K * diamIn (rho D g) (ball 0 (2 * R)) (ball 0 R) <
            setDistIn (rho D g) univ (sphere 0 (2 * R)) (sphere 0 (S * R)))} ≤
            ENNReal.ofReal (CK * S ^ (-pesc)) :=
  hU.escape

end SmallParameterAllDim.R2.Escape2
