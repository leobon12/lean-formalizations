import LBMHigherDim.GMC.L1Phase.SphereProc

/-!
# The engine hypotheses for spherical averages (packet LBM-GMC1; blueprint L1, Lemma L1.3 for spheres)

On the joint process `jointProc h`: the spheres `sphFam ε x = inl (ε, x)`, the mollifier `molFam ε x = inr ρ_{ε,x}`, the
good variables `goodFam k x = inr ρ_{e^{−k},x}`, the limits `jointκ (inr φ) x = covLim φ x`, the sphere weights
`sphW α ε x = e^{α²(κ_σ − ℓ_ε(x))}` (so that `sphW · e^{αh_ε − α² Var/2} = ε^{α²/2} e^{α h_ε}`), and one constant `cJ R`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `ε` as a positive radius (`1` if `ε ≤ 0`). -/
noncomputable def sclamp (ε : ℝ) : {r : ℝ // 0 < r} := if h : 0 < ε then ⟨ε, h⟩ else ⟨1, one_pos⟩

theorem sclamp_of_pos {ε : ℝ} (hε : 0 < ε) : (sclamp ε : ℝ) = ε := by
  unfold sclamp; rw [dif_pos hε]

/-- The spheres. -/
noncomputable def sphFam (ε : ℝ) (x : Rd d) : SphIdx d := .inl (sclamp ε, x)
/-- The mollifier. -/
noncomputable def molFam (ε : ℝ) (x : Rd d) : SphIdx d := .inr (mollTest ε x)
/-- The good variables. -/
noncomputable def goodFam (k : ℕ) (x : Rd d) : SphIdx d := .inr (mollG d k x)
/-- The limits `κ`. -/
noncomputable def jointκ (i : SphIdx d) (x : Rd d) : ℝ := Sum.elim (fun _ => 0) (fun φ => covLim φ x) i
/-- The sphere weights. -/
noncomputable def sphW (d : ℕ) (α ε : ℝ) (x : Rd d) : ℝ := Real.exp (α ^ 2 * (kappaSphere d - lrS ε x))

/-- The bound of `ℓ_ε`, `A_δ` on `B̄(0,R)`. -/
noncomputable def cL (d : ℕ) (R : ℝ) : ℝ := 2 ^ d + Real.log (|R| + 2)

theorem cL_nonneg (d : ℕ) (R : ℝ) : 0 ≤ cL d R := by
  unfold cL
  have : 0 ≤ Real.log (|R| + 2) := Real.log_nonneg (by linarith [abs_nonneg R])
  positivity

theorem abs_lrS_le' (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {R : ℝ} {x : Rd d} (hx : ‖x‖ ≤ R) :
    |lrS ε x| ≤ cL d R := by
  refine (abs_lrS_le hd hε hε1 hx).trans ?_
  unfold cL
  have h0 : 0 ≤ R := (norm_nonneg _).trans hx
  rw [abs_of_nonneg h0]

theorem abs_sphA_mollTest_le' (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {R : ℝ} {z : Rd d} (hz : ‖z‖ ≤ R) :
    |sphA (mollTest t z)| ≤ cL d R := by
  refine (abs_sphA_mollTest_le hd ht ht1 z).trans ?_
  unfold cL
  have h0 : 0 ≤ R := (norm_nonneg _).trans hz
  rw [abs_of_nonneg h0]
  have := Real.log_le_log (by positivity) (show ‖z‖ + 2 ≤ R + 2 by linarith)
  linarith

/-- The common constant. -/
noncomputable def cJ (d : ℕ) (R : ℝ) : ℝ :=
  cMollLog d R + 2 * cSph d + |cPotUp d| + 2 * cL d R + |kappaSphere d| + Real.log 3

theorem le_cJ (d : ℕ) (R : ℝ) : cMollLog d R ≤ cJ d R := by
  unfold cJ
  have := cSph_nonneg d
  have := cL_nonneg d R
  have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  have := abs_nonneg (cPotUp d)
  have := abs_nonneg (kappaSphere d)
  linarith

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

theorem cov_goodFam_sphFam (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (k : ℕ) {ε : ℝ} (hε : 0 < ε) (z x : Rd d) :
    cov[jointProc h (goodFam k z), jointProc h (sphFam ε x); P] =
      potS (mollTest (Real.exp (-(k : ℝ))) z) ε x - lrS ε x - sphA (mollTest (Real.exp (-(k : ℝ))) z) +
        kappaSphere d := by
  unfold goodFam sphFam mollG
  rw [cov_jointProc_inr_inl hH hd (integral_mollTest (Real.exp_pos _) z), sclamp_of_pos hε]

theorem cov_sphFam_molFam (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (x y : Rd d) :
    cov[jointProc h (sphFam ε x), jointProc h (molFam δ y); P] =
      potS (mollTest δ y) ε x - lrS ε x - sphA (mollTest δ y) + kappaSphere d := by
  unfold sphFam molFam
  rw [cov_jointProc_inl_inr hH hd (integral_mollTest hδ y), sclamp_of_pos hε]

theorem cov_sphFam_sphFam (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (x y : Rd d) :
    cov[jointProc h (sphFam ε x), jointProc h (sphFam δ y); P] =
      logEnergy (sphMeas ε x) (sphMeas δ y) - lrS ε x - lrS δ y + kappaSphere d := by
  unfold sphFam
  rw [cov_jointProc_inl_inl hH hd, sclamp_of_pos hε, sclamp_of_pos hδ]

/-- The good variables. -/
theorem jointGoodVarHyp (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (R : ℝ) :
    GoodVarHyp P (jointProc h) goodFam R (cJ d R) := by
  have hm := mollGoodVarHyp hd (IsNormalizedLGF.isCovField hd hH) R
  exact ⟨fun k => hm.meas k, fun k x hx => (hm.var k x hx).trans (by linarith [le_cJ d R])⟩

/-- The mollifier against the good variables. -/
theorem jointMolRegHyp (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) (R : ℝ) :
    GoodRegHyp P (jointProc h) goodFam molFam jointκ R (cJ d R) := by
  have hm := mollGoodRegHyp hd (IsNormalizedLGF.isCovField hd hH) R
  have hc := le_cJ d R
  refine ⟨fun ε hε => hm.meas ε hε, fun ε hε hε1 k z x hz hx => (hm.up ε hε hε1 k z x hz hx).trans (by linarith),
    fun ε hε hε1 k z x hz hx hzx => (hm.upFar ε hε hε1 k z x hz hx hzx).trans (by linarith),
    fun ε hε hε1 k z x hz hx h1 h2 => le_trans (by linarith) (hm.low ε hε hε1 k z x hz hx h1 h2),
    fun k z x => hm.lim k z x⟩

theorem measurable_sphFam_joint (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    Measurable fun q : Ω × Rd d => jointProc h (sphFam ε q.2) q.1 := by
  have h1 := IsNormalizedLGF.measurable_sphereAvg_joint hH hd
  have e : (fun q : Ω × Rd d => jointProc h (sphFam ε q.2) q.1) = fun q => sphereAvg (h q.1) ε q.2 := by
    funext q
    show sphereAvg (h q.1) (sclamp ε : ℝ) q.2 = _
    rw [sclamp_of_pos hε]
  rw [e]
  exact Measurable.comp (g := fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2)
    (f := fun q : Ω × Rd d => ((q.1, (ε, q.2)) : Ω × ℝ × Rd d)) h1
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- **The spheres against the good variables** (Lemma L1.3 for spheres, two scales). -/
theorem jointSphRegHyp (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    GoodRegHyp P (jointProc h) goodFam sphFam jointκ R (cJ d R) := by
  have hd1 : 1 ≤ d := by omega
  have hc0 := cSph_nonneg d
  have hcL := cL_nonneg d R
  have hcM := cMollLog_nonneg d R
  have hl3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  have hP1 := le_abs_self (cPotUp d)
  have hP2 := neg_abs_le (cPotUp d)
  have hk1 := le_abs_self (kappaSphere d)
  have hk2 := neg_abs_le (kappaSphere d)
  refine ⟨fun ε hε => measurable_sphFam_joint hH hd hε, ?_, ?_, ?_, ?_⟩
  · intro ε hε hε1 k z x hz hx
    rw [cov_goodFam_sphFam hH hd k hε z x]
    have h1 := potS_mollTest_le_max hd (Real.exp_pos (-(k : ℝ))) hε z x
    have h2 := neg_log_max_le_of_le (Real.exp_pos (-(k : ℝ)))
      (le_trans (le_max_right ε (Real.exp (-(k : ℝ)))) (le_max_left _ ‖x - z‖))
    rw [Real.log_exp, neg_neg] at h2
    have h3 := abs_le.1 (abs_lrS_le' hd hε hε1 hx)
    have h4 := abs_le.1 (abs_sphA_mollTest_le' hd (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k) hz)
    unfold cJ
    linarith [h3.1, h4.1]
  · intro ε hε hε1 k z x hz hx hzx
    rw [cov_goodFam_sphFam hH hd k hε z x]
    have h1 := potS_mollTest_le_max hd (Real.exp_pos (-(k : ℝ))) hε z x
    have h2 := neg_log_max_le_of_le (norm_pos_iff.2 (sub_ne_zero.2 hzx.symm))
      (le_max_right (max ε (Real.exp (-(k : ℝ)))) ‖x - z‖)
    have e : Real.log ‖x - z‖ = Real.log ‖z - x‖ := by rw [norm_sub_rev]
    have h3 := abs_le.1 (abs_lrS_le' hd hε hε1 hx)
    have h4 := abs_le.1 (abs_sphA_mollTest_le' hd (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k) hz)
    unfold cJ
    linarith [h3.1, h4.1, e]
  · intro ε hε hε1 k z x hz hx hεk hzk
    rw [cov_goodFam_sphFam hH hd k hε z x]
    have h1 := potS_mollTest_ge hd (Real.exp_pos (-(k : ℝ))) hε.le z x
    have hle : ‖x - z‖ + ε + Real.exp (-(k : ℝ)) ≤ 3 * Real.exp (-(k : ℝ)) := by
      rw [norm_sub_rev]; linarith
    have h2 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := abs_le.1 (abs_lrS_le' hd hε hε1 hx)
    have h4 := abs_le.1 (abs_sphA_mollTest_le' hd (Real.exp_pos (-(k : ℝ))) (exp_neg_nat_le_one k) hz)
    unfold cJ
    linarith [h3.2, h4.2]
  · intro k z x
    have hlim := ((tendsto_potS_zero hd (mollTest (Real.exp (-(k : ℝ))) z) x).sub (tendsto_lrS hd x)).sub_const
      (sphA (mollTest (Real.exp (-(k : ℝ))) z)) |>.add_const (kappaSphere d)
    have e : markovLogPot (mollTest (Real.exp (-(k : ℝ))) z) x - sphPot d x -
        sphA (mollTest (Real.exp (-(k : ℝ))) z) + kappaSphere d = jointκ (goodFam k z) x := by
      simp only [jointκ, goodFam, mollG, Sum.elim_inr, covLim, integral_mollTest (Real.exp_pos _) z, one_mul]
      ring
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [cov_goodFam_sphFam hH hd k hε z x]

/-- Spheres against spheres. -/
theorem jointPairUp_sph_sph (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {R : ℝ} :
    PairUpHyp P (jointProc h) sphFam sphFam R (cJ d R) := by
  intro ε hε hε1 δ hδ hδ1 x y hx hy
  rw [cov_sphFam_sphFam hH hd hε hδ x y]
  have h1 := logEnergy_sphMeas_le_max hd hε hδ x y
  have h3 := abs_le.1 (abs_lrS_le' hd hε hε1 hx)
  have h4 := abs_le.1 (abs_lrS_le' hd hδ hδ1 hy)
  have := cMollLog_nonneg d R
  have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  have := abs_nonneg (cPotUp d)
  have := le_abs_self (kappaSphere d)
  unfold cJ
  linarith [h3.1, h4.1]

/-- Spheres against the mollifier. -/
theorem jointPairUp_sph_mol (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {R : ℝ} :
    PairUpHyp P (jointProc h) sphFam molFam R (cJ d R) := by
  intro ε hε hε1 δ hδ hδ1 x y hx hy
  rw [cov_sphFam_molFam hH hd hε hδ x y]
  have h1 := potS_mollTest_le_max hd hδ hε y x
  have h3 := abs_le.1 (abs_lrS_le' hd hε hε1 hx)
  have h4 := abs_le.1 (abs_sphA_mollTest_le' hd hδ hδ1 hy)
  have := cMollLog_nonneg d R
  have := cSph_nonneg d
  have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  have := le_abs_self (cPotUp d)
  have := le_abs_self (kappaSphere d)
  unfold cJ
  linarith [h3.1, h4.1]

/-- The mollifier against itself. -/
theorem jointPairUp_mol_mol (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {R : ℝ} :
    PairUpHyp P (jointProc h) molFam molFam R (cJ d R) := by
  intro ε hε hε1 δ hδ hδ1 x y hx hy
  exact (mollPairUpHyp hd (IsNormalizedLGF.isCovField hd hH) R ε hε hε1 δ hδ hδ1 x y hx hy).trans
    (by linarith [le_cJ d R])

end Normalized

/-- The common weight bound. -/
noncomputable def nbJ (d : ℕ) (α R : ℝ) : ℝ := max (nnKBound d α R) (Real.exp (α ^ 2 * (|kappaSphere d| + cL d R)))

theorem sphWGoodWeightHyp (hd : 2 ≤ d) (α R : ℝ) : GoodWeightHyp (sphW d α) (qK α) R (nbJ d α R) := by
  refine ⟨fun ε x => (Real.exp_pos _).le, fun ε _ => ?_, fun ε hε hε1 x hx => ?_, fun x => ?_⟩
  · unfold sphW
    exact (continuous_const.mul (continuous_const.sub (continuous_lrS hd ε))).rexp
  · refine le_trans ?_ (le_max_right _ _)
    unfold sphW
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg α))
    have h3 := abs_le.1 (abs_lrS_le' hd hε hε1 hx)
    linarith [le_abs_self (kappaSphere d), h3.1]
  · have h := ((tendsto_lrS hd x).const_sub (kappaSphere d)).const_mul (α ^ 2)
    have h2 := (Real.continuous_exp.tendsto _).comp h
    unfold qK
    rw [show α ^ 2 * kappaSphere d - α ^ 2 * sphPot d x = α ^ 2 * (kappaSphere d - sphPot d x) by ring]
    exact h2

theorem nnKGoodWeightHyp' (hd : 2 ≤ d) (α R : ℝ) :
    GoodWeightHyp (fun ε (x : Rd d) => nnK α ε x) (qK α) R (nbJ d α R) := by
  have h := nnKGoodWeightHyp (d := d) hd α R
  exact ⟨h.nonneg, h.cont, fun ε hε hε1 x hx => (h.bdd ε hε hε1 x hx).trans (le_max_left _ _), h.lim⟩

end LBMHigherDim
