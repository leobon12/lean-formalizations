import PositiveQMetric.S17.Persistence
import PositiveQMetric.S17.ProfileBounds

/-!
# SV-17.19: perturbing the profile preserves a relaxed strict contract

Lemma 13.26 (first paragraph) with Lemma 13.25, paper p. 75, text lines
3990–4005. If `‖g − f‖∞ ≤ t` and `{g > 0} ⊆ Z`, every weight changes by a
factor in `[e^{-ξt}, e^{ξt}]`. The same finite geometry, charts, bodies and
bracketing then form a certificate for `g` with the rescaled constants
`λ₋e^{-ξt}, λ₊e^{ξt}, B₋e^{-ξt}, B₊e^{ξt}, η₀e^{ξt}`, provided the finitely
many perturbed reserves hold (`PerturbedReserves`). These hold for all small
`t` (`eventually_perturbedReserves`), obtained from the explicit finite
inequalities, not by a supremum over profiles already satisfying the contract.
The original-arm cutoff `T` is fixed before the charts and must already exceed
`e^{ξt} C A / λ₋` (this is the perturbed cutoff reserve).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

namespace WallCertificate

variable {X : Type*} [MetricSpace X] (cert : WallCertificate X)

/-- The finitely many perturbed numerical reserves at profile error `t`. -/
structure PerturbedReserves (t : ℝ) : Prop where
  wall : 2 * cert.A < cert.Bminus * Real.exp (-cert.ξ * t) * cert.aWall
  cutWall : ∀ R s, 2 * cert.A < cert.Bminus * Real.exp (-cert.ξ * t) * cert.cutWallLow R s
  insertion : (2 * (cert.η₀ * Real.exp (cert.ξ * t)) +
      cert.lamPlus * Real.exp (cert.ξ * t) * cert.LT) / cert.cstar < cert.a / 2
  shortcut : ∀ R, 2 * (cert.Bplus * Real.exp (cert.ξ * t)) * cert.δ +
      cert.lamPlus * Real.exp (cert.ξ * t) * (cert.markUpper R + 2 * cert.ηcut) <
      cert.cprime * (cert.lamMinus * Real.exp (-cert.ξ * t)) * cert.cutLow R
  threshold : ∀ R, cert.b < cert.lamMinus * Real.exp (-cert.ξ * t) * cert.cutLow R
  cutoff : cert.C * cert.A / (cert.lamMinus * Real.exp (-cert.ξ * t)) ≤ cert.T

/-- The explicit profile tolerance: the perturbed reserves hold for all small
`t`, provided the cutoff reserve of the certificate is strict. -/
theorem eventually_perturbedReserves (hcut : cert.C * cert.A / cert.lamMinus < cert.T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), cert.PerturbedReserves t := by
  have hcont (k : ℝ) : Continuous (fun t : ℝ => Real.exp (k * t)) := by fun_prop
  have hwall : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * cert.A < cert.Bminus * Real.exp (-cert.ξ * t) * cert.aWall :=
    (continuous_const.mul (hcont _) |>.mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (by simpa using cert.reserve_wall)) |>.mono fun t h => h
  have hcw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R s,
      2 * cert.A < cert.Bminus * Real.exp (-cert.ξ * t) * cert.cutWallLow R s :=
    Filter.eventually_all.mpr fun R => Filter.eventually_all.mpr fun s =>
      (continuous_const.mul (hcont _) |>.mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (by simpa using cert.reserve_cutWall R s))
  have hins : ∀ᶠ t in 𝓝 (0 : ℝ), (2 * (cert.η₀ * Real.exp (cert.ξ * t)) +
      cert.lamPlus * Real.exp (cert.ξ * t) * cert.LT) / cert.cstar < cert.a / 2 := by
    have hc : Continuous (fun t : ℝ => (2 * (cert.η₀ * Real.exp (cert.ξ * t)) +
        cert.lamPlus * Real.exp (cert.ξ * t) * cert.LT) / cert.cstar) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using cert.reserve_insertion))
  have hsh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R, 2 * (cert.Bplus * Real.exp (cert.ξ * t)) * cert.δ +
      cert.lamPlus * Real.exp (cert.ξ * t) * (cert.markUpper R + 2 * cert.ηcut) <
      cert.cprime * (cert.lamMinus * Real.exp (-cert.ξ * t)) * cert.cutLow R := by
    refine Filter.eventually_all.mpr fun R => ?_
    have hl : Continuous (fun t : ℝ => 2 * (cert.Bplus * Real.exp (cert.ξ * t)) * cert.δ +
        cert.lamPlus * Real.exp (cert.ξ * t) * (cert.markUpper R + 2 * cert.ηcut)) := by fun_prop
    have hr : Continuous (fun t : ℝ =>
        cert.cprime * (cert.lamMinus * Real.exp (-cert.ξ * t)) * cert.cutLow R) := by fun_prop
    exact hl.continuousAt.eventually_lt hr.continuousAt (by
      simpa [mul_assoc] using (by linarith [cert.reserve_shortcut R] :
        2 * cert.Bplus * cert.δ + cert.lamPlus * (cert.markUpper R + 2 * cert.ηcut) <
          cert.cprime * cert.lamMinus * cert.cutLow R))
  have hth : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R,
      cert.b < cert.lamMinus * Real.exp (-cert.ξ * t) * cert.cutLow R :=
    Filter.eventually_all.mpr fun R =>
      (continuous_const.mul (hcont _) |>.mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (by simpa using cert.reserve_threshold R))
  have hco : ∀ᶠ t in 𝓝 (0 : ℝ),
      cert.C * cert.A / (cert.lamMinus * Real.exp (-cert.ξ * t)) < cert.T := by
    have hc : ContinuousAt (fun t : ℝ =>
        cert.C * cert.A / (cert.lamMinus * Real.exp (-cert.ξ * t))) 0 := by
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      simpa using cert.lamMinus_pos.ne'
    exact hc.eventually (gt_mem_nhds (by simpa using hcut))
  filter_upwards [hwall, hcw, hins, hsh, hth, hco] with t h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6.le⟩

/-- SV-17.19: the certificate for a perturbed profile `g`, with the same
geometry, charts and routes and the rescaled weight constants. -/
def perturb (g : X → ℝ) (t : ℝ) (hξ : 0 ≤ cert.ξ) (ht : 0 ≤ t)
    (herr : UniformProfileError cert.profile g t) (hgc : Continuous g)
    (hgsupp : ∀ x, x ∉ cert.collector → g x = 0) (hgpos : ∀ x, 0 < g x → x ∈ cert.Z)
    (hres : cert.PerturbedReserves t) : WallCertificate X :=
  { cert with
    profile := g
    lamMinus := cert.lamMinus * Real.exp (-cert.ξ * t)
    lamPlus := cert.lamPlus * Real.exp (cert.ξ * t)
    Bminus := cert.Bminus * Real.exp (-cert.ξ * t)
    Bplus := cert.Bplus * Real.exp (cert.ξ * t)
    η₀ := cert.η₀ * Real.exp (cert.ξ * t)
    lamMinus_pos := mul_pos cert.lamMinus_pos (Real.exp_pos _)
    lamPlus_pos := mul_pos cert.lamPlus_pos (Real.exp_pos _)
    Bminus_pos := mul_pos cert.Bminus_pos (Real.exp_pos _)
    Bplus_nonneg := mul_nonneg cert.Bplus_nonneg (Real.exp_pos _).le
    η₀_nonneg := mul_nonneg cert.η₀_nonneg (Real.exp_pos _).le
    reserve_wall := hres.wall
    reserve_cutWall := hres.cutWall
    reserve_insertion := hres.insertion
    reserve_shortcut := hres.shortcut
    reserve_threshold := hres.threshold
    reserve_cutoff := hres.cutoff
    weight_lower := fun x => by
      have h := (profileWeight_bounds hξ herr x).1
      have := mul_le_mul_of_nonneg_left (cert.weight_lower x) (Real.exp_pos (-cert.ξ * t)).le
      nlinarith [Real.exp_pos (-cert.ξ * t)]
    weight_upper := fun x => by
      have h := (profileWeight_bounds hξ herr x).2
      have := mul_le_mul_of_nonneg_left (cert.weight_upper x) (Real.exp_pos (cert.ξ * t)).le
      nlinarith [Real.exp_pos (cert.ξ * t)]
    weight_tube := fun x hx => by
      have h := (profileWeight_bounds hξ herr x).2
      have := mul_le_mul_of_nonneg_left (cert.weight_tube x hx) (Real.exp_pos (cert.ξ * t)).le
      nlinarith [Real.exp_pos (cert.ξ * t)]
    profile_continuous := hgc
    profile_support := hgsupp
    carrier_pos := hgpos
    wall_weight := fun x hx hh hl hu => by
      have h := (profileWeight_bounds hξ herr x).1
      have := mul_le_mul_of_nonneg_left (cert.wall_weight x hx hh hl hu)
        (Real.exp_pos (-cert.ξ * t)).le
      nlinarith [Real.exp_pos (-cert.ξ * t)]
    cutWall_weight := fun R s x hx hh hl hu => by
      have h := (profileWeight_bounds hξ herr x).1
      have := mul_le_mul_of_nonneg_left (cert.cutWall_weight R s x hx hh hl hu)
        (Real.exp_pos (-cert.ξ * t)).le
      nlinarith [Real.exp_pos (-cert.ξ * t)] }

/-- Weighted path costs for the perturbed weight are at most `e^{ξt}` times
the original ones. -/
theorem pathWeightedLength_perturb_le {Y : Type*} [PseudoEMetricSpace Y] (v : Y → X)
    {f g : X → ℝ} {ξ t : ℝ} (hξ : 0 ≤ ξ) (herr : UniformProfileError f g t)
    {y z : Y} (γ : Path y z) :
    HigherDimLQGMetric.pathWeightedLength ((fun x => Real.exp (-ξ * g x)) ∘ v) γ ≤
      ENNReal.ofReal (Real.exp (ξ * t)) *
        HigherDimLQGMetric.pathWeightedLength ((fun x => Real.exp (-ξ * f x)) ∘ v) γ := by
  unfold HigherDimLQGMetric.pathWeightedLength
  rw [← SupercriticalConformalCovariance.BiLip.weightedLength_const_mul _ _ _ _ (Real.exp_pos _)]
  exact HigherDimLQGMetric.weightedLength_mono_weight fun s _ =>
    (profileWeight_bounds hξ herr (v (γ.extend s))).2

/-- SV-17.19: validity transfers verbatim to the perturbed certificate; only
the insertion weighted costs change, by at most the factor `e^{ξt}`. -/
theorem valid_perturb (g : X → ℝ) (t : ℝ) (hξ : 0 ≤ cert.ξ) (ht : 0 ≤ t)
    (herr : UniformProfileError cert.profile g t) (hgc : Continuous g)
    (hgsupp : ∀ x, x ∉ cert.collector → g x = 0) (hgpos : ∀ x, 0 < g x → x ∈ cert.Z)
    (hres : cert.PerturbedReserves t) {D E : LSCMetric X} {eligible : Set (X × X)}
    (hv : cert.Valid D E eligible) :
    (cert.perturb g t hξ ht herr hgc hgsupp hgpos hres).Valid D E eligible := by
  refine ⟨hv.comparable, hv.outerLower, hv.cutWallLower, hv.cutLower, hv.leafChart, hv.cutChart,
    hv.stubRoute, hv.networkRoute, hv.cutMiddleRoute, fun x y hxy => ?_⟩
  obtain ⟨p, q, left, right, tree, hlf, hrf, htree, hlc, hrc, htube, hlU, hrU, htU⟩ :=
    hv.insertionRoute x y hxy
  refine ⟨p, q, left, right, tree, hlf, hrf, htree, ?_, ?_, htube, hlU, hrU, htU⟩
  · refine (pathWeightedLength_perturb_le E.toExtMetric.val hξ herr left).trans ?_
    change _ ≤ ENNReal.ofReal (cert.η₀ * Real.exp (cert.ξ * t))
    rw [mul_comm cert.η₀, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' le_rfl hlc
  · refine (pathWeightedLength_perturb_le E.toExtMetric.val hξ herr right).trans ?_
    change _ ≤ ENNReal.ofReal (cert.η₀ * Real.exp (cert.ξ * t))
    rw [mul_comm cert.η₀, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' le_rfl hrc

/-- SV-17.19 (`strictCertificate_stable_profile`): a valid certificate for `f`
and a profile `g` with `‖g − f‖∞ ≤ t`, `{g > 0} ⊆ Z`, `g = 0` off the
collector, and the perturbed reserves give the relaxed signed contract for
`g`, with the same finite charts, bodies and bracketing. -/
theorem strictCertificate_stable_profile [T2Space X] (g : X → ℝ) (t : ℝ) (hξ : 0 ≤ cert.ξ)
    (ht : 0 ≤ t) (herr : UniformProfileError cert.profile g t) (hgc : Continuous g)
    (hgsupp : ∀ x, x ∉ cert.collector → g x = 0) (hgpos : ∀ x, 0 < g x → x ∈ cert.Z)
    (hres : cert.PerturbedReserves t) {D E : LSCMetric X} {eligible : Set (X × X)}
    (hv : cert.Valid D E eligible) :
    SignedLocalContract D.toExtMetric E.toExtMetric cert.ξ g cert.collector cert.W
      cert.U cert.Ui cert.A cert.b cert.c1 cert.a cert.ε₀ cert.rRest cert.buffers eligible :=
  (cert.perturb g t hξ ht herr hgc hgsupp hgpos hres).signedContract D E eligible
    (cert.valid_perturb g t hξ ht herr hgc hgsupp hgpos hres hv)

end WallCertificate

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.WallCertificate.eventually_perturbedReserves
#print axioms PositiveQMetric.S17.WallCertificate.pathWeightedLength_perturb_le
#print axioms PositiveQMetric.S17.WallCertificate.valid_perturb
#print axioms PositiveQMetric.S17.WallCertificate.strictCertificate_stable_profile
