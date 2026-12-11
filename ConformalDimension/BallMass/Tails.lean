import ConformalDimension.BallMass.Grid
import ConformalDimension.Inputs.MetricTails
import ConformalDimension.Chaos.Facts
import ConformalDimension.Chaos.SphereGrid
import HigherDimLQGMetric.Sharp.ShellScaling
import HigherDimLQGMetric.Config.Geometry
import LBMHigherDim.GMC.Moments.PointBound

/-!
# One-point tails for Proposition 6.2 (packet PC3; blueprint C §C.6.2.1, dyadic form)

For a grid mark `(w, r)` the multiscale chaining lemma of HigherDimLQGMetric (`internalDiam_le_of_multiscale`) uses
the crossing cost `D(∂B(w, r/8), ∂B(w, r); A(w, r/16, 2r))` and the connection cost `aroundDist(D, w, 3r/16, 3r/8)`.

* `MetricTails.shell_cross_tail`, `MetricTails.shell_around_tail`: both costs have superpolynomial upper tails at the
  scale of the normalizer `𝔰_r(w) = r^{ξQ} e^{ξ h_r(w)}`, uniformly in `w`, `r` and the field (from `MetricTails`, i.e.
  P-TAILS, every `d ≥ 2`; the same argument as HDM's `w3_across_upper_superpoly` for `d ≥ 3`).
* `mass_tail`: for a normalized LGF, the rescaled chaos mass `canonGMC γ (h̄^{r,w})(B(0,1))` (which equals
  `r^{-γQ} e^{-γ h̄_r(w)} µ(B(w, r))` by exact scaling) has `P(· < t) ≤ K t^β` for every `β > 0`, uniformly in `r, w`
  (Markov, the law invariance `lintegral_canonGMC_simNorm` and the negative moments `chaos_negMoment`).
* `deficit_tail`: the Gaussian tail `P(h̄_{2^{-m}}(w) > a m log 2) ≤ 2 e^{a²C_R/2} (2^{-a²/2})^m` (`‖w‖ ≤ R`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open LBMHigherDim (canonGMC simNorm)

namespace ConformalDimension.BallMass

variable {d : ℕ}

/-- Spheres of positive radius are nontrivial in dimension `d ≥ 1`. -/
theorem sphere_nontrivial (hd : 0 < d) {r : ℝ} (hr : 0 < r) : (Metric.sphere (0 : Rd d) r).Nontrivial := by
  let i : Fin d := ⟨0, hd⟩
  let u : Rd d := EuclideanSpace.single i (1 : ℝ)
  let x : Rd d := r • u
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hnorm : ‖x‖ = r := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  have hx : x ∈ Metric.sphere (0 : Rd d) r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm
  have hneg : -x ∈ Metric.sphere (0 : Rd d) r := by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using hnorm
  refine ⟨x, hx, -x, hneg, ?_⟩
  intro he
  have h2 : (2 : ℝ) • x = 0 := by
    calc (2 : ℝ) • x = x + x := by norm_num [two_smul]
      _ = 0 := (congrArg (fun y : Rd d => x + y) he).trans (add_neg_cancel x)
  have hn : 2 * ‖x‖ = 0 := by
    have heq := congrArg norm h2
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_zero] using heq
  linarith

/-- **Crossing cost tail** (the across cost of the multiscale lemma), every `d ≥ 2`. -/
theorem MetricTails.shell_cross_tail {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hT : MetricTails d ξ Q D)
    (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ A : ℝ, 1 ≤ A →
      P {ω | ENNReal.ofReal (A * sNorm ξ Q (h ω) r z) <
        setDistIn (D (h ω)) (ann z (r / 16) (2 * r)) (Metric.sphere z (r / 8)) (Metric.sphere z r)} ≤
        ENNReal.ofReal (C * A ^ (-p)) := by
  let V : Set (Rd d) := ann 0 (1 / 16) 2
  let S₁ : Set (Rd d) := Metric.sphere 0 (1 / 8)
  let S₂ : Set (Rd d) := Metric.sphere 0 1
  have hrank : 1 < Module.rank ℝ (Rd d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d by omega)
  have hS₁V : S₁ ⊆ V := by
    intro x hx
    have he : ‖x‖ = (1 : ℝ) / 8 := by simpa only [S₁, Metric.mem_sphere, dist_zero_right] using hx
    change x ∈ V
    dsimp [V, ann]
    simp only [sub_zero]
    rw [he]
    norm_num
  have hS₂V : S₂ ⊆ V := by
    intro x hx
    have he : ‖x‖ = (1 : ℝ) := by simpa only [S₂, Metric.mem_sphere, dist_zero_right] using hx
    change x ∈ V
    dsimp [V, ann]
    simp only [sub_zero]
    rw [he]
    norm_num
  obtain ⟨C, hC⟩ := hT.cross_upper V S₁ S₂ (isOpen_ann _ _ _)
    (config_isConnected_ann hd 0 (by norm_num) (by norm_num))
    (isCompact_sphere _ _) (isConnected_sphere hrank 0 (by norm_num))
    (sphere_nontrivial (by omega) (by norm_num))
    (isCompact_sphere _ _) (isConnected_sphere hrank 0 (by norm_num))
    (sphere_nontrivial (by omega) (by norm_num)) hS₁V hS₂V p hp
  refine ⟨C, ?_⟩
  intro Ω _ P _ h hh r hr z A hA
  have hV : affineSet r z V = ann z (r / 16) (2 * r) := by
    unfold V affineSet
    rw [show (fun x : Rd d => z + r • x) = (fun x => r • x + z) by funext x; abel]
    rw [image_ann_affine hr z]
    rw [show r * ((1 : ℝ) / 16) = r / 16 by ring, mul_comm r 2]
  have hS₁ : affineSet r z S₁ = Metric.sphere z (r / 8) := by
    unfold S₁ affineSet
    rw [show (fun x : Rd d => z + r • x) = (fun x => r • x + z) by funext x; abel]
    rw [image_sphere_affine hr z]
    rw [show r * ((1 : ℝ) / 8) = r / 8 by ring]
  have hS₂ : affineSet r z S₂ = Metric.sphere z r := by
    unfold S₂ affineSet
    rw [show (fun x : Rd d => z + r • x) = (fun x => r • x + z) by funext x; abel]
    simpa only [mul_one] using image_sphere_affine hr z 1
  simpa only [hV, hS₁, hS₂] using hC P h hh r hr z A hA

/-- **Connection cost tail** (the around cost of the multiscale lemma), every `d ≥ 2`. -/
theorem MetricTails.shell_around_tail {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hT : MetricTails d ξ Q D)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P → ∀ r : ℝ, 0 < r → ∀ z : Rd d, ∀ A : ℝ, 1 ≤ A →
      P {ω | ENNReal.ofReal (A * sNorm ξ Q (h ω) r z) < aroundDist (D (h ω)) z (3 * r / 16) (3 * r / 8)} ≤
        ENNReal.ofReal (C * A ^ (-p)) := by
  obtain ⟨C, hC⟩ := hT.around_upper (3 / 16) (3 / 8) (by norm_num) (by norm_num) p hp
  refine ⟨C, fun P _ h hh r hr z A hA => ?_⟩
  have h1 := hC P h hh r hr z A hA
  rw [show (3 / 16 : ℝ) * r = 3 * r / 16 by ring, show (3 / 8 : ℝ) * r = 3 * r / 8 by ring] at h1
  exact h1

/-- **Mass tail**: for a normalized LGF and `β > 0`, `P(canonGMC γ (h̄^{s,w})(B(0,1)) < t) ≤ K t^β` uniformly in
`s > 0`, `w` and `t > 0` (`h̄^{s,w} = simNorm s id w h̄`). -/
theorem mass_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → ∀ w : Rd d, ∀ t : ℝ, 0 < t →
      P {ω | canonGMC γ (simNorm s (LinearIsometryEquiv.refl ℝ (Rd d)) w (h ω)) (ball 0 1) < ENNReal.ofReal t} ≤
        ENNReal.ofReal (K * t ^ β) := by
  set F : Measure (Rd d) → ℝ≥0∞ := fun μ => μ (ball 0 1) ^ (-β) with hFdef
  have hF : Measurable F := (Measure.measurable_coe measurableSet_ball).pow_const _
  set I : ℝ≥0∞ := ∫⁻ ω, F (canonGMC γ (h ω)) ∂P with hIdef
  have hI : I < ⊤ := Chaos.chaos_negMoment hd hγ hγ2 hh isOpen_ball ⟨0, mem_ball_self one_pos⟩ hβ
  refine ⟨I.toReal, ENNReal.toReal_nonneg, fun s hs w t ht => ?_⟩
  set Y : Ω → ℝ≥0∞ := fun ω =>
    canonGMC γ (simNorm s (LinearIsometryEquiv.refl ℝ (Rd d)) w (h ω)) (ball 0 1) with hY
  have hYm : Measurable fun ω => F (canonGMC γ (simNorm s (LinearIsometryEquiv.refl ℝ (Rd d)) w (h ω))) :=
    hF.comp ((LBMHigherDim.measurable_canonGMC' γ).comp
      ((LBMHigherDim.measurable_simNorm s _ w).comp hh.1.measurable))
  have hlaw := LBMHigherDim.lintegral_canonGMC_simNorm hd hh γ hs (LinearIsometryEquiv.refl ℝ (Rd d)) w hF
  have htpos : (0 : ℝ≥0∞) < ENNReal.ofReal t ^ (-β) := by
    rw [ENNReal.ofReal_rpow_of_pos ht]; exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)
  have htfin : ENNReal.ofReal t ^ (-β) ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos ht]; exact ENNReal.ofReal_ne_top
  have hsub : {ω | Y ω < ENNReal.ofReal t} ⊆
      {ω | ENNReal.ofReal t ^ (-β) ≤ F (canonGMC γ (simNorm s (LinearIsometryEquiv.refl ℝ (Rd d)) w (h ω)))} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    simp only [hFdef, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hω.le hβ.le)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hYm.aemeasurable htpos.ne' htfin).trans ?_)
  rw [hlaw, ← hIdef, ← ENNReal.ofReal_toReal hI.ne, ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht _), Real.rpow_neg ht.le, div_inv_eq_mul,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- `0 < C_R` (the constant of the sphere-average variance bound). -/
theorem sphVarConst_pos {R : ℝ} (hR : 0 ≤ R) : 0 < Chaos.sphVarConst d R := by
  have : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  unfold Chaos.sphVarConst; positivity

/-- **Gaussian deficit tail at dyadic radii**: for a normalized LGF, `a ≥ 0`, `‖w‖ ≤ R`:
`P(h̄_{2^{-m}}(w) > a m log 2) ≤ 2 e^{a² C_R/2} (e^{-(a²/2) log 2})^m`. -/
theorem deficit_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (m : ℕ) {w : Rd d}
    (hw : ‖w‖ ≤ R) :
    P {ω | a * (m * Real.log 2) < sphereAvg (h ω) (sc m) w} ≤
      ENNReal.ofReal (2 * Real.exp (a ^ 2 * Chaos.sphVarConst d R / 2) *
        Real.exp (-(a ^ 2 / 2 * Real.log 2)) ^ m) := by
  set C : ℝ := Chaos.sphVarConst d R with hC
  have hC0 : 0 < C := sphVarConst_pos hR
  set n : ℝ := m * Real.log 2 with hn
  have hn0 : 0 ≤ n := mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by norm_num))
  have hvar := Chaos.variance_sphereAvg_le hd hh (sc_pos m) (sc_le_one m) hw
  rw [log_sc, neg_neg] at hvar
  have hlaw := Chaos.hasLaw_sphereAvg hd hh (sc_pos m) w
  have hV : (0 : ℝ) < n + C := by linarith
  have htail := LQGMetric.DZZ.tail_abs_le_of_hasLaw_le hlaw hV
    ((Real.coe_toNNReal _ (variance_nonneg _ _)).trans_le hvar) (by positivity : 0 ≤ a * n)
  have hsub : {ω | a * n < sphereAvg (h ω) (sc m) w} ⊆ {ω | a * n ≤ |sphereAvg (h ω) (sc m) w|} :=
    fun ω hω => show a * n ≤ |sphereAvg (h ω) (sc m) w| from (show a * n < _ from hω).le.trans (le_abs_self _)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
  have e : Real.exp (-(a ^ 2 / 2 * Real.log 2)) ^ m = Real.exp (-(a ^ 2 / 2 * n)) := by
    rw [← Real.exp_nat_mul, hn]; ring_nf
  rw [e, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  rw [neg_div, neg_le, le_div_iff₀ (by positivity)]
  have : (-(a ^ 2 * C / 2 + -(a ^ 2 / 2 * n))) * (2 * (n + C)) = a ^ 2 * (n ^ 2 - C ^ 2) := by ring
  nlinarith [sq_nonneg (a * C)]

end ConformalDimension.BallMass
