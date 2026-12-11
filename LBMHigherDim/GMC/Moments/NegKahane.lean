import LBMHigherDim.GMC.Moments.Smoothing
import LBMHigherDim.GMC.Moments.Gamma
import LBMHigherDim.GMC.Moments.Juxtapose
import LBMHigherDim.GMC.Moments.Limit
import LBMHigherDim.GMC.Moments.Cubes

/-!
# Kahane for Laplace transforms on several pieces with independent copies (blueprint L1B, Lemma L1B.2)

For a log-correlated family `X_ε` (`IsLogCorrFamily P X C β`), `m` pieces `B(z_i, r)` (`‖z_i‖ ≤ R`, pairwise
`‖z_i − z_j‖ ≥ 3r`), a bump `ψ₀ ≥ 0` carried by `B̄(0,1)` and `ψ_i = ψ₀((· − z_i)/r)`, the regularized masses
`M_ε(ψ) = ∫ ψ ε^{β/2} e^{X_ε} dx` (`regMass`) satisfy, for `0 < ε ≤ r ≤ 1` and `s ≥ 0`,
`E exp(−s Σ_i M_ε(ψ_i)) ≤ E exp(−s κ r^d e^{G − c/2} Σ_i M^{(i)}_{ε/r}(ψ₀))`,
where `M^{(i)}` are built from `m` independent copies of `X_{ε/r}`, `G ~ N(0, c)` is independent,
`c = β log(1/r) + c₀` and `κ = e^{−c₁}` (`c₀`, `c₁` depend only on `R`). This is `integral_exp_neg_chaosMass_le`
(MOM) on the parameter space `ℕ × ℝ^d`, with the reference measure `ψ₀(u) r^d ε^{β/2} e^{C_ε(x,x)/2} du` on each piece.

Main result: `IsLogCorrFamily.integral_exp_neg_regMass_pieces_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The regularized mass `M_ε(ψ)(ω) = ∫⁻ ψ ε^{β/2} e^{X_ε(ω)} dx`. -/
noncomputable def regMass (X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (β ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ψ x * (ε ^ (β / 2) * Real.exp (X ε ω x)))

/-- The piece functions `ψ₀((x − z)/r)`. -/
noncomputable def pieceFun (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ψ₀ (r⁻¹ • (x - z))

theorem pieceFun_affMap (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin d)) : pieceFun ψ₀ z r (affMap z r u) = ψ₀ u := by
  unfold pieceFun affMap
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The index map `ℕ → Fin m`, `n ↦ n mod m`. -/
def pieceIdx (m : ℕ) [NeZero m] (n : ℕ) : Fin m := ⟨n % m, Nat.mod_lt _ (NeZero.pos m)⟩

theorem pieceIdx_val {m : ℕ} [NeZero m] (i : Fin m) : pieceIdx m i = i := by
  ext; simp [pieceIdx, Nat.mod_eq_of_lt i.2]

theorem measurable_regMass {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {β ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Measurable ψ) (hX : Measurable (Function.uncurry (X ε))) :
    Measurable (regMass X β ε ψ) := by
  have h : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (ψ p.2 * (ε ^ (β / 2) * Real.exp (X ε p.1 p.2))) :=
    ENNReal.measurable_ofReal.comp ((hψ.comp measurable_snd).mul (measurable_const.mul (Real.measurable_exp.comp hX)))
  exact h.lintegral_prod_right'

omit [MeasurableSpace Ω] in
/-- For `ψ ≥ 0`, the Bochner mass of `IsGMCLimitOf` is the real part of `regMass`. -/
theorem integral_eq_toReal_regMass {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {β ε : ℝ} (hε : 0 ≤ ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Measurable ψ) (hψ0 : ∀ x, 0 ≤ ψ x) {ω : Ω}
    (hXm : Measurable (X ε ω)) :
    ∫ x, ψ x * (ε ^ (β / 2) * Real.exp (X ε ω x)) = (regMass X β ε ψ ω).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => mul_nonneg (hψ0 x)
    (mul_nonneg (Real.rpow_nonneg hε _) (Real.exp_pos _).le))
    (hψ.mul (measurable_const.mul (Real.measurable_exp.comp hXm))).aestronglyMeasurable]
  rfl

/-! ### The reference measure of one piece -/

/-- The reference measure of the piece `(z, r)` in the `u`-coordinates `x = z + r u`:
`ψ₀(u) r^d ε^{β/2} e^{C_ε(x,x)/2} du`. -/
noncomputable def pieceRef (C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (β ε r : ℝ)
    (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun u =>
    ENNReal.ofReal (ψ₀ u * (r ^ d * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2))))

section PieceRef

variable {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {β ε r : ℝ}
  {ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem isFiniteMeasure_pieceRef (hψ : Continuous ψ₀) (hψc : HasCompactSupport ψ₀)
    (hC : Continuous (Function.uncurry (C ε))) (z : EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure (pieceRef C β ε r ψ₀ z) := by
  have hF : Continuous fun u => ψ₀ u * (r ^ d * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2))) :=
    hψ.mul (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      ((hC.comp ((continuous_affMap z r).prodMk (continuous_affMap z r))).div_const 2))))
  have hFc : HasCompactSupport fun u =>
      ψ₀ u * (r ^ d * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2))) := hψc.mul_right
  refine ⟨?_⟩
  rw [pieceRef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hF.integrable_of_hasCompactSupport hFc).lintegral_lt_top

theorem pieceRef_compl_closedBall (hψs : ∀ u, ψ₀ u ≠ 0 → ‖u‖ ≤ 1) (z : EuclideanSpace ℝ (Fin d)) :
    pieceRef C β ε r ψ₀ z (closedBall 0 1)ᶜ = 0 := by
  rw [pieceRef, withDensity_apply _ isClosed_closedBall.measurableSet.compl]
  have h0 : ∀ u ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, ENNReal.ofReal
      (ψ₀ u * (r ^ d * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2)))) = 0 := by
    intro u hu
    have hu' : 1 < ‖u‖ := by simpa using hu
    have : ψ₀ u = 0 := by
      by_contra hne
      exact absurd (hψs u hne) (not_le.2 hu')
    rw [this, zero_mul, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl h0, lintegral_zero]

/-- **The `X`-side mass of one piece** is the regularized mass of `ψ₀((· − z)/r)`. -/
theorem lintegral_pieceRef_wick (hψm : Measurable ψ₀) (hψ0 : ∀ u, 0 ≤ ψ₀ u) (hε : 0 ≤ ε) (hr : 0 < r)
    (hCm : Measurable fun x => C ε x x) (z : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx : Measurable x) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (x (affMap z r u) - C ε (affMap z r u) (affMap z r u) / 2))
        ∂(pieceRef C β ε r ψ₀ z) =
      ∫⁻ y, ENNReal.ofReal (pieceFun ψ₀ z r y * (ε ^ (β / 2) * Real.exp (x y))) := by
  have ham := measurable_affMap z r
  have hdens : Measurable fun u => ENNReal.ofReal
      (ψ₀ u * (r ^ d * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2)))) := by
    refine ENNReal.measurable_ofReal.comp (hψm.mul (measurable_const.mul (measurable_const.mul ?_)))
    exact Real.measurable_exp.comp ((hCm.comp ham).div_const 2)
  have hg : Measurable fun u => ENNReal.ofReal
      (Real.exp (x (affMap z r u) - C ε (affMap z r u) (affMap z r u) / 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hx.comp ham).sub ((hCm.comp ham).div_const 2)))
  rw [pieceRef, lintegral_withDensity_eq_lintegral_mul _ hdens hg]
  have hF : Measurable fun y => ENNReal.ofReal (pieceFun ψ₀ z r y * (ε ^ (β / 2) * Real.exp (x y))) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ (measurable_const.mul (Real.measurable_exp.comp hx)))
    exact hψm.comp ((measurable_id.sub_const z).const_smul r⁻¹)
  have hFa : Measurable fun u =>
      ENNReal.ofReal (pieceFun ψ₀ z r (affMap z r u) * (ε ^ (β / 2) * Real.exp (x (affMap z r u)))) := hF.comp ham
  rw [lintegral_comp_affMap z hr hF, ← lintegral_const_mul _ hFa]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply, pieceFun_affMap ψ₀ z hr u]
  rw [← ENNReal.ofReal_mul (mul_nonneg (hψ0 u) (by positivity)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : Real.exp (C ε (affMap z r u) (affMap z r u) / 2) *
      Real.exp (x (affMap z r u) - C ε (affMap z r u) (affMap z r u) / 2) = Real.exp (x (affMap z r u)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ψ₀ u * (r ^ d * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2))) *
        Real.exp (x (affMap z r u) - C ε (affMap z r u) (affMap z r u) / 2)
      = r ^ d * (ψ₀ u * (ε ^ (β / 2) * (Real.exp (C ε (affMap z r u) (affMap z r u) / 2) *
        Real.exp (x (affMap z r u) - C ε (affMap z r u) (affMap z r u) / 2)))) := by ring
    _ = r ^ d * (ψ₀ u * (ε ^ (β / 2) * Real.exp (x (affMap z r u)))) := by rw [e]

/-- **The comparison-side mass of one piece, from below**: if the weight satisfies
`κ ε'^{β/2} ≤ ε^{β/2} e^{C_ε(x,x)/2} e^{−C'(u,u)/2}` on `B̄(0,1)`, then
`κ r^d ∫ ψ₀ ε'^{β/2} e^{x'} ≤ ∫ e^{x' − C'/2} d(pieceRef)`. -/
theorem le_lintegral_pieceRef_wick (hψm : Measurable ψ₀) (hψ0 : ∀ u, 0 ≤ ψ₀ u)
    (hψs : ∀ u, ψ₀ u ≠ 0 → ‖u‖ ≤ 1) (hε : 0 ≤ ε) (hr : 0 < r) (hCm : Measurable fun x => C ε x x)
    (z : EuclideanSpace ℝ (Fin d)) {x' : EuclideanSpace ℝ (Fin d) → ℝ} (hx' : Measurable x')
    {C' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hC'm : Measurable fun u => C' u u)
    {κ ε' : ℝ} (hκ : 0 ≤ κ)
    (hw : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → κ * ε' ^ (β / 2) ≤
      ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2) * Real.exp (-(C' u u / 2))) :
    ENNReal.ofReal (κ * r ^ d) * ∫⁻ u, ENNReal.ofReal (ψ₀ u * (ε' ^ (β / 2) * Real.exp (x' u))) ≤
      ∫⁻ u, ENNReal.ofReal (Real.exp (x' u - C' u u / 2)) ∂(pieceRef C β ε r ψ₀ z) := by
  have ham := measurable_affMap z r
  have hdens : Measurable fun u => ENNReal.ofReal
      (ψ₀ u * (r ^ d * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2)))) := by
    refine ENNReal.measurable_ofReal.comp (hψm.mul (measurable_const.mul (measurable_const.mul ?_)))
    exact Real.measurable_exp.comp ((hCm.comp ham).div_const 2)
  have hg : Measurable fun u => ENNReal.ofReal (Real.exp (x' u - C' u u / 2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hx'.sub (hC'm.div_const 2)))
  have hF : Measurable fun u => ENNReal.ofReal (ψ₀ u * (ε' ^ (β / 2) * Real.exp (x' u))) :=
    ENNReal.measurable_ofReal.comp (hψm.mul (measurable_const.mul (Real.measurable_exp.comp hx')))
  rw [pieceRef, lintegral_withDensity_eq_lintegral_mul _ hdens hg, ← lintegral_const_mul _ hF]
  refine lintegral_mono fun u => ?_
  simp only [Pi.mul_apply]
  have hr' : 0 ≤ r ^ d := by positivity
  rw [← ENNReal.ofReal_mul (mul_nonneg hκ hr'), ← ENNReal.ofReal_mul (mul_nonneg (hψ0 u)
    (mul_nonneg hr' (mul_nonneg (Real.rpow_nonneg hε _) (Real.exp_pos _).le)))]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h0 : ψ₀ u = 0
  · rw [h0]; simp
  have hu := hψs u h0
  have e : Real.exp (x' u - C' u u / 2) = Real.exp (x' u) * Real.exp (-(C' u u / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (hw u hu)
    (mul_nonneg (mul_nonneg (hψ0 u) hr') (Real.exp_pos (x' u)).le)
  calc κ * r ^ d * (ψ₀ u * (ε' ^ (β / 2) * Real.exp (x' u)))
      = ψ₀ u * r ^ d * Real.exp (x' u) * (κ * ε' ^ (β / 2)) := by ring
    _ ≤ ψ₀ u * r ^ d * Real.exp (x' u) * (ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2) *
        Real.exp (-(C' u u / 2))) := h1
    _ = _ := by ring

end PieceRef

/-! ### The weight comparison from the log-correlation -/

section LogCorr

variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ}

/-- `e^{−c} (ε/r)^{β/2} ≤ ε^{β/2} e^{C_ε(x,x)/2} e^{−C_{ε/r}(u,u)/2}` for `x = z + r u`, `‖z‖ ≤ R`, `‖u‖ ≤ 1`,
`0 < ε ≤ r ≤ 1` (from the two-sided log bound on the diagonal). -/
theorem IsLogCorrFamily.weight_ge (hX : IsLogCorrFamily P X C β) (R : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → ∀ ε, 0 < ε → ε ≤ r →
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
        Real.exp (-c) * (ε / r) ^ (β / 2) ≤
          ε ^ (β / 2) * Real.exp (C ε (affMap z r u) (affMap z r u) / 2) * Real.exp (-(C (ε / r) u u / 2)) := by
  obtain ⟨c, hc, hb⟩ := hX.logBound (|R| + 1)
  refine ⟨c, hc, fun z hz r hr hr1 ε hε hεr u hu => ?_⟩
  have hε1 : ε ≤ 1 := hεr.trans hr1
  have hεr0 : 0 < ε / r := div_pos hε hr
  have hεr1 : ε / r ≤ 1 := (div_le_one hr).2 hεr
  have hx : ‖affMap z r u‖ ≤ |R| + 1 := by
    unfold affMap
    calc ‖z + r • u‖ ≤ ‖z‖ + ‖r • u‖ := norm_add_le _ _
      _ = ‖z‖ + r * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ ≤ |R| + 1 * 1 := add_le_add (hz.trans (le_abs_self R)) (mul_le_mul hr1 hu (norm_nonneg _) zero_le_one)
      _ = |R| + 1 := by ring
  have hu' : ‖u‖ ≤ |R| + 1 := hu.trans (by linarith [abs_nonneg R])
  have h1 := abs_le.1 (hb ε hε hε1 _ _ hx hx)
  have h2 := abs_le.1 (hb (ε / r) hεr0 hεr1 u u hu' hu')
  simp only [sub_self, norm_zero, max_eq_left hε.le, max_eq_left hεr0.le] at h1 h2
  have hl1 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hl2 : Real.log (1 / (ε / r)) = Real.log r - Real.log ε := by
    rw [one_div, Real.log_inv, Real.log_div hε.ne' hr.ne']; ring
  rw [hl1] at h1
  rw [hl2] at h2
  rw [Real.rpow_def_of_pos hε, Real.rpow_def_of_pos hεr0, Real.log_div hε.ne' hr.ne', ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hβ := hX.nonneg
  nlinarith

end LogCorr

/-! ### Lemma L1B.2 in Laplace form, `m` pieces -/

section Pieces

variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ}

/-- **Lemma L1B.2 (Laplace form) for `m` pieces with independent copies** (blueprint L1B, Lemma L1B.2 (a) with
Lemma L1B.1): for pieces `B(z_i, r)`, `‖z_i‖ ≤ R`, pairwise `‖z_i − z_j‖ ≥ 3r`, a bump `ψ₀ ≥ 0` carried by `B̄(0,1)`,
`0 < ε ≤ r ≤ 1`, `s ≥ 0`, and `v = β log(1/r) + c₀`:
`E exp(−s Σ_i M_ε(ψ₀((·−z_i)/r))) ≤ E exp(−s κ r^d e^{G − v/2} Σ_i M^{(i)}_{ε/r}(ψ₀))`, `G ~ N(0, v)`, the `M^{(i)}`
built from `m` independent copies (`Measure.pi`). The constants `c₀ ≥ 0`, `κ > 0` depend only on `R`. -/
theorem IsLogCorrFamily.integral_exp_neg_regMass_pieces_le (hX : IsLogCorrFamily P X C β) (R : ℝ) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (m : ℕ) [NeZero m] (z : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖z i‖ ≤ R) → ∀ r, 0 < r → r ≤ 1 → (∀ i j, i ≠ j → 3 * r ≤ ‖z i - z j‖) →
      ∀ ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous ψ₀ → HasCompactSupport ψ₀ → (∀ u, 0 ≤ ψ₀ u) →
      (∀ u, ψ₀ u ≠ 0 → ‖u‖ ≤ 1) → ∀ ε, 0 < ε → ε ≤ r → ∀ s, 0 ≤ s →
      ∀ v : ℝ≥0, (v : ℝ) = β * Real.log (1 / r) + c₀ →
        ∫ ω, Real.exp (-(s * ∑ i, (regMass X β ε (pieceFun ψ₀ (z i) r) ω).toReal)) ∂P ≤
          ∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) *
            ∑ i, (regMass X β (ε / r) ψ₀ (p.1 i)).toReal)))
            ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) := by
  classical
  obtain ⟨c₁, hc₁, hcov₁⟩ := hX.cov_affMap_le R 1
  obtain ⟨c₂, hc₂, hlog₂⟩ := hX.logBound (R + 1)
  obtain ⟨c₃, hc₃, hw⟩ := hX.weight_ge R
  refine ⟨c₁ + c₂, Real.exp (-c₃), by positivity, Real.exp_pos _,
    fun m _ z hz r hr hr1 hsep ψ₀ hψ hψc hψ0 hψs ε hε hεr s hs v hv => ?_⟩
  have hε1 : ε ≤ 1 := hεr.trans hr1
  have hεr0 : 0 < ε / r := div_pos hε hr
  have hεr1 : ε / r ≤ 1 := (div_le_one hr).2 hεr
  have hP := (hX.field ε hε hε1).isProbabilityMeasure
  have hCm : Measurable fun x => C ε x x :=
    ((hX.cont ε hε hε1).comp (continuous_id.prodMk continuous_id)).measurable
  have hC'm : Measurable fun x => C (ε / r) x x :=
    ((hX.cont (ε / r) hεr0 hεr1).comp (continuous_id.prodMk continuous_id)).measurable
  have hXm : ∀ ε', 0 < ε' → ε' ≤ 1 → ∀ ω, Measurable (X ε' ω) := fun ε' h0 h1 ω =>
    (hX.field ε' h0 h1).measurable.comp (measurable_const.prodMk measurable_id)
  -- the two fields on `ℕ × ℝ^d`
  have hfX : Continuous fun p : ℕ × EuclideanSpace ℝ (Fin d) => affMap (z (pieceIdx m p.1)) r p.2 :=
    continuous_prod_of_discrete_left.2 fun n => (continuous_affMap (z (pieceIdx m n)) r :)
  have hXE := (hX.field ε hε hε1).comp hfX.measurable
  have hgY : Measurable fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      ((pieceIdx m p.1, p.2) : Fin m × EuclideanSpace ℝ (Fin d)) :=
    ((measurable_of_countable (pieceIdx m)).comp measurable_fst).prodMk measurable_snd
  have hYE := ((hX.field (ε / r) hεr0 hεr1).pi (ι := Fin m)).comp hgY
  have hCX : Continuous (Function.uncurry fun s t : ℕ × EuclideanSpace ℝ (Fin d) =>
      C ε (affMap (z (pieceIdx m s.1)) r s.2) (affMap (z (pieceIdx m t.1)) r t.2)) :=
    (hX.cont ε hε hε1).comp (hfX.prodMap hfX)
  have hCY : Continuous (Function.uncurry fun s t : ℕ × EuclideanSpace ℝ (Fin d) =>
      if (pieceIdx m s.1, s.2).1 = (pieceIdx m t.1, t.2).1 then
        C (ε / r) (pieceIdx m s.1, s.2).2 (pieceIdx m t.1, t.2).2 else 0) := by
    have h1 : Continuous fun w : (ℕ × ℕ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        if pieceIdx m w.1.1 = pieceIdx m w.1.2 then C (ε / r) w.2.1 w.2.2 else 0 := by
      refine continuous_prod_of_discrete_left.2 fun a => ?_
      by_cases ha : pieceIdx m a.1 = pieceIdx m a.2
      · simp only [ha, ↓reduceIte]; exact hX.cont _ hεr0 hεr1
      · simp only [ha, ↓reduceIte]; exact continuous_const
    exact h1.comp (Homeomorph.prodProdProdComm _ _ _ _).continuous
  -- the reference measure
  have hνs : ∀ i : Fin m, IsFiniteMeasure (pieceRef C β ε r ψ₀ (z i)) := fun i =>
    isFiniteMeasure_pieceRef hψ hψc (hX.cont ε hε hε1) (z i)
  set ν : Measure (ℕ × EuclideanSpace ℝ (Fin d)) :=
    ∑ i : Fin m, (pieceRef C β ε r ψ₀ (z i)).map (Prod.mk (i : ℕ)) with hνdef
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [hνdef, Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ => by have := hνs i; exact measure_lt_top _ _⟩
  set K : Set (ℕ × EuclideanSpace ℝ (Fin d)) :=
    ((Finset.range m : Finset ℕ) : Set ℕ) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 with hKdef
  have hK : IsCompact K := (Finset.finite_toSet _).isCompact.prod (isCompact_closedBall 0 1)
  have hνK : ν Kᶜ = 0 := by
    rw [hνdef, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.map_apply measurable_prodMk_left hK.isClosed.measurableSet.compl]
    have : Prod.mk (i : ℕ) ⁻¹' Kᶜ = (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
      ext u; simp [hKdef, i.2]
    rw [this]; exact pieceRef_compl_closedBall hψs (z i)
  -- the covariance comparison on `K × K`
  have hβlog : 0 ≤ β * Real.log (1 / r) :=
    mul_nonneg hX.nonneg (Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hr |>.2 hr1))
  have hnormx : ∀ (i : Fin m) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ 1 → ‖affMap (z i) r u‖ ≤ R + 1 := by
    intro i u hu
    unfold affMap
    calc ‖z i + r • u‖ ≤ ‖z i‖ + ‖r • u‖ := norm_add_le _ _
      _ = ‖z i‖ + r * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ ≤ R + 1 * 1 := add_le_add (hz i) (mul_le_mul hr1 hu (norm_nonneg _) zero_le_one)
      _ = R + 1 := by ring
  have hcomp : ∀ s ∈ K, ∀ t ∈ K, C ε (affMap (z (pieceIdx m s.1)) r s.2) (affMap (z (pieceIdx m t.1)) r t.2) ≤
      (if (pieceIdx m s.1, s.2).1 = (pieceIdx m t.1, t.2).1 then
        C (ε / r) (pieceIdx m s.1, s.2).2 (pieceIdx m t.1, t.2).2 else 0) + (v : ℝ) := by
    rintro ⟨n, u⟩ ⟨-, hu⟩ ⟨n', u'⟩ ⟨-, hu'⟩
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    have hu1' : ‖u'‖ ≤ 1 := by simpa using hu'
    rw [hv]
    simp only
    by_cases hii : pieceIdx m n = pieceIdx m n'
    · simp only [hii, ↓reduceIte]
      have h := hcov₁ (z (pieceIdx m n')) (hz _) r hr hr1 ε hε hεr u u' hu1 hu1'
      linarith
    · simp only [hii, ↓reduceIte, zero_add]
      have hx := hnormx (pieceIdx m n) u hu1
      have hy := hnormx (pieceIdx m n') u' hu1'
      have hsep' : r ≤ ‖affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u'‖ := by
        have h3 := hsep _ _ hii
        have e : z (pieceIdx m n) - z (pieceIdx m n') = (affMap (z (pieceIdx m n)) r u -
            affMap (z (pieceIdx m n')) r u') - r • (u - u') := by
          unfold affMap; rw [smul_sub]; abel
        have h4 : ‖r • (u - u')‖ ≤ 2 * r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          have := norm_sub_le u u'
          nlinarith
        rw [e] at h3
        have := norm_sub_le (affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u') (r • (u - u'))
        linarith
      have hl := abs_le.1 (hlog₂ ε hε hε1 _ _ hx hy)
      have hmax : Real.log (1 / max ε ‖affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u'‖) ≤
          Real.log (1 / r) := by
        have hpos : 0 < max ε ‖affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u'‖ :=
          lt_max_of_lt_left hε
        exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr (hsep'.trans (le_max_right _ _)))
      have := mul_le_mul_of_nonneg_left hmax hX.nonneg
      linarith
  have hKah := integral_exp_neg_chaosMass_le hs hK hνK hXE hYE hCX hCY v hcomp
  -- identification of the `X`-side mass
  have hLid : ∀ ω, chaosMass ν (fun s t : ℕ × EuclideanSpace ℝ (Fin d) =>
      C ε (affMap (z (pieceIdx m s.1)) r s.2) (affMap (z (pieceIdx m t.1)) r t.2))
      (fun s => X ε ω (affMap (z (pieceIdx m s.1)) r s.2)) = ∑ i, regMass X β ε (pieceFun ψ₀ (z i) r) ω := by
    intro ω
    have hmw := ENNReal.measurable_ofReal.comp ((hXE.measurable_wick_uncurry measurable_id).comp
      ((measurable_const (a := ω)).prodMk measurable_id))
    unfold chaosMass chaosMassAt
    rw [hνdef, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_map ?_ measurable_prodMk_left]
    · simp only [id, wick, pieceIdx_val]
      exact lintegral_pieceRef_wick hψ.measurable hψ0 hε.le hr hCm (z i) (hXm ε hε hε1 ω)
    · exact hmw
  -- the comparison-side mass from below
  have hRid : ∀ ω' : Fin m → Ω, ENNReal.ofReal (Real.exp (-c₃) * r ^ d) * ∑ i, regMass X β (ε / r) ψ₀ (ω' i) ≤
      chaosMass ν (fun s t : ℕ × EuclideanSpace ℝ (Fin d) => if (pieceIdx m s.1, s.2).1 = (pieceIdx m t.1, t.2).1
        then C (ε / r) (pieceIdx m s.1, s.2).2 (pieceIdx m t.1, t.2).2 else 0)
        (fun s => X (ε / r) (ω' (pieceIdx m s.1, s.2).1) (pieceIdx m s.1, s.2).2) := by
    intro ω'
    have hmw := ENNReal.measurable_ofReal.comp ((hYE.measurable_wick_uncurry measurable_id).comp
      ((measurable_const (a := ω')).prodMk measurable_id))
    unfold chaosMass chaosMassAt
    rw [hνdef, lintegral_finsetSum_measure, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_map ?_ measurable_prodMk_left]
    · simp only [id, wick, pieceIdx_val, ↓reduceIte]
      exact le_lintegral_pieceRef_wick hψ.measurable hψ0 hψs hε.le hr hCm (z i) (hXm _ hεr0 hεr1 (ω' i)) hC'm
        (Real.exp_pos _).le (fun u hu => hw (z i) (hz i) r hr hr1 ε hε hεr u hu)
    · exact hmw
  have hfinX := hXE.ae_chaosMassAt_lt_top (ν := ν) measurable_id
  have hfinY := hYE.ae_chaosMassAt_lt_top (ν := ν) measurable_id
  have hYm := (hYE.measurable_chaosMassAt (ν := ν) measurable_id).ennreal_toReal
  have hRm : ∀ i, Measurable fun ω' : Fin m → Ω => (regMass X β (ε / r) ψ₀ (ω' i)).toReal := fun i =>
    ((measurable_regMass hψ.measurable (hX.field _ hεr0 hεr1).measurable).comp (measurable_pi_apply i)).ennreal_toReal
  have hgm : Measurable fun p : (Fin m → Ω) × ℝ => Real.exp (p.2 - v / 2) :=
    Real.measurable_exp.comp (measurable_snd.sub_const _)
  refine le_trans (le_of_eq ?_) (le_trans hKah ?_)
  · refine integral_congr_ae (hfinX.mono fun ω hω => ?_)
    have hlt : ∑ i, regMass X β ε (pieceFun ψ₀ (z i) r) ω < ⊤ := by rw [← hLid ω]; exact hω
    simp only
    rw [hLid ω, ENNReal.toReal_sum fun i _ => ne_top_of_le_ne_top hlt.ne
      (Finset.single_le_sum (f := fun j => regMass X β ε (pieceFun ψ₀ (z j) r) ω) (fun j _ => zero_le)
        (Finset.mem_univ i))]
  · have hint : ∀ F : (Fin m → Ω) × ℝ → ℝ, Measurable F → (∀ p, 0 ≤ F p) →
        Integrable (fun p => Real.exp (-F p)) ((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) := by
      intro F hF hF0
      refine Integrable.mono' (integrable_const 1) (Real.measurable_exp.comp hF.neg).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.2 (hF0 p)
    refine integral_mono_ae (hint _ (measurable_const.mul (hgm.mul (hYm.comp measurable_fst)))
      fun p => mul_nonneg hs (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg))
      (hint _ (measurable_const.mul ((measurable_const.mul hgm).mul
        (Finset.measurable_sum _ fun i _ => (hRm i).comp measurable_fst)))
      fun p => mul_nonneg hs (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg))) ?_
    filter_upwards [Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hfinY] with p hp
    have hle := hRid p.1
    have hk : 0 < Real.exp (-c₃) * r ^ d := by positivity
    have hS : ∑ i, regMass X β (ε / r) ψ₀ (p.1 i) < ⊤ :=
      ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hp).ne (by simpa using hk)
    have h1 := ENNReal.toReal_mono hp.ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le, ENNReal.toReal_sum fun i _ => ne_top_of_le_ne_top hS.ne
      (Finset.single_le_sum (f := fun j => regMass X β (ε / r) ψ₀ (p.1 j)) (fun j _ => zero_le)
        (Finset.mem_univ i))] at h1
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hs))
    have he := (Real.exp_pos (p.2 - v / 2)).le
    calc Real.exp (-c₃) * r ^ d * Real.exp (p.2 - v / 2) * ∑ i, (regMass X β (ε / r) ψ₀ (p.1 i)).toReal
        = Real.exp (p.2 - v / 2) * (Real.exp (-c₃) * r ^ d * ∑ i, (regMass X β (ε / r) ψ₀ (p.1 i)).toReal) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 he

end Pieces

end LBMHigherDim
