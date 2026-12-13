import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import HigherDimLQGContinuity.Core.Interfaces
import HigherDimLQGMetric.Sphere.Conv

/-!
# The continuum Proposition 5.1 of F, every `d ≥ 2` (packet PF-51c of `planning/PLAN-F.md`)

F p. 10, Proposition 5.1, (5.1), in the continuum (no cutoff), with the Euclidean profile: for every `R, p ≥ 1`,
`E sup_{x, y ∈ B̄_R} |ρ_ξ(x, y) - |x - y| - ξ L(x, y)|^p ≤ C ξ^{(1 + 1/512) p}` for small `ξ`.

Route (PLAN-F D-4: PF-51c = PF-510 + PF-ALPHA). On `B̄_R`, with `α = ξ Q(ξ) = ξ * distExp d ξ` and `r = |x - y| ≤ 2R`,
`|ρ - r - ξL| ≤ |ρ - r^α - ξL| + |r^α - r|`. The first term is the spatial error of PF-510 (rate `ξ^{1 + 1/16}`); the
second is at most `(2 + (2R)³) |α - 1| ≤ (2 + (2R)³) C ξ^{1 + 1/512}` (the power profile is Lipschitz in the exponent on
`[1/2, 2]`, `prop51_rpow_sub_le`; PF-ALPHA's rate). Then `(a + b)^p ≤ 2^{p-1}(a^p + b^p)` and `ξ ≤ 1`.

Inputs still being proved elsewhere (named hypotheses, the plan's EXACT statements):
* `Prop51FirstOrderInput d` — PF-510's `firstOrder_sup_Lp hd` (`F/Spatial/FirstOrderSup.lean`), with its definition
  `firstOrderErr ξ (rho D g).1 g R` unfolded (the same body as PF-INC's `FirstOrderSupLpInput`; separate name to avoid
  a clash when both modules are imported);
* `Prop51ExponentInput d` — PF-ALPHA's `phiXi_sub_one_rate hd` (`F/Spatial/Exponent.lean`), the part after `hd`.

Main result: `prop51_continuum` (the plan's statement, with the two inputs as hypotheses).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Metric
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

variable {d : ℕ}

/-! ## The two inputs -/

/-- **Input from PF-510** (`F/Spatial/FirstOrderSup.lean`, `firstOrder_sup_Lp`, PLAN-F §3 Layer E), verbatim, with
`firstOrderErr ξ (rho D g).1 g R` unfolded. Discharged by `firstOrder_sup_Lp hd`. -/
def Prop51FirstOrderInput (d : ℕ) : Prop :=
  ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ (ξ * distExp d ξ) - ξ * segLenPairing g x y|) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + 1 / 16) * p))

/-- **Input from PF-ALPHA** (`F/Spatial/Exponent.lean`, `phiXi_sub_one_rate`, PLAN-F §3 Layer E), verbatim after the
binder `hd`. Discharged by `phiXi_sub_one_rate hd`. -/
def Prop51ExponentInput (d : ℕ) : Prop :=
  ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, |ξ * distExp d ξ - 1| ≤ C * ξ ^ (1 + 1 / 512 : ℝ)

/-! ## Deterministic estimates -/

/-- The power profile is Lipschitz in the exponent: `|r^s - r^t| ≤ (2 + M³) |s - t|` for `0 ≤ r ≤ M`, `1 ≤ M`,
`s, t ∈ [1/2, 2]`. -/
theorem prop51_rpow_sub_le {M r s t : ℝ} (hM : 1 ≤ M) (hr0 : 0 ≤ r) (hrM : r ≤ M)
    (hs : s ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
    |r ^ s - r ^ t| ≤ (2 + M ^ 3) * |s - t| := by
  rcases hr0.eq_or_lt with h0 | hr
  · subst h0
    rw [Real.zero_rpow (by linarith [hs.1]), Real.zero_rpow (by linarith [ht.1]), sub_self, abs_zero]
    positivity
  have hder : ∀ u ∈ Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (fun u => r ^ u) (r ^ u * Real.log r) (Icc (1 / 2 : ℝ) 2) u :=
    fun u _ => (Real.hasStrictDerivAt_const_rpow hr u).hasDerivAt.hasDerivWithinAt
  have hbd : ∀ u ∈ Icc (1 / 2 : ℝ) 2, ‖r ^ u * Real.log r‖ ≤ 2 + M ^ 3 := by
    intro u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr u)]
    rcases le_total r 1 with hr1 | hr1
    · have h1 : r ^ u ≤ r ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 hu.1
      have h2 := Real.abs_log_mul_self_rpow_lt r (1 / 2) hr hr1 (by norm_num)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)] at h2
      have h3 : r ^ u * |Real.log r| ≤ |Real.log r| * r ^ (1 / 2 : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have : (0 : ℝ) ≤ M ^ 3 := by positivity
      norm_num at h2
      linarith
    · have h1 : r ^ u ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hu.2
      have h1' : r ^ (2 : ℝ) ≤ M ^ 2 := by
        rw [Real.rpow_two]; exact pow_le_pow_left₀ hr.le hrM 2
      have hlog : |Real.log r| ≤ M := by
        rw [abs_of_nonneg (Real.log_nonneg hr1)]
        linarith [Real.log_le_sub_one_of_pos hr]
      have : r ^ u * |Real.log r| ≤ M ^ 2 * M :=
        mul_le_mul (h1.trans h1') hlog (abs_nonneg _) (by positivity)
      nlinarith
  have h := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd ht hs
  simpa only [Real.norm_eq_abs] using h

/-- The Euclidean profile against the power profile: `|r^α - r| ≤ (2 + M³) |α - 1|` for `0 ≤ r ≤ M`, `1 ≤ M`,
`|α - 1| ≤ 1/2`. -/
theorem prop51_rpow_sub_self_le {M r α : ℝ} (hM : 1 ≤ M) (hr0 : 0 ≤ r) (hrM : r ≤ M)
    (hα : |α - 1| ≤ 1 / 2) : |r ^ α - r| ≤ (2 + M ^ 3) * |α - 1| := by
  have hα' := abs_le.1 hα
  have h := prop51_rpow_sub_le (s := α) (t := 1) hM hr0 hrM
    ⟨by linarith [hα'.1], by linarith [hα'.2]⟩ ⟨by norm_num, by norm_num⟩
  rwa [Real.rpow_one] at h

/-- The pointwise triangle step on `B̄_R`: `|ρ - |x-y| - ξL| ≤ |ρ - |x-y|^α - ξL| + (2 + (2R)³) |α - 1|`. -/
theorem prop51_pointwise {R α a l : ℝ} {x y : Rd d} (hR : 1 ≤ R) (hx : x ∈ closedBall (0 : Rd d) R)
    (hy : y ∈ closedBall (0 : Rd d) R) (hα : |α - 1| ≤ 1 / 2) :
    |a - ‖x - y‖ - l| ≤ |a - ‖x - y‖ ^ α - l| + (2 + (2 * R) ^ 3) * |α - 1| := by
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
  have hr : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y]
  have h := prop51_rpow_sub_self_le (M := 2 * R) (by linarith) (norm_nonneg (x - y)) hr hα
  have e : a - ‖x - y‖ - l = (a - ‖x - y‖ ^ α - l) + (‖x - y‖ ^ α - ‖x - y‖) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

/-- The sup step: the Euclidean-profile sup error is at most the power-profile sup error plus a constant. -/
theorem prop51_iSup_le {R α c : ℝ} (hR : 1 ≤ R) (hα : |α - 1| ≤ 1 / 2)
    (hc : (2 + (2 * R) ^ 3) * |α - 1| ≤ c) (F : Rd d × Rd d → ℝ) (L : Rd d → Rd d → ℝ) :
    (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |F (x, y) - ‖x - y‖ - L x y|) ≤
      (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |F (x, y) - ‖x - y‖ ^ α - L x y|) + ENNReal.ofReal c := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  have h1 := prop51_pointwise (a := F (x, y)) (l := L x y) hR hx hy hα
  calc ENNReal.ofReal |F (x, y) - ‖x - y‖ - L x y|
      ≤ ENNReal.ofReal (|F (x, y) - ‖x - y‖ ^ α - L x y| + c) :=
        ENNReal.ofReal_le_ofReal (h1.trans (by linarith))
    _ ≤ ENNReal.ofReal |F (x, y) - ‖x - y‖ ^ α - L x y| + ENNReal.ofReal c := ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-! ## The `Lp` step -/

/-- `∫ (E + c)^p ≤ 2^{p-1} (∫ E^p + c^p)` on a probability space. -/
theorem prop51_lintegral_add_const_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Ω → ℝ≥0∞) (c : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, (E ω + c) ^ p ∂P ≤ 2 ^ (p - 1) * (∫⁻ ω, E ω ^ p ∂P + c ^ p) := by
  calc ∫⁻ ω, (E ω + c) ^ p ∂P ≤ ∫⁻ ω, 2 ^ (p - 1) * (E ω ^ p + c ^ p) ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = 2 ^ (p - 1) * (∫⁻ ω, E ω ^ p ∂P + c ^ p) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ, mul_one]

/-! ## The continuum Proposition 5.1 -/

/-- **Continuum Proposition 5.1 of F, every `d ≥ 2`** (PLAN-F packet PF-51c; F p. 10, (5.1) in the continuum with the
Euclidean profile). The plan's statement, conditional on the two named inputs `Prop51FirstOrderInput d` (PF-510) and
`Prop51ExponentInput d` (PF-ALPHA). -/
theorem prop51_continuum (hd : 2 ≤ d) (h510 : Prop51FirstOrderInput d) (hα : Prop51ExponentInput d) :
    ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|) ^ p ∂(normLGFLaw d) ≤
        ENNReal.ofReal (C * ξ ^ ((1 + 1 / 512) * p)) := by
  intro R p hR hp
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  obtain ⟨ξ₁, C₁, hξ₁, h1⟩ := h510 R p hR hp
  obtain ⟨ξ₂, C₂, hξ₂, h2⟩ := hα
  set K : ℝ := 2 + (2 * R) ^ 3 with hK
  have hK0 : 0 ≤ K := by rw [hK]; have : 0 ≤ R := by linarith
                         positivity
  set A : ℝ := |C₂| + 1 with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨min (min ξ₁ ξ₂) (min 1 (1 / (2 * A))), 2 ^ (p - 1) * (max C₁ 0 + (K * A) ^ p),
    lt_min (lt_min hξ₁ hξ₂) (lt_min one_pos (by positivity)), ?_⟩
  intro ξ hξ D hD
  have hξ0 : 0 < ξ := hξ.1
  have hξ1 : ξ ≤ ξ₁ := hξ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξ2 : ξ ≤ ξ₂ := hξ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξle1 : ξ ≤ 1 := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξA : ξ ≤ 1 / (2 * A) := hξ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the exponent rate
  set α : ℝ := ξ * distExp d ξ with hαdef
  set e : ℝ := ξ ^ (1 + 1 / 512 : ℝ) with he
  have he0 : 0 ≤ e := by rw [he]; positivity
  have heξ : e ≤ ξ := by
    have := Real.rpow_le_rpow_of_exponent_ge hξ0 hξle1 (show (1 : ℝ) ≤ 1 + 1 / 512 by norm_num)
    rwa [Real.rpow_one] at this
  have hαe : |α - 1| ≤ A * e := by
    have := h2 ξ ⟨hξ0, hξ2⟩
    have hC : C₂ ≤ A := by rw [hA]; linarith [le_abs_self C₂]
    exact this.trans (mul_le_mul_of_nonneg_right hC he0)
  have hαhalf : |α - 1| ≤ 1 / 2 := by
    refine hαe.trans ?_
    have h3 : A * e ≤ A * ξ := mul_le_mul_of_nonneg_left heξ hA0.le
    have h4 : A * ξ ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left hξA hA0.le
    have h5 : A * (1 / (2 * A)) = 1 / 2 := by field_simp
    linarith
  -- the pointwise/sup step
  set c : ℝ := K * A * e with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcK : K * |α - 1| ≤ c := by
    rw [hc, mul_assoc]; exact mul_le_mul_of_nonneg_left hαe hK0
  have hsup : ∀ g : DistRd d,
      (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|) ≤
      (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y|) + ENNReal.ofReal c :=
    fun g => prop51_iSup_le (d := d) hR hαhalf hcK (fun q => (rho D g).1 q)
      (fun x y => ξ * segLenPairing g x y)
  have hp0 : 0 ≤ p := by linarith
  calc _ ≤ ∫⁻ g, ((⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y|) + ENNReal.ofReal c) ^ p
          ∂(normLGFLaw d) := lintegral_mono fun g => ENNReal.rpow_le_rpow (hsup g) hp0
    _ ≤ 2 ^ (p - 1) * (∫⁻ g, (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
          (_ : y ∈ closedBall (0 : Rd d) R),
          ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ ^ α - ξ * segLenPairing g x y|) ^ p ∂(normLGFLaw d) +
          ENNReal.ofReal c ^ p) := prop51_lintegral_add_const_rpow_le _ _ hp
    _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal (C₁ * ξ ^ ((1 + 1 / 16) * p)) + ENNReal.ofReal c ^ p) := by
          gcongr
          exact h1 ξ ⟨hξ0, hξ1⟩ D hD
    _ ≤ ENNReal.ofReal (2 ^ (p - 1) * (max C₁ 0 + (K * A) ^ p) * ξ ^ ((1 + 1 / 512) * p)) := by
          have hmono : ξ ^ ((1 + 1 / 16) * p) ≤ ξ ^ ((1 + 1 / 512) * p) :=
            Real.rpow_le_rpow_of_exponent_ge hξ0 hξle1 (by nlinarith)
          have hξp0 : 0 ≤ ξ ^ ((1 + 1 / 512) * p) := by positivity
          have hcp : c ^ p = (K * A) ^ p * ξ ^ ((1 + 1 / 512) * p) := by
            rw [hc, he, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hξ0.le]
          have h2p : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith), ENNReal.ofReal_ofNat]
          have hC1 : C₁ * ξ ^ ((1 + 1 / 16) * p) ≤ max C₁ 0 * ξ ^ ((1 + 1 / 512) * p) :=
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
              (mul_le_mul_of_nonneg_left hmono (le_max_right _ _))
          rw [ENNReal.ofReal_rpow_of_nonneg hc0 hp0, h2p]
          calc ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
                (ENNReal.ofReal (C₁ * ξ ^ ((1 + 1 / 16) * p)) + ENNReal.ofReal (c ^ p))
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
                (ENNReal.ofReal (max C₁ 0 * ξ ^ ((1 + 1 / 512) * p)) + ENNReal.ofReal (c ^ p)) := by
                gcongr
            _ = ENNReal.ofReal (2 ^ (p - 1) * (max C₁ 0 + (K * A) ^ p) * ξ ^ ((1 + 1 / 512) * p)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_mul (by positivity), hcp]
                congr 1
                ring

end SmallParameterAllDim.F
