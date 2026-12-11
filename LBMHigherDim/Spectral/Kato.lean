import LBMHigherDim.Spectral.Inputs
import LBMHigherDim.GMC.Moments.PointBound
import LBMHigherDim.Params.Basic
import LBMHigherDim.Field.SphPath

/-!
# Lemma L3.3: the measure `µ̄ = |·|^{−αβ} 1_{·≠0} µ_h` is in the Kato class (blueprint L3, Lemma L3.3)

* `logDensity α β y = |y|^{−αβ} 1_{y ≠ 0}` and `gmcLog_zero_eq` (`µ̄ = µ_h.withDensity logDensity`, Definition L3.2).
* `isLocalPowerBound_logWeighted` (deterministic): from F1 (the ball bound at `0`, exponent `a₀`), F2 (Lemma A.2, exponent
  `a₁`) and F3 (Lemma A.4), `µ̄` has a local power ball bound with every exponent `a < min a₀ a₁` (the three cases of the
  blueprint's proof).
* `ae_isLocalPowerBound_specGMC`, `ae_isKatoPB_specGMC` (Lemma L3.3), on the canonical field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `φ_β(y) = |y|^{−αβ} 1_{y ≠ 0}` (Definition L3.2). -/
noncomputable def logDensity (α β : ℝ) (y : Euc d) : ℝ≥0∞ :=
  ({0}ᶜ : Set (Euc d)).indicator (fun x => ENNReal.ofReal (‖x‖ ^ (-(α * β)))) y

theorem measurable_logDensity (α β : ℝ) : Measurable (logDensity (d := d) α β) :=
  (measurable_norm.pow_const _).ennreal_ofReal.indicator (measurableSet_singleton 0).compl

theorem logDensity_of_ne {α β : ℝ} {y : Euc d} (hy : y ≠ 0) :
    logDensity α β y = ENNReal.ofReal (‖y‖ ^ (-(α * β))) := by
  simp [logDensity, hy]

theorem logDensity_zero (α β : ℝ) : logDensity (d := d) α β 0 = 0 := by simp [logDensity]

theorem gmcLog_zero_eq (α β : ℝ) (g : DistRd d) :
    gmcLog α β 0 g = (canonGMC α g).withDensity (logDensity α β) := by
  simp only [gmcLog, sub_zero]; rfl

theorem specGMC_eq (d : ℕ) (γ β : ℝ) (g : DistRd d) :
    specGMC d γ β g = (lbmGMC d γ g).withDensity (logDensity (GMCTilings.alpha d γ) β) :=
  gmcLog_zero_eq _ _ g

/-- A power on an annulus: `‖y‖^p ≤ lo^p + hi^p` for `0 < lo ≤ ‖y‖ ≤ hi`. -/
theorem rpow_norm_le_add {p lo hi : ℝ} (hlo : 0 < lo) {y : Euc d} (h1 : lo ≤ ‖y‖) (h2 : ‖y‖ ≤ hi) :
    ‖y‖ ^ p ≤ lo ^ p + hi ^ p := by
  rcases le_total 0 p with hp | hp
  · exact (Real.rpow_le_rpow (norm_nonneg y) h2 hp).trans (le_add_of_nonneg_left (Real.rpow_nonneg hlo.le _))
  · exact (Real.rpow_le_rpow_of_nonpos hlo h1 hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hlo.le.trans (h1.trans h2)) _))

/-- `ν.withDensity f (B) ≤ K µ(B)` when `f ≤ K` on `B`. -/
theorem withDensity_le_mul_of_le {μ : Measure (Euc d)} {f : Euc d → ℝ≥0∞} {B : Set (Euc d)} (hB : MeasurableSet B)
    {K : ℝ≥0∞} (h : ∀ y ∈ B, f y ≤ K) : μ.withDensity f B ≤ K * μ B := by
  rw [withDensity_apply _ hB, ← setLIntegral_const]
  exact setLIntegral_mono' hB h

/-- Monotonicity of the local power ball bound in the exponent. -/
theorem IsLocalPowerBound.of_le_exponent {μ : Measure (Euc d)} {a a' : ℝ} (h : IsLocalPowerBound μ a)
    (ha : a' ≤ a) : IsLocalPowerBound μ a' := by
  intro R hR
  obtain ⟨C, hC⟩ := h R hR
  refine ⟨max C 0, fun x hx r hr => (hC x hx r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hr.1.le _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 ha) (le_max_right C 0))

/-- A local power ball bound gives local finiteness. -/
theorem IsLocalPowerBound.isLocallyFiniteMeasure {μ : Measure (Euc d)} {a : ℝ} (h : IsLocalPowerBound μ a) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨C, hC⟩ := h (‖x‖ + 1) (by positivity)
  refine ⟨ball x 1, ball_mem_nhds x one_pos, (hC x ?_ 1 ⟨one_pos, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top⟩
  rw [mem_closedBall, dist_zero_right]; linarith

/-- The real inequality of the third case: `u^τ r^b ≤ r^a` for `2r ≤ u ≤ 1`, `a ≤ b`, `a ≤ τ + b`. -/
theorem rpow_mul_rpow_le_of_caseC {u r τ b a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hu : 2 * r ≤ u) (hu1 : u ≤ 1)
    (hb : a ≤ b) (hτb : a ≤ τ + b) : u ^ τ * r ^ b ≤ r ^ a := by
  have hu0 : 0 < u := by linarith
  rcases le_total 0 τ with hτ | hτ
  · calc u ^ τ * r ^ b ≤ 1 * r ^ a :=
          mul_le_mul (Real.rpow_le_one hu0.le hu1 hτ) (Real.rpow_le_rpow_of_exponent_ge hr hr1 hb)
            (Real.rpow_nonneg hr.le _) zero_le_one
      _ = r ^ a := one_mul _
  · calc u ^ τ * r ^ b ≤ r ^ τ * r ^ b :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr (by linarith) hτ) (Real.rpow_nonneg hr.le _)
      _ = r ^ (τ + b) := (Real.rpow_add hr τ b).symm
      _ ≤ r ^ a := Real.rpow_le_rpow_of_exponent_ge hr hr1 hτb

/-- **Lemma L3.3, deterministic core** (the three cases of the blueprint's proof). With `ν = φ_β µ`: F1 (`ν(B(0,r)) ≤
C r^{a₀−ε}`), F2 (`µ` has the local power ball bound with every exponent `< a₁`) and F3 (`µ(B(x,r)) ≤ C s^{θ−ε} r^{a₁−ε}`
for `r ≤ s ≤ 1`, `x ∈ B(0,s)`), where `θ − αβ = a₀ − a₁`, give the local power ball bound of `ν` with every exponent
`a ∈ [0, min a₀ a₁)`. -/
theorem isLocalPowerBound_logWeighted {μ : Measure (Euc d)} [IsLocallyFiniteMeasure μ] {α β a₀ a₁ θ : ℝ}
    (hθ : θ - α * β = a₀ - a₁)
    (hF1 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      μ.withDensity (logDensity α β) (ball 0 r) ≤ ENNReal.ofReal (C * r ^ (a₀ - ε)))
    (hF2 : ∀ a : ℝ, a < a₁ → IsLocalPowerBound μ a)
    (hF3 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) s, ∀ x ∈ ball (0 : Euc d) s,
      μ (ball x r) ≤ ENNReal.ofReal (C * s ^ (θ - ε) * r ^ (a₁ - ε)))
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a < min a₀ a₁) :
    IsLocalPowerBound (μ.withDensity (logDensity α β)) a := by
  set ν := μ.withDensity (logDensity α β) with hν
  set ε : ℝ := (min a₀ a₁ - a) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have ha₀ : a + 2 * ε ≤ a₀ := by rw [hε]; linarith [min_le_left a₀ a₁]
  have ha₁ : a + 2 * ε ≤ a₁ := by rw [hε]; linarith [min_le_right a₀ a₁]
  obtain ⟨C1, hC1⟩ := hF1 ε hεpos
  obtain ⟨C3, hC3⟩ := hF3 ε hεpos
  intro R hR
  obtain ⟨C2, hC2⟩ := hF2 (a₁ - ε) (by linarith) (R + 1) (by linarith)
  set p : ℝ := -(α * β) with hp
  -- `ν(B(0,3)) < ∞`
  have hK0 : ν (ball 0 3) ≠ ⊤ := by
    have hsub : ball (0 : Euc d) 3 ⊆ ball 0 1 ∪ (ball 0 3 ∩ {y | 1 ≤ ‖y‖}) := by
      intro y hy
      by_cases h1 : ‖y‖ < 1
      · exact Or.inl (by rwa [mem_ball, dist_zero_right])
      · exact Or.inr ⟨hy, le_of_not_gt h1⟩
    have hm : MeasurableSet (ball (0 : Euc d) 3 ∩ {y | 1 ≤ ‖y‖}) :=
      measurableSet_ball.inter (measurableSet_le measurable_const measurable_norm)
    have h2 : ν (ball 0 3 ∩ {y | 1 ≤ ‖y‖}) ≤ ENNReal.ofReal (1 ^ p + 3 ^ p) * μ (ball 0 3) := by
      refine (withDensity_le_mul_of_le hm fun y hy => ?_).trans
        (mul_le_mul' le_rfl (measure_mono inter_subset_left))
      have hy1 : (1 : ℝ) ≤ ‖y‖ := hy.2
      have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy1; norm_num at hy1
      rw [logDensity_of_ne hy0]
      refine ENNReal.ofReal_le_ofReal (rpow_norm_le_add one_pos hy.2 ?_)
      have := hy.1; rw [mem_ball, dist_zero_right] at this; exact this.le
    refine ne_top_of_le_ne_top ?_ ((measure_mono hsub).trans (measure_union_le _ _))
    refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hC1 1 ⟨one_pos, le_rfl⟩)), ?_⟩
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) h2
  set K0 : ℝ := (ν (ball 0 3)).toReal with hK0def
  set K1 : ℝ := (1 / 4 : ℝ) ^ p + (R + 1) ^ p with hK1
  set K3 : ℝ := (1 / 2 : ℝ) ^ p + 2 ^ p with hK3
  have hK1n : 0 ≤ K1 := by positivity
  have hK3n : 0 ≤ K3 := by positivity
  set A1 : ℝ := max C1 0 * 3 ^ a
  set A2 : ℝ := K0 * 3 ^ a
  set A3 : ℝ := K1 * max C2 0
  set A4 : ℝ := K3 * max C3 0 * 2 ^ (θ - ε)
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  have hA4 : 0 ≤ A4 := by positivity
  refine ⟨A1 + A2 + A3 + A4, fun x hx r hr => ?_⟩
  have hra : 0 ≤ r ^ a := Real.rpow_nonneg hr.1.le _
  -- it suffices to bound by one of the four constants
  suffices h : ν (ball x r) ≤ ENNReal.ofReal (A1 * r ^ a) ∨ ν (ball x r) ≤ ENNReal.ofReal (A2 * r ^ a) ∨
      ν (ball x r) ≤ ENNReal.ofReal (A3 * r ^ a) ∨ ν (ball x r) ≤ ENNReal.ofReal (A4 * r ^ a) by
    have hle : ∀ A : ℝ, A ≤ A1 + A2 + A3 + A4 → ENNReal.ofReal (A * r ^ a) ≤
        ENNReal.ofReal ((A1 + A2 + A3 + A4) * r ^ a) := fun A hA =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA hra)
    rcases h with h | h | h | h
    · exact h.trans (hle _ (by linarith))
    · exact h.trans (hle _ (by linarith))
    · exact h.trans (hle _ (by linarith))
    · exact h.trans (hle _ (by linarith))
  have hxR : ‖x‖ ≤ R := by rwa [mem_closedBall, dist_zero_right] at hx
  rcases lt_or_ge ‖x‖ (2 * r) with hxr | hxr
  · -- Case A: `B(x,r) ⊆ B(0,3r)`
    have hsub : ball x r ⊆ ball (0 : Euc d) (3 * r) := by
      intro y hy
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_le_insert' y x
      linarith [norm_sub_rev y x]
    rcases le_or_gt r (1 / 3) with hr3 | hr3
    · left
      have h3r : 3 * r ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith⟩
      refine (measure_mono hsub).trans ((hC1 _ h3r).trans (ENNReal.ofReal_le_ofReal ?_))
      have hexp : (3 * r) ^ (a₀ - ε) ≤ (3 * r) ^ a :=
        Real.rpow_le_rpow_of_exponent_ge h3r.1 h3r.2 (by linarith)
      calc C1 * (3 * r) ^ (a₀ - ε) ≤ max C1 0 * (3 * r) ^ a :=
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h3r.1.le _)).trans
              (mul_le_mul_of_nonneg_left hexp (le_max_right _ _))
        _ = A1 * r ^ a := by rw [Real.mul_rpow (by norm_num) hr.1.le]; ring
    · right; left
      have hsub3 : ball x r ⊆ ball (0 : Euc d) 3 := hsub.trans (ball_subset_ball (by linarith [hr.2]))
      refine (measure_mono hsub3).trans ?_
      rw [← ENNReal.ofReal_toReal hK0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ (3 : ℝ) ^ a * r ^ a := by
        rw [← Real.mul_rpow (by norm_num) hr.1.le]
        exact Real.one_le_rpow (by linarith) ha0
      calc K0 = K0 * 1 := (mul_one _).symm
        _ ≤ K0 * (3 ^ a * r ^ a) := mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
        _ = A2 * r ^ a := by ring
  rcases lt_or_ge (1 / 2 : ℝ) ‖x‖ with hx2 | hx2
  · -- Case B: far from the origin
    right; right; left
    have hdens : ∀ y ∈ ball x r, logDensity α β y ≤ ENNReal.ofReal K1 := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h1 : 1 / 4 ≤ ‖y‖ := by
        have := norm_sub_norm_le x y
        linarith [norm_sub_rev y x]
      have h2 : ‖y‖ ≤ R + 1 := by
        have := norm_le_insert' y x
        linarith [norm_sub_rev y x, hr.2]
      have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at h1; norm_num at h1
      rw [logDensity_of_ne hy0]
      exact ENNReal.ofReal_le_ofReal (rpow_norm_le_add (by norm_num) h1 h2)
    refine (withDensity_le_mul_of_le measurableSet_ball hdens).trans ?_
    refine (mul_le_mul' le_rfl (hC2 x (by rw [mem_closedBall, dist_zero_right]; linarith) r hr)).trans ?_
    rw [← ENNReal.ofReal_mul hK1n]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : r ^ (a₁ - ε) ≤ r ^ a := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith)
    calc K1 * (C2 * r ^ (a₁ - ε)) ≤ K1 * (max C2 0 * r ^ a) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hr.1.le _)).trans (mul_le_mul_of_nonneg_left hexp (le_max_right _ _))) hK1n
      _ = A3 * r ^ a := by ring
  · -- Case C: `2r ≤ |x| ≤ 1/2`
    right; right; right
    set u : ℝ := ‖x‖ with hu
    have hu0 : 0 < u := by linarith [hr.1]
    have hdens : ∀ y ∈ ball x r, logDensity α β y ≤ ENNReal.ofReal (K3 * u ^ p) := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h1 : u / 2 ≤ ‖y‖ := by
        have := norm_sub_norm_le x y
        linarith [norm_sub_rev y x]
      have h2 : ‖y‖ ≤ 2 * u := by
        have := norm_le_insert' y x
        linarith [norm_sub_rev y x]
      have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
      rw [logDensity_of_ne hy0]
      refine ENNReal.ofReal_le_ofReal ((rpow_norm_le_add (by positivity) h1 h2).trans (le_of_eq ?_))
      rw [div_eq_mul_inv, mul_comm u, Real.mul_rpow (by norm_num) hu0.le, Real.mul_rpow (by norm_num) hu0.le,
        hK3, one_div]
      ring
    have hs : 2 * u ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hrs : r ∈ Ioc (0 : ℝ) (2 * u) := ⟨hr.1, by linarith [hr.1]⟩
    have hxs : x ∈ ball (0 : Euc d) (2 * u) := by rw [mem_ball, dist_zero_right]; linarith
    refine (withDensity_le_mul_of_le measurableSet_ball hdens).trans ?_
    refine (mul_le_mul' le_rfl ((hC3 _ hs r hrs x hxs).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C3 0)
        (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg hr.1.le _))))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hkey : u ^ (a₀ - a₁ - ε) * r ^ (a₁ - ε) ≤ r ^ a :=
      rpow_mul_rpow_le_of_caseC hr.1 hr.2 hxr (by linarith) (by linarith) (by linarith)
    have e1 : K3 * u ^ p * (max C3 0 * (2 * u) ^ (θ - ε) * r ^ (a₁ - ε)) =
        A4 * (u ^ (a₀ - a₁ - ε) * r ^ (a₁ - ε)) := by
      have hpe : a₀ - a₁ - ε = p + (θ - ε) := by rw [hp]; linarith
      rw [Real.mul_rpow (by norm_num) hu0.le, hpe, Real.rpow_add hu0]
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hkey hA4

/-! ### Lemma L3.3 for the field -/

/-- **Transfer from the canonical field** (as LBM-ASM's `ae_of_normLGFLaw`): an a.s. property of `g ∼ normLGFLaw d` holds a.s.
for every normalized LGF. -/
theorem ae_comp_of_ae_normLGFLaw (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {p : DistRd d → Prop} (hp : ∀ᵐ g ∂(normLGFLaw d), p g) :
    ∀ᵐ ω ∂P, p (h ω) := by
  rw [← hh.map_eq_normLGFLaw hd] at hp
  exact ae_of_ae_map hh.1.measurable.aemeasurable hp

/-- The exponent of Lemma L3.3: `e = d + α²/2 − (β ∨ √(2d)) α`. -/
noncomputable def specExp (d : ℕ) (α β : ℝ) : ℝ := d + α ^ 2 / 2 - max β (Real.sqrt (2 * d)) * α

theorem specExp_eq_min (d : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    specExp d α β = min ((d : ℝ) + α ^ 2 / 2 - α * β) ((d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α) := by
  unfold specExp
  rcases le_total β (Real.sqrt (2 * d)) with h | h
  · rw [max_eq_right h, min_eq_right (by nlinarith)]
  · rw [max_eq_left h, min_eq_left (by nlinarith)]; ring

/-- `e − (d − 2) = min(κ_α, ϰ) > 0` (blueprint L3, Lemma L3.3). -/
theorem sub_two_lt_specExp {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    (d : ℝ) - 2 < specExp d (GMCTilings.alpha d γ) β := by
  have hα := hγ.alpha_pos
  rw [specExp_eq_min d hα, lt_min_iff]
  refine ⟨?_, hγ.sub_two_lt_aAlpha⟩
  have h1 := hγ.alpha_mul_coupling'
  nlinarith

theorem alpha_lt_sqrt {γ : ℝ} (hγ : Subcritical d γ) : GMCTilings.alpha d γ < Real.sqrt (2 * d) :=
  hγ.alpha_lt_two.trans_le (two_le_sqrt_two_mul hγ.two_le)

/-- **Lemma L3.3** (blueprint L3; Lemma A.3 for `γ := α`), on the canonical field: a.s. `µ̄` has the local power ball bound
with every exponent `a < d + α²/2 − (β ∨ √(2d)) α`, and `µ̄ ∈ 𝒦_pb`. Inputs: F1 (LBM-MOM2's `ae_gmcLog_ball_le_rpow`), F2
(LBM-MOM2's `ae_isLocalPowerBound_canonGMC_of_subcritical`), F3 (`OriginBallBoundInput`, Lemma A.4). -/
theorem ae_isKatoPB_specGMC {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hA4 : OriginBallBoundInput d (GMCTilings.alpha d γ)) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (specGMC d γ β g) ∧
      ∀ a : ℝ, a < specExp d (GMCTilings.alpha d γ) β → IsLocalPowerBound (specGMC d γ β g) a := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  have hh := (normLGFLaw_spec d hd).2.1
  set α := GMCTilings.alpha d γ with hαdef
  have hα := hγ.alpha_pos
  have hα' := alpha_lt_sqrt hγ
  have hβ' : β < gmcQ d α := hβ.trans_le hγ.coupling_le_gmcQ
  filter_upwards [ae_gmcLog_ball_le_rpow hd hL1 hα hα' hh hβ' 0,
    ae_isLocalPowerBound_canonGMC_of_subcritical hd hL1 hα hα' hh, hA4] with g hF1 hF2 hF3
  have hlf : IsLocallyFiniteMeasure (canonGMC α g) := isLocallyFiniteMeasure_canonGMC hd α g
  have hpos : 0 < specExp d α β := by have := sub_two_lt_specExp hγ hβ; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                      linarith
  have hall : ∀ a : ℝ, a < specExp d α β → IsLocalPowerBound (specGMC d γ β g) a := by
    intro a ha
    have hmax : max a 0 < min ((d : ℝ) + α ^ 2 / 2 - α * β) ((d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α) := by
      rw [← specExp_eq_min d hα]; exact max_lt ha hpos
    have hb := isLocalPowerBound_logWeighted (μ := canonGMC α g) (α := α) (β := β)
      (θ := Real.sqrt (2 * d) * α) (by ring)
      (fun ε hε => by
        obtain ⟨C, hC⟩ := hF1 ε hε
        exact ⟨C, fun r hr => by rw [← gmcLog_zero_eq]; exact hC r hr⟩)
      hF2 hF3 (le_max_right a 0) hmax
    rw [specGMC_eq]
    exact hb.of_le_exponent (le_max_left a 0)
  refine ⟨⟨(hall 0 hpos).isLocallyFiniteMeasure, ((d : ℝ) - 2 + specExp d α β) / 2, ?_, hall _ ?_⟩, hall⟩
  · have := sub_two_lt_specExp hγ hβ; linarith
  · have := sub_two_lt_specExp hγ hβ; linarith

end LBMHigherDim
