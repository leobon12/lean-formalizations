import MinkowskiContent.Profile.Law
import MinkowskiContent.Profile.Measurability
import MinkowskiContent.Coarse.Lemma31

/-!
# The tilt of the profiles (blueprint C §C.12.P (P3); packet MC-5)

**(P3)**: for `0 ≤ L ≤ t`, `x`, every real `λ` and every measurable `Ψ ≥ 0` on `ℝ × C(U) × C(U)`:
`E[Ψ(X_t(x), g_{t,x}, g^{[L]}_{t,x}) e^{λ X_t(x) − λ² t/2}] = E[Ψ(X_t(x) + λ t, g_{t,x} + λ m_t, g^{[L]}_{t,x} + λ m_L)]`
(`lintegral_mul_tilt_prof`): under the tilt the profile is shifted by `λ m_t`, the window by `λ m_L`, hence the past
`R = g − g^{[L]}` by `λ (m_t − m_L)`.

Route: MA-2's Cameron–Martin formula for the space–time band field (`MinkowskiContent.Coarse.lintegral_mul_tilt_bandField`,
all functionals of the path, product σ-algebra) applied to the indicator of `profCoord⁻¹(B)`; `profCoord` is the formal
coordinate map `f ↦ (f(t,x), f(t, x + e^{-t}·) − f(t,x), …)`; the transfer to `C(U)`-valued profiles is
`lintegral_mul_eq_of_indicator` with `prod3_measurableSpace_eq_comap`. The shifts are computed from
`Cov(X_s(y), X_t(x)) = G_{min(s,t)}(y − x)`: `G_t(e^{-t} z) − t = m_t(z)` and, for the window,
`G_t(e^{-t}z) − G_{t−L}(e^{-t}z) − L = m_L(z)` (`bandG_sub_bandG_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField bandG)

namespace MinkowskiContent.Profile

variable {d : ℕ}

/-- The formal coordinate map of a space–time path onto `(f(t, x), profile, window)` (arbitrary paths). -/
def profCoord (ρ L t : ℝ) (x : Rd d) (f : ℝ × Rd d → ℝ) : ℝ × (PBall d ρ → ℝ) × (PBall d ρ → ℝ) :=
  (f (t, x), fun z => f (t, x + Real.exp (-t) • (z : Rd d)) - f (t, x),
    fun z => (f (t, x + Real.exp (-t) • (z : Rd d)) - f (t - L, x + Real.exp (-t) • (z : Rd d))) -
      (f (t, x) - f (t - L, x)))

theorem measurable_profCoord (ρ L t : ℝ) (x : Rd d) : Measurable (profCoord (d := d) ρ L t x) := by
  unfold profCoord
  refine (measurable_pi_apply _).prodMk (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.2 fun z => ?_
    exact (measurable_pi_apply (t, x + Real.exp (-t) • (z : Rd d))).sub (measurable_pi_apply (t, x))
  · refine measurable_pi_iff.2 fun z => ?_
    exact ((measurable_pi_apply (t, x + Real.exp (-t) • (z : Rd d))).sub
      (measurable_pi_apply (t - L, x + Real.exp (-t) • (z : Rd d)))).sub
      ((measurable_pi_apply (t, x)).sub (measurable_pi_apply (t - L, x)))

/-- The coordinate map `id × coe × coe` of `ℝ × C(U) × C(U)`. -/
abbrev profIota (ρ : ℝ) : ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) → ℝ × (PBall d ρ → ℝ) × (PBall d ρ → ℝ) :=
  Prod.map id (Prod.map (fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ)) fun f : C(PBall d ρ, ℝ) =>
    (f : PBall d ρ → ℝ))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem profIota_eq (ρ L t : ℝ) (x : Rd d) (ω : Ω) :
    profIota ρ (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) =
      profCoord ρ L t x (fun p => bandField P W p.1 p.2 ω) := rfl

theorem profIota_shift_eq {ρ L t : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) (x : Rd d) (lam : ℝ) (ω : Ω) :
    profIota ρ (bandField P W t x ω + lam * t, prof P W ρ t x ω + lam • meanTC ρ t,
        winProf P W ρ L t x ω + lam • meanTC ρ L) =
      profCoord ρ L t x (fun p => bandField P W p.1 p.2 ω + lam * bandG (min p.1 t) (p.2 - x)) := by
  have ht : 0 ≤ t := hL.trans hLt
  have htL : 0 ≤ t - L := sub_nonneg.2 hLt
  have hmin : min (t - L) t = t - L := min_eq_left (by linarith)
  simp only [profIota, profCoord, Prod.map_apply, id, min_self, sub_self,
    ConformalDimension.Chaos.bandG_self ht, hmin, ConformalDimension.Chaos.bandG_self htL, add_sub_cancel_left]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext z
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, prof_apply, meanTC_apply, meanT, smul_eq_mul]
    ring
  · funext z
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, winProf_apply, winIncr, meanTC_apply,
      smul_eq_mul, meanT]
    have h := bandG_sub_bandG_eq hL hLt (z : Rd d)
    rw [show bandG t (Real.exp (-t) • (z : Rd d)) =
      bandG (t - L) (Real.exp (-t) • (z : Rd d)) + bandG L (Real.exp (-L) • (z : Rd d)) by linarith]
    ring

theorem measurable_profTriple (ρ L t : ℝ) (x : Rd d) :
    Measurable fun ω => (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) :=
  (MinkowskiContent.Field.measurable_bandField t x).prodMk
    ((measurable_prof ρ t x).prodMk (measurable_winProf ρ L t x))

/-- **(P3), the tilt of the profiles**: for `0 ≤ L ≤ t`, every real `λ` and measurable `Ψ ≥ 0`,
`E[Ψ(X_t(x), g_{t,x}, g^{[L]}_{t,x}) e^{λX_t(x) − λ²t/2}] = E[Ψ(X_t(x) + λt, g_{t,x} + λ m_t, g^{[L]}_{t,x} + λ m_L)]`. -/
theorem lintegral_mul_tilt_prof (hW : IsWhiteNoise P W) (ρ : ℝ) {t L : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) (x : Rd d)
    (lam : ℝ) {Ψ : ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) *
        ENNReal.ofReal (Real.exp (lam * bandField P W t x ω - lam ^ 2 * t / 2)) ∂P =
      ∫⁻ ω, Ψ (bandField P W t x ω + lam * t, prof P W ρ t x ω + lam • meanTC ρ t,
        winProf P W ρ L t x ω + lam • meanTC ρ L) ∂P := by
  have ht : 0 ≤ t := hL.trans hLt
  have hc1 : Continuous fun g : C(PBall d ρ, ℝ) => g + lam • meanTC ρ t := continuous_id.add continuous_const
  have hc2 : Continuous fun g : C(PBall d ρ, ℝ) => g + lam • meanTC ρ L := continuous_id.add continuous_const
  have hV' : Measurable fun ω => (bandField P W t x ω + lam * t, prof P W ρ t x ω + lam • meanTC ρ t,
      winProf P W ρ L t x ω + lam • meanTC ρ L) :=
    ((MinkowskiContent.Field.measurable_bandField t x).add_const _).prodMk
      ((hc1.measurable.comp (measurable_prof ρ t x)).prodMk (hc2.measurable.comp (measurable_winProf ρ L t x)))
  refine lintegral_mul_eq_of_indicator prod3_measurableSpace_eq_comap (measurable_profTriple ρ L t x) hV'
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (MinkowskiContent.Field.measurable_bandField t x)).sub_const _)))
    (fun B hB => ?_) hΨ
  have hΦ : Measurable fun f : ℝ × Rd d → ℝ =>
      B.indicator (1 : ℝ × (PBall d ρ → ℝ) × (PBall d ρ → ℝ) → ℝ≥0∞) (profCoord ρ L t x f) :=
    (measurable_one.indicator hB).comp (measurable_profCoord ρ L t x)
  have h := MinkowskiContent.Coarse.lintegral_mul_tilt_bandField hW ht x lam hΦ
  have hm : Measurable (profIota (d := d) ρ) :=
    measurable_id.prodMap (measurable_coe_continuousMap.prodMap measurable_coe_continuousMap)
  refine Eq.trans (lintegral_congr fun ω => rfl) (Eq.trans h ?_)
  rw [← lintegral_indicator_one (hV' (hm hB))]
  refine lintegral_congr fun ω => ?_
  rw [← profIota_shift_eq hL hLt x lam ω]
  rfl

/-- (P3) for the profile alone: `E[Ψ(g_{t,x}) e^{λX_t(x) − λ²t/2}] = E[Ψ(g_{t,x} + λ m_t)]` (`t ≥ 0`). -/
theorem lintegral_mul_tilt_prof_only (hW : IsWhiteNoise P W) (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (lam : ℝ)
    {Ψ : C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (prof P W ρ t x ω) * ENNReal.ofReal (Real.exp (lam * bandField P W t x ω - lam ^ 2 * t / 2)) ∂P =
      ∫⁻ ω, Ψ (prof P W ρ t x ω + lam • meanTC ρ t) ∂P :=
  lintegral_mul_tilt_prof (Ψ := fun q => Ψ q.2.1) hW ρ le_rfl ht x lam (hΨ.comp measurable_snd.fst)

end MinkowskiContent.Profile
