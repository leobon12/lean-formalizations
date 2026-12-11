import ConformalDimension.Rooting.RFieldIdentity
import ConformalDimension.Chaos.InwardIntegral

/-!
# The shift rule (R) under rooting (blueprint C §C.7.3.2, last paragraph; packet PC7a item 2)

The localization functionals, as Borel functions of the inputs `(h̄, (H, Z))` of the rooting identity
`lintegral_canonGMC_rooted_coarse` (`H` the band field as a continuous field on `ℝ × ℝ^d`, `Z` the coarse field):

* `jF ξ Q f x = ∫_0^∞ e^{ξ(f(t, x) − Qt)} dt` (`J_X(x)` for `f = H`, `jF_bandC`); `measurable_jF`.
* `kappaF γ a g z x = z(x) + ⟨g, θ⟩ + γ(2 sphLog(x) + κ_d) + a c_K` (`κ_x` for `(g, z) = (h̄, Z)`, `kappaX_eq_kappaF`);
  `measurable_kappaF`.

**The shift rule (R)** (deterministic, every `ω`): under rooting at `x`, `(h̄, H, Z) ↦ (h̄ + γK̄(x,·), H + γc_·(x),
Z + γ cZ_·(x))`, and with `Q = a + γ`, `0 ≤ ξ`, `0 ≤ γ`, `B_* = log 2 + 2^d + 4` (`bStar`):

* **`jF_rooted_le`, `le_jF_rooted`**: `e^{−ξγB_*} jF ξ a H x ≤ jF ξ Q (H + γc(x)) x ≤ jF ξ a H x`
  (the rooted band field at the root is `H_t(x) + γ(t − b_x(t))`, `0 ≤ b_x ≤ B_*`);
* **`ae_jInt_envMap_eq_jF`**: a.s. `jF ξ a H x = J₀(Env(W^x)) = jInt ξ (envMap P W^x a (ω, ϑ)) 0` (inward radial process
  `B^x_{−t} = H_t(x)`);
* **`kappaF_rooted`**: `kappaF γ a (g + γK̄(x,·)) (z + γ cZx x) x = kappaF γ a g z x + δ(x)`,
  `δ(x) = γ(cZ_x(x) + u_θ(x))` (`deltaR`), continuous (`continuous_deltaR`).

`rooted_shift` packages (R) in the form Proposition 7.2 substitutes: for every `x`, a.s., for every phase `ϑ`,
`e^{−ξγB_*} J₀^x ≤ J_X(x)^{rooted} ≤ J₀^x` and `κ_x^{rooted} = κ_x + δ(x)`, with `κ_x = f_x(0)` the constant of
`ae_affineComp_rooted_eq`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim ConformalDimension.Chaos ConformalDimension.Field
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ}

/-! ### The inward-integral functional -/

/-- `jF ξ Q f x = ∫_0^∞ e^{ξ(f(t, x) − Qt)} dt` for a continuous field `f` on `ℝ × ℝ^d`. -/
def jF (ξ Q : ℝ) (f : C(ℝ × Rd d, ℝ)) (x : Rd d) : ℝ := ∫ t in Ioi 0, Real.exp (ξ * (f (t, x) - Q * t))

theorem measurable_jF (ξ Q : ℝ) : Measurable fun p : C(ℝ × Rd d, ℝ) × Rd d => jF ξ Q p.1 p.2 := by
  have hev : Measurable fun q : (C(ℝ × Rd d, ℝ) × Rd d) × ℝ => q.1.1 (q.2, q.1.2) :=
    measurable_contEval.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hm : Measurable fun q : (C(ℝ × Rd d, ℝ) × Rd d) × ℝ => Real.exp (ξ * (q.1.1 (q.2, q.1.2) - Q * q.2)) :=
    Real.measurable_exp.comp (measurable_const.mul (hev.sub (measurable_const.mul measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

section Band

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

theorem jF_bandC (hH : IsBandField P W H) (ξ Q : ℝ) (ω : Ω) (x : Rd d) : jF ξ Q (bandC H ω) x = jX H ξ Q x ω := by
  simp only [jF, jX, bandC_apply hH]

theorem measurable_bandC (hH : IsBandField P W H) : Measurable (bandC H) :=
  ContinuousMap.measurable_iff_eval.2 fun p => by
    simp only [bandC_apply hH]
    exact hH.measurable p.1 p.2

/-- `B_* = log 2 + 2^d + 4`: the bound of PC1's `bX_le` (`0 ≤ b_x(t) ≤ B_*`). -/
def bStar (d : ℕ) : ℝ := Real.log 2 + 2 ^ d + 4

theorem bStar_nonneg : 0 ≤ bStar d := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold bStar; positivity

/-- The rooted integrand at the root: `e^{ξ((H + γc(x))(t, x) − Qt)} = e^{ξ(H_t(x) − at)} e^{−ξγ b_x(t)}` (`t ≥ 0`,
`Q = a + γ`). -/
theorem rooted_integrand_eq (hH : IsBandField P W H) {ξ γ a Q : ℝ} (hQ : Q = a + γ) (ω : Ω) (x : Rd d) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (ξ * ((bandC H ω + γ • cTYx x) (t, x) - Q * t)) =
      Real.exp (ξ * (bandC H ω (t, x) - a * t)) * Real.exp (-(ξ * γ) * bX t x) := by
  rw [rootedBand_self hH γ ω x ht, bandC_apply hH, ← Real.exp_add, hQ]
  congr 1
  ring

/-- **(R) for `J_X`, upper bound**: `J_X(x)^{rooted} ≤ jF ξ a H x` (`0 ≤ ξ`, `0 ≤ γ`, `Q = a + γ`). -/
theorem jF_rooted_le (hd : 2 ≤ d) (hH : IsBandField P W H) {ξ γ a Q : ℝ} (hξ : 0 ≤ ξ) (hγ : 0 ≤ γ)
    (hQ : Q = a + γ) (ω : Ω) (x : Rd d) :
    jF ξ Q (bandC H ω + γ • cTYx x) x ≤ jF ξ a (bandC H ω) x := by
  set F : ℝ → ℝ := fun t => Real.exp (ξ * (bandC H ω (t, x) - a * t)) with hF
  set G : ℝ → ℝ := fun t => Real.exp (ξ * ((bandC H ω + γ • cTYx x) (t, x) - Q * t)) with hG
  have hGc : Continuous G := by
    simp only [hG]; fun_prop
  have hGF : ∀ t ∈ Ioi (0 : ℝ), G t ≤ F t := fun t ht => by
    simp only [hG]
    rw [rooted_integrand_eq hH hQ ω x (le_of_lt ht)]
    refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    have := bX_nonneg t x
    have : 0 ≤ ξ * γ := mul_nonneg hξ hγ
    nlinarith
  by_cases hFi : IntegrableOn F (Ioi 0)
  · have hGi : IntegrableOn G (Ioi 0) := by
      refine Integrable.mono' hFi hGc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hGF t ht
    exact setIntegral_mono_on hGi hFi measurableSet_Ioi hGF
  · have : ¬IntegrableOn G (Ioi 0) := by
      intro hGi
      apply hFi
      refine Integrable.mono' (hGi.const_mul (Real.exp (ξ * γ * bStar d))) ?_ ?_
      · have hFc : Continuous F := by simp only [hF]; fun_prop
        exact hFc.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        simp only [hG]
        rw [rooted_integrand_eq hH hQ ω x (le_of_lt ht), mul_comm (Real.exp (ξ * γ * bStar d)), mul_assoc,
          ← Real.exp_add]
        refine le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp ?_)
        have := bX_le hd t x
        have : 0 ≤ ξ * γ := mul_nonneg hξ hγ
        unfold bStar
        nlinarith
    show ∫ t in Ioi 0, G t ≤ ∫ t in Ioi 0, F t
    rw [integral_undef this, integral_undef hFi]

/-- **(R) for `J_X`, lower bound**: `e^{−ξγB_*} jF ξ a H x ≤ J_X(x)^{rooted}` (`0 ≤ ξ`, `0 ≤ γ`, `Q = a + γ`). -/
theorem le_jF_rooted (hd : 2 ≤ d) (hH : IsBandField P W H) {ξ γ a Q : ℝ} (hξ : 0 ≤ ξ) (hγ : 0 ≤ γ)
    (hQ : Q = a + γ) (ω : Ω) (x : Rd d) :
    Real.exp (-(ξ * γ * bStar d)) * jF ξ a (bandC H ω) x ≤ jF ξ Q (bandC H ω + γ • cTYx x) x := by
  set F : ℝ → ℝ := fun t => Real.exp (ξ * (bandC H ω (t, x) - a * t)) with hF
  set G : ℝ → ℝ := fun t => Real.exp (ξ * ((bandC H ω + γ • cTYx x) (t, x) - Q * t)) with hG
  have hGc : Continuous G := by
    simp only [hG]; fun_prop
  have hFc : Continuous F := by
    simp only [hF]; fun_prop
  have hFG : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(ξ * γ * bStar d)) * F t ≤ G t := fun t ht => by
    simp only [hG, hF]
    rw [rooted_integrand_eq hH hQ ω x (le_of_lt ht), mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have := bX_le hd t x
    have : 0 ≤ ξ * γ := mul_nonneg hξ hγ
    unfold bStar at *
    nlinarith
  show Real.exp (-(ξ * γ * bStar d)) * ∫ t in Ioi 0, F t ≤ ∫ t in Ioi 0, G t
  rw [← integral_const_mul]
  by_cases hGi : IntegrableOn G (Ioi 0)
  · have hFi : IntegrableOn (fun t => Real.exp (-(ξ * γ * bStar d)) * F t) (Ioi 0) := by
      refine Integrable.mono' hGi (continuous_const.mul hFc).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact hFG t ht
    exact setIntegral_mono_on hFi hGi measurableSet_Ioi hFG
  · have : ¬IntegrableOn (fun t => Real.exp (-(ξ * γ * bStar d)) * F t) (Ioi 0) := by
      intro hFi
      apply hGi
      refine Integrable.mono' (hFi.const_mul (Real.exp (ξ * γ * bStar d))) hGc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul]
      simp only [hF]
      rw [rooted_integrand_eq hH hQ ω x (le_of_lt ht)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by
        have := bX_nonneg t x
        have : 0 ≤ ξ * γ := mul_nonneg hξ hγ
        nlinarith))
    rw [integral_undef this, integral_undef hGi]

/-- **`J₀` of the translated environment**: for every `x`, a.s., for every phase `ϑ`,
`J₀(Env(W^x)) = ∫_{v ≤ 0} e^{ξ w(v)} dv = ∫_0^∞ e^{ξ(H_t(x) − at)} dt = jF ξ a H x` (`B^x_{−t} = H_t(x)`). -/
theorem ae_jInt_envMap_eq_jF [NeZero d] (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (ξ a : ℝ) (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 = jF ξ a (bandC H ω) x := by
  filter_upwards [hH.ae_eq_radialBM hW x] with ω hω ϑ
  have e := integral_comp_neg_Iic (0 : ℝ)
    (fun t => Real.exp (ξ * (envMap P (wnTranslate W x) a (ω, ϑ)).1 (-t)))
  simp only [neg_neg, neg_zero] at e
  rw [Radial.jInt, e, jF]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [envMap, Radial.driftAdd_apply, bandC_apply hH, hω t (le_of_lt ht)]
  congr 1
  ring

end Band

/-! ### The functional `κ` -/

/-- `kappaF γ a g z x = z(x) + ⟨g, θ⟩ + γ(2 sphLog(x) + κ_d) + a c_K` (`= κ_x` at `(g, z) = (h̄, Z)`). -/
def kappaF [NeZero d] (γ a : ℝ) (g : DistRd d) (z : C(Rd d, ℝ)) (x : Rd d) : ℝ :=
  z x + g (theta d) + γ * (2 * sphLog d x + GMCTilings.kappaSphere d) + a * cK d

theorem measurable_kappaF [NeZero d] (hd : 2 ≤ d) (γ a : ℝ) :
    Measurable fun q : (DistRd d × C(Rd d, ℝ)) × Rd d => kappaF γ a q.1.1 q.1.2 q.2 := by
  have h1 : Measurable fun q : (DistRd d × C(Rd d, ℝ)) × Rd d => q.1.2 q.2 :=
    measurable_contEval.comp (measurable_fst.snd.prodMk measurable_snd)
  have h2 : Measurable fun q : (DistRd d × C(Rd d, ℝ)) × Rd d => q.1.1 (theta d) :=
    (measurable_distOn_apply (theta d)).comp measurable_fst.fst
  have h3 : Measurable fun q : (DistRd d × C(Rd d, ℝ)) × Rd d => sphLog d q.2 :=
    (continuous_sphLog hd).measurable.comp measurable_snd
  exact ((h1.add h2).add (measurable_const.mul ((measurable_const.mul h3).add_const _))).add_const _

section Kappa

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem kappaX_eq_kappaF [NeZero d] (γ a : ℝ) (x : Rd d) (ω : Ω) :
    kappaX γ a P W x ω = kappaF γ a (hbar P W ω) (coarseC P W ω) x := rfl

/-- `κ_x` is continuous in `x` for every `ω`. -/
theorem continuous_kappaX [NeZero d] (hd : 2 ≤ d) (γ a : ℝ) (ω : Ω) : Continuous fun x => kappaX γ a P W x ω :=
  (((continuous_coarsePt P W ω).add continuous_const).add
    (continuous_const.mul ((continuous_const.mul (continuous_sphLog hd)).add continuous_const))).add continuous_const

/-- `(ω, x) ↦ κ_x(ω)` is jointly measurable. -/
theorem measurable_kappaX [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (γ a : ℝ) :
    Measurable fun p : Ω × Rd d => kappaX γ a P W p.2 p.1 := by
  have hh : Measurable fun ω : Ω => hbar P W ω (theta d) :=
    (measurable_distOn_apply (theta d)).comp (isNormalizedLGF_hbar hd hW).1.measurable
  exact (((measurable_coarsePt_uncurry hW).add (hh.comp measurable_fst)).add
    (measurable_const.mul ((measurable_const.mul ((continuous_sphLog hd).measurable.comp measurable_snd)).add_const
      _))).add_const _

end Kappa

/-- **The shift of `κ` under rooting**: `δ(x) = γ(cZ_x(x) + u_θ(x))`. -/
def deltaR (d : ℕ) [NeZero d] (γ : ℝ) (x : Rd d) : ℝ := γ * (cZ d x x + kernelPotC d (theta d) x)

theorem continuous_deltaR [NeZero d] (γ : ℝ) : Continuous (deltaR d γ) := by
  have h1 : Continuous fun x : Rd d => cZ d x x := by
    have h := (continuous_cZ (d := d)).comp' (continuous_id.prodMk continuous_id)
    exact h
  exact continuous_const.mul (h1.add (kernelPotC d (theta d)).continuous)

/-- **(R) for `κ`**: `κ^{rooted} = κ + δ(x)`, i.e. `kappaF γ a (g + γK̄(x,·)) (z + γ cZx x) x = kappaF γ a g z x + δ(x)`. -/
theorem kappaF_rooted [NeZero d] (hd : 2 ≤ d) (γ a : ℝ) (g : DistRd d) (z : C(Rd d, ℝ)) (x : Rd d) :
    kappaF γ a (g + GMCTilings.Normalizer.insF γ x) (z + γ • cZx d x) x = kappaF γ a g z x + deltaR d γ x := by
  simp only [kappaF, deltaR, ContinuousMap.add_apply, ContinuousMap.smul_apply, cZx_apply, smul_eq_mul, add_apply,
    insF_apply_eq_kernelPotC hd]
  ring

/-! ### (R) in the form Proposition 7.2 substitutes -/

section Packaged

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

/-- **The shift rule (R)** (blueprint C §C.7.3.2): for every root `x`, almost surely, for every phase `ϑ`, with
`J₀^x = J₀(Env(W^x))`:
`e^{−ξγB_*} J₀^x ≤ J_X(x)^{rooted} ≤ J₀^x` and `κ_x^{rooted} = κ_x + δ(x)`, where the rooted quantities are the
functionals `jF`, `kappaF` evaluated at the rooted inputs `(h̄ + γK̄(x,·), H + γc_·(x), Z + γ cZ_·(x))` of
`lintegral_canonGMC_rooted_coarse` and `κ_x = f_x(0)` is the constant of `ae_affineComp_rooted_eq`. -/
theorem rooted_shift [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (hH : IsBandField P W H) {ξ γ a Q : ℝ}
    (hξ : 0 ≤ ξ) (hγ : 0 ≤ γ) (hQ : Q = a + γ) (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      Real.exp (-(ξ * γ * bStar d)) * Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ≤
          jF ξ Q (bandC H ω + γ • cTYx x) x ∧
        jF ξ Q (bandC H ω + γ • cTYx x) x ≤ Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ∧
        kappaF γ a (hbar P W ω + GMCTilings.Normalizer.insF γ x) (coarseC P W ω + γ • cZx d x) x =
          kappaX γ a P W x ω + deltaR d γ x := by
  filter_upwards [ae_jInt_envMap_eq_jF hH hW ξ a x] with ω hω ϑ
  rw [hω ϑ, kappaX_eq_kappaF]
  exact ⟨le_jF_rooted hd hH hξ hγ hQ ω x, jF_rooted_le hd hH hξ hγ hQ ω x, kappaF_rooted hd γ a _ _ x⟩

/-- **The environment field `F = H − ξ⁻¹ log J₀` in rooted coordinates** (blueprint C §C.5.1.2, C.7.3.4): for every
root `x`, almost surely, for every phase `ϑ` and every continuous `g`,
`F(Env(W^x)) + g = τ_x R_x + (g − f_x − ξ⁻¹ log J₀(Env(W^x)))` (`Q = a + γ`). -/
theorem ae_addFun_envF_eq [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ a Q : ℝ} (ξ : ℝ) (hQ : Q = a + γ)
    (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle, ∀ g : C(Rd d, ℝ),
      addFun (envF a Q ξ (envMap P (wnTranslate W x) a (ω, ϑ))) g =
        addFun (affineComp 1 x (hbar P W ω + GMCTilings.Normalizer.insF γ x))
          (g - fX γ a P W x ω - ContinuousMap.const (Rd d)
            (ξ⁻¹ * Real.log (Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0))) := by
  filter_upwards [ae_affineComp_rooted_eq hd hW hQ x] with ω hω ϑ g
  rw [hω ϑ, addFun_addFun, envF, addConst, addFun_addFun]
  congr 1
  ext z
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  ring

end Packaged

end ConformalDimension.Rooting
