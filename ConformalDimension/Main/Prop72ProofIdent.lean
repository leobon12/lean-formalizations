import ConformalDimension.Main.Prop51Input
import ConformalDimension.Rooting.RootApprox
import ConformalDimension.Rooting.RootTranslate
import ConformalDimension.Rooting.RFieldIdentity
import ConformalDimension.Rooting.LocalComparisonTranslate

/-!
# Proof of Proposition 7.2, step 1: the environment metric at a sampled root (packet PC7)

White noise `W` on `(Ω, P)` (`Ω : Type`), `h̄ = hbar P W`, `R_x = h̄ + γK̄(x,·)` (`insF γ x`), `W^x = wnTranslate W x`,
`Env(W^x) = envMap P W^x a (·, ϑ)` (law `P₀` for every `x`), `τ_x = transl x` on metrics.

**`ae_ae_envMetric_eq`.** For Lebesgue-a.e. root `x`, for every continuous `f`, almost surely, for every phase `ϑ`:
`envMetric D γ a ξ (Env(W^x)) f = τ_x D(R_x + g_{x,f})` with the explicit continuous function
`g_{x,f}(y) = f(y − x) − c_x − a c_K − ξ⁻¹ log J₀^x + γ(sphPot(x) + sphPot(y) − κ_d)` (`gX`), where
`c_x = Z_x + ⟨h̄, θ⟩` (`cX`, PC7a) and `J₀^x = J₀(Env(W^x))` (`j0`).

Proof. For every `n` the cut-off field of the environment is the translate of an LGF-plus-continuous field:
`F_n(Env(W^x)) + f = τ_x(h̄ + ψ_{x,n} + g_{x,f})` (`ψ_{x,n} = cutInsCM hd γ n x`, PC4b), by PC7a's
`τ_x h̄ = h^{(3.1)}(W^x) + c_x` and PB5's `h(Env(W^x)) = h^{(3.1)}(W^x)` (`envCutMetric_envMap_eq`). Property (IV) of `D` at
the FIXED point `x` (r = 1) gives `D(τ_x(h̄ + ψ_{x,n} + g)) = τ_x D(h̄ + ψ_{x,n} + g)` a.s. (countably many `n`). These
metrics increase in `n` (property (III) at `h̄` and `ψ_{x,n} ↑`) and converge uniformly to `τ_x D(R_x + g)` (PC4b's
`ae_ae_tendstoUniformly_cut`), so the limit metric of the sequence (`limMetric_eq_of_tendstoUniformly`) is
`τ_x D(R_x + g)`. No translation covariance at random points is used (ruling C10).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Prop72Proof

open HigherDimLQGMetric GMCTilings.Normalizer ConformalDimension.Rooting ConformalDimension.Chaos
  ConformalDimension.Field
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ}

/-- The cut-off insertion increases with the cut-off index (`γ ≥ 0`). -/
theorem cutIns_le_succ {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (x y : Rd d) :
    cutIns d γ n x y ≤ cutIns d γ (n + 1) x y := by
  have hpos : 0 < max ‖x - y‖ (1 / (((n + 1 : ℕ) : ℝ) + 1)) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hle : max ‖x - y‖ (1 / (((n + 1 : ℕ) : ℝ) + 1)) ≤ max ‖x - y‖ (1 / ((n : ℝ) + 1)) := by
    refine max_le_max le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
    push_cast; linarith
  have hlog := Real.log_le_log hpos hle
  simp only [cutIns]
  exact mul_le_mul_of_nonneg_left (by linarith) hγ

section Defs

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω]

/-- The random constant `c_x = Z_x + ⟨h̄, θ⟩` of PC7a's `τ_x h̄ = h^{(3.1)}(W^x) + c_x`. -/
def cX (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (ω : Ω) : ℝ := coarsePt P W x ω + hbar P W ω (theta d)

/-- `J₀^x = J₀(Env(W^x))` (it does not depend on the phase, `jInt_envMap_eq`). -/
def j0 (ξ a : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, 0)) 0

theorem jInt_envMap_eq (ξ a : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (ω : Ω) (ϑ : UnitAddCircle) :
    Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 = j0 ξ a P W x ω := rfl

/-- The continuous function `g_{x,f}(y) = f(y − x) − c_x − a c_K − ξ⁻¹ log J₀^x + γ(sphPot x + sphPot y − κ_d)`. -/
def gX (hd : 2 ≤ d) (γ a ξ : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (f : C(Rd d, ℝ)) (ω : Ω) :
    C(Rd d, ℝ) :=
  ⟨fun y => f (y - x) - cX P W x ω - a * cK d - ξ⁻¹ * Real.log (j0 ξ a P W x ω) +
      γ * (sphPot d x + sphPot d y - GMCTilings.kappaSphere d), by
    have hs := continuous_sphPot (d := d) hd
    exact ((((f.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const).sub continuous_const).sub
      continuous_const).add (continuous_const.mul ((continuous_const.add hs).sub continuous_const))⟩

theorem gX_apply (hd : 2 ≤ d) (γ a ξ : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (f : C(Rd d, ℝ)) (ω : Ω)
    (y : Rd d) :
    gX hd γ a ξ P W x f ω y = f (y - x) - cX P W x ω - a * cK d - ξ⁻¹ * Real.log (j0 ξ a P W x ω) +
      γ * (sphPot d x + sphPot d y - GMCTilings.kappaSphere d) := rfl

variable {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem measurable_cX (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (x : Rd d) : Measurable (cX P W x) :=
  (measurable_coarsePt hW x).add
    ((measurable_distOn_apply (theta d)).comp (isNormalizedLGF_hbar hd hW).1.measurable)

theorem measurable_j0 (hW : IsWhiteNoise P W) (ξ a : ℝ) (x : Rd d) : Measurable (j0 ξ a P W x) := by
  have h1 : Measurable fun ω : Ω => envMap P (wnTranslate W x) a (ω, 0) :=
    (measurable_envMap (isWhiteNoise_wnTranslate hW x) a).comp (measurable_id.prodMk measurable_const)
  have h2 := (Radial.measurable_jInt_uncurry (d := d) ξ).comp ((measurable_const (a := (0 : ℝ))).prodMk h1)
  exact h2

theorem measurable_gX (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (γ a ξ : ℝ) (x : Rd d) (f : C(Rd d, ℝ)) :
    Measurable (gX hd γ a ξ P W x f) := by
  refine ContinuousMap.measurable_iff_eval.2 fun y => ?_
  simp only [gX_apply]
  exact (((measurable_const.sub (measurable_cX hd hW x)).sub measurable_const).sub
    (measurable_const.mul (Real.measurable_log.comp (measurable_j0 hW ξ a x)))).add measurable_const

/-- **The cut-off field of the environment at `Env(W^x)` as a translate**: for every `x`, a.s., for every phase and every
`n`, `h(Env(W^x)) + envCutW n + f = τ_x(h̄ + ψ_{x,n} + g_{x,f})` as distributions. -/
theorem ae_envCutField_eq (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (γ a ξ : ℝ) (x : Rd d) (f : C(Rd d, ℝ)) :
    ∀ᵐ ω ∂P, ∀ (ϑ : UnitAddCircle) (n : ℕ),
      addFun (envField a (envMap P (wnTranslate W x) a (ω, ϑ)))
          (envCutW γ a ξ n (envMap P (wnTranslate W x) a (ω, ϑ)) + f) =
        affineComp 1 x (addFun (hbar P W ω) (cutInsCM hd γ n x + gX hd γ a ξ P W x f ω)) := by
  filter_upwards [ae_affineComp_hbar hW x] with ω hω ϑ n
  rw [envField_envMap_wnTranslate, affineComp_addFun one_pos, hω, addConst, addFun_addFun]
  congr 1
  ext z
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, affinePt_apply, one_smul, cutInsCM_apply,
    ContinuousMap.const_apply, gX_apply, envCutW_apply, cutIns, add_sub_cancel_right, jInt_envMap_eq, cX]
  rw [show x - (z + x) = -z by abel, norm_neg]
  ring

end Defs

section Ident

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {γ ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- **The environment metric at a sampled root** (blueprint C §C.7.3.4 (ii) input; rulings C10, C14): for
Lebesgue-a.e. root `x`, for every continuous `f`, a.s., for every phase `ϑ`,
`envMetric D γ a ξ (Env(W^x)) f = τ_x D(R_x + g_{x,f})`. -/
theorem ae_ae_envMetric_eq (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      envMetric D γ a ξ (envMap P (wnTranslate W x) a (ω, ϑ)) f =
        transl x (D (addFun (hbar P W ω + insF γ x) (gX hd γ a ξ P W x f ω))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hh := isNormalizedLGF_hbar hd hW
  have hweyl := hD.weyl P (hbar P W) hh.1.isLGFPlusCont
  filter_upwards [ae_ae_tendstoUniformly_cut hd hγ hγ2 hξ hD hh] with x hx f
  -- (IV) at the fixed point `x` for the fields `h̄ + ψ_{x,n} + g_{x,f}`, all `n`
  have hIV : ∀ᵐ ω ∂P, ∀ n : ℕ,
      D (affineComp 1 x (addFun (hbar P W ω) (cutInsCM hd γ n x + gX hd γ a ξ P W x f ω))) =
        transl x (D (addFun (hbar P W ω) (cutInsCM hd γ n x + gX hd γ a ξ P W x f ω))) := by
    refine ae_all_iff.2 fun n => ?_
    have hY : IsLGFPlusCont (fun ω => addFun (hbar P W ω) (cutInsCM hd γ n x + gX hd γ a ξ P W x f ω)) P :=
      hh.1.isLGFPlusCont.addFun (measurable_const.add (measurable_gX hd hW γ a ξ x f))
    exact ae_eq_affine_translate hD hY x
  filter_upwards [hx, hIV, hweyl, ae_envCutField_eq hd hW γ a ξ x f] with ω hconv hIVω hwω hfield ϑ
  set g := gX hd γ a ξ P W x f ω with hg
  -- the cut-off metrics of the environment are the translates
  have hcut : ∀ n, envCutMetric D γ a ξ n (envMap P (wnTranslate W x) a (ω, ϑ)) f =
      transl x (D (addFun (hbar P W ω) (cutInsCM hd γ n x + g))) := fun n => by
    rw [envCutMetric, hfield ϑ n, hIVω n]
  have hfun : (fun n => envCutMetric D γ a ξ n (envMap P (wnTranslate W x) a (ω, ϑ)) f) =
      fun n => transl x (D (addFun (hbar P W ω) (cutInsCM hd γ n x + g))) := funext hcut
  rw [envMetric, hfun]
  refine limMetric_eq_of_tendstoUniformly (fun n p => ?_) ?_
  · -- monotone in `n` (property (III) at `h̄`, the weights increase)
    rw [transl_apply, transl_apply]
    have h1 := hwω (cutInsCM hd γ n x + g) (p.1 + x) (p.2 + x)
    have h2 := hwω (cutInsCM hd γ (n + 1) x + g) (p.1 + x) (p.2 + x)
    have hmono := weylScale_mono_of_le (D := D (hbar P W ω)) (z := p.1 + x) (w := p.2 + x)
      (f := cutInsCM hd γ n x + g) (g := cutInsCM hd γ (n + 1) x + g) hξ.le (fun y => by
        simp only [ContinuousMap.add_apply, cutInsCM_apply]
        linarith [cutIns_le_succ (d := d) hγ.le n x y])
    rw [h1, h2] at hmono
    exact (ENNReal.ofReal_le_ofReal_iff (ContMetric.nonneg _ _ _)).1 hmono
  · -- uniform convergence of the translates (PC4b)
    have hc := (hconv g).comp (fun p : Rd d × Rd d => (p.1 + x, p.2 + x))
    have e1 : (fun (n : ℕ) (p : Rd d × Rd d) => (transl x (D (addFun (hbar P W ω) (cutInsCM hd γ n x + g)))).1 p) =
        fun n => (fun p => (D (addFun (hbar P W ω) (cutInsCM hd γ n x + g))).1 p) ∘
          (fun p : Rd d × Rd d => (p.1 + x, p.2 + x)) := by
      funext n ⟨u, v⟩
      simp only [Function.comp_apply, transl_apply]
    have e2 : (fun p => (transl x (D (addFun (hbar P W ω + insF γ x) g))).1 p) =
        (fun p => (D (addFun (hbar P W ω + insF γ x) g)).1 p) ∘ (fun p : Rd d × Rd d => (p.1 + x, p.2 + x)) := by
      funext ⟨u, v⟩
      simp only [Function.comp_apply, transl_apply]
    rw [e1, e2]
    exact hc

end Ident

end ConformalDimension.Prop72Proof
