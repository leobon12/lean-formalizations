import ConformalDimension.Radial.PB12Limit
import ConformalDimension.Main.Prop72ProofIdent

/-!
# The cut-off sequence of the environment metric is a.s. monotone and locally uniformly Cauchy (packet PB-12, part 2)

`ae_isMonoCauchy_envCut`: for every continuous `f`, `P₀`-almost surely the cut-off metrics
`envCutMetric D γ a ξ n e f = D(h(e) − γ log max(|·|, 1/(n+1)) − a c_K − ξ⁻¹ log J₀(e) + f)` form a monotone, locally
uniformly Cauchy sequence (PC7's `IsMonoCauchy`), so that `envMetric D γ a ξ e f` is their supremum (not the junk value).

Proof (transport, as PC7 announced). On the standard white noise `W` (on `ℕ → ℝ`), for Lebesgue-a.e. root `x` and a.s., the
cut-off metrics at `Env(W^x)` are the translates `τ_x D(h̄ + ψ_{x,n} + g_{x,f})` (PC7's `ae_envCutField_eq`, property (IV)
at the fixed point `x`), nondecreasing in `n` (property (III) at `h̄`) and uniformly convergent (PC4b's
`ae_ae_tendstoUniformly_cut`); hence `IsMonoCauchy` (`isMonoCauchy_of_tendstoUniformly`). Fix one such `x`. The event
`{e | IsMonoCauchy …}` is measurable (PC7's `measurableSet_isMonoCauchy`) and `Env(W^x)` has the law `P₀` under
`P ⊗ Haar` (PB5's `map_envMap_wnTranslate`), so the event has full `P₀`-measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB12

open HigherDimLQGMetric GMCTilings.Normalizer ConformalDimension.Rooting ConformalDimension.Chaos
  ConformalDimension.Field ConformalDimension.Prop72Proof
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ} [NeZero d]

/-- At a fixed root `x` (good for PC4b's uniform approximation), a.s. for every phase the cut-off sequence of the
environment at `Env(W^x)` is `IsMonoCauchy`. -/
theorem ae_ae_isMonoCauchy_envCut {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hd : 2 ≤ d) {γ ξ Q : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      IsMonoCauchy (fun n => envCutMetric D γ a ξ n (envMap P (wnTranslate W x) a (ω, ϑ)) f) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hh := isNormalizedLGF_hbar hd hW
  have hweyl := hD.weyl P (hbar P W) hh.1.isLGFPlusCont
  filter_upwards [ae_ae_tendstoUniformly_cut hd hγ hγ2 hξ hD hh] with x hx f
  have hIV : ∀ᵐ ω ∂P, ∀ n : ℕ,
      D (affineComp 1 x (addFun (hbar P W ω) (cutInsCM hd γ n x + gX hd γ a ξ P W x f ω))) =
        transl x (D (addFun (hbar P W ω) (cutInsCM hd γ n x + gX hd γ a ξ P W x f ω))) := by
    refine ae_all_iff.2 fun n => ?_
    have hY : IsLGFPlusCont (fun ω => addFun (hbar P W ω) (cutInsCM hd γ n x + gX hd γ a ξ P W x f ω)) P :=
      hh.1.isLGFPlusCont.addFun (measurable_const.add (measurable_gX hd hW γ a ξ x f))
    exact ae_eq_affine_translate hD hY x
  filter_upwards [hx, hIV, hweyl, ae_envCutField_eq hd hW γ a ξ x f] with ω hconv hIVω hwω hfield ϑ
  set g := gX hd γ a ξ P W x f ω with hg
  have hcut : ∀ n, envCutMetric D γ a ξ n (envMap P (wnTranslate W x) a (ω, ϑ)) f =
      transl x (D (addFun (hbar P W ω) (cutInsCM hd γ n x + g))) := fun n => by
    rw [envCutMetric, hfield ϑ n, hIVω n]
  have hfun : (fun n => envCutMetric D γ a ξ n (envMap P (wnTranslate W x) a (ω, ϑ)) f) =
      fun n => transl x (D (addFun (hbar P W ω) (cutInsCM hd γ n x + g))) := funext hcut
  rw [hfun]
  refine isMonoCauchy_of_tendstoUniformly (L := transl x (D (addFun (hbar P W ω + insF γ x) g)))
    (fun n p => ?_) ?_
  · rw [transl_apply, transl_apply]
    have h1 := hwω (cutInsCM hd γ n x + g) (p.1 + x) (p.2 + x)
    have h2 := hwω (cutInsCM hd γ (n + 1) x + g) (p.1 + x) (p.2 + x)
    have hmono := weylScale_mono_of_le (D := D (hbar P W ω)) (z := p.1 + x) (w := p.2 + x)
      (f := cutInsCM hd γ n x + g) (g := cutInsCM hd γ (n + 1) x + g) hξ.le (fun y => by
        simp only [ContinuousMap.add_apply, cutInsCM_apply]
        linarith [cutIns_le_succ (d := d) hγ.le n x y])
    rw [h1, h2] at hmono
    exact (ENNReal.ofReal_le_ofReal_iff (ContMetric.nonneg _ _ _)).1 hmono
  · have hc := (hconv g).comp (fun p : Rd d × Rd d => (p.1 + x, p.2 + x))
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

/-- **The cut-off sequence is a.s. `IsMonoCauchy` under `P₀`** (for every continuous `f`; `2 ≤ d`, `0 < γ`,
`γ² < 2d`, `ξ > 0`, `D` strong at any `Q`, any drift `a`). -/
theorem ae_isMonoCauchy_envCut (hd : 2 ≤ d) {γ ξ Q : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) (a : ℝ) (f : C(Rd d, ℝ)) :
    ∀ᵐ e ∂(envLaw₀ d a (residualLaw d)), IsMonoCauchy (fun n => envCutMetric D γ a ξ n e f) := by
  have hW := isWhiteNoise_stdWN (d := d)
  have : IsProbabilityMeasure LQGDimension.ExistAsm.stdP := hW.isProbabilityMeasure
  obtain ⟨x, hx⟩ := (ae_ae_isMonoCauchy_envCut hd hγ hγ2 hξ hD hW a).exists
  have hxf := hx f
  rw [← map_envMap_wnTranslate hW x a]
  have hm : MeasurableSet {e : envSpace d | IsMonoCauchy (fun n => envCutMetric D γ a ξ n e f)} :=
    measurableSet_isMonoCauchy (M := fun e n => envCutMetric D γ a ξ n e f)
      fun n => measurable_envCutMetric hD.measurable γ a ξ n f
  rw [ae_map_iff (measurable_envMap (isWhiteNoise_wnTranslate hW x) a).aemeasurable hm]
  have h2 := Measure.quasiMeasurePreserving_fst (μ := LQGDimension.ExistAsm.stdP)
    (ν := (circleLaw : Measure UnitAddCircle)) |>.ae hxf
  filter_upwards [h2] with q hq
  exact hq q.2

end ConformalDimension.Radial.PB12
