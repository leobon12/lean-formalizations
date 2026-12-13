import ConformalDimension.Chaos.BandField
import MinkowskiContent.Field.Scaling

/-!
# CH-VER: versions of the band field and the rescaled noise (blueprint CHAOS §4.2, MK-B FB)

Source: CD l. 862–864 ("`(X − H_n)(z + e^{−n}·)` has the law of `X` and is independent of the coarse noise through
time `n`"); MK (6.2)/(6.7). Packet P-MK-CH-VER of `planning/PACKETS-MK.md` (infrastructure, closes no graph node).

* `IsBandField.ae_forall_eq`: two continuous versions of the band field (`ConformalDimension.Chaos.IsBandField`) of the
  same noise are indistinguishable (agree a.s. at every `(t, x)` simultaneously).
* `simL2_bandT`: `V_T (bandT s u) = bandT (t + s) (z + e^{−t} u) − bandT t (z + e^{−t} u)` in `WN d`
  (`T u = z + e^{−t} u`, `0 ≤ s, t`; HigherDimLFPP `bandVec_sim` plus `bandT_sub_bandT`).
* **headline** `ae_bandField_wnScale`: a.s., for all `s ≥ 0` and `u`, the band field of the rescaled noise
  `W ∘ V_T = MinkowskiContent.Field.wnScale W e^{−t} z` is the increment `H_{t+s}(z + e^{−t}u) − H_t(z + e^{−t}u)` of
  the band field of `W`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec simL2)
open HigherDimLQGMetric (kappa0)

namespace CriticalCase.Chaos

open ConformalDimension.Chaos (bandT bandField IsBandField isBandField_bandField)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Versions are indistinguishable**: two jointly continuous versions of the band field of the same noise agree
a.s. at every `(t, x)` simultaneously (agreement on a countable dense set of `ℝ × ℝ^d`, then continuity). -/
theorem IsBandField.ae_forall_eq {H H' : ℝ → Rd d → Ω → ℝ} (h : IsBandField P W H) (h' : IsBandField P W H') :
    ∀ᵐ ω ∂P, ∀ t x, H t x ω = H' t x ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ × Rd d)
  have := hDc.to_subtype
  have hD : ∀ᵐ ω ∂P, ∀ p : D, H (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω = H' (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω :=
    ae_all_iff.2 fun p => (h.ae_eq _ _).trans (h'.ae_eq _ _).symm
  filter_upwards [hD] with ω hω t x
  have heq := Continuous.ext_on hDd (h.continuous ω) (h'.continuous ω) fun p hp => hω ⟨p, hp⟩
  exact congr_fun heq (t, x)

/-- **The band vectors under the rescaling** `T u = z + e^{−t} u`: for `0 ≤ t`, `0 ≤ s`,
`V_T (bandT s u) = bandT (t + s) (T u) − bandT t (T u)`. -/
theorem simL2_bandT {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (z u : Rd d) :
    simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z (Real.exp_pos (-t)) (bandT s u) =
      bandT (t + s) (z + Real.exp (-t) • u) - bandT t (z + Real.exp (-t) • u) := by
  rw [ConformalDimension.Chaos.bandT_sub_bandT ht (by linarith)]
  have h := HigherDimLFPP.bandVec_sim ConformalDimension.Field.isLFPPKernel_kappa0
    (LinearIsometryEquiv.refl ℝ (Rd d)) z (Real.exp_pos (-t)) (Real.exp_pos (-(t + s))) (Real.exp (-t)) u
  rw [LinearIsometryEquiv.coe_refl, id] at h
  rw [h, div_self (Real.exp_pos _).ne', ← Real.exp_sub, show -(t + s) - -t = -s by ring]
  rfl

/-- The increment field `(s, u) ↦ H_{t + s⁺}(z + e^{−t}u) − H_t(z + e^{−t}u)` is a continuous version of the band field
of the rescaled noise `wnScale W e^{−t} z`. -/
theorem isBandField_wnScale_incr (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d) :
    IsBandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t)) z)
      (fun s u ω => bandField P W (t + max s 0) (z + Real.exp (-t) • u) ω -
        bandField P W t (z + Real.exp (-t) • u) ω) := by
  have hH := isBandField_bandField hW
  refine ⟨fun ω => ?_, fun s u => ?_, fun s u => ?_⟩
  · have hT : Continuous fun p : ℝ × Rd d => z + Real.exp (-t) • p.2 :=
      continuous_const.add (continuous_snd.const_smul (Real.exp (-t)))
    have h1 : Continuous fun p : ℝ × Rd d => bandField P W (t + max p.1 0) (z + Real.exp (-t) • p.2) ω :=
      (hH.continuous ω).comp ((continuous_const.add (continuous_fst.max continuous_const)).prodMk hT)
    have h2 : Continuous fun p : ℝ × Rd d => bandField P W t (z + Real.exp (-t) • p.2) ω :=
      (hH.continuous ω).comp (continuous_const.prodMk hT)
    exact h1.sub h2
  · exact (hH.measurable _ _).sub (hH.measurable _ _)
  · show _ =ᵐ[P] fun ω => W (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z (Real.exp_pos (-t)) (bandT s u)) ω
    rw [← ConformalDimension.Chaos.bandT_max_zero s u, simL2_bandT ht (le_max_right s 0)]
    filter_upwards [hW.sub_ae (bandT (t + max s 0) (z + Real.exp (-t) • u)) (bandT t (z + Real.exp (-t) • u)),
      hH.ae_eq (t + max s 0) (z + Real.exp (-t) • u), hH.ae_eq t (z + Real.exp (-t) • u)] with ω h1 h2 h3
    rw [h1, h2, h3]

/-- **CH-VER headline** (= MK-B FB; infrastructure, recorded reason: KTH-1's (6.7), CH-DEC of CD). -/
theorem ae_bandField_wnScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
      ConformalDimension.Chaos.bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t)) z) s u ω =
        ConformalDimension.Chaos.bandField P W (t + s) (z + Real.exp (-t) • u) ω -
          ConformalDimension.Chaos.bandField P W t (z + Real.exp (-t) • u) ω := by
  have hW' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t)) z
  filter_upwards [IsBandField.ae_forall_eq (isBandField_bandField hW') (isBandField_wnScale_incr hW ht z)]
    with ω hω s hs u
  rw [hω s u, max_eq_left hs]

end CriticalCase.Chaos
