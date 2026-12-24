import StrongConfluence.StatementCheckPin
import PositiveQMetric.Lit.CMEquivalence

/-!
# Limits of LFPP: the shifted field after repinning has equivalent law (Cameron–Martin)

`repin ρ g = g - (g,ρ)`. For the pinned field `h` and a test function `f`, the law of `h + f - (f,ρ)` is absolutely continuous with respect to the law of `h` (`shift_ac`).
The library has this for the pin by the unit sphere; `repin` carries it over.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (ofCont addFun addConst shiftNorm)
open scoped Distributions ENNReal

namespace StrongConfluence.Lfp

variable {d : ℕ}

theorem addF_add_const (g : Dist (Space d)) (a b : ℝ) : addF (addF g fun _ => a) (fun _ => b) = addF g fun _ => a + b := by
  change g + ofCont (ContinuousMap.const _ a) + ofCont (ContinuousMap.const _ b) = g + ofCont (ContinuousMap.const _ (a + b))
  rw [add_assoc, ← HigherDimLQGMetric.ofCont_add]; rfl

theorem addF_zero (g : Dist (Space d)) : (addF g fun _ => 0) = g := by
  change g + Distribution.ofFun ⊤ (0 : Space d → ℝ) volume ⊤ = g
  rw [Distribution.ofFun_zero, add_zero]

theorem addF_right_comm (g : Dist (Space d)) (f f' : Space d → ℝ) : addF (addF g f) f' = addF (addF g f') f := add_right_comm _ _ _

/-- `g - (g,ρ)` -/
def repin (ρ : PinDensity (Space d)) (g : Dist (Space d)) : Dist (Space d) := addF g fun _ => -(g ρ.toFun)

theorem measurable_repin (ρ : PinDensity (Space d)) : Measurable (repin ρ) := by
  have h : repin ρ = fun g => addFun g (ContinuousMap.const (Space d) (-(g ρ.toFun))) := rfl
  rw [h]
  exact HigherDimLQGMetric.measurable_addFun.comp (measurable_id.prodMk (HigherDimLQGMetric.measurable_const_continuousMap.comp (HigherDimLQGMetric.measurable_distOn_apply ρ.toFun).neg))

theorem repin_add_const (ρ : PinDensity (Space d)) (g : Dist (Space d)) (c : ℝ) : repin ρ (addF g fun _ => c) = repin ρ g := by
  unfold repin
  rw [Pin.addF_const_apply, addF_add_const]; congr 2; funext _; ring

/-- `(f,ρ)` -/
def pair (ρ : PinDensity (Space d)) (f : 𝓓((⊤ : Opens (Space d)), ℝ)) : ℝ := Distribution.ofFun ⊤ (f : Space d → ℝ) volume ⊤ ρ.toFun

theorem repin_add_smooth (ρ : PinDensity (Space d)) {g : Dist (Space d)} (hg : g ρ.toFun = 0) (f : 𝓓((⊤ : Opens (Space d)), ℝ)) : repin ρ (addF g f) = addF (addF g f) fun _ => -pair ρ f := by
  have : (addF g f) ρ.toFun = pair ρ f := by
    change g ρ.toFun + pair ρ f = _
    rw [hg, zero_add]
  unfold repin; rw [this]

/-- **Cameron and Martin for the pin `ρ`.** -/
theorem shift_ac (hd : 2 ≤ d) (ρ : PinDensity (Space d)) (f : 𝓓((⊤ : Opens (Space d)), ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)}
    (hh : IsPinnedField ρ h P) : P.map (fun ω => addF (addF (h ω) f) fun _ => -pair ρ f) ≪ P.map h := by
  have hL := Pin.field_iff.1 hh.field
  have hn := hL.isNormalizedLGF_normalize (by omega) (hL.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)
  set h₀ : Ω → Dist (Space d) := fun ω => addConst (h ω) (-HigherDimLQGMetric.sphereAvg (h ω) 1 0)
  let F : C(Space d, ℝ) := ⟨f, f.contDiff.continuous⟩
  have hac := (Lit.cameronMartin_observation_equivalence hd hn F f.contDiff f.hasCompactSupport (repin ρ) (measurable_repin ρ)).1
  have h1 : (fun ω => repin ρ (h₀ ω)) =ᵐ[P] h := by
    filter_upwards [hh.pinned] with ω hω
    refine (repin_add_const ρ (h ω) _).trans ?_
    unfold repin; rw [hω, neg_zero, addF_zero]
  have h2 : (fun ω => repin ρ (shiftNorm (h₀ ω) F)) =ᵐ[P] fun ω => addF (addF (h ω) f) fun _ => -pair ρ f := by
    filter_upwards [hh.pinned] with ω hω
    refine (repin_add_const ρ (addFun (h₀ ω) F) _).trans ?_
    refine (congrArg (repin ρ) (addF_right_comm (h ω) (fun _ => -HigherDimLQGMetric.sphereAvg (h ω) 1 0) f)).trans ?_
    rw [repin_add_const, repin_add_smooth ρ hω]
  rwa [Measure.map_congr h1, Measure.map_congr h2] at hac

end StrongConfluence.Lfp
