import LBMHigherDim.TimeChange.Path

/-!
# Target (a7)(i) and the law of the LBM under Hypothesis L2A.1 (blueprint L2A, Lemma L2A.1a (b))

Hypothesis L2A.1 is stated as in the prototype: `2 ≤ d`, `ν ∈ 𝒦_pb` (`IsKatoPB ν`) and, for every `x`, `P_x`-a.s. strict
increase and divergence of `pcafClock ν` (`P_x(Λ) = 1` is Theorem L2.10(b), `PCAF.ae_clockExists`).

* `ae_lbmPath_eq_invClock'`: the prototype's `ae_lbmPath_eq_invClock` (target (a7)(i)), proved;
* `ae_lbmPath_eq_tcPath`, `aemeasurable_lbmPath`: GMCTilings' `lbmPath ν` is `P_x`-a.e. the measurable `tcPath ν`;
* `tcKernel ν`: the Markov kernel `x ↦ Law_{P_x}(X)`; `lbmLawFrom_eq_tcKernel`: `lbmLawFrom ν x = tcKernel ν x`;
* `lbmLawFrom_zero'`: the prototype's bridge `lbmLawFrom_zero` (GMCTilings' `lbmLaw`), proved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- **Target (a7)(i)** (prototype `ae_lbmPath_eq_invClock`): under Hypothesis L2A.1, `P_x`-a.s. the inverse clock is finite
and GMCTilings' LBM path is `B_{C_t}`. -/
theorem ae_lbmPath_eq_invClock' (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t, invClock (pcafClock ν) ω t ≠ ⊤ ∧
      (GMCTilings.lbmPath ν ω).path t = ω (invClock (pcafClock ν) ω t).toNNReal := by
  haveI := hν.1
  filter_upwards [ae_mem_tcGoodSet hd hν hinc x] with ω hω t
  exact ⟨invClock_ne_top_of_mem hω t, lbmPath_path_eq_of_mem hω t⟩

variable [IsLocallyFiniteMeasure ν]

theorem ae_lbmPath_eq_tcPath (hd : 2 ≤ d) (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) (x : Euc d) :
    GMCTilings.lbmPath ν =ᵐ[bm x] tcPath ν := by
  filter_upwards [ae_mem_tcGoodSet hd hν hinc x] with ω hω
  exact lbmPath_eq_tcPath_of_mem hω

/-- The first conjunct of `lbm_a7`, `lbm_a8` (SV#01) for every `ν` satisfying Hypothesis L2A.1. -/
theorem aemeasurable_lbmPath (hd : 2 ≤ d) (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) (x : Euc d) :
    AEMeasurable (GMCTilings.lbmPath ν) (bm x) :=
  ⟨tcPath ν, measurable_tcPath, ae_lbmPath_eq_tcPath hd hν hinc x⟩

variable (ν) in
/-- The Markov kernel `x ↦ Law_{P_x}(X)` of the time-changed path `X = tcPath ν`. -/
noncomputable def tcKernel : Kernel (Euc d) (PathSpace d) := (bmKernel d).map (tcPath ν)

theorem tcKernel_apply (x : Euc d) : tcKernel ν x = (bm x).map (tcPath ν) := by
  rw [tcKernel, Kernel.map_apply _ measurable_tcPath, bmKernel_apply]

instance : IsMarkovKernel (tcKernel ν) := Kernel.IsMarkovKernel.map _ measurable_tcPath

theorem lbmLawFrom_eq_tcKernel (hd : 2 ≤ d) (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) (x : Euc d) :
    lbmLawFrom ν x = tcKernel ν x := by
  rw [lbmLawFrom, tcKernel_apply, Measure.map_congr (ae_lbmPath_eq_tcPath hd hν hinc x)]

end LBMHigherDim

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The prototype's bridge `lbmLawFrom_zero` (ruling L7): `Law_{P_0}(X)` is GMCTilings' `lbmLaw ν`. -/
theorem lbmLawFrom_zero' (ν : Measure (Euc d)) : lbmLawFrom ν 0 = GMCTilings.lbmLaw ν := by
  have h : (fun ω : BrownianPath d => ContinuousMap.const ℝ≥0 (0 : Euc d) + ω) = id := by
    funext ω; ext t; simp
  rw [lbmLawFrom, GMCTilings.lbmLaw, bm, h, Measure.map_id]

end LBMHigherDim
