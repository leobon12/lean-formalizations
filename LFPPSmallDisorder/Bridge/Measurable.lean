import LFPPSmallDisorder.Defs.Bridge
import HigherDimLQGMetric.Field.Bump
import HigherDimLQGMetric.Field.Affine
import HigherDimLQGMetric.Field.Measurable
import HigherDimLFPP.Paths.Measurable

/-!
# Bridge: measurability of the distance event (packet P-LS-B1)

SD (1.2)–(1.4), l. 39–58; blueprint LS-L1 N2–N3 (plan `planning/PACKETS-LS.md`, packet B1).

* `L1:N2` — `continuous_sdField`: for `ε ≠ 0` and every distribution `h`, `z ↦ h*_ε(z)` is continuous
  (translation `z ↦ φ((z − ·)/ε)` is continuous into `𝓓(ℝ^d)`, composed with the continuous linear `h`).
* `L1:N3#ratpoly-inf` — `lfppDistance_eq_iInf_ratPoly_cube`: for a continuous field the frozen distance is the
  infimum over the countably many rational polygons in the open cube (host `lfppDistOn_eq_iInf_ratPoly`).
* `L1:N3` — `measurable_lfppDistance_sdField` (cylinder σ-algebra) and `lfppDistance_sdField_pos`.
* `L1:N8#lipschitz` — `abs_log_lfppDistance_sub_le_of_pos` (host `abs_log_lfppDistance_sub_le`).
* Headline `P_B1_measurable`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Topology TopologicalSpace Metric

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd lfppDistance)
open HigherDimLQGMetric (TestRd DistRd testAffinePull)

variable {d : ℕ}

/-- Translates of a fixed test function: `z ↦ ψ(· − z)` is continuous into `𝓓(ℝ^d)` (all `z`, not only the
closed unit ball of `HigherDimLQGMetric.l2b_continuous_translated_test`). -/
theorem sdB1_continuous_translate (ψ : TestRd d) :
    Continuous fun z : Rd d => testAffinePull 1 z ψ := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y : Rd d, R < ‖y‖ → ψ y = 0 := by
    obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Rd d)
    refine ⟨R, fun y hy => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
    have := hR hmem
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  rw [continuous_iff_continuousAt]
  intro z₀
  let S := closedBall z₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Compacts (Rd d) := ⟨closedBall 0 (‖z₀‖ + R + 1), isCompact_closedBall _ _⟩
  have hs : ∀ z : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => ψ (y + -(z : Rd d)) :=
    fun z => ψ.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ z : S, ∀ y ∉ (K : Set (Rd d)), ψ (y + -(z : Rd d)) = 0 := by
    intro z y hy
    apply hR
    have hz : ‖(z : Rd d) - z₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact mem_closedBall.1 z.2
    have hy' : ‖z₀‖ + R + 1 < ‖y‖ := by simpa [K] using hy
    have h1 : ‖y‖ ≤ ‖y + -(z : Rd d)‖ + ‖(z : Rd d) - z₀‖ + ‖z₀‖ := by
      calc ‖y‖ = ‖(y + -(z : Rd d)) + ((z : Rd d) - z₀) + z₀‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
    linarith
  have hD : ∀ i : ℕ, Continuous fun p : S × Rd d =>
      iteratedFDeriv ℝ i (fun y => ψ (y + -(p.1 : Rd d))) p.2 := by
    intro i
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (ψ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add (continuous_subtype_val.comp continuous_fst).neg)
  have hc := HigherDimLQGMetric.continuous_testFamK K (fun (z : S) y => ψ (y + -(z : Rd d))) hs hK hD
  have e : (fun z : S => testAffinePull 1 (z : Rd d) ψ) =
      HigherDimLQGMetric.ofSuppRd K ∘ HigherDimLQGMetric.testFamK K _ hs hK := by
    funext z
    refine TestFunction.ext fun y => ?_
    show testAffinePull 1 (z : Rd d) ψ y = ψ (y + -(z : Rd d))
    rw [HigherDimLQGMetric.testAffinePull_one_apply, sub_eq_add_neg]
  have h2 : Continuous fun z : S => testAffinePull 1 (z : Rd d) ψ := by
    rw [e]; exact (HigherDimLQGMetric.ofSuppRd K).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.2 h2).continuousAt
    (closedBall_mem_nhds _ one_pos)

/-- For `r ≠ 0`, `z ↦ φ((· − z)/r)` is continuous into `𝓓(ℝ^d)`. -/
theorem sdB1_continuous_testAffinePull {r : ℝ} (hr : r ≠ 0) (φ : TestRd d) :
    Continuous fun z : Rd d => testAffinePull r z φ := by
  have e : (fun z : Rd d => testAffinePull r z φ) =
      fun z => testAffinePull 1 z (testAffinePull r 0 φ) := by
    funext z
    ext y
    rw [HigherDimLQGMetric.testAffinePull_one_apply, HigherDimLQGMetric.testAffinePull_apply hr,
      HigherDimLQGMetric.testAffinePull_apply hr, sub_zero]
  rw [e]
  exact sdB1_continuous_translate _

/-- **`L1:N2`**: for `ε ≠ 0` and every distribution `h`, the mollified field `z ↦ h*_ε(z)` is continuous. -/
theorem continuous_sdField (φ : TestRd d) {ε : ℝ} (hε : ε ≠ 0) (h : DistRd d) :
    Continuous (sdField φ ε h) :=
  continuous_const.mul
    ((map_continuous h).comp (sdB1_continuous_testAffinePull (neg_ne_zero.2 hε) φ))

/-- For each point `x`, `h ↦ h*_ε(x)` is measurable for the cylinder σ-algebra. -/
theorem measurable_sdField_apply (φ : TestRd d) (ε : ℝ) (x : Rd d) :
    Measurable fun h : DistRd d => sdField φ ε h x :=
  measurable_const.mul (HigherDimLQGMetric.measurable_distOn_apply _)

/-- **`L1:N3#ratpoly-inf`**: for a continuous field `f`, the frozen distance `D^ξ_f(0, e₁; U)` is the infimum
over the countable, field-independent family of rational polygons from `0` to `e₁` inside `U = (−2, 2)^d`. -/
theorem lfppDistance_eq_iInf_ratPoly_cube {f : Rd d → ℝ} (hf : Continuous f) (ξ : ℝ) :
    lfppDistance d ξ f =
      ⨅ q : {q : HigherDimLFPP.RatPolyIdx d //
          MapsTo (HigherDimLFPP.ratPoly 0 (HigherDimLFPP.e₁ d) q) (Icc 0 1) (HigherDimLFPP.cube d)},
        HigherDimLFPP.lfppLength ξ f (HigherDimLFPP.ratPoly 0 (HigherDimLFPP.e₁ d) q.1) := by
  rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
  exact HigherDimLFPP.lfppDistOn_eq_iInf_ratPoly (HigherDimLFPP.isOpen_cube d) hf _ _

/-- **`L1:N3`** (measurability): `h ↦ D^{ξ,ε}_h(0, e₁; U)` is measurable on `𝒟'(ℝ^d)` with the cylinder
σ-algebra (a countable infimum of measurable path costs, `L1:N3#ratpoly-inf`). -/
theorem measurable_lfppDistance_sdField (φ : TestRd d) (ξ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Measurable fun h : DistRd d => lfppDistance d ξ (sdField φ ε h) :=
  HigherDimLFPP.measurable_lfppDistance (H := fun z h => sdField φ ε h z)
    (fun h => continuous_sdField φ hε h) (fun z => measurable_sdField_apply φ ε z) ξ

/-- **`L1:N3`** (positivity): `0 < D^{ξ,ε}_h(0, e₁; U)` for every distribution `h` (the value is real, so
finite by construction). -/
theorem lfppDistance_sdField_pos (hd : 0 < d) (φ : TestRd d) (ξ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (h : DistRd d) : 0 < lfppDistance d ξ (sdField φ ε h) :=
  HigherDimLFPP.lfppDistance_pos hd (continuous_sdField φ hε h)

/-- **`L1:N8#lipschitz`**: for continuous `f, g` with `|f − g| ≤ M` on `U` and `ξ > 0`,
`|log D^ξ(f) − log D^ξ(g)| ≤ ξ M`. -/
theorem abs_log_lfppDistance_sub_le_of_pos {ξ : ℝ} (hξ : 0 < ξ) {f g : Rd d → ℝ} (hf : Continuous f)
    (hg : Continuous g) {M : ℝ} (hM : ∀ z ∈ HigherDimLFPP.cube d, |f z - g z| ≤ M) :
    |Real.log (lfppDistance d ξ f) - Real.log (lfppDistance d ξ g)| ≤ ξ * M := by
  have := HigherDimLFPP.abs_log_lfppDistance_sub_le (ζ := ξ) hf hg hM
  rwa [abs_of_pos hξ] at this

set_option linter.unusedVariables false in
/-- **Packet B1 headline** (probe, verbatim): the distance event `{D^{ξ,ε}_h(0, e₁; U) ≤ m}` is measurable
(`hd`, `hξ` are not needed: the event is measurable for every `d` and `ξ`). -/
theorem P_B1_measurable (d : ℕ) (hd : 2 ≤ d) (φ : TestRd d) (ξ ε m : ℝ) (hξ : 0 < ξ) (hε : 0 < ε) :
    MeasurableSet {h : DistRd d | lfppDistance d ξ (sdField φ ε h) ≤ m} :=
  measurableSet_le (measurable_lfppDistance_sdField φ ξ hε.ne') measurable_const

end LFPPSmallDisorder
