import AlmostSureLFPP.EvfCore
import AlmostSureLFPP.EvfTst
import AlmostSureLFPP.LimBor
import AlmostSureLFPP.LczReg
import AlmostSureLFPP.NogDet
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.StpMany

/-!
# Step B1, field model: the end

`main_v0`: B1 for the field model with `v₀ = 1`, for all tests at once. From it `main : Skel.StB1F d` and `main_u : Stp.StB1Fu d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw)
open scoped ENNReal

namespace AlmostSureLFPP.Evf
open Skel
variable {d : ℕ}

/-! ### The pair of metrics as a Borel function of the field -/

/-- a path metric as an lsc metric -/
def pM (ψ : ℝ) (φ : C(Space d, ℝ)) : LSCMetric (Space d) := ⟨pathMet ψ φ, (pathMet ψ φ).isExtMetric, (pLSC ψ φ).2⟩

theorem pM_toExt (ψ : ℝ) (φ : C(Space d, ℝ)) : (pM ψ φ).toExtMetric = pathMet ψ φ := rfl

theorem measurable_pM (ψ : ℝ) : Measurable (pM (d := d) ψ) := Lim.measurable_of_toEpi (Ner.measurable_pLSC ψ)

theorem measurable_fld (ψ : ℝ) (a : Scale → ℝ) (κ : Mollifier d) (v : ℝ) : Measurable (fld ψ a κ v) := (measurable_mollifiedField κ (dep v)).sub_const _

/-- with the weight `1` the hypothesis of a test gives the test -/
theorem hyp_on {ψ : ℝ} {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {φ : C(Space d, ℝ)} {v : ℝ} : ∀ {t : Tst}, t.Hyp ψ 0 v E φ → t.On v E (pathMet ψ φ)
  | .pkg _, h => h
  | .tau _ _, h => h
  | .root _ _, h => h
  | .junc _ _ _, h => h
  | .lm cap η ζ, h => by
    have h1 := h 0 ⟨fun x _ => by simp, fun x _ y _ => by simp⟩
    have h2 : weylMet E (fun x => Real.exp (ψ * (0 : C(Space d, ℝ)) x)) = E := Lcz.W_zero hE
    rwa [h2, add_zero] at h1
  | .and _ _, h => ⟨hyp_on hE h.1, hyp_on hE h.2⟩

/-- `v - j ≥ vk ρ₀` makes the mollifier small compared with the level `j` -/
theorem small {ρ₀ v : ℝ} {j : ℕ} (h : 1 * vk ρ₀ ≤ v - j) : ρ₀ * (dep v).1 ≤ rad j / 16 := by
  have h0 : (0 : ℝ) < 16 * max ρ₀ 0 + 16 := by positivity
  rw [one_mul, vk, Real.logb_le_iff_le_rpow one_lt_two h0] at h
  have h1 : (0 : ℝ) < 2 ^ (-v) := Real.rpow_pos_of_pos two_pos _
  have h2 : (rad j : ℝ) = 2 ^ (v - j) * 2 ^ (-v) := by
    change (2 : ℝ) ^ (-(j : ℝ)) = _
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [h2]
  change ρ₀ * 2 ^ (-v) ≤ _
  have h3 : ρ₀ * 16 ≤ 2 ^ (v - j) := by linarith [le_max_left ρ₀ 0]
  nlinarith

/-- **B1, field model, `v₀ = 1` for all tests.** -/
theorem main_v0 [NeZero d] (hd : 2 ≤ d) {ψ : ℝ} (t : Tst) (ht : t.Ok) {q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (o : Option (Mollifier d)) (ρ₀ : ℝ) (ho : (World.field h hh).Adm o ρ₀) (a : Scale → ℝ) (ha : ∀ ε, 0 < a ε) (v : ℝ) (j : ℕ) (z : Space d) (hv : 1 * vk ρ₀ ≤ v - j) :
    ∃ E : Set Ω, Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ P Eᶜ ≤ P ((World.field h hh).badHyp o ψ a D t 0 (v - j)) ∧ ∀ ω ∈ E, t.At ψ q a v ((World.field h hh).M D ω) ((World.field h hh).T o ψ a v ω) z j := by
  match o, ho with
  | none, ho => exact ho.elim
  | some κ, ho =>
  obtain ⟨hμ, hid, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have hmap := ST.map_eq_normLGFLaw hd hh
  set μ := normLGFLaw d with hμd
  -- the test as a condition on the field
  let O : Set (Distribution d) := {g | t.On (v - j) (D g).toExtMetric (pathMet ψ (fld ψ a κ (v - j) g))}
  have hO : NullMeasurableSet O μ := by
    obtain ⟨R, hR, hR'⟩ := on_uMeas (d := d) t (v - j)
    have hm : Measurable fun g : Distribution d => (D g, pM ψ (fld ψ a κ (v - j) g)) := (Lim.measurable_D hD).prodMk ((measurable_pM ψ).comp (measurable_fld ψ a κ (v - j)))
    refine ((hR.preimage hm).nullMeasurableSet μ).congr ?_
    filter_upwards [Nog.ae_regular μ hD hid] with g hg
    exact propext (hR' _ _ hg (pathMet_isLocallyRegular ψ _))
  obtain ⟨A, hAO, hA, hAe⟩ := hO.exists_measurable_subset_ae_eq
  obtain ⟨E, h1, h2, h3⟩ := core hd hD P hh (κ := κ) ho ha z (small hv) (Q := fun F G => t.On (v - j) F G) (fun h h' H => on_congr ht h h' H) hA fun g hg => hAO hg
  refine ⟨E, h1, ?_, h3⟩
  have h4 : P Eᶜ ≤ μ Oᶜ := by
    rw [prob_compl_eq_one_sub₀ (h1.nullMeasurableSet hh.1.measurable), prob_compl_eq_one_sub₀ hO, ← measure_congr hAe]
    exact tsub_le_tsub_left h2 1
  refine h4.trans ?_
  rw [← hmap] at hO ⊢
  rw [Measure.map_apply₀ hh.1.measurable.aemeasurable hO.compl]
  refine measure_mono_ae ?_
  filter_upwards [Nog.ae_regular P hD hh] with ω hω hωO hH
  exact hωO (hyp_on hω hH)

/-- B1, field model, with `v₀` before the test. -/
theorem main_s (d : ℕ) [NeZero d] : 2 ≤ d → ∀ ψ : ℝ, 0 < ψ → ∃ v₀ : ℝ, 1 ≤ v₀ ∧ ∀ t : Tst, t.Ok → ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P)
    (o : Option (Mollifier d)) (ρ₀ : ℝ), (World.field h hh).Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ (v : ℝ) (j : ℕ) (z : Space d), v₀ * vk ρ₀ ≤ v - j →
      ∃ E : Set Ω, Mnh.IsLoc P h (Mnh.lshl z (1 / 8 * rad j) (80 * rad j)) E ∧ P Eᶜ ≤ P ((World.field h hh).badHyp o ψ a D t 0 (v - j)) ∧ ∀ ω ∈ E, t.At ψ q a v ((World.field h hh).M D ω) ((World.field h hh).T o ψ a v ω) z j :=
  fun hd _ _ => ⟨1, le_rfl, fun t ht _ _ hD _ _ P _ h hh o ρ₀ ho a ha v j z hv => main_v0 hd t ht hD P h hh o ρ₀ ho a ha v j z hv⟩

/-- `v₀` before `Λ`, for the package -/
theorem main_u (d : ℕ) [NeZero d] : Stp.StB1Fu d := fun hd ψ hψ => by
  obtain ⟨v₀, h0, H⟩ := main_s d hd ψ hψ
  exact ⟨v₀, h0, fun Λ hΛ => H (.pkg Λ) hΛ⟩

/-- **Step B1, field model.** -/
theorem main (d : ℕ) [NeZero d] : Skel.StB1F d := fun hd ψ t hψ ht => by
  obtain ⟨v₀, h0, H⟩ := main_s d hd ψ hψ
  exact ⟨v₀, h0, H t ht⟩

end AlmostSureLFPP.Evf
