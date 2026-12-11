import GMCTilings.Rerooting.Offset

/-!
# The abstract Palm argument behind Theorem 5.8 (block F)

Two statements of pure measure theory, with no limit and no Prokhorov compactness.

* `map_eq_of_transport`: if `(x, U) ↦ (T_U x, -U)` preserves `𝕄 ⊗ Leb` and `T` is a flow, then every `T_U` preserves `𝕄`. No countability of the σ-algebra is needed: the a.e. in `U` is removed for each set
  separately, by comparing a set `B` with `T_V⁻¹ B`.
* `map_section_eq`: if `𝕄 = κ ∫dτ ∫C(dξ) δ_{a_τ ξ}` is the suspension of `C` by a flow `a`, with section `Sec` and height `Tm`, and a map `T` preserves `𝕄` and commutes with `a`, then `Sec ∘ T` preserves `C`.

Theorem 5.8 is these two applied to `𝕄 = Leb(dc) ⊗ Law(H) ⊗ BM`, with `a` the dilation flow and `T_U` the rerooting at LBM time `U`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace GMCTilings
namespace Rerooting

variable {E : Type*} [MeasurableSpace E]

section Transport

variable {𝕄 : Measure E} [SFinite 𝕄] {T : ℝ → E → E}

/-- `U ↦ 𝕄(T_U⁻¹ B)`. -/
theorem measurable_measure_preimage (hT : Measurable fun p : E × ℝ => T p.2 p.1) {B : Set E} (hB : MeasurableSet B) :
    Measurable fun U : ℝ => 𝕄 (T U ⁻¹' B) :=
  measurable_measure_prodMk_right (hT hB)

/-- The mass-transport identity, integrated: `∫_A 𝕄(T_U⁻¹ B) dU = |A| 𝕄(B)`. -/
theorem setLIntegral_measure_preimage (hT : Measurable fun p : E × ℝ => T p.2 p.1)
    (hMT : (𝕄.prod volume).map (fun p : E × ℝ => (T p.2 p.1, -p.2)) = 𝕄.prod volume) {B : Set E} (hB : MeasurableSet B)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ U in A, 𝕄 (T U ⁻¹' B) = volume A * 𝕄 B := by
  have hm : Measurable fun p : E × ℝ => (T p.2 p.1, -p.2) := hT.prodMk measurable_snd.neg
  have hset : MeasurableSet (B ×ˢ (Neg.neg ⁻¹' A : Set ℝ)) := hB.prod (measurable_neg hA)
  have h1 : ((𝕄.prod volume).map (fun p : E × ℝ => (T p.2 p.1, -p.2))) (B ×ˢ (Neg.neg ⁻¹' A : Set ℝ)) =
      (𝕄.prod volume) (B ×ˢ (Neg.neg ⁻¹' A : Set ℝ)) := by rw [hMT]
  rw [Measure.map_apply hm hset, Measure.prod_prod, Measure.measure_preimage_neg, mul_comm] at h1
  rw [← h1]
  have hsec : (fun p : E × ℝ => (T p.2 p.1, -p.2)) ⁻¹' B ×ˢ (Neg.neg ⁻¹' A : Set ℝ) = {p : E × ℝ | T p.2 p.1 ∈ B ∧ p.2 ∈ A} := by
    ext p
    simp
  rw [hsec, Measure.prod_apply_symm (by exact (hT hB).inter (measurable_snd hA))]
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun U => ?_
  by_cases hU : U ∈ A
  · rw [indicator_of_mem hU]
    congr 1
    ext x
    simp [hU]
  · rw [indicator_of_notMem hU]
    have : (fun x : E => (x, U)) ⁻¹' {p : E × ℝ | T p.2 p.1 ∈ B ∧ p.2 ∈ A} = ∅ := by
      ext x
      simp [hU]
    rw [this, measure_empty]

/-- For a.e. `U`, `𝕄(T_U⁻¹ B) = 𝕄(B)`. -/
theorem ae_measure_preimage_eq (hT : Measurable fun p : E × ℝ => T p.2 p.1)
    (hMT : (𝕄.prod volume).map (fun p : E × ℝ => (T p.2 p.1, -p.2)) = 𝕄.prod volume) {B : Set E} (hB : MeasurableSet B) :
    ∀ᵐ U : ℝ, 𝕄 (T U ⁻¹' B) = 𝕄 B := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_measure_preimage hT hB) measurable_const fun A hA _ => ?_
  rw [setLIntegral_measure_preimage hT hMT hB hA, setLIntegral_const, mul_comm]

/-- **The Palm time change**: if `(x, U) ↦ (T_U x, -U)` preserves `𝕄 ⊗ Leb`, and `T_U ∘ T_V = T_{U+V}` a.e., then every `T_V` preserves `𝕄`. -/
theorem map_eq_of_transport (hT : Measurable fun p : E × ℝ => T p.2 p.1)
    (hMT : (𝕄.prod volume).map (fun p : E × ℝ => (T p.2 p.1, -p.2)) = 𝕄.prod volume)
    (hflow : ∀ U V : ℝ, ∀ᵐ x ∂𝕄, T V (T U x) = T (U + V) x) (V : ℝ) : 𝕄.map (T V) = 𝕄 := by
  have hTV : Measurable (T V) := hT.comp (measurable_id.prodMk measurable_const)
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hTV hB]
  have hB' : MeasurableSet (T V ⁻¹' B) := hTV hB
  have h1 := ae_measure_preimage_eq hT hMT hB'
  have h2 := ae_measure_preimage_eq hT hMT hB
  have h2' : ∀ᵐ U : ℝ, 𝕄 (T (U + V) ⁻¹' B) = 𝕄 B := by
    have := (measurePreserving_add_right volume V).quasiMeasurePreserving.ae h2
    exact this
  obtain ⟨U, hU1, hU2⟩ := (h1.and h2').exists
  rw [← hU1, ← hU2]
  refine measure_congr ?_
  filter_upwards [hflow U V] with x hx
  apply propext
  show T V (T U x) ∈ B ↔ T (U + V) x ∈ B
  rw [hx]

end Transport

section Section

variable {C : Measure E} [IsProbabilityMeasure C] {a : ℝ → E → E} {Sec : E → E} {Tm : E → ℝ} {𝔾 : Set E} {κ : ℝ≥0∞} {T : E → E}

/-- The suspension of `C` by the flow `a`, with factor `κ`. -/
noncomputable def suspension (κ : ℝ≥0∞) (C : Measure E) (a : ℝ → E → E) : Measure E :=
  κ • ((volume : Measure ℝ).prod C).map fun p => a p.1 p.2

theorem suspension_apply (ha : Measurable fun p : ℝ × E => a p.1 p.2) {A : Set E} (hA : MeasurableSet A) :
    suspension κ C a A = κ * ∫⁻ ξ, volume {τ : ℝ | a τ ξ ∈ A} ∂C := by
  rw [suspension, Measure.smul_apply, smul_eq_mul, Measure.map_apply ha hA, Measure.prod_apply_symm (ha hA)]
  rfl

/-- **The section.** Let `𝕄` be the suspension of `C` by `a`, with `0 < κ < ∞`. Let `𝔾` be a set invariant under the flow on which `Sec` is constant along orbits and `Tm` is the height, with `C`-a.e. `ξ` in `𝔾` at height
`0` and `Sec ξ = ξ`. If `T` preserves `𝕄` and commutes with the flow, then `Sec ∘ T` preserves `C`. -/
theorem map_section_eq (ha : Measurable fun p : ℝ × E => a p.1 p.2) (hSec : Measurable Sec) (hTm : Measurable Tm)
    (h𝔾m : MeasurableSet 𝔾) (hT : Measurable T) (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤)
    (hinv : ∀ x τ, a (-τ) (a τ x) = x)
    (h𝔾 : ∀ x ∈ 𝔾, ∀ τ, a τ x ∈ 𝔾 ∧ Sec (a τ x) = Sec x ∧ Tm (a τ x) = τ + Tm x)
    (hzero : ∀ᵐ ξ ∂C, ξ ∈ 𝔾 ∧ Sec ξ = ξ ∧ Tm ξ = 0)
    (h𝔾full : suspension κ C a 𝔾ᶜ = 0)
    (hTM : (suspension κ C a).map T = suspension κ C a)
    (hcomm : ∀ᵐ ξ ∂C, ∀ᵐ τ : ℝ, T (a τ ξ) = a τ (T ξ)) :
    C.map (Sec ∘ T) = C := by
  classical
  have haξ : ∀ ξ : E, Measurable fun τ : ℝ => a τ ξ := fun ξ => ha.comp (measurable_id.prodMk measurable_const)
  -- `T ξ ∈ 𝔾`, almost surely
  have hTG : ∀ᵐ ξ ∂C, T ξ ∈ 𝔾 := by
    have h1 : suspension κ C a (T ⁻¹' 𝔾ᶜ) = 0 := by
      rw [← Measure.map_apply hT h𝔾m.compl, hTM, h𝔾full]
    rw [suspension_apply ha (hT h𝔾m.compl), mul_eq_zero, or_iff_right hκ0] at h1
    have hmeas : Measurable fun ξ : E => volume {τ : ℝ | a τ ξ ∈ T ⁻¹' 𝔾ᶜ} :=
      measurable_measure_prodMk_right (show MeasurableSet {p : ℝ × E | a p.1 p.2 ∈ T ⁻¹' 𝔾ᶜ} from ha (hT h𝔾m.compl)) |>.comp measurable_id
    have h2 := (lintegral_eq_zero_iff hmeas).1 h1
    filter_upwards [h2, hcomm] with ξ hξ hc
    have h3 : ∀ᵐ τ : ℝ, a τ ξ ∉ T ⁻¹' 𝔾ᶜ := by
      refine measure_eq_zero_iff_ae_notMem.1 hξ
    obtain ⟨τ, hτ1, hτ2⟩ := (h3.and hc).exists
    have hmem : a τ (T ξ) ∈ 𝔾 := by
      rw [← hτ2]
      simpa using hτ1
    have := (h𝔾 _ hmem (-τ)).1
    rwa [hinv] at this
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (hSec.comp hT) hB]
  set A : Set E := Sec ⁻¹' B ∩ Tm ⁻¹' Ioc 0 1 with hA
  have hAm : MeasurableSet A := (hSec hB).inter (hTm measurableSet_Ioc)
  have hvol : ∀ c : ℝ, volume {τ : ℝ | τ + c ∈ Ioc (0 : ℝ) 1} = 1 := fun c => by
    have : {τ : ℝ | τ + c ∈ Ioc (0 : ℝ) 1} = Ioc (0 - c) (1 - c) := by
      ext τ
      simp only [mem_ofPred_eq, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, Real.volume_Ioc]
    simp
  have hleft : ∫⁻ ξ, volume {τ : ℝ | a τ ξ ∈ A} ∂C = C B := by
    have hm : MeasurableSet (Sec ⁻¹' B) ∨ True := Or.inr trivial
    rw [← lintegral_indicator_one hB]
    refine lintegral_congr_ae ?_
    filter_upwards [hzero] with ξ ⟨h1, h2, h3⟩
    have hset : {τ : ℝ | a τ ξ ∈ A} = if ξ ∈ B then {τ : ℝ | τ + 0 ∈ Ioc (0 : ℝ) 1} else ∅ := by
      ext τ
      have := h𝔾 ξ h1 τ
      by_cases hξ : ξ ∈ B <;> simp [hA, this.2.1, this.2.2, h2, h3, hξ]
    rw [hset]
    by_cases hξ : ξ ∈ B
    · simp only [hξ, ite_true, hvol, indicator_of_mem, Pi.one_apply]
    · simp [hξ]
  have hright : ∫⁻ ξ, volume {τ : ℝ | a τ ξ ∈ T ⁻¹' A} ∂C = C ((Sec ∘ T) ⁻¹' B) := by
    rw [← lintegral_indicator_one ((hSec.comp hT) hB)]
    refine lintegral_congr_ae ?_
    filter_upwards [hTG, hcomm] with ξ h1 hc
    have hae : {τ : ℝ | a τ ξ ∈ T ⁻¹' A} =ᵐ[volume] {τ : ℝ | a τ (T ξ) ∈ A} := by
      filter_upwards [hc] with τ hτ
      apply propext
      show T (a τ ξ) ∈ A ↔ a τ (T ξ) ∈ A
      rw [hτ]
    rw [measure_congr hae]
    have hset : {τ : ℝ | a τ (T ξ) ∈ A} = if Sec (T ξ) ∈ B then {τ : ℝ | τ + Tm (T ξ) ∈ Ioc (0 : ℝ) 1} else ∅ := by
      ext τ
      have := h𝔾 (T ξ) h1 τ
      by_cases hξ : Sec (T ξ) ∈ B <;> simp [hA, this.2.1, this.2.2, hξ]
    rw [hset]
    by_cases hξ : Sec (T ξ) ∈ B
    · have hmem : ξ ∈ (Sec ∘ T) ⁻¹' B := hξ
      simp only [hξ, ite_true, hvol, indicator_of_mem hmem, Pi.one_apply]
    · have hmem : ξ ∉ (Sec ∘ T) ⁻¹' B := hξ
      simp [hξ, indicator_of_notMem hmem]
  have hmass : suspension κ C a (T ⁻¹' A) = suspension κ C a A := by
    rw [← Measure.map_apply hT hAm, hTM]
  rw [suspension_apply ha (hT hAm), suspension_apply ha hAm, hleft, hright] at hmass
  exact (ENNReal.mul_right_inj hκ0 hκt).1 hmass

end Section

/-! ### The section from a height defined up to null sets of the flow time

The first passage of a field is only known along the flow for almost every flow time: at a non-dyadic scale the library's sphere average is an almost sure notion. So the height is averaged along the orbit, which makes it
exactly equivariant. The value `tan ∫_0^1 arctan(Tm₀(a_τ x) - τ) dτ` is the a.e. constant of `τ ↦ Tm₀(a_τ x) - τ` whenever there is one. -/

section Height

variable {a : ℝ → E → E} {Tm₀ : E → ℝ}

/-- The averaged height. -/
noncomputable def tmHat (a : ℝ → E → E) (Tm₀ : E → ℝ) (x : E) : ℝ :=
  Real.tan (∫ τ in Ioc (0 : ℝ) 1, Real.arctan (Tm₀ (a τ x) - τ))

/-- The section built on the averaged height. -/
noncomputable def secHat (a : ℝ → E → E) (Tm₀ : E → ℝ) (x : E) : E := a (-tmHat a Tm₀ x) x

/-- The orbits with an a.e. constant `Tm₀(a_τ x) - τ`. -/
def goodHeight (a : ℝ → E → E) (Tm₀ : E → ℝ) : Set E := {x | ∀ᵐ τ : ℝ, Tm₀ (a τ x) - τ = tmHat a Tm₀ x}

theorem tmHat_eq_of_ae {x : E} {c : ℝ} (h : ∀ᵐ τ : ℝ, Tm₀ (a τ x) - τ = c) : tmHat a Tm₀ x = c := by
  have h1 : ∫ τ in Ioc (0 : ℝ) 1, Real.arctan (Tm₀ (a τ x) - τ) = Real.arctan c := by
    have hae : (fun τ => Real.arctan (Tm₀ (a τ x) - τ)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun _ => Real.arctan c := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h] with τ hτ
      rw [hτ]
    rw [integral_congr_ae hae]
    simp
  rw [tmHat, h1, Real.tan_arctan]

theorem mem_goodHeight_of_ae {x : E} {c : ℝ} (h : ∀ᵐ τ : ℝ, Tm₀ (a τ x) - τ = c) : x ∈ goodHeight a Tm₀ := by
  show ∀ᵐ τ : ℝ, Tm₀ (a τ x) - τ = tmHat a Tm₀ x
  rw [tmHat_eq_of_ae h]
  exact h

theorem measurable_tmHat (ha : Measurable fun p : ℝ × E => a p.1 p.2) (hTm : Measurable Tm₀) : Measurable (tmHat a Tm₀) := by
  have hj : Measurable fun p : ℝ × E => Real.arctan (Tm₀ (a p.1 p.2) - p.1) :=
    Real.measurable_arctan.comp ((hTm.comp ha).sub measurable_fst)
  have hi : Measurable fun x : E => ∫ τ in Ioc (0 : ℝ) 1, Real.arctan (Tm₀ (a τ x) - τ) := by
    have hs : StronglyMeasurable fun p : E × ℝ => Real.arctan (Tm₀ (a p.2 p.1) - p.2) := (hj.comp measurable_swap).stronglyMeasurable
    exact (hs.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have ht : Measurable Real.tan := by
    have : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [this]
    exact Real.measurable_sin.div Real.measurable_cos
  exact ht.comp hi

theorem measurableSet_goodHeight (ha : Measurable fun p : ℝ × E => a p.1 p.2) (hTm : Measurable Tm₀) : MeasurableSet (goodHeight a Tm₀) := by
  have hm := measurable_tmHat ha hTm
  have hS : MeasurableSet {p : ℝ × E | Tm₀ (a p.1 p.2) - p.1 ≠ tmHat a Tm₀ p.2} :=
    (measurableSet_eq_fun ((hTm.comp ha).sub measurable_fst) (hm.comp measurable_snd)).compl
  have hv : Measurable fun x : E => volume ((fun τ : ℝ => (τ, x)) ⁻¹' {p : ℝ × E | Tm₀ (a p.1 p.2) - p.1 ≠ tmHat a Tm₀ p.2}) :=
    measurable_measure_prodMk_right hS
  have heq : goodHeight a Tm₀ = (fun x : E => volume ((fun τ : ℝ => (τ, x)) ⁻¹' {p : ℝ × E | Tm₀ (a p.1 p.2) - p.1 ≠ tmHat a Tm₀ p.2})) ⁻¹' {0} := by
    ext x
    simp only [goodHeight, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    rfl
  rw [heq]
  exact hv (measurableSet_singleton 0)

/-- The equivariance, for every `x` on a good orbit. -/
theorem goodHeight_flow (hgroup : ∀ τ τ' x, a τ (a τ' x) = a (τ + τ') x) {x : E} (hx : x ∈ goodHeight a Tm₀) (τ₀ : ℝ) :
    a τ₀ x ∈ goodHeight a Tm₀ ∧ tmHat a Tm₀ (a τ₀ x) = τ₀ + tmHat a Tm₀ x := by
  have h1 : ∀ᵐ τ : ℝ, Tm₀ (a τ (a τ₀ x)) - τ = τ₀ + tmHat a Tm₀ x := by
    have hx' : ∀ᵐ τ : ℝ, Tm₀ (a τ x) - τ = tmHat a Tm₀ x := hx
    have := (measurePreserving_add_right volume τ₀).quasiMeasurePreserving.ae hx'
    filter_upwards [this] with τ hτ
    rw [hgroup]
    linarith
  exact ⟨mem_goodHeight_of_ae h1, tmHat_eq_of_ae h1⟩

/-- **The section theorem, from a height known a.e. along the flow.** -/
theorem map_secHat_eq {C : Measure E} [IsProbabilityMeasure C] {κ : ℝ≥0∞} {T : E → E} (ha : Measurable fun p : ℝ × E => a p.1 p.2) (hTm : Measurable Tm₀)
    (hT : Measurable T) (hκ0 : κ ≠ 0) (hκt : κ ≠ ⊤) (hgroup : ∀ τ τ' x, a τ (a τ' x) = a (τ + τ') x) (hzero : ∀ x, a 0 x = x)
    (hC : ∀ᵐ ξ ∂C, ∀ᵐ τ : ℝ, Tm₀ (a τ ξ) = τ)
    (hTM : (suspension κ C a).map T = suspension κ C a)
    (hcomm : ∀ x τ, T (a τ x) = a τ (T x)) :
    C.map (secHat a Tm₀ ∘ T) = C := by
  have hG := measurableSet_goodHeight ha hTm
  have hgoodC : ∀ᵐ ξ ∂C, ξ ∈ goodHeight a Tm₀ ∧ tmHat a Tm₀ ξ = 0 := by
    filter_upwards [hC] with ξ hξ
    have h : ∀ᵐ τ : ℝ, Tm₀ (a τ ξ) - τ = 0 := by
      filter_upwards [hξ] with τ hτ
      rw [hτ, sub_self]
    exact ⟨mem_goodHeight_of_ae h, tmHat_eq_of_ae h⟩
  have hSm : Measurable (secHat a Tm₀) := by
    have h1 : Measurable fun x : E => (-tmHat a Tm₀ x, x) := (measurable_tmHat ha hTm).neg.prodMk measurable_id
    exact ha.comp h1
  refine map_section_eq (Tm := tmHat a Tm₀) ha hSm (measurable_tmHat ha hTm) hG hT hκ0 hκt (fun x τ => by rw [hgroup, neg_add_cancel, hzero]) ?_ ?_ ?_ hTM
    (Eventually.of_forall fun ξ => Eventually.of_forall fun τ => hcomm ξ τ)
  · intro x hx τ
    obtain ⟨h1, h2⟩ := goodHeight_flow hgroup hx τ
    refine ⟨h1, ?_, h2⟩
    simp only [secHat]
    rw [h2, hgroup]
    congr 1
    ring
  · filter_upwards [hgoodC] with ξ ⟨h1, h2⟩
    refine ⟨h1, ?_, h2⟩
    simp [secHat, h2, hzero]
  · rw [suspension_apply ha hG.compl]
    have : ∫⁻ ξ, volume {τ : ℝ | a τ ξ ∈ (goodHeight a Tm₀)ᶜ} ∂C = 0 := by
      rw [← lintegral_zero (μ := C)]
      refine lintegral_congr_ae ?_
      filter_upwards [hgoodC] with ξ hξ
      have : {τ : ℝ | a τ ξ ∈ (goodHeight a Tm₀)ᶜ} = ∅ := by
        ext τ
        simp [(goodHeight_flow hgroup hξ.1 τ).1]
      rw [this, measure_empty]
    rw [this, mul_zero]

end Height

/-! ### The transport on the image, from the symmetry of the two-point measure -/

section TwoPoint

variable {Eₓ : Type*} [MeasurableSpace Eₓ] {𝕄 : Measure E} [SFinite 𝕄] {F inv : E → ℝ → ℝ} {M : E → ℝ → E} {π : E → Eₓ} {R : ℝ → Eₓ → Eₓ}

/-- **From the two-point symmetry to the mass transport on the image.** Let `F x` be the clock of `x`, `inv x` its inverse, `M x s` the rerooting of `x` at the Brownian time `s`, `π x` the image (field, LBM path), `R U` the rerooting at the
LBM time `U`. If the measure `𝕄(dx) dF_x(s)`, which is the image of `𝕄 ⊗ Leb` under `(x, U) ↦ (x, inv x U)`, is invariant under `(x, s) ↦ (M x s, -s)`, then `(y, U) ↦ (R U y, -U)` preserves `(𝕄 ∘ π⁻¹) ⊗ Leb`. -/
theorem transport_of_twoPoint (hF : Measurable fun p : E × ℝ => F p.1 p.2) (hinv : Measurable fun p : E × ℝ => inv p.1 p.2)
    (hM : Measurable fun p : E × ℝ => M p.1 p.2) (hπ : Measurable π) (hR : Measurable fun p : Eₓ × ℝ => R p.2 p.1)
    (hgood : ∀ᵐ x ∂𝕄, (∀ U, F x (inv x U) = U) ∧ (∀ s, F (M x s) (-s) = -F x s) ∧ ∀ s, π (M x s) = R (F x s) (π x))
    (hsym : ((𝕄.prod volume).map fun p : E × ℝ => (p.1, inv p.1 p.2)).map (fun p : E × ℝ => (M p.1 p.2, -p.2)) =
      (𝕄.prod volume).map fun p : E × ℝ => (p.1, inv p.1 p.2)) :
    ((𝕄.map π).prod volume).map (fun p : Eₓ × ℝ => (R p.2 p.1, -p.2)) = (𝕄.map π).prod volume := by
  set Ξ : E × ℝ → E × ℝ := fun p => (p.1, inv p.1 p.2) with hΞ
  set Sw : E × ℝ → E × ℝ := fun p => (M p.1 p.2, -p.2) with hSw
  set Υ : E × ℝ → Eₓ × ℝ := fun p => (π p.1, F p.1 p.2) with hΥ
  have hΞm : Measurable Ξ := measurable_fst.prodMk hinv
  have hSwm : Measurable Sw := hM.prodMk measurable_snd.neg
  have hΥm : Measurable Υ := (hπ.comp measurable_fst).prodMk hF
  have hπU : Measurable fun p : E × ℝ => (π p.1, p.2) := (hπ.comp measurable_fst).prodMk measurable_snd
  have hprod : (𝕄.map π).prod volume = (𝕄.prod volume).map (fun p : E × ℝ => (π p.1, p.2)) := by
    have := Measure.map_prod_map 𝕄 (volume : Measure ℝ) hπ measurable_id
    rw [Measure.map_id] at this
    exact this
  have hRm : Measurable fun p : Eₓ × ℝ => (R p.2 p.1, -p.2) := hR.prodMk measurable_snd.neg
  have hae : ∀ᵐ p ∂(𝕄.prod (volume : Measure ℝ)), (∀ U, F p.1 (inv p.1 U) = U) ∧ (∀ s, F (M p.1 s) (-s) = -F p.1 s) ∧ ∀ s, π (M p.1 s) = R (F p.1 s) (π p.1) :=
    Measure.quasiMeasurePreserving_fst.ae hgood
  have h1 : (fun p : E × ℝ => (R p.2 (π p.1), -p.2)) =ᵐ[𝕄.prod volume] Υ ∘ Sw ∘ Ξ := by
    filter_upwards [hae] with p hp
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [Function.comp_apply, hΞ, hSw, hΥ]
    rw [h2, h3, h1]
  have h2 : Υ ∘ Ξ =ᵐ[𝕄.prod volume] fun p : E × ℝ => (π p.1, p.2) := by
    filter_upwards [hae] with p hp
    simp only [Function.comp_apply, hΞ, hΥ]
    rw [hp.1]
  rw [hprod, Measure.map_map hRm hπU]
  calc (𝕄.prod volume).map ((fun p : Eₓ × ℝ => (R p.2 p.1, -p.2)) ∘ fun p : E × ℝ => (π p.1, p.2))
      = (𝕄.prod volume).map (Υ ∘ Sw ∘ Ξ) := Measure.map_congr h1
    _ = (((𝕄.prod volume).map Ξ).map Sw).map Υ := by
        rw [Measure.map_map hSwm hΞm, Measure.map_map hΥm (hSwm.comp hΞm)]
    _ = ((𝕄.prod volume).map Ξ).map Υ := by rw [hsym]
    _ = (𝕄.prod volume).map (Υ ∘ Ξ) := Measure.map_map hΥm hΞm
    _ = _ := Measure.map_congr h2

end TwoPoint

end Rerooting
end GMCTilings
