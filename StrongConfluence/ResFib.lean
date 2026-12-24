import StrongConfluence.ResMeas
import NonposCharge.Proofs.S10SysD
import NonposCharge.Proofs.S10SysF

/-!
# The fibre rule

| notion | Lean |
|---|---|
| a field `h = R + Σ_i Z_i g_i`, `Z_i` independent standard normal, independent of the rest `R` | `Coef P h g Z R` |
| `D̃(R + Σ a_i g_i) = e^{ξ Σ (a_i - b_i) g_i} · D̃(R + Σ b_i g_i)` | `Rel ξ ρ D g R a b` |
| the good coefficient vectors on the fibre of `R` | `cod ξ ρ D g R` |

* `rel_of_cod`: ANY two vectors of `cod R` are related, for every `R` (no probability).
* `Coef.ae_cod`: for almost every `(R,a)`, for the law of `R` times Lebesgue measure, `a ∈ cod R`. So one exceptional set of `R` serves all coefficients (`Coef.ae_ae_cod`), and there is a reference vector (`Coef.exists_ref`).
* `Coef.rel_of_ac`: random coefficient vectors `U`, `V`, for which `(R,U)` and `(R,V)` have absolutely continuous laws, are related almost surely, also if their joint law is singular.
* `Coef.ae_of_ac`: an almost sure property of the field, invariant or not, holds for `R + Σ U_i g_i`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Sys
open AllChargeCovariance (IsWholeSpaceField)
open StrongConfluence.Nrm
open StrongConfluence.Lfp (repin pair)
open scoped ENNReal

namespace StrongConfluence.Res

variable {d : ℕ} {I : Type*} [Fintype I] {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)} {g : I → Nrm.Test d}

/-! ### The relation -/

/-- `D̃(r + Σ a_i g_i) = e^{ξ Σ (a_i - b_i) g_i} · D̃(r + Σ b_i g_i)` -/
def Rel (ξ : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (g : I → Nrm.Test d) (r : Dist (Space d)) (a b : I → ℝ) : Prop :=
  ∀ x, nrm ξ ρ D (addF r (comb g a)) x = weyl (nrm ξ ρ D (addF r (comb g b))).toExtMetric (fun y => Real.exp (ξ * comb g (a - b) y)) x

theorem weylAt_iff_rel (r : Dist (Space d)) (a b : I → ℝ) : WeylAt ξ ρ D (comb g (a - b)) (addF r (comb g b)) ↔ Rel ξ ρ D g r a b := by
  rw [WeylAt, addF_comb_add, add_sub_cancel]; rfl

theorem weylMet_apply' {M : ExtMetric (Space d)} (hM : IsLocallyRegular M) (ξ : ℝ) (f : Nrm.Test d) (x : Space d × Space d) :
    weylMet M (fun y => Real.exp (ξ * f y)) x = weyl M (fun y => Real.exp (ξ * f y)) x :=
  weylMet_apply ((continuous_expf ξ (continuous_test f)).comp hM.continuous_val) (fun _ => Real.exp_pos _) x

theorem rel_iff {r : Dist (Space d)} {a b : I → ℝ} (h : Good (nrm ξ ρ D (addF r (comb g b)))) :
    Rel ξ ρ D g r a b ↔ (nrm ξ ρ D (addF r (comb g a))).toExtMetric = weylMet (nrm ξ ρ D (addF r (comb g b))).toExtMetric fun y => Real.exp (ξ * comb g (a - b) y) := by
  constructor
  · exact fun h1 => ExtMetric.ext fun x => (h1 x).trans (weylMet_apply' h.regular ξ _ x).symm
  · intro h1 x
    rw [← weylMet_apply' h.regular, ← h1]; rfl

theorem Rel.trans {r : Dist (Space d)} {a b c : I → ℝ} (hb : Good (nrm ξ ρ D (addF r (comb g b)))) (hc : Good (nrm ξ ρ D (addF r (comb g c)))) (h1 : Rel ξ ρ D g r a b) (h2 : Rel ξ ρ D g r b c) :
    Rel ξ ρ D g r a c := by
  rw [rel_iff hb] at h1
  rw [rel_iff hc] at h2 ⊢
  rw [h1, h2, weyl_add hc.regular ξ (continuous_test _) (continuous_test _)]
  congr 1; funext y; congr 2
  rw [← test_add_apply, ← comb_add]; congr 2; abel

theorem Rel.refl {r : Dist (Space d)} {a : I → ℝ} (ha : Good (nrm ξ ρ D (addF r (comb g a)))) : Rel ξ ρ D g r a a := by
  rw [rel_iff ha]
  have h : (fun y => Real.exp (ξ * comb g (a - a) y)) = fun _ => Real.exp (ξ * 0) := by rw [sub_self, comb_zero]; rfl
  rw [h, weyl_zero ha.regular]

theorem Rel.symm {r : Dist (Space d)} {a b : I → ℝ} (ha : Good (nrm ξ ρ D (addF r (comb g a)))) (hb : Good (nrm ξ ρ D (addF r (comb g b)))) (h : Rel ξ ρ D g r a b) : Rel ξ ρ D g r b a := by
  rw [rel_iff hb] at h
  rw [rel_iff ha, h, weyl_add hb.regular ξ (continuous_test _) (continuous_test _)]
  have h1 : (fun y => Real.exp (ξ * (comb g (a - b) y + comb g (b - a) y))) = fun _ => Real.exp (ξ * 0) := funext fun y => by
    rw [← test_add_apply, ← comb_add, sub_add_sub_cancel, sub_self, comb_zero]; rfl
  rw [h1, weyl_zero hb.regular]

/-! ### The good coefficient vectors -/

/-- The good coefficient vectors on the fibre of `r`: the metric is good, and it is related to the metrics for almost every other vector. -/
def cod (ξ : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (g : I → Nrm.Test d) (r : Dist (Space d)) : Set (I → ℝ) :=
  {a | Good (nrm ξ ρ D (addF r (comb g a))) ∧ ∀ᵐ b : I → ℝ, Good (nrm ξ ρ D (addF r (comb g b))) ∧ Rel ξ ρ D g r a b}

/-- **Any two good coefficient vectors are related.** -/
theorem rel_of_cod {r : Dist (Space d)} {a b : I → ℝ} (ha : a ∈ cod ξ ρ D g r) (hb : b ∈ cod ξ ρ D g r) : Rel ξ ρ D g r a b := by
  obtain ⟨c, h1, h2⟩ := (ha.2.and hb.2).exists
  exact Rel.trans h1.1 hb.1 h1.2 (h2.2.symm hb.1 h1.1)

/-! ### The frame -/

/-- the law of `card I` independent standard normal variables -/
abbrev Γ (I : Type*) [Fintype I] : Measure (I → ℝ) := Measure.pi fun _ => gaussianReal 0 1

theorem volume_ac_Γ : (volume : Measure (I → ℝ)) ≪ Γ I := by
  rw [volume_pi]; exact pi_ac fun _ => gaussianReal_absolutelyContinuous' 0 one_ne_zero
theorem Γ_ac_volume : Γ I ≪ (volume : Measure (I → ℝ)) := by
  rw [volume_pi]; exact pi_ac fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero

/-- **`h = R + Σ_i Z_i g_i`**, where the `Z_i` are independent standard normal variables, independent of the rest `R`. -/
structure Coef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Dist (Space d)) (g : I → Nrm.Test d) (Z : Ω → I → ℝ) (R : Ω → Dist (Space d)) : Prop where
  field : IsWholeSpaceField h P
  rest : Measurable R
  coef : Measurable Z
  law : P.map (fun ω => (R ω, Z ω)) = (P.map R).prod (Γ I)
  eq : ∀ᵐ ω ∂P, h ω = addF (R ω) (comb g (Z ω))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)} {Z : Ω → I → ℝ} {R : Ω → Dist (Space d)}

theorem measurable_addF_comb' (g : I → Nrm.Test d) : Measurable fun p : Dist (Space d) × (I → ℝ) => addF p.1 (comb g p.2) := (measurable_addF_comb g).comp measurable_swap

omit [IsProbabilityMeasure P] in
theorem Coef.measurable (H : Coef P h g Z R) : Measurable h := (Pin.field_iff.1 H.field).measurable

omit [IsProbabilityMeasure P] in
/-- the law of the field in terms of the rest and the coefficients -/
theorem Coef.map_eq (H : Coef P h g Z R) : ((P.map R).prod (Γ I)).map (fun p => addF p.1 (comb g p.2)) = P.map h := by
  rw [← H.law, Measure.map_map (measurable_addF_comb' g) (H.rest.prodMk H.coef)]
  exact Measure.map_congr (H.eq.mono fun _ h => h.symm)

theorem Coef.isProb (H : Coef P h g Z R) : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff H.rest.aemeasurable).2 inferInstance

omit [IsProbabilityMeasure P] in
theorem absc_prod (μ : Measure (Dist (Space d))) [SFinite μ] : μ.prod (volume : Measure (I → ℝ)) ≪ μ.prod (Γ I) := (Measure.AbsolutelyContinuous.refl μ).prod volume_ac_Γ

/-- an almost sure property of the pinned field, invariant under constants, for the law of a whole-space field -/
theorem ae_map_of_as {p : Dist (Space d) → Prop} (hp : Inv p) (H : AS ρ p) (hh : IsWholeSpaceField h P) : ∀ᵐ r ∂P.map h, p r := by
  have hm := (Pin.field_iff.1 hh).measurable
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  exact H.field hp (P.map h) id (Pin.field_iff.2 (Pin.field_iff.1 hh).map_id)

/-- **Transfer.** A property which holds almost surely for the field holds for almost every `(R, a)`. -/
theorem Coef.ae_prod (H : Coef P h g Z R) {p : Dist (Space d) → Prop} (hp : ∀ᵐ r ∂P.map h, p r) : ∀ᵐ y ∂(P.map R).prod (volume : Measure (I → ℝ)), p (addF y.1 (comb g y.2)) := by
  have := H.isProb
  rw [← H.map_eq] at hp
  exact (absc_prod _).ae_le (ae_of_ae_map (measurable_addF_comb' g).aemeasurable hp)

/-- the rule from the point `h`, for almost every shift -/
theorem as_ae_weylAt (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (g : I → Nrm.Test d) :
    AS ρ fun h => Good (nrm ξ ρ D h) ∧ ∀ᵐ t : I → ℝ, WeylAt ξ ρ D (comb g t) h ∧ Good (nrm ξ ρ D (addF h (comb g t))) := by
  have := isProb_law (by omega) ρ
  refine (as_good hD).and ((as_iff (by omega)).2 ?_)
  have h1 := (ae_weylAt_comb hd hD g).and (ae_shift hd inv_good (as_good hD) g)
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := law ρ) (ν := (volume : Measure (I → ℝ)))).quasiMeasurePreserving.ae h1)

theorem inv_ae_weylAt (g : I → Nrm.Test d) : Inv fun h => Good (nrm ξ ρ D h) ∧ ∀ᵐ t : I → ℝ, WeylAt ξ ρ D (comb g t) h ∧ Good (nrm ξ ρ D (addF h (comb g t))) := fun r c h =>
  ⟨inv_good r c h.1, h.2.mono fun t ht => ⟨inv_weylAt _ r c ht.1, by
    change Good (nrm ξ ρ D (addF (addF r fun _ => c) (comb g t)))
    rw [Lfp.addF_right_comm]; exact inv_good _ c ht.2⟩⟩

/-- **Fibre rule, part 1.** For almost every `(R,a)`, for the law of `R` times Lebesgue measure, `a` is a good coefficient vector on the fibre of `R`. -/
theorem Coef.ae_cod (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (H : Coef P h g Z R) : ∀ᵐ y ∂(P.map R).prod (volume : Measure (I → ℝ)), y.2 ∈ cod ξ ρ D g y.1 := by
  filter_upwards [H.ae_prod (ae_map_of_as (inv_ae_weylAt g) (as_ae_weylAt hd hD g) H.field)] with y hy
  obtain ⟨r, a⟩ := y
  refine ⟨hy.1, ?_⟩
  have h1 := (measurePreserving_sub_right (volume : Measure (I → ℝ)) a).quasiMeasurePreserving.ae hy.2
  filter_upwards [h1] with b hb
  have h2 : Good (nrm ξ ρ D (addF r (comb g b))) := by
    have := hb.2
    change Good (nrm ξ ρ D (addF (addF r (comb g a)) (comb g (b - a)))) at this
    rwa [addF_comb_add, add_sub_cancel] at this
  exact ⟨h2, ((weylAt_iff_rel r b a).1 hb.1).symm h2 hy.1⟩

/-- the same, fibre by fibre: one exceptional set of `R` serves almost all coefficients -/
theorem Coef.ae_ae_cod (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (H : Coef P h g Z R) : ∀ᵐ r ∂P.map R, ∀ᵐ a : I → ℝ, a ∈ cod ξ ρ D g r := by
  have := H.isProb
  exact Measure.ae_ae_of_ae_prod (H.ae_cod hd hD)

/-- **The fibre rule.** Almost surely in the rest `R` there is a reference vector `b` such that for Lebesgue-almost every `a`: `D̃(R + Σ a_i g_i) = e^{ξ Σ (a_i - b_i) g_i} · D̃(R + Σ b_i g_i)`.
(And `b` can be any vector of the conull set `cod R`; for `I = ∅` the statement is `D̃(R) = 1 · D̃(R)`.) -/
theorem Coef.exists_ref (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (H : Coef P h g Z R) :
    ∀ᵐ ω ∂P, ∃ b : I → ℝ, Good (nrm ξ ρ D (addF (R ω) (comb g b))) ∧ ∀ᵐ a : I → ℝ, Good (nrm ξ ρ D (addF (R ω) (comb g a))) ∧
      ∀ x, nrm ξ ρ D (addF (R ω) (comb g a)) x = weyl (nrm ξ ρ D (addF (R ω) (comb g b))).toExtMetric (fun y => Real.exp (ξ * comb g (a - b) y)) x := by
  filter_upwards [ae_of_ae_map H.rest.aemeasurable (H.ae_ae_cod hd hD)] with ω h1
  obtain ⟨b, hb⟩ := h1.exists
  exact ⟨b, hb.1, h1.mono fun a ha => ⟨ha.1, rel_of_cod ha hb⟩⟩

/-! ### Random coefficient vectors -/

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {R' : Ω' → Dist (Space d)} {U V : Ω' → I → ℝ}

theorem Coef.ae_cod_of_ac (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (H : Coef P h g Z R) (hU : AEMeasurable (fun ω => (R' ω, U ω)) P') (hac : P'.map (fun ω => (R' ω, U ω)) ≪ (P.map R).prod volume) :
    ∀ᵐ ω ∂P', U ω ∈ cod ξ ρ D g (R' ω) := ae_of_ae_map hU (hac.ae_le (H.ae_cod hd hD))

/-- **Coupling.** If `(R',U)` and `(R',V)` have absolutely continuous laws with respect to `law(R) × Lebesgue`, the metrics with the coefficients `U` and `V` are related almost surely, for any joint law of `U`, `V`. -/
theorem Coef.rel_of_ac (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (H : Coef P h g Z R) (hU : AEMeasurable (fun ω => (R' ω, U ω)) P') (hV : AEMeasurable (fun ω => (R' ω, V ω)) P')
    (hacU : P'.map (fun ω => (R' ω, U ω)) ≪ (P.map R).prod volume) (hacV : P'.map (fun ω => (R' ω, V ω)) ≪ (P.map R).prod volume) :
    ∀ᵐ ω ∂P', Good (nrm ξ ρ D (addF (R' ω) (comb g (U ω)))) ∧ Rel ξ ρ D g (R' ω) (U ω) (V ω) := by
  filter_upwards [H.ae_cod_of_ac hd hD hU hacU, H.ae_cod_of_ac hd hD hV hacV] with ω h1 h2
  exact ⟨h1.1, rel_of_cod h1 h2⟩

/-- the law of `R' + Σ U_i g_i` is absolutely continuous with respect to the law of the field -/
theorem Coef.map_ac (H : Coef P h g Z R) (hU : AEMeasurable (fun ω => (R' ω, U ω)) P') (hac : P'.map (fun ω => (R' ω, U ω)) ≪ (P.map R).prod volume) :
    P'.map (fun ω => addF (R' ω) (comb g (U ω))) ≪ P.map h := by
  have := H.isProb
  have h1 := (hac.trans (absc_prod _)).map (measurable_addF_comb' g)
  rwa [H.map_eq, AEMeasurable.map_map_of_aemeasurable (measurable_addF_comb' g).aemeasurable hU] at h1

/-- every almost sure property of the field holds for `R' + Σ U_i g_i` -/
theorem Coef.ae_of_ac (H : Coef P h g Z R) (hU : AEMeasurable (fun ω => (R' ω, U ω)) P') (hac : P'.map (fun ω => (R' ω, U ω)) ≪ (P.map R).prod volume)
    {p : Dist (Space d) → Prop} (hp : ∀ᵐ r ∂P.map h, p r) : ∀ᵐ ω ∂P', p (addF (R' ω) (comb g (U ω))) :=
  ae_of_ae_map ((measurable_addF_comb' g).comp_aemeasurable hU) ((H.map_ac hU hac).ae_le hp)

end StrongConfluence.Res
