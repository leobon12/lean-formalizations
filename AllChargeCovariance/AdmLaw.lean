import AllChargeCovariance.AdmCov
import AllChargeCovariance.PlaneCopy
import AllChargeCovariance.StatementCheckInternal
import HigherDimLQGMetric.Field.StandardBorel
import LQGMetric.Field.KilledHeatLaw

/-!
# The coupling of the pulled back field with a whole-space field, part 2

`θ : B → U` is a conformal diffeomorphism, `d ≥ 3`, `B` connected, `g` a whole-space field. Modulo constants, `(g|_U) ∘ θ` and `g|_B` have the same law
(`map_nrm_eq`). By a conditional law there is, on an extension of the probability space, a whole-space field `G` with `(g|_U) ∘ θ = G|_B + c`, `c` a random constant
(`exists_coupling`). No Markov property and no decomposition of `θ` are used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric
open scoped Distributions

namespace AllChargeCovariance.Adm

attribute [local instance] cylinder

variable {d : ℕ} {B U : Opens (Space d)}

theorem ofFun_const_apply (c : ℝ) (ψ : 𝓓(B, ℝ)) : Distribution.ofFun B (fun _ => c) volume ⊤ ψ = c * ∫ x, ψ x := by
  rw [Distribution.ofFun_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
  simp only [smul_eq_mul]
  rw [integral_mul_const, mul_comm]

/-- The normalization `T - T(ρ)`. -/
def nrm (ρ : 𝓓(B, ℝ)) (T : 𝓓'(B, ℝ)) : 𝓓'(B, ℝ) := T - Distribution.ofFun B (fun _ => T ρ) volume ⊤

/-- `ψ - (∫ψ) ρ`. -/
def cen (ρ ψ : 𝓓(B, ℝ)) : 𝓓(B, ℝ) := ψ - (∫ x, ψ x) • ρ

theorem nrm_apply (ρ : 𝓓(B, ℝ)) (T : 𝓓'(B, ℝ)) (ψ : 𝓓(B, ℝ)) : nrm ρ T ψ = T ψ - T ρ * ∫ x, ψ x := by
  change T ψ - Distribution.ofFun B (fun _ => T ρ) volume ⊤ ψ = _
  rw [ofFun_const_apply]

theorem nrm_eq_cen (ρ : 𝓓(B, ℝ)) (T : 𝓓'(B, ℝ)) (ψ : 𝓓(B, ℝ)) : nrm ρ T ψ = T (cen ρ ψ) := by
  rw [nrm_apply, cen, map_sub, map_smul, smul_eq_mul, mul_comm]

theorem integral_cen {ρ : 𝓓(B, ℝ)} (hρ : ∫ x, ρ x = 1) (ψ : 𝓓(B, ℝ)) : ∫ x, cen ρ ψ x = 0 := by
  have h1 := ψ.continuous.integrable_of_hasCompactSupport (μ := volume) ψ.hasCompactSupport
  have h2 := ρ.continuous.integrable_of_hasCompactSupport (μ := volume) ρ.hasCompactSupport
  change ∫ x, (ψ x - (∫ y, ψ y) * ρ x) = 0
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul, hρ, mul_one, sub_self]

theorem measurable_nrm (ρ : 𝓓(B, ℝ)) : Measurable (nrm ρ) := by
  refine ST.measurable_cylinder_iff.2 fun ψ => ?_
  simp only [nrm_eq_cen]
  exact ST.measurable_cylinder_iff.1 measurable_id _

theorem measurable_compDist (θ : ConformalDiffeo B U) : Measurable (compDist θ) :=
  ST.measurable_cylinder_iff.2 fun ψ => ST.measurable_cylinder_iff.1 measurable_id (θ.pushTest ψ)

/-- Laws on `𝓓'(B)` are determined by the pairings. -/
theorem map_eq_of_pairings {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {X : Ω → 𝓓'(B, ℝ)} {Y : Ω' → 𝓓'(B, ℝ)}
    (hX : Measurable X) (hY : Measurable Y) (h : P.map (fun ω (ψ : 𝓓(B, ℝ)) => X ω ψ) = P'.map fun ω (ψ : 𝓓(B, ℝ)) => Y ω ψ) : P.map X = P'.map Y := by
  have hX' : Measurable fun ω (ψ : 𝓓(B, ℝ)) => X ω ψ := measurable_pi_iff.2 fun ψ => ST.measurable_cylinder_iff.1 hX ψ
  have hY' : Measurable fun ω (ψ : 𝓓(B, ℝ)) => Y ω ψ := measurable_pi_iff.2 fun ψ => ST.measurable_cylinder_iff.1 hY ψ
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
  obtain ⟨t, ht, rfl⟩ := hs
  have h1 := congrArg (fun μ => μ t) h
  exact (Measure.map_apply hX' ht).symm.trans (h1.trans (Measure.map_apply hY' ht))

/-- Centered Gaussian processes with the same covariance have the same law on the product space, for any index set. -/
theorem map_eq_of_cov {T Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P') (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hm : ∀ t, P[X t] = P'[Y t])
    (hc : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P']) : P.map (fun ω t => X t ω) = P'.map fun ω t => Y t ω := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hXm' : Measurable fun ω t => X t ω := measurable_pi_iff.2 hXm
  have hYm' : Measurable fun ω t => Y t ω := measurable_pi_iff.2 hYm
  have hfin : ∀ I : Finset T, (P.map fun ω t => X t ω).map I.restrict = (P'.map fun ω t => Y t ω).map I.restrict := fun I => by
    rw [Measure.map_map (Finset.measurable_restrict I) hXm', Measure.map_map (Finset.measurable_restrict I) hYm']
    exact LQGMetric.KilledHeat.map_restrict_eq_of_gaussian hX hY hm hc I
  exact IsProjectiveLimit.unique (P := fun I => (P'.map fun ω t => Y t ω).map I.restrict) hfin fun _ => rfl

/-- `W ⊆ ℝ^d` : test functions on `W` as test functions on `ℝ^d`. -/
def ext (W : Opens (Space d)) (ψ : 𝓓(W, ℝ)) : 𝓓((⊤ : Opens (Space d)), ℝ) := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := ⊤) ψ

theorem ext_coe (W : Opens (Space d)) (ψ : 𝓓(W, ℝ)) : (ext W ψ : Space d → ℝ) = ψ := ST.coe_mono le_top ψ

/-- **Same law modulo constants.** -/
theorem map_nrm_eq (hd : 3 ≤ d) (hB : IsPreconnected (B : Set (Space d))) (θ : ConformalDiffeo B U) {ρ : 𝓓(B, ℝ)} (hρ : ∫ x, ρ x = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → 𝓓'((⊤ : Opens (Space d)), ℝ)} (hg : IsWholeSpaceField g P) :
    P.map (fun ω => nrm ρ (compDist θ (restr U (g ω)))) = P.map fun ω => nrm ρ (restr B (g ω)) := by
  have hm1 : Measurable fun ω => nrm ρ (compDist θ (restr U (g ω))) :=
    (measurable_nrm ρ).comp ((measurable_compDist θ).comp (ST.measurable_restr U hg.measurable))
  have hm2 : Measurable fun ω => nrm ρ (restr B (g ω)) := (measurable_nrm ρ).comp (ST.measurable_restr B hg.measurable)
  refine map_eq_of_pairings hm1 hm2 ?_
  let a : 𝓓(B, ℝ) → {ψ : 𝓓((⊤ : Opens (Space d)), ℝ) // ∫ z, ψ z = 0} := fun ψ =>
    ⟨ext U (θ.pushTest (cen ρ ψ)), by rw [ext_coe, integral_push_one, integral_cen hρ]⟩
  let b : 𝓓(B, ℝ) → {ψ : 𝓓((⊤ : Opens (Space d)), ℝ) // ∫ z, ψ z = 0} := fun ψ =>
    ⟨ext B (cen ρ ψ), by rw [ext_coe, integral_cen hρ]⟩
  have e1 : (fun ω (ψ : 𝓓(B, ℝ)) => nrm ρ (compDist θ (restr U (g ω))) ψ) = fun ω ψ => g ω (a ψ).1 := by
    funext ω ψ; rw [nrm_eq_cen]; rfl
  have e2 : (fun ω (ψ : 𝓓(B, ℝ)) => nrm ρ (restr B (g ω)) ψ) = fun ω ψ => g ω (b ψ).1 := by
    funext ω ψ; rw [nrm_eq_cen]; rfl
  rw [e1, e2]
  have hm := ST.measurable_cylinder_iff.1 hg.measurable
  refine map_eq_of_cov (hg.gaussian.comp_right a) (hg.gaussian.comp_right b) (fun ψ => hm _) (fun ψ => hm _)
    (fun ψ => (hg.centered (a ψ)).trans (hg.centered (b ψ)).symm) fun ψ χ => ?_
  refine (hg.covariance_eq (a ψ) (a χ)).trans (Eq.trans ?_ (hg.covariance_eq (b ψ) (b χ)).symm)
  simp only [a, b, ext_coe]
  exact logCov_push hd hB θ _ _ (integral_cen hρ ψ) (integral_cen hρ χ)

/-- **The coupling.** The extension `Ω × 𝓓'` reflects almost sure statements about `Ω`, measurable or not (`Plane.Descends`). -/
theorem exists_coupling (hd : 3 ≤ d) (hB : IsPreconnected (B : Set (Space d))) (θ : ConformalDiffeo B U) {ρ : 𝓓(B, ℝ)} (hρ : ∫ x, ρ x = 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → 𝓓'((⊤ : Opens (Space d)), ℝ)} (hg : IsWholeSpaceField g P) :
    ∃ Q : Measure (Ω × 𝓓'((⊤ : Opens (Space d)), ℝ)), IsProbabilityMeasure Q ∧ Plane.Descends P Q Prod.fst ∧ IsWholeSpaceField Prod.snd Q ∧
      ∀ᵐ q ∂Q, compDist θ (restr U (g q.1)) = restr B q.2 +
        Distribution.ofFun B (fun _ => compDist θ (restr U (g q.1)) ρ - restr B q.2 ρ) volume ⊤ := by
  have hsT : StandardBorelSpace 𝓓'((⊤ : Opens (Space d)), ℝ) := HigherDimLQGMetric.standardBorelSpace_distOn (U := ⊤)
  have hsB : StandardBorelSpace 𝓓'(B, ℝ) := HigherDimLQGMetric.standardBorelSpace_distOn (U := B)
  have hm1 : Measurable fun ω => nrm ρ (compDist θ (restr U (g ω))) :=
    (measurable_nrm ρ).comp ((measurable_compDist θ).comp (ST.measurable_restr U hg.measurable))
  have hm2 : Measurable fun ω => nrm ρ (restr B (g ω)) := (measurable_nrm ρ).comp (ST.measurable_restr B hg.measurable)
  have hmf : Measurable fun q : Ω × 𝓓'((⊤ : Opens (Space d)), ℝ) => (nrm ρ (compDist θ (restr U (g q.1))), q.2) :=
    (hm1.comp measurable_fst).prodMk measurable_snd
  have hgm : Measurable g := hg.measurable
  have hmg : Measurable fun ω => (nrm ρ (restr B (g ω)), g ω) := hm2.prodMk hgm
  obtain ⟨Q, hQ, hdesc, hl⟩ := Plane.exists_copy P P hm1 hm2 hgm (map_nrm_eq hd hB θ hρ hg)
  refine ⟨Q, hQ, hdesc, ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) hl
    rw [Measure.map_map measurable_snd hmf, Measure.map_map measurable_snd hmg] at h1
    have h2 : IsWholeSpaceField (id : 𝓓'((⊤ : Opens (Space d)), ℝ) → _) (P.map g) :=
      (ST.isWholeSpaceField_iff_LGF _ _).2 ((ST.isWholeSpaceField_iff_LGF _ _).1 hg).map_id
    exact ST.IsWholeSpaceField.comp (π := Prod.snd) ⟨measurable_snd, h1⟩ h2
  · have hS : MeasurableSet {b : 𝓓'(B, ℝ) × 𝓓'((⊤ : Opens (Space d)), ℝ) | b.1 = nrm ρ (restr B b.2)} :=
      measurableSet_eq_fun measurable_fst ((measurable_nrm ρ).comp (ST.measurable_restr B measurable_snd))
    have h1 : ∀ᵐ b ∂(P.map fun ω => (nrm ρ (restr B (g ω)), g ω)), b.1 = nrm ρ (restr B b.2) :=
      (ae_map_iff hmg.aemeasurable hS).2 (Eventually.of_forall fun _ => rfl)
    rw [← hl] at h1
    filter_upwards [ae_of_ae_map hmf.aemeasurable h1] with q hq
    ext ψ
    have h2 := DFunLike.congr_fun hq ψ
    rw [nrm_apply, nrm_apply] at h2
    change _ = restr B q.2 ψ + Distribution.ofFun B _ volume ⊤ ψ
    rw [ofFun_const_apply]
    linear_combination h2

end AllChargeCovariance.Adm
