import ParameterizedWalk.Domain.P2Divergence
import ParameterizedWalk.Domain.P2WeylL1
import ParameterizedWalk.Domain.P2GreenBoundary
import ParameterizedWalk.Domain.DecayLemmas

/-!
# The divergence theorem for Green potentials and distributional solutions (Paper Lemma 9.8, packet PW2-P2)

For a bounded open set `U`, measures `µ₁`, `µ₂` with (9.1) for the same `0 < δ < 1` (the signed `µ = µ₁ - µ₂`),
`u = G_U[µ₁] - G_U[µ₂]` and a convex polytope `P ⊆ U`:

`µ(P) = -∫_{∂P} ∇u · n dH^{d-1}` (`flux_domainGreenPotential_sub`);

and every distributional solution `w ∈ L¹_loc(U)` of `-Δw = µ` in `U` has a `C¹(U)` representative
(`exists_contDiffOn_ae_eq_of_weak`), for which the same formula holds (`flux_of_ae_eq_of_weak`).

Ingredients: Prop 9.7 (`isC1HolderOn_domainGreenPotential`), the weak equation of `G_U[σ]`
(`integral_domainGreenPotential_mul_neg_laplacian`), `|µ_i|(∂P) = 0` from (9.1) (`measure_frontier_inter_eq_zero`), the flux
identity (`measure_sub_eq_neg_integral_frontier`) and Weyl's lemma for `L¹_loc` (`exists_contDiffOn_ae_eq_of_weaklyHarmonic`).
-/

open MeasureTheory Filter Set Metric InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The flux identity in dimension `d` (`measure_sub_eq_neg_integral_frontier` with `d = n + 1`). -/
theorem measure_sub_eq_neg_integral_frontier_of_one_le (hd : 1 ≤ d) (P : ConvexPolytope d) {O : Set (Euc d)}
    (hO : IsOpen O) (hPO : P.carrier ⊆ O) {σ₁ σ₂ : Measure (Euc d)}
    (hσ₁K : ∀ K, IsCompact K → K ⊆ O → σ₁ K ≠ ⊤) (hσ₂K : ∀ K, IsCompact K → K ⊆ O → σ₂ K ≠ ⊤)
    (hσ₁ : σ₁ (frontier P.carrier) = 0) (hσ₂ : σ₂ (frontier P.carrier) = 0) {u : Euc d → ℝ}
    (hu : ContDiffOn ℝ 1 u O)
    (hweak : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, u x * -Δ φ x = (∫ x, φ x ∂σ₁) - ∫ x, φ x ∂σ₂) :
    (σ₁ P.carrier).toReal - (σ₂ P.carrier).toReal =
      -∫ x in frontier P.carrier, ⟪gradient u x, polytopeOutwardNormal P x⟫ ∂μHE[d - 1] := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact measure_sub_eq_neg_integral_frontier P hO hPO hσ₁K hσ₂K hσ₁ hσ₂ hu hweak

/-- (9.1) with `δ < 1` does not charge the boundary of a convex polytope (covering argument,
`measure_frontier_inter_eq_zero`). -/
theorem measure_frontier_eq_zero_of_hasDecayBound (hd : 1 ≤ d) {μ : Measure (Euc d)} {δ A : ℝ}
    (h : HasDecayBound μ δ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (P : ConvexPolytope d) :
    μ (frontier P.carrier) = 0 := by
  have h' : HasDecayBound μ δ (max A 1) := h.mono_const (le_max_left _ _)
  have hc := h'.decayCondition hδ0 hδ1 (lt_of_lt_of_le one_pos (le_max_right _ _)) univ
  have := measure_frontier_inter_eq_zero hc hd P
  simpa only [Measure.restrict_univ, inter_univ] using this

/-- (9.1) gives finiteness on bounded (in particular compact) sets. -/
theorem measure_ne_top_of_hasDecayBound {μ : Measure (Euc d)} {δ A : ℝ} (h : HasDecayBound μ δ A)
    {K : Set (Euc d)} (hK : IsCompact K) : μ K ≠ ⊤ :=
  (h.measure_lt_top_of_isBounded hK.isBounded).ne

section Green

variable {U : Set (Euc d)} {μ₁ μ₂ : Measure (Euc d)} {δ A B : ℝ}

/-- `u ∈ L¹_loc(U)` times `Δφ`, `φ ∈ C_c^∞(U)`, is integrable. -/
theorem integrable_mul_laplacian_of_locallyIntegrableOn {w : Euc d → ℝ} (hw : LocallyIntegrableOn w U)
    {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable fun x => w x * Δ φ x := by
  have hwK : IntegrableOn w (tsupport φ) := hw.integrableOn_compact_subset hφU hφc
  have h1 : IntegrableOn (fun x => w x * Δ φ x) (tsupport φ) :=
    hwK.mul_continuousOn (continuous_laplacian hφ).continuousOn hφc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra hxs
  exact hx (show w x * Δ φ x = 0 by rw [laplacian_eq_zero_of_notMem_tsupport hxs, mul_zero])

/-- **The Green potential of the signed measure**: `u = G_U[µ₁] - G_U[µ₂]` is `C¹` on `U` and solves `-Δu = µ₁ - µ₂`
in `𝒟'(U)`. -/
theorem contDiffOn_domainGreenPotential_sub (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h₁ : HasDecayBound μ₁ δ A) (h₂ : HasDecayBound μ₂ δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContDiffOn ℝ 1 (fun x => domainGreenPotential U μ₁ x - domainGreenPotential U μ₂ x) U ∧
      ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ x, (domainGreenPotential U μ₁ x - domainGreenPotential U μ₂ x) * -Δ φ x =
          (∫ x, φ x ∂μ₁) - ∫ x, φ x ∂μ₂ := by
  have h₁' : HasDecayBound μ₁ δ (max A 1) := h₁.mono_const (le_max_left _ _)
  have h₂' : HasDecayBound μ₂ δ (max B 1) := h₂.mono_const (le_max_left _ _)
  have hA : 0 ≤ max A 1 := le_trans zero_le_one (le_max_right _ _)
  have hB : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
  have hc₁ := (isC1HolderOn_domainGreenPotential hd hU hb (h₁'.restrict U) hδ0 hδ1 hA).1
  have hc₂ := (isC1HolderOn_domainGreenPotential hd hU hb (h₂'.restrict U) hδ0 hδ1 hB).1
  refine ⟨hc₁.sub hc₂, fun φ hφ hφc hφU => ?_⟩
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc := continuous_laplacian hφ2
  have hΔs := hasCompactSupport_laplacian hφc
  have hΔU : tsupport (fun x => -Δ φ x) ⊆ U := by
    refine (closure_mono ?_).trans ((tsupport_laplacian_subset φ).trans hφU)
    intro y hy hzero
    exact hy (by simp [show Δ φ y = 0 from hzero])
  have hint : ∀ F : Euc d → ℝ, ContinuousOn F U → Integrable fun x => F x * -Δ φ x := fun F hF => by
    have hcont : Continuous fun x => F x * -Δ φ x :=
      ContinuousOn.continuous_of_tsupport_subset (hF.mul hΔc.neg.continuousOn) hU
        ((tsupport_mul_subset_right (f := F)).trans hΔU)
    exact hcont.integrable_of_hasCompactSupport hΔs.neg.mul_left
  have hφ0 : ∀ x ∉ U, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφU h)
  simp_rw [sub_mul]
  rw [integral_sub (hint _ hc₁.continuousOn) (hint _ hc₂.continuousOn),
    integral_domainGreenPotential_mul_neg_laplacian hd hU hb (h₁'.restrict U) hδ0 hδ1 hA hφ2 hφc hφU,
    integral_domainGreenPotential_mul_neg_laplacian hd hU hb (h₂'.restrict U) hδ0 hδ1 hB hφ2 hφc hφU,
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ0, setIntegral_eq_integral_of_forall_compl_eq_zero hφ0]

/-- **Lemma 9.8, Green-potential part**: for a convex polytope `P ⊆ U`,
`µ₁(P) - µ₂(P) = -∫_{∂P} ∇(G_U[µ₁] - G_U[µ₂]) · n dH^{d-1}`. -/
theorem flux_domainGreenPotential_sub (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h₁ : HasDecayBound μ₁ δ A) (h₂ : HasDecayBound μ₂ δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (P : ConvexPolytope d) (hPU : P.carrier ⊆ U) :
    (μ₁ P.carrier).toReal - (μ₂ P.carrier).toReal =
      -∫ x in frontier P.carrier,
        ⟪gradient (fun x => domainGreenPotential U μ₁ x - domainGreenPotential U μ₂ x) x,
          polytopeOutwardNormal P x⟫ ∂μHE[d - 1] := by
  obtain ⟨hc, hweak⟩ := contDiffOn_domainGreenPotential_sub hd hU hb h₁ h₂ hδ0 hδ1
  exact measure_sub_eq_neg_integral_frontier_of_one_le (by omega) P hU hPU
    (fun K hK _ => measure_ne_top_of_hasDecayBound h₁ hK) (fun K hK _ => measure_ne_top_of_hasDecayBound h₂ hK)
    (measure_frontier_eq_zero_of_hasDecayBound (by omega) h₁ hδ0 hδ1 P)
    (measure_frontier_eq_zero_of_hasDecayBound (by omega) h₂ hδ0 hδ1 P) hc hweak

/-- A function a.e. equal on `U` to a distributional solution on `U` is one (the test functions live in `U`). -/
theorem weak_of_ae_eq {w w' : Euc d → ℝ} (hww' : w =ᵐ[volume.restrict U] w') (hU : MeasurableSet U)
    {σ₁ σ₂ : Measure (Euc d)}
    (hweak : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, w x * -Δ φ x = (∫ x, φ x ∂σ₁) - ∫ x, φ x ∂σ₂) :
    ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, w' x * -Δ φ x = (∫ x, φ x ∂σ₁) - ∫ x, φ x ∂σ₂ := by
  intro φ hφ hφc hφU
  rw [← hweak φ hφ hφc hφU]
  have hae : ∀ᵐ x, x ∈ U → w x = w' x := (ae_restrict_iff' hU).1 hww'
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  by_cases hxU : x ∈ U
  · rw [hx hxU]
  · have : x ∉ tsupport φ := fun h => hxU (hφU h)
    rw [laplacian_eq_zero_of_notMem_tsupport this, neg_zero, mul_zero, mul_zero]

/-- **The `C¹_loc` representative**: a distributional solution `w ∈ L¹_loc(U)` of `-Δw = µ₁ - µ₂` in `U` agrees a.e. on `U`
with a `C¹(U)` function (it differs from the Green potential by a weakly harmonic `L¹_loc` function, which is smooth by
Weyl's lemma for `L¹_loc`). -/
theorem exists_contDiffOn_ae_eq_of_weak (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (h₁ : HasDecayBound μ₁ δ A) (h₂ : HasDecayBound μ₂ δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : Euc d → ℝ}
    (hw : LocallyIntegrableOn w U)
    (hweak : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, w x * -Δ φ x = (∫ x, φ x ∂μ₁) - ∫ x, φ x ∂μ₂) :
    ∃ w' : Euc d → ℝ, ContDiffOn ℝ 1 w' U ∧ w =ᵐ[volume.restrict U] w' := by
  obtain ⟨hc, hweakG⟩ := contDiffOn_domainGreenPotential_sub hd hU hb h₁ h₂ hδ0 hδ1
  set u := fun x => domainGreenPotential U μ₁ x - domainGreenPotential U μ₂ x with hu
  have hul : LocallyIntegrableOn u U := hc.continuousOn.locallyIntegrableOn hU.measurableSet
  have hhw : IsWeaklyHarmonicOn (fun x => w x - u x) U := by
    intro φ hφ hφc hφU
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have i1 := integrable_mul_laplacian_of_locallyIntegrableOn hw hφ2 hφc hφU
    have i2 := integrable_mul_laplacian_of_locallyIntegrableOn hul hφ2 hφc hφU
    have e1 := hweak φ hφ hφc hφU
    have e2 := hweakG φ hφ hφc hφU
    simp only [mul_neg, integral_neg] at e1 e2
    simp_rw [sub_mul]
    rw [integral_sub i1 i2]
    linarith
  obtain ⟨H, hH, hae⟩ := exists_contDiffOn_ae_eq_of_weaklyHarmonic hd hU (hw.sub hul) hhw
  refine ⟨fun x => u x + H x, hc.add (hH.of_le (by simp)), ?_⟩
  filter_upwards [hae] with x hx
  rw [Pi.sub_apply] at hx
  show w x = u x + H x
  linarith

/-- **Lemma 9.8, distributional part**: the flux formula for any `C¹(U)` representative of a distributional solution
of `-Δw = µ₁ - µ₂` in `U`. -/
theorem flux_of_ae_eq_of_weak (hd : 2 ≤ d) (hU : IsOpen U) (h₁ : HasDecayBound μ₁ δ A)
    (h₂ : HasDecayBound μ₂ δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) {w w' : Euc d → ℝ}
    (hweak : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, w x * -Δ φ x = (∫ x, φ x ∂μ₁) - ∫ x, φ x ∂μ₂)
    (hw' : ContDiffOn ℝ 1 w' U) (hww' : w =ᵐ[volume.restrict U] w') (P : ConvexPolytope d)
    (hPU : P.carrier ⊆ U) :
    (μ₁ P.carrier).toReal - (μ₂ P.carrier).toReal =
      -∫ x in frontier P.carrier, ⟪gradient w' x, polytopeOutwardNormal P x⟫ ∂μHE[d - 1] :=
  measure_sub_eq_neg_integral_frontier_of_one_le (by omega) P hU hPU
    (fun K hK _ => measure_ne_top_of_hasDecayBound h₁ hK) (fun K hK _ => measure_ne_top_of_hasDecayBound h₂ hK)
    (measure_frontier_eq_zero_of_hasDecayBound (by omega) h₁ hδ0 hδ1 P)
    (measure_frontier_eq_zero_of_hasDecayBound (by omega) h₂ hδ0 hδ1 P) hw'
    (weak_of_ae_eq hww' hU.measurableSet hweak)

end Green

end ParameterizedWalk
