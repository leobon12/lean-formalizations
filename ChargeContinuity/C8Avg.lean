import ChargeContinuity.C8Reg

/-!
# `StC8`, part 2: the averaging inequality (`NonposCharge.Proofs.Mean.avg_ineq`) for averages over `Ω × V`

`avg_ae`: the bounds for the integrand are known for almost every `v`, off a null set of `Ω` which may depend on `v`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {N : ℕ} {Θ : Type*} [MeasurableSpace Θ]

theorem volume_ac_stdGaussian (N : ℕ) : (volume : Measure (GSpace N)) ≪ stdGaussian (GSpace N) := by
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin N)).map_eq, volume_pi]
  exact (GaussianLQG.GaussLp.pi_absolutelyContinuous fun _ => gaussianReal_absolutelyContinuous' 0 one_ne_zero).map (PiLp.volume_preserving_toLp (Fin N)).measurable

/-! ### Null sets for iterated measures -/

section Ae
variable {X Ω V : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace V] {γ : Measure X} {P : Measure Ω} {τ : Measure V} [SFinite γ] [SFinite P] [SFinite τ]

/-- a measurable property which holds for almost every `v`, almost every `ω`, almost every `x` -/
theorem ae_joint {E : Set (X × (Ω × V))} (hE : MeasurableSet E) (h : ∀ᵐ v ∂τ, ∀ᵐ ω ∂P, ∀ᵐ x ∂γ, (x, (ω, v)) ∈ E) : ∀ᵐ x ∂γ, ∀ᵐ θ ∂(P.prod τ), (x, θ) ∈ E := by
  have h1 : MeasurableSet {θ : Ω × V | ∀ᵐ x ∂γ, (x, θ) ∈ E} := by
    have h2 : Measurable fun θ : Ω × V => γ ((fun x => (x, θ)) ⁻¹' Eᶜ) := measurable_measure_prodMk_right hE.compl
    exact h2 (measurableSet_singleton 0)
  have h3 : ∀ᵐ θ ∂(P.prod τ), ∀ᵐ x ∂γ, (x, θ) ∈ E := by
    rw [Measure.ae_prod_iff_ae_ae h1]
    exact (Measure.ae_ae_comm (p := fun ω v => ∀ᵐ x ∂γ, (x, (ω, v)) ∈ E) h1).2 h
  exact (Measure.ae_ae_comm (p := fun x θ => (x, θ) ∈ E) hE).2 h3
end Ae

/-! ### The averaged inequality -/

/-- the good set for the gradient is measurable -/
theorem measurableSet_grad {ψ : Θ → GSpace N → ℝ} (hψ : ∀ x, Measurable fun θ => ψ θ x) (hc : ∀ θ, Continuous (ψ θ)) {M : GSpace N → Θ → Fin N → ℝ} (hM : ∀ i, Measurable fun p : GSpace N × Θ => M p.1 p.2 i) (Λ : ℝ) :
    MeasurableSet {p : GSpace N × Θ | DifferentiableAt ℝ (ψ p.2) p.1 → ∀ n : ℕ, |fderiv ℝ (ψ p.2) p.1 (denseSeq (GSpace N) n) - ∑ i, denseSeq (GSpace N) n i * M p.1 p.2 i| ≤ Λ * ‖denseSeq (GSpace N) n‖} := by
  let c : Θ → C(GSpace N, ℝ) := fun θ => ⟨ψ θ, hc θ⟩
  have hcm : Measurable c := ContinuousMap.measurable_iff_eval.2 hψ
  have hcu : Continuous (Function.uncurry fun (f : C(GSpace N, ℝ)) (x : GSpace N) => f x) := continuous_fst.eval continuous_snd
  have hq : Measurable fun p : GSpace N × Θ => (c p.2, p.1) := (hcm.comp measurable_snd).prodMk measurable_fst
  have h1 : MeasurableSet {p : GSpace N × Θ | DifferentiableAt ℝ (ψ p.2) p.1} := hq (measurableSet_of_differentiableAt_with_param ℝ hcu)
  have h2 : ∀ y, Measurable fun p : GSpace N × Θ => fderiv ℝ (ψ p.2) p.1 y := fun y => (measurable_fderiv_apply_const_with_param ℝ hcu y).comp hq
  have h3 : MeasurableSet {p : GSpace N × Θ | ∀ n : ℕ, |fderiv ℝ (ψ p.2) p.1 (denseSeq (GSpace N) n) - ∑ i, denseSeq (GSpace N) n i * M p.1 p.2 i| ≤ Λ * ‖denseSeq (GSpace N) n‖} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (((h2 _).sub (Finset.measurable_fun_sum _ fun i _ => (hM i).const_mul _)).abs) measurable_const
  exact h1.himp h3

/-- **The averaging inequality for averages over `Θ = Ω × V`.** `G` is measurable; for almost every `v`, for almost every `ω`, `G(·,ω,v)` is almost everywhere the Lipschitz function `ψ₀(ω,v)`, whose derivatives along lines are, up to `Λ`, those of `Σ_i h_i ∫ m e_i`. -/
theorem avg_ae : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Ω V Q : Type} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Q] (P : Measure Ω) [IsProbabilityMeasure P] (τ : Measure V) [IsProbabilityMeasure τ]
    (ρ : Measure Q) [SigmaFinite ρ] {m : GSpace N → Ω × V → Q → ℝ} (_ : Measurable fun p : (GSpace N × (Ω × V)) × Q => m p.1.1 p.1.2 p.2) {B : ℝ} (_ : ∀ x θ q, 0 ≤ m x θ q) (_ : ∀ x θ q, m x θ q ≤ B)
    {Q₀ : Set Q} (_ : MeasurableSet Q₀) (_ : ρ Q₀ ≠ ∞) (_ : ∀ x θ, ∀ q ∉ Q₀, m x θ q = 0) {e : Fin N → Lp ℝ 2 ρ} (_ : Orthonormal ℝ e)
    {G : GSpace N → Ω × V → ℝ} (_ : Measurable (Function.uncurry G)) {B' : ℝ} (_ : ∀ x θ, |G x θ| ≤ B') {L : ℝ≥0} {ψ₀ : Ω × V → GSpace N → ℝ}
    (_ : ∀ᵐ v ∂τ, ∀ᵐ ω ∂P, LipschitzWith L (ψ₀ (ω, v)) ∧ (∀ x, |ψ₀ (ω, v) x| ≤ B') ∧ (fun x => G x (ω, v)) =ᵐ[volume] ψ₀ (ω, v))
    {Λ : ℝ} (_ : 0 ≤ Λ) (_ : ∀ᵐ v ∂τ, ∀ᵐ p ∂((stdGaussian (GSpace N)).prod P), ∀ (h : GSpace N) (δ : ℝ), HasDerivAt (fun s : ℝ => ψ₀ (p.2, v) (p.1 + s • h)) δ 0 →
      |δ - ∑ i, h i * ∫ q, m p.1 (p.2, v) q * e i q ∂ρ| ≤ Λ * ‖h‖)
    {φ : GSpace N → ℝ} (_ : Measurable φ) (_ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {p : ℝ} (_ : ∫ x, φ x ∂(stdGaussian (GSpace N)) = p) (_ : 0 < p)
    {U : ℝ} (_ : 0 ≤ U) (_ : ∫⁻ q, hypInt ((stdGaussian (GSpace N)).prod (P.prod τ)) (fun p : GSpace N × (Ω × V) => m p.1 p.2 q) ∂ρ ≤ ENNReal.ofReal U),
    ∫ x, ∫ θ, G x θ ∂(P.prod τ) ∂(stdGaussian (GSpace N)) ≤ 1 / p * ∫ x, (∫ θ, G x θ ∂(P.prod τ)) * φ x ∂(stdGaussian (GSpace N)) +
      C * Λ * √(Real.log (Real.exp 1 / p)) + √(U / p) := by
  obtain ⟨C, hC, key⟩ := SkelC.avg_ineq_meas
  refine ⟨C, hC, fun {N Ω V Q} _ _ _ P _ τ _ ρ _ m hm B h0 hB Q₀ hQ₀ hρ hs e he G hG B' hB' L ψ₀ hψ₀ Λ hΛ hgrad φ hφ hφ01 p hp hp0 U hU0 hU => ?_⟩
  set γ := stdGaussian (GSpace N) with hγ
  have hγv : γ ≪ volume := stdGaussian_ac N
  have hvγ : (volume : Measure (GSpace N)) ≪ γ := volume_ac_stdGaussian N
  have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hB' 0 (nonempty_of_isProbabilityMeasure (P.prod τ)).some)
  set ψ := rg L B' G with hψ
  have hψm : ∀ x, Measurable fun θ => ψ θ x := fun x => measurable_rg hG x
  have hψL : ∀ θ, LipschitzWith L (ψ θ) := fun θ => lipschitz_rg hB' θ
  have hψu : Measurable (Function.uncurry fun (x : GSpace N) θ => ψ θ x) := measurable_uncurry_of_continuous_of_measurable (u := fun x θ => ψ θ x) (fun θ => (hψL θ).continuous) hψm
  have heq : ∀ᵐ v ∂τ, ∀ᵐ ω ∂P, ψ (ω, v) = ψ₀ (ω, v) ∧ (fun x => G x (ω, v)) =ᵐ[volume] ψ₀ (ω, v) := by
    filter_upwards [hψ₀] with v hv
    filter_upwards [hv] with ω hω
    exact ⟨rg_eq hB' _ hω.1 hω.2.1 hω.2.2, hω.2.2⟩
  -- `ψ = G` almost everywhere
  have hψG : ∀ᵐ x ∂γ, ∀ᵐ θ ∂(P.prod τ), (x, θ) ∈ {p : GSpace N × (Ω × V) | ψ p.2 p.1 = G p.1 p.2} := by
    refine ae_joint (measurableSet_eq_fun hψu hG) ?_
    filter_upwards [heq] with v hv
    filter_upwards [hv] with ω hω
    filter_upwards [hγv.ae_le hω.2] with x hx
    rw [hω.1]; exact hx.symm
  have hint : ∀ᵐ x ∂γ, ∫ θ, ψ θ x ∂(P.prod τ) = ∫ θ, G x θ ∂(P.prod τ) := hψG.mono fun x hx => integral_congr_ae hx
  -- the gradient
  set M : GSpace N → Ω × V → Fin N → ℝ := fun x θ i => ∫ q, m x θ q * e i q ∂ρ with hMd
  have hMm : ∀ i, Measurable fun p : GSpace N × (Ω × V) => M p.1 p.2 i := fun i =>
    (hm.mul ((Lp.stronglyMeasurable (e i)).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hE := measurableSet_grad hψm (fun θ => (hψL θ).continuous) hMm Λ
  have hgr := ae_joint (γ := γ) (P := P) (τ := τ) hE (by
    filter_upwards [heq, hgrad] with v hv hgv
    have hsec := hE.preimage ((measurable_fst (α := GSpace N) (β := Ω)).prodMk ((measurable_snd (α := GSpace N) (β := Ω)).prodMk (measurable_const (a := v))))
    refine (Measure.ae_ae_comm (p := fun x ω => (x, (ω, v)) ∈ _) hsec).1 (Measure.ae_ae_of_ae_prod (μ := γ) (ν := P) (p := fun z => (z.1, (z.2, v)) ∈ _) ?_)
    filter_upwards [hgv, Measure.quasiMeasurePreserving_snd.ae hv] with z hz hz2 hd n
    change DifferentiableAt ℝ (ψ (z.2, v)) z.1 at hd
    change |fderiv ℝ (ψ (z.2, v)) z.1 (denseSeq (GSpace N) n) - ∑ i, denseSeq (GSpace N) n i * ∫ q, m z.1 (z.2, v) q * e i q ∂ρ| ≤ _
    rw [hz2.1] at hd ⊢
    refine hz _ _ ?_
    have h1 : HasDerivAt (fun s : ℝ => z.1 + s • denseSeq (GSpace N) n) (denseSeq (GSpace N) n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (denseSeq (GSpace N) n)).const_add z.1
    have h2 : HasFDerivAt (ψ₀ (z.2, v)) (fderiv ℝ (ψ₀ (z.2, v)) z.1) (z.1 + (0 : ℝ) • denseSeq (GSpace N) n) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1)
  have hfin := key (P.prod τ) ρ hm h0 hB hQ₀ hρ hs he (ψ := ψ) hψm hψL (fun θ x => abs_rg_le hB'0 θ x) hΛ (hvγ.ae_le (hgr.mono fun x hx => hx.mono fun θ hθ hd h => by
    have h1 := hθ hd
    refine (denseRange_denseSeq (GSpace N)).induction_on (p := fun h => |fderiv ℝ (ψ θ) x h - ∑ i, h i * ∫ q, m x θ q * e i q ∂ρ| ≤ Λ * ‖h‖) h ?_ h1
    refine isClosed_le ?_ (continuous_const.mul continuous_norm)
    exact (((fderiv ℝ (ψ θ) x).continuous).sub (continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul continuous_const)).abs)) hφ hφ01 hp hp0 hU0 hU
  rw [integral_congr_ae hint, integral_congr_ae (hint.mono fun x hx => show (∫ θ, ψ θ x ∂(P.prod τ)) * φ x = (∫ θ, G x θ ∂(P.prod τ)) * φ x by rw [hx])] at hfin
  exact hfin

end ChargeContinuity.C8
