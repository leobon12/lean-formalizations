import GMCTilings.NonVacuity.Witness
import GMCTilings.ConeMass.Discharge

/-!
# Non-vacuity of the hypotheses of anchor D, including the walk hypothesis `hVlaw` (worker GST-NV2)

Anchor D (`cond_law_annealedWalkLaw`, `Prototype/Statement.lean`) assumes a walk `V : Ω → ℕ → Euc d` whose conditional law given
`(h, N)` is `walkTrajLaw (nuclei N)`, in integrated form (`hVlaw`). The audit GST-SA-VERIFY (V#2) found that no statement of the surface
witnesses this hypothesis. Here it is witnessed, for every admissible `(d, γ)` and every `ε > 0`.

**Construction.** Take the cone with its Cox family `(Ω₀, P₀, h₀, pts₀)` of GST-NV (`NV.exists_cone_cox`) and fix `ε > 0`. The walk kernel
`N ↦ walkK N` (`Voronoi/WalkKernel.lean`: `walkTrajLaw (nuclei N)` on `goodSet d`, a Dirac mass off it) is measurable with no
hypothesis (`Voronoi.measurable_walkK`). Put `Ω = Ω₀ × (ℕ → Euc d)`, `P = P₀ ⊗ₘ (walkKernel ∘ pts₀ ε)`, `h = h₀ ∘ fst`,
`N = pts₀ ε ∘ fst`, `V = snd`. The cone and the Cox property pass along the measure-preserving `fst`. For `hVlaw`, `walkK` agrees with
`walkTrajLaw ∘ nuclei` wherever `N ∈ goodSet d`, and this holds `P₀`-a.s.: `P₀(N ∉ goodSet) = ∫ pppLaw(ε⁻¹ M_h)(goodSetᶜ) dP₀ = 0` by the
Cox property and `Voronoi.pppLaw_smul_goodSet_compl`, whose inputs are `gmcInput`, `massBoundsInput` (GST-W4) and `ConeMassInput`
(`ConeMass.coneMassInput_of_gmcInput`).

**`ClockLawInput` is not needed.** GST-NV's remark concerned the measurability of the *annealed* `bind` kernels via `ConeData`
(`Limit/Step.lean`). The hypotheses of anchor D need only the measurability of the *quenched* walk kernel, which is unconditional, and
the a.s. goodness of the nuclei, which needs only the proved field inputs. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

As a corollary, anchor D's provider `cond_law_annealedWalkLaw_proof` applies to the witness: the interpolated and step paths of `V` have
the field-conditional laws `annealedWalkLaw (ε⁻¹ M_h) t₀`, `annealedStepLaw (ε⁻¹ M_h) t₀` (`exists_anchorD_conclusion`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GMCTilings.NV

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- The walk hypothesis `hVlaw` of anchor D, verbatim. -/
def WalkHyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (V : Ω → ℕ → Euc d) :
    Prop :=
  ∀ (A : Set (DistRd d)) (B : Set (Config (Euc d))) (C : Set (ℕ → Euc d)),
    MeasurableSet A → MeasurableSet B → MeasurableSet C →
    P (h ⁻¹' A ∩ N ⁻¹' B ∩ V ⁻¹' C) = ∫⁻ ω in h ⁻¹' A ∩ N ⁻¹' B, walkTrajLaw (nuclei (N ω)) C ∂P

/-- The hypotheses of anchor D on `(Ω, P, h, N, V)` at `(d, γ, ε)`. -/
structure AnchorDHyps (d : ℕ) (γ ε : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d)
    (N : Ω → Config (Euc d)) (V : Ω → ℕ → Euc d) : Prop where
  inRange : InRange d γ
  prob : IsProbabilityMeasure P
  cone : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P
  pos : 0 < ε
  cox : IsCoxGiven h N (poissonIntensity γ ε) P
  measurable : Measurable V
  walk : WalkHyp P h N V

/-- For a Cox pair over the cone, the nuclei are almost surely in `goodSet d`. Inputs: `gmcInput`, `massBoundsInput`, and
`ConeMassInput` from them. -/
theorem ae_mem_goodSet {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {ε : ℝ} (hε : 0 < ε) {N : Ω → Config (Euc d)}
    (hN : IsCoxGiven h N (poissonIntensity γ ε) P) : ∀ᵐ ω ∂P, N ω ∈ Voronoi.goodSet d := by
  have hd : 1 ≤ d := by have := hγ.three_le; omega
  have hc := ConeMass.coneMassInput_of_gmcInput gmcInput massBoundsInput
  have h0 : ∀ᵐ ω ∂P, pppLaw (poissonIntensity γ ε (h ω)) (Voronoi.goodSet d)ᶜ = 0 := by
    filter_upwards [massBoundsInput d γ hγ Ω _ P inferInstance h H, hc d γ hγ Ω _ P inferInstance h H] with ω h1 h2
    exact Voronoi.pppLaw_smul_goodSet_compl hd h1 h2 (inv_pos.2 hε)
  have hj := hN.joint univ (Voronoi.goodSet d)ᶜ MeasurableSet.univ Voronoi.measurableSet_goodSet.compl
  rw [preimage_univ, univ_inter, Measure.restrict_univ, lintegral_congr_ae h0, lintegral_zero] at hj
  rw [ae_iff]
  exact hj

/-- The Cox property passes along a measure-preserving map. -/
theorem isCoxGiven_comp {γ ε : ℝ} {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω] {P₀ : Measure Ω₀} {P : Measure Ω}
    {h₀ : Ω₀ → DistRd d} (hh₀ : Measurable h₀) {N₀ : Ω₀ → Config (Euc d)} (hN : IsCoxGiven h₀ N₀ (poissonIntensity γ ε) P₀)
    {π : Ω → Ω₀} (hπ : MeasurePreserving π P P₀) : IsCoxGiven (h₀ ∘ π) (N₀ ∘ π) (poissonIntensity γ ε) P := by
  have hI : Measurable fun f : DistRd d => poissonIntensity γ ε f :=
    Spec.measurable_smul_gmc (measurable_gmc_spec_proof γ) _
  have hσ : ∀ f : DistRd d, SigmaFinite (poissonIntensity γ ε f) := fun f => Spec.sigmaFinite_smul_gmc γ ε⁻¹ f
  refine ⟨hN.measurable.comp hπ.measurable, fun A B hA hB => ?_⟩
  have hS : MeasurableSet (h₀ ⁻¹' A ∩ N₀ ⁻¹' B) := (hh₀ hA).inter (hN.measurable hB)
  have hg : Measurable fun ω₀ => pppLaw (poissonIntensity γ ε (h₀ ω₀)) B :=
    (measurable_pppLaw_apply_proof hB hI hσ).comp hh₀
  calc P ((h₀ ∘ π) ⁻¹' A ∩ (N₀ ∘ π) ⁻¹' B) = P (π ⁻¹' (h₀ ⁻¹' A ∩ N₀ ⁻¹' B)) := rfl
    _ = P₀ (h₀ ⁻¹' A ∩ N₀ ⁻¹' B) := hπ.measure_preimage hS.nullMeasurableSet
    _ = ∫⁻ ω₀ in h₀ ⁻¹' A, pppLaw (poissonIntensity γ ε (h₀ ω₀)) B ∂P₀ := hN.joint A B hA hB
    _ = ∫⁻ ω in π ⁻¹' (h₀ ⁻¹' A), pppLaw (poissonIntensity γ ε (h₀ (π ω))) B ∂P :=
      (hπ.setLIntegral_comp_preimage (hh₀ hA) hg).symm

/-- **Task 1.** For every admissible `(d, γ)` and every `ε > 0`, the full hypothesis set of anchor D, including the walk hypothesis
`hVlaw`, is satisfied on some probability space `Ω : Type`. -/
theorem exists_anchorDHyps {γ : ℝ} (hγ : InRange d γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (V : Ω → ℕ → Euc d),
      AnchorDHyps d γ ε Ω P h N V := by
  have hd : 1 ≤ d := by have := hγ.three_le; omega
  obtain ⟨Ω₀, m₀, P₀, hP₀, h₀, pts, H₀, hcox⟩ := exists_cone_cox hγ
  have hN₀ := hcox ε hε
  let K : Kernel Ω₀ (ℕ → Euc d) := (Voronoi.walkKernel hd).comap (pts ε) hN₀.measurable
  have : IsMarkovKernel K := by
    have := Voronoi.isMarkovKernel_walkKernel (d := d) hd
    infer_instance
  have hfst : MeasurePreserving Prod.fst (P₀ ⊗ₘ K) P₀ := ⟨measurable_fst, Measure.fst_compProd P₀ K⟩
  refine ⟨Ω₀ × (ℕ → Euc d), inferInstance, P₀ ⊗ₘ K, h₀ ∘ Prod.fst, pts ε ∘ Prod.fst, Prod.snd,
    ⟨hγ, inferInstance, Spec.IsAlphaQuantumCone.comp H₀ hfst, hε, isCoxGiven_comp H₀.measurable hN₀ hfst, measurable_snd,
      fun A B C hA hB hC => ?_⟩⟩
  have hS : MeasurableSet (h₀ ⁻¹' A ∩ pts ε ⁻¹' B) := (H₀.measurable hA).inter (hN₀.measurable hB)
  have hgood := ae_mem_goodSet hγ H₀ hε hN₀
  have hmeas : Measurable fun ω₀ => Voronoi.walkK (pts ε ω₀) C :=
    (Measure.measurable_coe hC).comp ((Voronoi.measurable_walkK hd).comp hN₀.measurable)
  calc (P₀ ⊗ₘ K) ((h₀ ∘ Prod.fst) ⁻¹' A ∩ (pts ε ∘ Prod.fst) ⁻¹' B ∩ Prod.snd ⁻¹' C)
      = (P₀ ⊗ₘ K) ((h₀ ⁻¹' A ∩ pts ε ⁻¹' B) ×ˢ C) := by
        congr 1
    _ = ∫⁻ ω₀ in h₀ ⁻¹' A ∩ pts ε ⁻¹' B, Voronoi.walkK (pts ε ω₀) C ∂P₀ := Measure.compProd_apply_prod hS hC
    _ = ∫⁻ ω₀ in h₀ ⁻¹' A ∩ pts ε ⁻¹' B, walkTrajLaw (nuclei (pts ε ω₀)) C ∂P₀ := by
        refine setLIntegral_congr_fun_ae hS ?_
        filter_upwards [hgood] with ω₀ hω₀ _
        simp [Voronoi.walkK, hω₀]
    _ = ∫⁻ ω in Prod.fst ⁻¹' (h₀ ⁻¹' A ∩ pts ε ⁻¹' B), Voronoi.walkK (pts ε ω.1) C ∂(P₀ ⊗ₘ K) := by
        rw [hfst.setLIntegral_comp_preimage hS hmeas]
        refine setLIntegral_congr_fun_ae hS ?_
        filter_upwards [hgood] with ω₀ hω₀ _
        simp [Voronoi.walkK, hω₀]
    _ = ∫⁻ ω in (h₀ ∘ Prod.fst) ⁻¹' A ∩ (pts ε ∘ Prod.fst) ⁻¹' B,
          walkTrajLaw (nuclei ((pts ε ∘ Prod.fst) ω)) C ∂(P₀ ⊗ₘ K) := by
        refine setLIntegral_congr_fun_ae (measurable_fst hS) ?_
        filter_upwards [hfst.quasiMeasurePreserving.ae hgood] with ω hω _
        simp [Voronoi.walkK, hω]

/-- Anchor D's conclusion on the witness of `exists_anchorDHyps` (provider `cond_law_annealedWalkLaw_proof`): the hypotheses are not
only satisfiable but D's integrated conditional-law identities hold there, for every `t₀` and every measurable `A`. -/
theorem exists_anchorD_conclusion {γ : ℝ} (hγ : InRange d γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (V : Ω → ℕ → Euc d),
      AnchorDHyps d γ ε Ω P h N V ∧ ∀ (t₀ : ℝ≥0) (A : Set (DistRd d)), MeasurableSet A →
      (∀ E : Set (PathSpace d), MeasurableSet E → P (h ⁻¹' A ∩ (fun ω => interpPath t₀ (V ω)) ⁻¹' E) =
        ∫⁻ ω in h ⁻¹' A, annealedWalkLaw (poissonIntensity γ ε (h ω)) t₀ E ∂P) ∧
      (∀ E : Set (CadlagPath d), MeasurableSet E → P (h ⁻¹' A ∩ (fun ω => stepPath t₀ (V ω)) ⁻¹' E) =
        ∫⁻ ω in h ⁻¹' A, annealedStepLaw (poissonIntensity γ ε (h ω)) t₀ E ∂P) := by
  obtain ⟨Ω, m, P, h, N, V, H⟩ := exists_anchorDHyps hγ hε
  have := H.prob
  exact ⟨Ω, m, P, h, N, V, H, fun t₀ A hA =>
    cond_law_annealedWalkLaw_proof hγ H.cone hε H.cox H.measurable H.walk t₀ hA⟩

end GMCTilings.NV
