import NonposCharge.Proofs.S13HmeA
import NonposCharge.Proofs.S16Rea

/-!
# Proposition 13.4 (`prop:hmeas`), second part: transfer between setups, and the tail argument

* `ae_transfer`: every setup has, almost surely, the fields of a setup on the space of noises, evaluated at its noise.
* `exists_resid_fun`: `Ψ_t * h` is a Borel function of `h`.
* `exists_const_of_tail`: a Borel function of `(η,q)` which depends only on the tail of `η` is, for each `q`, almost surely a constant `M₀ q`, and `M₀` is Borel.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Hme13
open S10Loc S10Lim

variable {d : ℕ}

/-! ### Transfer -/

section Transfer

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}

theorem ae_transfer {T : Ω → Ω'} (hT : Measurable T) (S : Setup K P) (S' : Setup K P') (hP : P.map T = P') (h : ∀ f ω, S'.W f (T ω) = S.W f ω) :
    ∀ᵐ ω ∂P, S'.G (T ω) = S.G ω ∧ S'.h (T ω) = S.h ω := by
  subst hP
  have h1 : (fun ω => S'.Hfine (T ω)) =ᵐ[P] S.Hfine := by
    refine S14.distribution_ae_eq_of_pairings fun φ => ?_
    filter_upwards [ae_of_ae_map hT.aemeasurable (S'.fine.ae_pairing φ), S.fine.ae_pairing φ] with ω e1 e3
    exact e1.trans ((h _ _).trans e3.symm)
  have h2 : IsCoarseVersion P S.W K fun x ω => S'.g (T ω) x := by
    refine ⟨fun ω => (S'.g (T ω)).continuous, fun x => (S'.coarse.measurable x).comp hT, fun x => ?_⟩
    filter_upwards [ae_of_ae_map hT.aemeasurable (S'.coarse.ae_eq x)] with ω e1
    exact e1.trans (h _ _)
  filter_upwards [h1, h2.ae_eq_forall S.coarse] with ω e1 e2
  have e2 : S'.g (T ω) = S.g ω := ContinuousMap.ext e2
  have e3 : S'.G (T ω) = S.G ω := by simp only [Setup.G, Setup.sphereConst, fineCoarseSum, e1, e2]
  exact ⟨e3, by simp only [Setup.h, e1, e3]⟩

theorem isResidField_comp {Ψ : ResidKernel K} {T : Ω → Ω'} (hT : Measurable T) (S : Setup K P) (S' : Setup K P') (hP : P.map T = P')
    (h : ∀ f ω, S'.W f (T ω) = S.W f ω) {Y : ℝ≥0 → Ω' → C(Space d, ℝ)} (hY : IsResidField S' Ψ Y) : IsResidField S Ψ fun t ω => Y t (T ω) := by
  subst hP
  refine ⟨fun t => (hY.measurable t).comp hT, fun t χ hχ => ?_⟩
  filter_upwards [ae_of_ae_map hT.aemeasurable (hY.ae_lim t χ hχ), ae_transfer hT S S' rfl h] with ω h1 h2 x
  rw [← h2.2]
  exact h1 x

end Transfer

/-! ### `Ψ_t * h` as a function of `h` -/

theorem polish_C : PolishSpace C(Space d, ℝ) := LQGMetric.polishSpace_continuousMap _ _

theorem exists_resid_fun [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {Ψ : ResidKernel K}
    {Y : ℝ≥0 → Ω → C(Space d, ℝ)} (hY : IsResidField S Ψ Y) (t : ℝ≥0) :
    ∃ y : Distribution d → C(Space d, ℝ), Measurable y ∧ ∀ᵐ ω ∂P, Y t ω = y (S.h ω) := by
  have := polish_C (d := d)
  obtain ⟨θ, hθ⟩ := exists_isCutoff (d := d)
  have hχ : ∀ᶠ y in 𝓝 (0 : Space d), θ y = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    exact hθ.one y (by simpa using hy)
  let ι : C(Space d, ℝ) → ℕ → ℝ := fun f n => f (denseSeq (Space d) n)
  have hι : Measurable ι := measurable_pi_iff.2 fun n => ContinuousMap.measurable_iff_eval.1 measurable_id _
  have hinj : Function.Injective ι := fun f g h => ContinuousMap.coe_injective
    (Continuous.ext_on (denseRange_denseSeq (Space d)) f.continuous g.continuous (by rintro _ ⟨n, rfl⟩; exact congrFun h n))
  have he : MeasurableEmbedding ι := hι.measurableEmbedding hinj
  let V : Distribution d → ℕ → ℝ := fun q n => limsup (fun N : ℕ => q (Ψ.cutTest t θ N (denseSeq (Space d) n))) atTop
  have hV : Measurable V := measurable_pi_iff.2 fun n => Measurable.limsup fun N => measurable_distOn_apply _
  refine ⟨fun q => he.invFun (V q), he.measurable_invFun.comp hV, ?_⟩
  filter_upwards [hY.ae_lim t θ hχ] with ω h
  have e : V (S.h ω) = ι (Y t ω) := funext fun n => (h _).limsup_eq
  rw [e]
  exact (he.leftInverse_invFun _).symm

/-! ### The tail argument -/

theorem exists_const_of_tail {Ω Q C G : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Q] [MeasurableSpace C]
    [Zero C] [MeasurableSpace G] [StandardBorelSpace G] {η : Ω → ℕ → C} (hη : Measurable η)
    (htail : ∀ A : Set Ω, MeasurableSet[⨅ m : ℕ, ⨆ (n : ℕ) (_ : m ≤ n), MeasurableSpace.comap (fun ω => η ω n) inferInstance] A → P A = 0 ∨ P A = 1)
    {Φ : (ℕ → C) × Q → G} (hΦ : Measurable Φ) (hdep : ∀ (q : Q) (m : ℕ) (u u' : ℕ → C), (∀ n, m ≤ n → u n = u' n) → Φ (u, q) = Φ (u', q)) :
    ∃ M₀ : Q → G, Measurable M₀ ∧ ∀ q, ∀ᵐ ω ∂P, Φ (η ω, q) = M₀ q := by
  have hm : ∀ q, Measurable fun ω => Φ (η ω, q) := fun q => hΦ.comp (hη.prodMk measurable_const)
  have h01 : ∀ (q : Q) (B : Set G), MeasurableSet B → P {ω | Φ (η ω, q) ∈ B} = 0 ∨ P {ω | Φ (η ω, q) ∈ B} = 1 := fun q B hB => by
    refine htail _ (MeasurableSpace.measurableSet_iInf.2 fun m => ?_)
    let mm : MeasurableSpace Ω := ⨆ (n : ℕ) (_ : m ≤ n), MeasurableSpace.comap (fun ω => η ω n) inferInstance
    let v : Ω → ℕ → C := fun ω n => if m ≤ n then η ω n else 0
    have hv : Measurable[mm] v := by
      refine @measurable_pi_iff _ _ _ mm _ _ |>.2 fun n => ?_
      by_cases hn : m ≤ n
      · have e : (fun ω => v ω n) = fun ω => η ω n := funext fun ω => ite_eq_left hn
        rw [e]
        exact Measurable.of_comap_le (le_iSup₂_of_le (f := fun (n : ℕ) (_ : m ≤ n) => MeasurableSpace.comap (fun ω => η ω n) inferInstance) n hn le_rfl)
      · have e : (fun ω => v ω n) = fun _ => 0 := funext fun ω => ite_eq_right hn
        rw [e]; exact @measurable_const _ _ _ mm _
    have h1 : Measurable[mm] fun ω => Φ (v ω, q) := (hΦ.comp measurable_prodMk_right).comp hv
    have e : (fun ω => Φ (η ω, q)) = fun ω => Φ (v ω, q) := funext fun ω => hdep q m _ _ fun n hn => (ite_eq_left hn).symm
    change MeasurableSet[mm] ((fun ω => Φ (η ω, q)) ⁻¹' B)
    rw [e]
    exact h1 hB
  have hconst : ∀ q, ∃ a : G, ∀ᵐ ω ∂P, Φ (η ω, q) = a := fun q => by
    have : Nonempty Ω := P.nonempty_of_neZero
    have : Nonempty G := ⟨Φ (η (Classical.arbitrary Ω), q)⟩
    refine Filter.exists_eventuallyEq_const_of_forall_separating (l := ae P) (f := fun ω => Φ (η ω, q)) MeasurableSet fun B hB => ?_
    rcases h01 q B hB with h | h
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
    · exact Or.inl ((prob_compl_eq_zero_iff ((hm q) hB)).2 h)
  choose M₀ hM₀ using hconst
  refine ⟨M₀, fun B hB => ?_, hM₀⟩
  have : IsProbabilityMeasure (P.map η) := (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).2 inferInstance
  have e : M₀ ⁻¹' B = {q | (P.map η) ((fun u => (u, q)) ⁻¹' (Φ ⁻¹' B)) = 1} := by
    ext q
    have h1 : (P.map η) ((fun u => (u, q)) ⁻¹' (Φ ⁻¹' B)) = P {ω | Φ (η ω, q) ∈ B} :=
      Measure.map_apply hη (measurable_prodMk_right (hΦ hB))
    simp only [mem_preimage, mem_ofPred_eq, h1]
    constructor
    · intro h
      refine (prob_compl_eq_zero_iff ((hm q) hB)).1 ?_
      have h2 : ∀ᵐ ω ∂P, Φ (η ω, q) ∈ B := (hM₀ q).mono fun ω hω => by rw [hω]; exact h
      exact ae_iff.1 h2
    · intro h
      have h2 : ∀ᵐ ω ∂P, Φ (η ω, q) ∈ B := (prob_compl_eq_zero_iff ((hm q) hB)).2 h
      obtain ⟨ω, h3, h4⟩ := (h2.and (hM₀ q)).exists
      rwa [h4] at h3
  rw [e]
  exact (measurable_measure_prodMk_right (hΦ hB)) (measurableSet_singleton 1)

end NonposCharge.Proofs.Hme13
