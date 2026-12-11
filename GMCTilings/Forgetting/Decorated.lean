import GMCTilings.Forgetting.Local
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Theorem 2.5: the decorated exterior zero-one law

The cone with its marked Poisson process has a trivial exterior tail. Given the field, the process on the exterior `U_R × ℝ` is independent of the process inside, so a tail event has conditional
probability `0` or `1` (`zero_one_poisson`); that probability is a function of the field on `U_R` (`measurable_ker_section`, by the locality of the chaos), for every `R`, so it is a.s. constant
(`zero_one_coneField`). The disintegration of T2 is the kernel `kerM`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open GMCTilings.Poisson

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-- `U_R × ℝ`. -/
def extProd (d R : ℕ) : Set (Rd d × ℝ) := (closedBall (0 : Rd d) R)ᶜ ×ˢ univ

lemma measurableSet_extProd (d R : ℕ) : MeasurableSet (extProd d R) := isClosed_closedBall.isOpen_compl.measurableSet.prod MeasurableSet.univ

/-- `𝓔_R` on the canonical space. -/
@[instance_reducible] noncomputable def gSig (d R : ℕ) : MeasurableSpace (DistRd d × Config (Rd d × ℝ)) :=
  MeasurableSpace.comap Prod.fst (sigR d R) ⊔ MeasurableSpace.comap Prod.snd (cntSig (extProd d R))

lemma gSig_le (d R : ℕ) : gSig d R ≤ (inferInstance : MeasurableSpace (DistRd d × Config (Rd d × ℝ))) :=
  sup_le ((MeasurableSpace.comap_mono (sigR_le d R)).trans measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono (cntSig_le _)).trans measurable_snd.comap_le)

/-- The Poisson kernel of the marked intensity. -/
noncomputable def kerM (d : ℕ) (γ : ℝ) : Kernel (DistRd d) (Config (Rd d × ℝ)) :=
  pppKernel (measurable_marked γ) (sigmaFinite_marked γ)

instance (d : ℕ) (γ : ℝ) : IsMarkovKernel (kerM d γ) := isMarkovKernel_pppKernel _ _

lemma kerM_apply (γ : ℝ) (f : DistRd d) : kerM d γ f = pppLaw (markedIntensity (gmc γ f)) := rfl

/-- The sections of a set of `𝓔_R` are events of the process on `U_R × ℝ`. -/
lemma section_mem {R : ℕ} {B : Set (DistRd d × Config (Rd d × ℝ))} (hB : MeasurableSet[gSig d R] B) (f : DistRd d) :
    MeasurableSet[cntSig (extProd d R)] (Prod.mk f ⁻¹' B) := by
  have hm : Measurable[cntSig (extProd d R), gSig d R] (Prod.mk f : Config (Rd d × ℝ) → DistRd d × Config (Rd d × ℝ)) := by
    rw [measurable_iff_comap_le]
    simp only [gSig, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    refine sup_le ?_ ?_
    · have : (Prod.fst ∘ Prod.mk f : Config (Rd d × ℝ) → DistRd d) = fun _ => f := rfl
      rw [this, MeasurableSpace.comap_const]
      exact bot_le
    · have : (Prod.snd ∘ Prod.mk f : Config (Rd d × ℝ) → Config (Rd d × ℝ)) = id := rfl
      rw [this, MeasurableSpace.comap_id]
  exact hm hB

variable {μ : Measure (DistRd d)} {γ : ℝ}

/-- **The conditional probability is a function of the field on `U_R`.** -/
theorem measurable_ker_section (hE : ∀ᵐ f ∂μ, ∃ ν, IsGMCLimit γ f ν) (R : ℕ) {B : Set (DistRd d × Config (Rd d × ℝ))} (hB : MeasurableSet[gSig d R] B) :
    Measurable[aeSigma (ae μ) (sigR d R)] fun f => kerM d γ f (Prod.mk f ⁻¹' B) := by
  let _ : MeasurableSpace (DistRd d) := aeSigma (ae μ) (sigR d R)
  have hle := gSig_le d R
  refine MeasurableSpace.induction_on_inter (m := gSig d R) (s := QuantumZipper.GermZeroOne.rectSets (MeasurableSpace.comap Prod.fst (sigR d R))
      (MeasurableSpace.comap Prod.snd (cntSig (extProd d R))))
    (C := fun B _ => Measurable fun f => kerM d γ f (Prod.mk f ⁻¹' B))
    (QuantumZipper.GermZeroOne.sup_eq_generateFrom_rectSets _ _) (QuantumZipper.GermZeroOne.isPiSystem_rectSets _ _) ?_ ?_ ?_ ?_ B hB
  · simp
  · rintro _ ⟨_, _, ⟨U, hU, rfl⟩, ⟨B', hB', rfl⟩, rfl⟩
    have hBm : MeasurableSet B' := cntSig_le _ _ hB'
    have hUm : MeasurableSet U := le_aeSigma (ae μ) (sigR d R) _ hU
    have hker : Measurable fun f => kerM d γ f B' := by
      have e : (fun f => kerM d γ f B') = fun f => pppLaw ((markedIntensity (gmc γ f)).restrict (extProd d R)) B' := by
        funext f
        exact pppLaw_cntSig_eq (measurableSet_extProd d R) hB'
      rw [e]
      refine GMCTilings.Poisson.measurable_pppLaw_apply hBm (measurable_marked_restrict hE R) fun f => ?_
      infer_instance
    have e : (fun f => kerM d γ f (Prod.mk f ⁻¹' (Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' B'))) = U.indicator fun f => kerM d γ f B' := by
      funext f
      by_cases hf : f ∈ U
      · rw [indicator_of_mem hf]
        congr 1
        ext n
        simp [hf]
      · rw [indicator_of_notMem hf]
        have : Prod.mk f ⁻¹' (Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' B') = ∅ := by
          ext n
          simp [hf]
        rw [this, measure_empty]
    rw [e]
    exact hker.indicator hUm
  · intro t ht ih
    have hsec : ∀ f, MeasurableSet (Prod.mk f ⁻¹' t) := fun f => measurable_prodMk_left (hle _ ht)
    have e : (fun f => kerM d γ f (Prod.mk f ⁻¹' tᶜ)) = fun f => 1 - kerM d γ f (Prod.mk f ⁻¹' t) := by
      funext f
      rw [preimage_compl, prob_compl_eq_one_sub (hsec f)]
    rw [e]
    exact measurable_const.sub ih
  · intro g hdisj hgm ih
    have e : (fun f => kerM d γ f (Prod.mk f ⁻¹' ⋃ i, g i)) = fun f => ∑' i, kerM d γ f (Prod.mk f ⁻¹' g i) := by
      funext f
      rw [preimage_iUnion, measure_iUnion (fun a b hab => (hdisj hab).preimage _) fun i => measurable_prodMk_left (hle _ (hgm i))]
    rw [e]
    exact Measurable.tsum ih

/-- The balls, with the marks. -/
def ballProd (d r : ℕ) : Set (Rd d × ℝ) := closedBall (0 : Rd d) (r + 1 : ℕ) ×ˢ univ

lemma compl_ballProd (d r : ℕ) : (ballProd d r)ᶜ = extProd d (r + 1) := by
  ext q
  simp [ballProd, extProd]

/-- **The conditional probability is `0` or `1`.** -/
theorem kerM_section_zero_one {f : DistRd d} {C : Set (Config (Rd d × ℝ))} (hCm : MeasurableSet C)
    (hC : ∀ r : ℕ, ∃ C', MeasurableSet[cntSig (extProd d (r + 1))] C' ∧ C =ᵐ[kerM d γ f] C') : kerM d γ f C = 0 ∨ kerM d γ f C = 1 := by
  have hP := isPoissonLaw_pppLaw (markedIntensity (gmc γ f))
  refine zero_one_poisson (F := ballProd d) hP (fun r => isClosed_closedBall.measurableSet.prod MeasurableSet.univ) ?_ ?_ hCm fun r => ?_
  · intro a b hab
    refine prod_mono (closedBall_subset_closedBall ?_) subset_rfl
    exact_mod_cast Nat.succ_le_succ hab
  · ext q
    simp only [mem_iUnion, ballProd, mem_prod, mem_univ, and_true, mem_closedBall, dist_zero_right, iff_true]
    obtain ⟨r, hr⟩ := exists_nat_ge ‖q.1‖
    refine ⟨r, hr.trans ?_⟩
    push_cast
    linarith
  · rw [compl_ballProd]
    exact hC r

/-- **Theorem 2.5, on the canonical space.** -/
theorem zero_one_core [IsProbabilityMeasure μ] (hE : ∀ᵐ f ∂μ, ∃ ν, IsGMCLimit γ f ν)
    (hfield : ∀ E : Set (DistRd d), (∀ R : ℕ, 1 ≤ R → ∃ E', MeasurableSet[sigR d R] E' ∧ E =ᵐ[μ] E') → μ E = 0 ∨ μ E = 1)
    {A : Set (DistRd d × Config (Rd d × ℝ))} (hAm : MeasurableSet A)
    (hA : ∀ R : ℕ, 1 ≤ R → ∃ B, MeasurableSet[gSig d R] B ∧ A =ᵐ[μ ⊗ₘ kerM d γ] B) : (μ ⊗ₘ kerM d γ) A = 0 ∨ (μ ⊗ₘ kerM d γ) A = 1 := by
  choose! B hBm hBe using hA
  have hsec : ∀ᵐ f ∂μ, ∀ R : ℕ, ∀ᵐ n ∂kerM d γ f, ((f, n) ∈ A ↔ (f, n) ∈ B (R + 1)) := by
    rw [ae_all_iff]
    intro R
    have h1 := hBe (R + 1) (by omega)
    have h2 : ∀ᵐ q ∂(μ ⊗ₘ kerM d γ), (q ∈ A ↔ q ∈ B (R + 1)) := by
      filter_upwards [h1] with q hq
      exact iff_of_eq hq
    exact Measure.ae_ae_of_ae_compProd h2
  let a : DistRd d → ℝ≥0∞ := fun f => kerM d γ f (Prod.mk f ⁻¹' A)
  have ha01 : ∀ᵐ f ∂μ, a f = 0 ∨ a f = 1 := by
    filter_upwards [hsec] with f hf
    refine kerM_section_zero_one (measurable_prodMk_left hAm) fun r => ⟨_, section_mem (hBm (r + 1) (by omega)) f, ?_⟩
    filter_upwards [hf r] with n hn
    exact propext hn
  set E := {f | a f = 1} with hEdef
  have hEfield : μ E = 0 ∨ μ E = 1 := by
    refine hfield E fun R hR => ?_
    have hmeas := measurable_ker_section hE R (hBm R hR)
    obtain ⟨E', hE', hEe⟩ := hmeas (measurableSet_singleton (1 : ℝ≥0∞))
    refine ⟨E', hE', Filter.EventuallyEq.trans ?_ hEe⟩
    obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
    filter_upwards [hsec] with f hf
    have h3 : a f = kerM d γ f (Prod.mk f ⁻¹' B (r + 1)) := by
      refine measure_congr ?_
      filter_upwards [hf r] with n hn
      exact propext hn
    refine propext ?_
    show a f = 1 ↔ kerM d γ f (Prod.mk f ⁻¹' B (r + 1)) = 1
    rw [h3]
  have hint : (μ ⊗ₘ kerM d γ) A = μ E := by
    rw [Measure.compProd_apply hAm]
    have hEm : MeasurableSet E := by
      have ham : Measurable a := Kernel.measurable_kernel_prodMk_left hAm
      exact ham (measurableSet_singleton 1)
    rw [← lintegral_indicator_one hEm]
    refine lintegral_congr_ae ?_
    filter_upwards [ha01] with f hf
    rcases hf with h0 | h1
    · have : f ∉ E := by
        simp only [hEdef, Set.mem_ofPred_eq, h0]
        simp
      show a f = _
      rw [h0, indicator_of_notMem this]
    · have : f ∈ E := h1
      show a f = _
      rw [h1, indicator_of_mem this]
      rfl
  rw [hint]
  exact hEfield

/-! ### The interface -/

/-- **`ExteriorTailInput`** (Theorem 2.5 with T5 (I3)), from the a.s. existence of the chaos. -/
theorem exteriorTailInput_of_gmcInput (hG : GMCInput) : ExteriorTailInput := by
  intro d γ hγ Ω mΩ P hP h H N hN A hA
  have hd : 3 ≤ d := hγ.1
  have hκ : 0 < kappa d γ := hγ.kappa_pos
  have hd1 : 1 ≤ d := by omega
  have hhm : Measurable h := H.measurable
  have hNm : Measurable N := hN.measurable
  let J : Ω → DistRd d × Config (Rd d × ℝ) := fun ω => (h ω, N ω)
  have hJ : Measurable J := hhm.prodMk hNm
  set μ := P.map h with hμ
  have hμp : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hhm.aemeasurable).2 inferInstance
  have hJp : IsProbabilityMeasure (P.map J) := (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 inferInstance
  -- the law of the pair
  have hlaw : P.map J = μ ⊗ₘ kerM d γ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      have hs' : MeasurableSet s := hs
      have ht' : MeasurableSet t := ht
      rw [Measure.map_apply hJ (hs'.prod ht'), Measure.compProd_apply_prod hs' ht']
      have e : J ⁻¹' (s ×ˢ t) = h ⁻¹' s ∩ N ⁻¹' t := rfl
      rw [e, hN.joint s t hs' ht', hμ, setLIntegral_map hs' (Kernel.measurable_coe _ ht') hhm]
      rfl
    · simp
  -- the chaos exists
  have hE : ∀ᵐ f ∂μ, ∃ ν, IsGMCLimit γ f ν := by
    rw [hμ, ae_map_iff hhm.aemeasurable (measurableSet_gmcExists γ)]
    filter_upwards [hG.ae_isGMCLimit d γ hγ Ω mΩ P hP h H] with ω hω
    exact ⟨_, hω.1⟩
  -- the field tail
  have hfield : ∀ E : Set (DistRd d), (∀ R : ℕ, 1 ≤ R → ∃ E', MeasurableSet[sigR d R] E' ∧ E =ᵐ[μ] E') → μ E = 0 ∨ μ E = 1 := by
    intro E hE'
    have e : μ = (piCone d (kappa d γ)).map (Cone.coneMap (alpha d γ)) := Cone.IsAlphaQuantumCone.map_eq_image hd1 H
    rw [e] at hE' ⊢
    exact zero_one_coneField hd hκ _ hE'
  -- the exterior σ-algebra
  have hext : ∀ R : ℕ, exteriorSigma R h N ≤ MeasurableSpace.comap J (gSig d R) := fun R => by
    refine sup_le (iSup_le fun φ => ?_) (iSup_le fun B => ?_)
    · rw [gSig, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      refine le_sup_of_le_left ?_
      have hφ : φ.1 ∈ extSub d R := φ.2
      have h1 : Measurable[sigR d R] fun f : DistRd d => f φ.1 :=
        (measurable_pi_apply (⟨φ.1, hφ⟩ : extSub d R)).comp (comap_measurable (extCoord d R))
      have e : (fun ω => h ω φ.1) = (fun f : DistRd d => f φ.1) ∘ h := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 h1)
    · rw [gSig, MeasurableSpace.comap_sup]
      refine le_sup_of_le_right ?_
      rw [MeasurableSpace.comap_comp]
      have h1 : Measurable[cntSig (extProd d R)] fun n : Config (Rd d × ℝ) => n B.1 := measurable_cntSig B.2.1 B.2.2
      have e : (fun ω => N ω B.1) = (fun n : Config (Rd d × ℝ) => n B.1) ∘ N := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 h1)
  have hrep : ∀ R : ℕ, 1 ≤ R → ∃ B, MeasurableSet[gSig d R] B ∧ A =ᵐ[P] J ⁻¹' B := fun R hR => by
    obtain ⟨A', hA', hAe⟩ := hA R hR
    obtain ⟨B, hB, rfl⟩ := hext R _ hA'
    exact ⟨B, hB, hAe⟩
  obtain ⟨B₁, hB₁, hB₁e⟩ := hrep 1 le_rfl
  have hB₁m : MeasurableSet B₁ := gSig_le d 1 _ hB₁
  rw [measure_congr hB₁e, ← Measure.map_apply hJ hB₁m, hlaw]
  refine zero_one_core hE hfield hB₁m fun R hR => ?_
  obtain ⟨B, hB, hBe⟩ := hrep R hR
  refine ⟨B, hB, ?_⟩
  have hBm : MeasurableSet B := gSig_le d R _ hB
  have hset : MeasurableSet {q : DistRd d × Config (Rd d × ℝ) | q ∈ B₁ ↔ q ∈ B} := by
    have : {q : DistRd d × Config (Rd d × ℝ) | q ∈ B₁ ↔ q ∈ B} = (B₁ ∩ B) ∪ (B₁ᶜ ∩ Bᶜ) := by
      ext q
      by_cases h1 : q ∈ B₁ <;> by_cases h2 : q ∈ B <;> simp [h1, h2]
    rw [this]
    exact (hB₁m.inter hBm).union (hB₁m.compl.inter hBm.compl)
  rw [← hlaw]
  have h2 : ∀ᵐ q ∂P.map J, (q ∈ B₁ ↔ q ∈ B) := by
    rw [ae_map_iff hJ.aemeasurable hset]
    filter_upwards [hB₁e, hBe] with ω h1 h2
    exact iff_of_eq (h1.symm.trans h2)
  filter_upwards [h2] with q hq
  exact propext hq

end GMCTilings.Forgetting
