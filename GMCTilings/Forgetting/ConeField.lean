import GMCTilings.Forgetting.Exterior
import GMCTilings.Forgetting.SphericalTail
import GMCTilings.Cone.ConeLaw

/-!
# Theorem 2.5, the field tail

The exterior tail of the `α`-quantum cone is trivial. On `(S, g) ∼ P⋆ ⊗ sphericalLaw`, the pairing `(R[S] + g)(φ)`, for `φ` supported outside `B̄_R`, is a function of `S|_{(-∞, -log R]}` and
of `g(φ)`. Theorem 2.4 and Lemma 2.O give the two tails, and `QuantumZipper.GermZeroOne.isTrivialSigma_iInf_sup` (Lemma 2.N) their join.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric GMCTilings.Cone
open HigherDimLFPP (Rd)
open QuantumZipper.GermZeroOne (IsTrivialSigma isTrivialSigma_iInf_sup)

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-- The pairings with test functions supported in `U_R`. -/
noncomputable def extCoord (d R : ℕ) (f : DistRd d) (φ : extSub d R) : ℝ := f φ.1

/-- `σ(g(φ) : tsupport φ ⊆ U_R)`. -/
@[instance_reducible] noncomputable def sigR (d R : ℕ) : MeasurableSpace (DistRd d) := MeasurableSpace.comap (extCoord d R) MeasurableSpace.pi

lemma measurable_extCoord (d R : ℕ) : Measurable (extCoord d R) := measurable_pi_iff.2 fun φ => measurable_distOn_apply φ.1

lemma sigR_le (d R : ℕ) : sigR d R ≤ (inferInstance : MeasurableSpace (DistRd d)) := (measurable_extCoord d R).comap_le

lemma extSub_anti {R R' : ℕ} (h : R ≤ R') : extSub d R' ≤ extSub d R := fun φ hφ => by
  refine Subset.trans hφ (compl_subset_compl.2 (closedBall_subset_closedBall ?_))
  exact_mod_cast h

lemma sigR_anti (d : ℕ) {R R' : ℕ} (h : R ≤ R') : sigR d R' ≤ sigR d R := by
  rintro _ ⟨A, hA, rfl⟩
  let sh : (extSub d R → ℝ) → (extSub d R' → ℝ) := fun u φ => u ⟨φ.1, extSub_anti h φ.2⟩
  have hsh : Measurable sh := measurable_pi_iff.2 fun φ => measurable_pi_apply _
  exact ⟨sh ⁻¹' A, hsh hA, rfl⟩

/-- The two factors. -/
noncomputable def piCone (d : ℕ) (κ : ℝ) : Measure (C(ℝ, ℝ) × DistRd d) := (coneRadialLaw d κ).prod (sphericalLaw d)

/-- Measurability into `C(ℝ,ℝ)`, for a sub-σ-algebra of the source. -/
lemma measurable_to_C {α : Type*} {m : MeasurableSpace α} {Z : α → C(ℝ, ℝ)} (h : ∀ t, Measurable[m] fun a => Z a t) : Measurable[m] Z := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap Z (borel C(ℝ, ℝ)) ≤ m
  rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (h t)

/-- The stopped path is `tailM T`-measurable. -/
lemma measurable_stopAt_tailM (T : ℝ) : Measurable[tailM T] (stopAt (-T)) := by
  refine measurable_to_C fun t => ?_
  have hs : 0 ≤ -T - min t (-T) := by linarith [min_le_right t (-T)]
  have := (measurable_pi_apply (⟨-T - min t (-T), hs⟩ : ℝ≥0)).comp
    (comap_measurable (fun (S : C(ℝ, ℝ)) (s : ℝ≥0) => S (-T - s)))
  have e : (fun S : C(ℝ, ℝ) => stopAt (-T) S t) =
      (fun u : ℝ≥0 → ℝ => u ⟨-T - min t (-T), hs⟩) ∘ fun (S : C(ℝ, ℝ)) (s : ℝ≥0) => S (-T - s) := by
    funext S
    show S (min t (-T)) = S (-T - (-T - min t (-T)))
    congr 1
    ring
  rw [e]
  exact this

/-- The radial pairing. -/
noncomputable def radPair (α : ℝ) (φ : TestRd d) (S : C(ℝ, ℝ)) : ℝ := ∫ x, φ x * radialValue α S ‖x‖

lemma measurable_radPair (α : ℝ) (φ : TestRd d) : Measurable (radPair α φ) := by
  have hm : Measurable fun q : C(ℝ, ℝ) × Rd d => φ q.2 * radialValue α q.1 ‖q.2‖ :=
    (φ.continuous.measurable.comp measurable_snd).mul (measurable_radialFun_uncurry α)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

lemma radialDist_apply (hd : 1 ≤ d) (α : ℝ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (φ : TestRd d) :
    (radialDist α S : DistRd d) φ = radPair α φ S := by
  rw [radialDist, Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 (locallyIntegrable_radialFun hd α hS))]
  rfl

lemma radPair_stopAt (α : ℝ) {R : ℕ} (hR : 1 ≤ R) {φ : TestRd d} (hφ : φ ∈ extSub d R) (S : C(ℝ, ℝ)) :
    radPair α φ (stopAt (-Real.log R) S) = radPair α φ S := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show φ x * radialValue α (stopAt (-Real.log R) S) ‖x‖ = φ x * radialValue α S ‖x‖
  by_cases h0 : φ x = 0
  · simp [h0]
  · have hx : x ∉ closedBall (0 : Rd d) R := hφ (subset_tsupport _ h0)
    have hnx : (R : ℝ) < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hlog : -Real.log ‖x‖ ≤ -Real.log R := neg_le_neg (Real.log_le_log hR0 hnx.le)
    congr 1
    show (stopAt (-Real.log R) S) (-Real.log ‖x‖) - α * Real.log ‖x‖ = S (-Real.log ‖x‖) - α * Real.log ‖x‖
    show S (min (-Real.log ‖x‖) (-Real.log R)) - α * Real.log ‖x‖ = _
    rw [min_eq_left hlog]

lemma isProb_sphericalLaw (hd : 3 ≤ d) : IsProbabilityMeasure (sphericalLaw d) := by
  have := (normLGFLaw_spec d (by omega)).1
  exact (Measure.isProbabilityMeasure_map_iff measurable_sphericalPart.aemeasurable).2 inferInstance

/-- **Theorem 2.5, the field tail.** -/
theorem zero_one_coneField (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) (α : ℝ) {E : Set (DistRd d)}
    (hE : ∀ R : ℕ, 1 ≤ R → ∃ E', MeasurableSet[sigR d R] E' ∧ E =ᵐ[(piCone d κ).map (coneMap α)] E') :
    (piCone d κ).map (coneMap α) E = 0 ∨ (piCone d κ).map (coneMap α) E = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw (d := d) hd
  have hP1 : IsProbabilityMeasure (coneRadialLaw d κ) := hA.isProbabilityMeasure_coneRadialLaw hκ
  have hP2 : IsProbabilityMeasure (sphericalLaw d) := isProb_sphericalLaw hd
  set Pc := piCone d κ with hPc
  have hPcp : IsProbabilityMeasure Pc := by rw [hPc, piCone]; infer_instance
  have hcm := measurable_coneMap (d := d) α
  have hsub : ∀ᵐ q ∂Pc, IsSublinear q.1 := by
    have := hA.ae_sublinear_coneRadialLaw hκ
    exact (Measure.quasiMeasurePreserving_fst (μ := coneRadialLaw d κ) (ν := sphericalLaw d)).ae this
  -- the join
  let 𝒜 : ℕ → MeasurableSpace (C(ℝ, ℝ) × DistRd d) := fun n => MeasurableSpace.comap Prod.fst (tailM n)
  let ℬ : ℕ → MeasurableSpace (C(ℝ, ℝ) × DistRd d) := fun n => MeasurableSpace.comap Prod.snd (sigR d n)
  have h𝒜le : ∀ n, 𝒜 n ≤ (inferInstance : MeasurableSpace (C(ℝ, ℝ) × DistRd d)) := fun n =>
    (Measurable.comap_le measurable_fst).trans' (MeasurableSpace.comap_mono (tailM_le _))
  have hℬle : ∀ n, ℬ n ≤ (inferInstance : MeasurableSpace (C(ℝ, ℝ) × DistRd d)) := fun n =>
    (Measurable.comap_le measurable_snd).trans' (MeasurableSpace.comap_mono (sigR_le _ _))
  have h𝒜a : Antitone 𝒜 := fun a b hab => MeasurableSpace.comap_mono (tailM_anti (by exact_mod_cast hab))
  have hℬa : Antitone ℬ := fun a b hab => MeasurableSpace.comap_mono (sigR_anti d hab)
  have hind : Indep (𝒜 0) (ℬ 0) Pc := by
    rw [Indep_iff]
    rintro _ _ ⟨C, hC, rfl⟩ ⟨D, hD, rfl⟩
    have hCm := tailM_le _ _ hC
    have hDm := sigR_le _ _ _ hD
    have e : Prod.fst ⁻¹' C ∩ Prod.snd ⁻¹' D = C ×ˢ D := by
      ext q; simp
    have e1 : Prod.fst ⁻¹' C = C ×ˢ (univ : Set (DistRd d)) := by
      ext q; simp
    have e2 : Prod.snd ⁻¹' D = (univ : Set C(ℝ, ℝ)) ×ˢ D := by
      ext q; simp
    rw [e, e1, e2, hPc, piCone, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  have hta : IsTrivialSigma (⨅ n, 𝒜 n) Pc := by
    intro A hA'
    have hAn : ∀ n, MeasurableSet[𝒜 n] A := fun n => MeasurableSpace.measurableSet_iInf.1 hA' n
    obtain ⟨C₀, hC₀, rfl⟩ := hAn 0
    have hall : ∀ n : ℕ, MeasurableSet[tailM n] C₀ := fun n => by
      obtain ⟨C, hC, hCe⟩ := hAn n
      have : C = C₀ := by
        ext S
        have := congrArg (fun A : Set (C(ℝ, ℝ) × DistRd d) => (S, (0 : DistRd d)) ∈ A) hCe
        simpa using this
      rwa [← this]
    have hC₀m : MeasurableSet C₀ := tailM_le _ _ (hall 0)
    have e1 : Prod.fst ⁻¹' C₀ = C₀ ×ˢ (univ : Set (DistRd d)) := by
      ext q; simp
    rw [e1, hPc, piCone, Measure.prod_prod, measure_univ, mul_one]
    exact isTrivial_tailM_palm hd hκ C₀ (MeasurableSpace.measurableSet_iInf.2 hall)
  have htb : IsTrivialSigma (⨅ n, ℬ n) Pc := by
    intro A hA'
    have hAn : ∀ n, MeasurableSet[ℬ n] A := fun n => MeasurableSpace.measurableSet_iInf.1 hA' n
    obtain ⟨C₀, hC₀, rfl⟩ := hAn 0
    have hall : ∀ n : ℕ, MeasurableSet[sigR d n] C₀ := fun n => by
      obtain ⟨C, hC, hCe⟩ := hAn n
      have : C = C₀ := by
        ext g
        have := congrArg (fun A : Set (C(ℝ, ℝ) × DistRd d) => ((0 : C(ℝ, ℝ)), g) ∈ A) hCe
        simpa using this
      rwa [← this]
    have e1 : Prod.snd ⁻¹' C₀ = (univ : Set C(ℝ, ℝ)) ×ˢ C₀ := by
      ext q; simp
    rw [e1, hPc, piCone, Measure.prod_prod, measure_univ, one_mul]
    refine zero_one_spherical hd fun R => ?_
    obtain ⟨B, hB, hBe⟩ := hall R
    exact ⟨B, hB, hBe.symm⟩
  have hjoin := isTrivialSigma_iInf_sup h𝒜le hℬle h𝒜a hℬa hind hta htb
  -- the approximation
  obtain ⟨E₁, hE₁, hE₁e⟩ := hE 1 le_rfl
  have hE₁m : MeasurableSet E₁ := sigR_le _ _ _ hE₁
  set A := coneMap α ⁻¹' E₁ with hAdef
  have hAm : MeasurableSet A := hcm hE₁m
  rw [measure_congr hE₁e, Measure.map_apply hcm hE₁m, ← hAdef]
  refine zero_one_of_ae_mem (fun a b hab => sup_le_sup (h𝒜a hab) (hℬa hab)) hjoin fun n => ?_
  -- the scale `R`
  obtain ⟨R, hRn, hRlog⟩ : ∃ R : ℕ, n ≤ R ∧ (n : ℝ) ≤ Real.log R ∧ 1 ≤ R := by
    obtain ⟨k, hk⟩ := exists_nat_ge (Real.exp n)
    refine ⟨max n (max k 1), le_max_left _ _, ?_, by omega⟩
    have h1 : Real.exp n ≤ (max n (max k 1) : ℕ) := by
      refine hk.trans ?_
      exact_mod_cast (le_max_left k 1).trans (le_max_right n (max k 1))
    calc (n : ℝ) = Real.log (Real.exp n) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨hRlog, hR1⟩ := hRlog
  obtain ⟨E', hE', hE'e⟩ := hE R hR1
  obtain ⟨C, hC, rfl⟩ := hE'
  set T := Real.log R with hT
  let Ψ : C(ℝ, ℝ) × DistRd d → extSub d R → ℝ := fun q φ => radPair α φ.1 (stopAt (-T) q.1) + q.2 φ.1
  have hΨ : Measurable[𝒜 n ⊔ ℬ n] Ψ := by
    refine @measurable_pi_iff _ _ _ (𝒜 n ⊔ ℬ n) _ _ |>.2 fun φ => ?_
    have h1 : Measurable[𝒜 n] fun q : C(ℝ, ℝ) × DistRd d => radPair α φ.1 (stopAt (-T) q.1) := by
      have h2 : Measurable[tailM n] fun S : C(ℝ, ℝ) => radPair α φ.1 (stopAt (-T) S) :=
        (measurable_radPair α φ.1).comp ((measurable_stopAt_tailM T).mono (tailM_anti hRlog) le_rfl)
      exact h2.comp (comap_measurable _)
    have h3 : Measurable[ℬ n] fun q : C(ℝ, ℝ) × DistRd d => q.2 φ.1 := by
      have hmem : φ.1 ∈ extSub d n := extSub_anti hRn φ.2
      have h4 : Measurable[sigR d n] fun g : DistRd d => g φ.1 :=
        (measurable_pi_apply (⟨φ.1, hmem⟩ : extSub d n)).comp (comap_measurable (extCoord d n))
      exact h4.comp (comap_measurable _)
    exact (h1.mono le_sup_left le_rfl).add (h3.mono le_sup_right le_rfl)
  refine ⟨Ψ ⁻¹' C, hΨ hC, ?_⟩
  have h1 : A =ᵐ[Pc] coneMap α ⁻¹' (extCoord d R ⁻¹' C) := by
    have h2 : E₁ =ᵐ[Pc.map (coneMap α)] (extCoord d R ⁻¹' C) := hE₁e.symm.trans hE'e
    filter_upwards [ae_of_ae_map hcm.aemeasurable h2] with q hq
    exact hq
  refine h1.trans ?_
  filter_upwards [hsub] with q hq
  refine propext ?_
  show extCoord d R (coneMap α q) ∈ C ↔ Ψ q ∈ C
  have e : extCoord d R (coneMap α q) = Ψ q := by
    funext φ
    show (radialDist α q.1 + q.2 : DistRd d) φ.1 = radPair α φ.1 (stopAt (-T) q.1) + q.2 φ.1
    rw [radPair_stopAt α hR1 φ.2, ← radialDist_apply hd1 α hq]
    rfl
  rw [e]

end GMCTilings.Forgetting
