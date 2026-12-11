import LBMHigherDim.ConeLBM.Coupling.Diverge

/-!
# Proposition L6.8 from the existence of a version of the cone's GMC (assembly of LBM-CLBM3)

* `coneClockGoodInput`: CLBM1's `ConeClockGoodInput` (Proposition L6.8 (a), (c), (d) Step 1, Lemma L6.8a (d)), no input.
* `coneClockInputs_of_gmc`: CLBM1's `ConeClockInputs` from `ConeGMCInput` alone; `coneClock_of_gmc`: the frozen statement
  of `coneClock` from `ConeGMCInput` alone.
* `coneGMCInput_of_isGMCOf`: `ConeGMCInput` (block CONE) reduces to the existence of a Borel version `m` of the `α`-GMC of
  the canonical cone on `ℝ^d ∖ {0}` (Definition L5.20, Lemma L5.20a): the restriction to `ℝ^d ∖ {0}` removes an atom at `0`,
  and the support facts (finite on compacts of `ℝ^d ∖ {0}`, positive on its nonempty open subsets) follow from the coupling
  (`ae_version_eq_cplGMC`), through countably many measurable conditions (`supportSet`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Proposition L6.8 (a), (c), (d) with Lemma L6.8a (d)**: every Borel version of the cone's GMC is a.s. in `𝒢_cl`. -/
theorem coneClockGoodInput {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ConeClockGoodInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) :=
  coneClockGoodInput_of (coneKatoInput hγ hβ) (coneIncreaseInput hγ hβ) (coneDivergeInput hγ hβ)

/-- The remaining named input of `coneClock`: `ConeGMCInput` for every even `d`, subcritical `γ`, `β < Q`. -/
def ConeGMCInputs : Prop :=
  ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
    ConeGMCInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β)

/-- CLBM1's `ConeClockInputs` from `ConeGMCInputs` alone. -/
theorem coneClockInputs_of_gmc (hgmc : ConeGMCInputs) : ConeClockInputs where
  gmc := hgmc
  kato := fun _ _ _ _ hγ hβ => coneKatoInput hγ hβ
  increase := fun _ _ _ _ hγ hβ => coneIncreaseInput hγ hβ
  diverge := fun _ _ _ _ hγ hβ => coneDivergeInput hγ hβ

-- (LBM-FROZEN2, switch to the frozen layer: `LBMHigherDim.coneClock_of_gmc` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

/-! ### `ConeGMCInput` from a version -/

/-- The countably many conditions that give the support facts: finite on the annuli `B̄(0, j+1) ∖ B(0, 1/(j+1))`, positive
on the balls with centres in a dense sequence and rational radii that avoid `0`. -/
def supportSet (d : ℕ) : Set (Measure (Rd d)) :=
  (⋂ j : ℕ, {ν | ν (closedBall 0 ((j : ℝ) + 1) \ ball 0 (1 / ((j : ℝ) + 1))) < ⊤}) ∩
    ⋂ i : ℕ, ⋂ q : ℚ, {ν | (0 < (q : ℝ) ∧ ball (TopologicalSpace.denseSeq (Rd d) i) q ⊆ {0}ᶜ) →
      0 < ν (ball (TopologicalSpace.denseSeq (Rd d) i) q)}

theorem measurableSet_supportSet : MeasurableSet (supportSet d) := by
  refine (MeasurableSet.iInter fun j => measurableSet_lt (Measure.measurable_coe
    (measurableSet_closedBall.diff measurableSet_ball)) measurable_const).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_)
  by_cases hP : 0 < (q : ℝ) ∧ ball (TopologicalSpace.denseSeq (Rd d) i) q ⊆ {0}ᶜ
  · have e : {ν : Measure (Rd d) | (0 < (q : ℝ) ∧ ball (TopologicalSpace.denseSeq (Rd d) i) q ⊆ {0}ᶜ) →
        0 < ν (ball (TopologicalSpace.denseSeq (Rd d) i) q)} =
        {ν : Measure (Rd d) | 0 < ν (ball (TopologicalSpace.denseSeq (Rd d) i) q)} := by
      ext ν; simp only [mem_ofPred_eq]; exact ⟨fun h => h hP, fun h _ => h⟩
    rw [e]
    exact measurableSet_lt measurable_const (Measure.measurable_coe (α := Rd d) measurableSet_ball)
  · have e : {ν : Measure (Rd d) | (0 < (q : ℝ) ∧ ball (TopologicalSpace.denseSeq (Rd d) i) q ⊆ {0}ᶜ) →
        0 < ν (ball (TopologicalSpace.denseSeq (Rd d) i) q)} = univ := by
      ext ν; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun h => absurd h hP
    rw [e]
    exact MeasurableSet.univ

/-- `µ⋆ ∈ supportSet` when `µ_{h,α}` charges every nonempty open set. -/
theorem cplGMC_mem_supportSet (hd : 2 ≤ d) {α β : ℝ} {ω : DistRd d × C(ℝ, ℝ)}
    (hω : ∀ U : Set (Rd d), IsOpen U → U.Nonempty → 0 < canonGMC α ω.1 U) : cplGMC α β ω ∈ supportSet d := by
  refine ⟨mem_iInter.2 fun j => ?_, mem_iInter.2 fun i => mem_iInter.2 fun q hq => ?_⟩
  · refine cplGMC_lt_top hd α β ω ((isCompact_closedBall _ _).diff isOpen_ball) fun x hx hx0 => ?_
    rw [mem_singleton_iff.1 hx0] at hx
    exact hx.2 (mem_ball_self (by positivity))
  · exact cplGMC_pos hω isOpen_ball (nonempty_ball.2 hq.1) hq.2

/-- The support facts from `supportSet`. -/
theorem support_of_mem_supportSet {ν : Measure (Rd d)} (hν : ν ∈ supportSet d) :
    (∀ K : Set (Rd d), IsCompact K → K ⊆ {0}ᶜ → ν K < ⊤) ∧
      ∀ O : Set (Rd d), IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < ν O := by
  obtain ⟨h1, h2⟩ := hν
  refine ⟨fun K hK hK0 => ?_, fun O hO hne hO0 => ?_⟩
  · obtain ⟨δ, hδ, hδK⟩ := exists_pos_three_mul_le_norm hK hK0
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
    obtain ⟨j, hj⟩ := exists_nat_gt (max R (1 / δ))
    have hj1 : R ≤ (j : ℝ) + 1 := by linarith [le_max_left R (1 / δ)]
    have hj2 : 1 / ((j : ℝ) + 1) ≤ 3 * δ := by
      have h1 : 1 / δ < (j : ℝ) + 1 := by linarith [le_max_right R (1 / δ)]
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at h1
      nlinarith
    have h1j : ν (closedBall 0 ((j : ℝ) + 1) \ ball 0 (1 / ((j : ℝ) + 1))) < ⊤ := mem_iInter.1 h1 j
    refine lt_of_le_of_lt (measure_mono ?_) h1j
    intro x hx
    refine ⟨closedBall_subset_closedBall hj1 (hR hx), fun hb => ?_⟩
    have := hδK x hx
    rw [mem_ball_zero_iff] at hb
    linarith
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x hx
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt x (half_pos hr)
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (half_pos hr)
    have hsub : ball (TopologicalSpace.denseSeq (Rd d) i) q ⊆ O := fun y hy => hrO (by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle y (TopologicalSpace.denseSeq (Rd d) i) x, dist_comm x (TopologicalSpace.denseSeq (Rd d) i)])
    have hpos := mem_iInter.1 (mem_iInter.1 h2 i) q ⟨hq0, hsub.trans hO0⟩
    exact lt_of_lt_of_le hpos (measure_mono hsub)

/-- **`ConeGMCInput` from the existence of a Borel version** of the `α`-GMC of the canonical cone on `ℝ^d ∖ {0}`
(Definition L5.20, Lemma L5.20a): the support facts come from the coupling. -/
theorem coneGMCInput_of_isGMCOf {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    {m : DistRd d → Measure (Rd d)} (hm : Measurable m)
    (hG : IsGMCOf (coneLaw d β (GMCTilings.coupling d γ - β)) (GMCTilings.alpha d γ) id {0}ᶜ m) :
    ConeGMCInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) := by
  have hd := hγ.two_le
  have hκ : 0 < GMCTilings.coupling d γ - β := by linarith
  have hα := hγ.alpha_pos
  have hα2 := alpha_sq_lt_two_mul hγ
  set m' : DistRd d → Measure (Rd d) := fun g => (m g).restrict {0}ᶜ with hm'
  have hm'm : Measurable m' := measurable_restrict_comp hm _ (measurableSet_singleton 0).compl
  have hm'0 : ∀ g, m' g {0} = 0 := fun g => by
    rw [hm', Measure.restrict_apply (measurableSet_singleton 0)]; simp
  have hG' : IsGMCOf (coneLaw d β (GMCTilings.coupling d γ - β)) (GMCTilings.alpha d γ) id {0}ᶜ m' := by
    intro ψ hψ hψc hψU
    refine (hG ψ hψ hψc hψU).congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun g => ?_)
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    exact image_eq_zero_of_notMem_tsupport fun h => hx (hψU h)
  have hver : IsConeVersion d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) m' := ⟨hm'm, hm'0, hG'⟩
  have := isProbabilityMeasure_cplLaw hd hκ
  have hsupp := canonFullSupportInput_of_sq_lt_two_mul.{0} hd hα2 (isNormalizedLGF_cplLaw hd hκ)
  have h := ae_coneLaw_of_cplGMC hd hα hα2 hκ hver measurableSet_supportSet
    (by filter_upwards [hsupp] with ω hω; exact cplGMC_mem_supportSet hd hω)
  refine ⟨m', hm'm, hm'0, hG', ?_⟩
  filter_upwards [h] with g hg
  exact support_of_mem_supportSet hg

/-- **Theorem E, the clock and measurability clauses** (CLBM1's `theoremE_clock_of_input`), from `ConeGMCInput` alone. -/
theorem theoremE_clock_of_gmc {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d β (GMCTilings.coupling d γ - β) hs P)
    (hgmc : ConeGMCInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β)) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
      (∀ᵐ ω ∂P, IsKatoPB (M ω) ∧ ∀ x, ∀ᵐ b ∂(bm x), pcafClock (M ω) b 0 = 0 ∧
        (∀ t, pcafClock (M ω) b t ≠ ⊤) ∧ Continuous (pcafClock (M ω) b) ∧ StrictMono (pcafClock (M ω) b) ∧
        Tendsto (pcafClock (M ω) b) atTop (𝓝 ⊤)) ∧
      AEMeasurable (fun q : Ω × BrownianPath d × BrownianPath d => (hs q.1, twoSidedLBM (M q.1) q.2))
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))) :=
  theoremE_clock_of_input hγ.two_le hcone hgmc (coneClockGoodInput hγ hβ)

-- (LBM-FROZEN2, switch to the frozen layer: an `example` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
