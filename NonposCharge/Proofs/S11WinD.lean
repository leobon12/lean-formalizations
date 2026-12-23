import NonposCharge.Proofs.S11WinC

/-!
# Lemma 11.3 (`lem:windows`), part 4: sub-labels, the set `𝔊`, transfer of events

`subC`: the data of the sub-label `(z,j)` as a function of a triple. The sub-label `(z,j)` of the label `(0,b)` is the label `(2^{-b}z, b+j)` (`sub_lab`). `goodO`: the set `𝔊` of the `ω` with `κ' = κ` which have a preimage under
every `θ^b`; it has full measure, because the image of `θ^b` is analytic (`goodO_mem`). `law_sub`: the second statement of (a). `transfer`: a universally measurable property of the triple has the same probability for windows of type `(b, θ^b ω)`
and for the label `(0,b)` under `P_ω`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Win
open NonposCharge.Proofs.Sys

variable {d : ℕ}

/-! ### Sub-labels as functions of the triple -/

/-- The data of the sub-label `(z,j)` of a triple. -/
def subC (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) (t : TC d) : TC d :=
  (fun l => ⟨labelEta (fun i => t.1 i) z j l, ((t.1 (j + l)).continuous.comp (by fun_prop : Continuous fun x : Space d => z + (2 : ℝ) ^ (-(j : ℝ)) • x)).sub continuous_const⟩,
    labelMet ξ κ (fun i => t.1 i) t.2.1 z j, labelMet ξ κ (fun i => t.1 i) t.2.2 z j)

theorem Reg.sub {t : TC d} (h : Reg t) (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) : Reg (subC ξ κ z j t) :=
  ⟨affMet_isLocallyRegular h.1 _ _ _, affMet_isLocallyRegular h.2 _ _ _⟩

theorem affMet_affMet' (c c' r r' : PosReal) (z z' : Space d) (D : ExtMetric (Space d)) :
    affMet c r z (affMet c' r' z' D) = affMet (c * c') (r' * r) (z' + (r' : ℝ) • z) D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [affMet_apply, affMet_apply, affMet_apply, Nor.ofReal_mul, mul_assoc]
  simp only [smul_add, smul_smul, Positive.val_mul, add_assoc]

/-- The unit of a sub-label as a function of the triple. -/
def subU (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) (t : TC d) : PosReal := (twoPow (-(j : ℝ)) * κ j * expPos (ξ * t.1 j z))⁻¹

theorem measurable_eval (j : ℕ) (z : Space d) : Measurable fun t : TC d => t.1 j z :=
  (ContinuousMap.measurable_iff_eval.1 measurable_id z).comp ((measurable_pi_apply j).comp measurable_fst)

theorem measurable_subU (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) : Measurable (subU ξ κ z j) := by
  have h : ∀ t : TC d, subU ξ κ z j t = (twoPow (-(j : ℝ)) * κ j)⁻¹ * expPos (-(ξ * t.1 j z)) := fun t => by rw [subU, mul_inv, expPos_inv]
  simp only [funext h]
  exact (show Continuous fun x : PosReal => (twoPow (-(j : ℝ)) * κ j)⁻¹ * x from (continuous_const.mul continuous_subtype_val).subtype_mk _).measurable.comp
    (measurable_expPos.comp ((measurable_eval j z).const_mul ξ).neg)

/-- The coordinates `iT` of a sub-label, as a Borel function. -/
def subM (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) (t : TC d) : (ℕ → ℕ → ℝ) × FamLSC d × FamLSC d :=
  (fun l n => t.1 (j + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • sq d n) - t.1 j z,
    fun F => Nor.smulLSC (subU ξ κ z j t) (pullF (twoPow (-(j : ℝ))) z F (famO univ t.2.1)),
    fun F => Nor.smulLSC (subU ξ κ z j t) (pullF (twoPow (-(j : ℝ))) z F (famO univ t.2.2)))

theorem measurable_subM (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) : Measurable (subM ξ κ z j) := by
  have hm : ∀ g : TC d → ExtMetric (Space d), Measurable g → Measurable fun (t : TC d) (F : Polycube d) =>
      Nor.smulLSC (subU ξ κ z j t) (pullF (twoPow (-(j : ℝ))) z F (famO univ (g t))) := fun g hg => measurable_pi_iff.2 fun F => by
    have := Nor.secondCountable_lscOn (d := d) F.1
    exact (Nor.continuous_smulLSC F.1).measurable.comp ((measurable_subU ξ κ z j).prodMk ((measurable_pullF _ z F).comp ((measurable_famO univ).comp hg)))
  exact Measurable.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun n => (measurable_eval _ _).sub (measurable_eval _ _))
    ((hm _ (measurable_fst.comp measurable_snd)).prodMk (hm _ (measurable_snd.comp measurable_snd)))

theorem iT_subC (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) {t : TC d} (h : Reg t) : iT (subC ξ κ z j t) = subM ξ κ z j t :=
  Prod.ext rfl (Prod.ext (funext fun F => fam_affMet isOpen_univ h.1 _ _ z F (subset_univ _)) (funext fun F => fam_affMet isOpen_univ h.2 _ _ z F (subset_univ _)))

/-! ### Certificates as universally measurable sets of triples -/

/-- The data of a triple in `𝐀`. -/
def datC (t : TC d) : Dat d := (fun i => (t.1 i).restrict annA, famU t.2.1, famU t.2.2)

theorem measurable_datC : Measurable (datC : TC d → Dat d) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_)
    (((measurable_famO annU).comp (measurable_fst.comp measurable_snd)).prodMk ((measurable_famO annU).comp (measurable_snd.comp measurable_snd)))
  exact (ContinuousMap.continuous_restrict _).measurable.comp ((measurable_pi_apply i).comp measurable_fst)

theorem datC_mem (hd : 2 ≤ d) {ξ q : ℝ} {L : ℕ} (hL : 10 ≤ L) {t : TC d} (h : Reg t) :
    datC t ∈ goodSet ξ q L ↔ Certified ξ q L ⊤ (fun l => t.1 l) t.2.1 t.2.2 := mem_goodSet_iff hd hL h.1 h.2 fun _ _ => rfl

/-- The data of a sub-label in `𝐀`, as a Borel function. -/
def datS (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) (t : TC d) : Dat d :=
  (fun i => ((subC ξ κ z j t).1 i).restrict annA, affFam (twoPow (-(j : ℝ))) z (subU ξ κ z j t, famO univ t.2.1),
    affFam (twoPow (-(j : ℝ))) z (subU ξ κ z j t, famO univ t.2.2))

theorem measurable_datS (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) : Measurable (datS ξ κ z j) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_)
    (((measurable_affFam _ z).comp ((measurable_subU ξ κ z j).prodMk ((measurable_famO univ).comp (measurable_fst.comp measurable_snd)))).prodMk
      ((measurable_affFam _ z).comp ((measurable_subU ξ κ z j).prodMk ((measurable_famO univ).comp (measurable_snd.comp measurable_snd)))))
  refine (ContinuousMap.continuous_restrict _).measurable.comp (ContinuousMap.measurable_iff_eval.2 fun x => ?_)
  exact (measurable_eval _ _).sub (measurable_eval _ _)

theorem datS_mem (hd : 2 ≤ d) {ξ q : ℝ} {L : ℕ} (hL : 10 ≤ L) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) {t : TC d} (h : Reg t) :
    datS ξ κ z j t ∈ goodSet ξ q L ↔ Certified ξ q L ⊤ (labelEta (fun i => t.1 i) z j) (labelMet ξ κ (fun i => t.1 i) t.2.1 z j) (labelMet ξ κ (fun i => t.1 i) t.2.2 z j) := by
  have e : datS ξ κ z j t = datC (subC ξ κ z j t) := Prod.ext rfl (Prod.ext (famU_affMet isOpen_univ h.1 _ _ z (subset_univ _)).symm
    (famU_affMet isOpen_univ h.2 _ _ z (subset_univ _)).symm)
  rw [e]
  exact datC_mem hd hL (h.sub ξ κ z j)

theorem um_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) {S : Set Y}
    (hS : ∀ (μ : Measure Y) [IsFiniteMeasure μ], NullMeasurableSet S μ) (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet (f ⁻¹' S) μ := by
  have := Measure.isFiniteMeasure_map μ f
  exact (hS (μ.map f)).preimage ⟨hf, Measure.AbsolutelyContinuous.rfl⟩

/-! ### The set `𝔊` -/

theorem ae_mem_range {O : Type*} [MeasurableSpace O] [StandardBorelSpace O] {Pi : Measure O} [IsProbabilityMeasure Pi] {f : O → O} (hf : MeasurePreserving f Pi Pi) :
    ∀ᵐ ω ∂Pi, ∃ ω', f ω' = ω := by
  let _ := upgradeStandardBorel O
  have h1 : MeasurableSet {p : O × O | f p.2 = p.1} := measurableSet_eq_fun (hf.measurable.comp measurable_snd) measurable_fst
  have h2 : NullMeasurableSet (range f) Pi := by
    convert ((Appendix.lemmaA8_borel_projection h1).2 Pi inferInstance).1 using 1
    ext y; simp
  have h3 : Pi (range f) = 1 := by rw [← hf.measure_preimage h2, preimage_range, measure_univ]
  have h4 : Pi (range f)ᶜ = 0 := by rw [prob_compl_eq_zero_iff₀ h2]; exact h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with ω hω
  exact not_not.1 hω

/-- The set `𝔊`. -/
def goodO {O : Type*} (A : ScaleData d O) : Set O := {ω | (∀ j, A.kE j ω = A.kD j ω) ∧ ∀ b : ℕ, ∃ ω', A.shift^[b] ω' = ω}

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

theorem goodO_mem [MeasurableSpace O] {Pi : Measure O} (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi) : goodO A ∈ ae Pi := by
  have := hS.borel
  have := hS.probability
  filter_upwards [hN, ae_all_iff.2 fun b : ℕ => ae_mem_range (hS.invariant.iterate b)] with ω h1 h2
  exact ⟨h1.1, h2⟩

/-! ### The sub-label of a label -/

theorem sub_lab (hA : IsScaleFamily K ξ A) {ω : O} (V : A.Field K ω) (b j : ℕ) (z : Space d) (hk : A.kE j (A.shift^[b] ω) = A.kD j (A.shift^[b] ω)) (p : Triple d) :
    subC ξ (A.kD · (A.shift^[b] ω)) z j (labC V ξ 0 b p) = labC V ξ ((2 : ℝ) ^ (-(b : ℝ)) • z) (b + j) p := by
  have e : twoPow (-(b : ℝ)) * twoPow (-(j : ℝ)) = twoPow (-((b + j : ℕ) : ℝ)) := by
    rw [← twoPow_add]; congr 1; push_cast; ring
  have e' : (2 : ℝ) ^ (-(b : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) = (2 : ℝ) ^ (-((b + j : ℕ) : ℝ)) := congrArg Subtype.val e
  have hz : V.1.levels p (b + j) (0 + (2 : ℝ) ^ (-(b : ℝ)) • z) = V.1.levels p (b + j) ((2 : ℝ) ^ (-(b : ℝ)) • z) := by rw [zero_add]
  have hu : ∀ κ : ℕ → PosReal, κ (b + j) = κ b * A.kD j (A.shift^[b] ω) →
      (unitAt ξ (A.kD · (A.shift^[b] ω)) (fun i => (labC V ξ 0 b p).1 i) z j)⁻¹ * (unitAt ξ κ (V.1.levels p) 0 b)⁻¹ =
        (unitAt ξ κ (V.1.levels p) ((2 : ℝ) ^ (-(b : ℝ)) • z) (b + j))⁻¹ := fun κ hκ => by
    rw [← mul_inv, unitAt, unitAt, unitAt, hκ, ← e]
    congr 1
    have h1 : expPos (ξ * V.1.levels p (b + j) ((2 : ℝ) ^ (-(b : ℝ)) • z)) = expPos (ξ * ((labC V ξ 0 b p).1 j z)) * expPos (ξ * V.1.levels p b 0) := by
      rw [← expPos_add]; congr 1
      change _ = ξ * (V.1.levels p (b + j) (0 + (2 : ℝ) ^ (-(b : ℝ)) • z) - V.1.levels p b 0) + _
      rw [hz]; ring
    rw [h1]
    ac_rfl
  have hm : ∀ (κ : ℕ → PosReal) (D : ExtMetric (Space d)), κ (b + j) = κ b * A.kD j (A.shift^[b] ω) →
      labelMet ξ (A.kD · (A.shift^[b] ω)) (fun i => (labC V ξ 0 b p).1 i) (labelMet ξ κ (V.1.levels p) D 0 b) z j =
        labelMet ξ κ (V.1.levels p) D ((2 : ℝ) ^ (-(b : ℝ)) • z) (b + j) := fun κ D hκ => by
    rw [labelMet, labelMet, labelMet, affMet_affMet', hu κ hκ, e, zero_add]; rfl
  refine Prod.ext (funext fun l => ContinuousMap.ext fun x => ?_) (Prod.ext (hm _ _ ?_) (hm _ _ ?_))
  · change (V.1.levels p (b + (j + l)) (0 + (2 : ℝ) ^ (-(b : ℝ)) • (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) - V.1.levels p b 0) -
        (V.1.levels p (b + j) (0 + (2 : ℝ) ^ (-(b : ℝ)) • z) - V.1.levels p b 0) =
      V.1.levels p (b + j + l) ((2 : ℝ) ^ (-(b : ℝ)) • z + (2 : ℝ) ^ (-((b + j : ℕ) : ℝ)) • x) - V.1.levels p (b + j) ((2 : ℝ) ^ (-(b : ℝ)) • z)
    rw [hz, zero_add, smul_add, smul_smul, e', add_assoc b j l]; ring
  · exact (hA.cocycle _ (Or.inl rfl)).2.1 b j ω
  · change A.kE (b + j) ω = A.kE b ω * _
    rw [← hk]; exact (hA.cocycle _ (Or.inr rfl)).2.1 b j ω

omit [NeZero d] in
theorem isDyadic_smul (b : ℕ) {z : Space d} (hz : IsDyadic z) : IsDyadic ((2 : ℝ) ^ (-(b : ℝ)) • z) := by
  obtain ⟨k, n, rfl⟩ := hz
  refine ⟨b + k, n, ?_⟩
  ext i
  rw [PiLp.smul_apply, HigherDimLFPP.DGZ.latPt_apply, HigherDimLFPP.DGZ.latPt_apply, smul_eq_mul, ← mul_assoc, ← Real.rpow_add two_pos]
  congr 2; push_cast; ring

/-! ### Laws and events -/

/-- The second statement of (a). -/
theorem law_sub (hd : 3 ≤ d) (hξ : 0 ≤ ξ) (hA : IsScaleFamily K ξ A) {ω : O} (b j : ℕ) {z : Space d} (hz : IsDyadic z)
    (hk : A.kE j (A.shift^[b] ω) = A.kD j (A.shift^[b] ω)) (V : A.Field K (A.shift^[b] ω)) (V' : A.Field K (A.shift^[b + j] ω)) :
    AEMeasurable (fun p => subC ξ (A.kD · (A.shift^[b] ω)) z j (winC V ξ p)) (V.windowLaw b) ∧
      (V.windowLaw b).map (fun p => subC ξ (A.kD · (A.shift^[b] ω)) z j (winC V ξ p)) = (V'.windowLaw (b + j)).map (winC V' ξ) := by
  obtain ⟨V₀⟩ := hA.nonempty_field ω
  obtain ⟨m1, l1⟩ := law_win hd hξ hA V₀ b Nor.isDyadic_zero V
  obtain ⟨m2, l2⟩ := law_win hd hξ hA V₀ (b + j) (isDyadic_smul b hz) V'
  have hM := measurable_subM (d := d) ξ (A.kD · (A.shift^[b] ω)) z j
  have e1 := (ae_reg_win (ξ := ξ) hA V b).mono fun p h => iT_subC ξ (A.kD · (A.shift^[b] ω)) z j h
  have e2 : ∀ᵐ p ∂A.law ω, iT (labC V₀ ξ ((2 : ℝ) ^ (-(b : ℝ)) • z) (b + j) p) = subM ξ (A.kD · (A.shift^[b] ω)) z j (labC V₀ ξ 0 b p) :=
    (ae_reg_lab (ξ := ξ) hA V₀ 0 b).mono fun p h => by rw [← sub_lab hA V₀ b j z hk p]; exact iT_subC ξ _ z j h
  have mw := aemeasurable_winC hξ hA V b
  have hr3 := (ae_reg_win (ξ := ξ) hA V b).mono fun p h => h.sub ξ (A.kD · (A.shift^[b] ω)) z j
  have m3 : AEMeasurable (fun p => subC ξ (A.kD · (A.shift^[b] ω)) z j (winC V ξ p)) (V.windowLaw b) :=
    aemeasurable_of_iT ((hM.comp_aemeasurable mw).congr (e1.mono fun _ h => h.symm)) hr3
  refine ⟨m3, Eq.trans (map_eq_of_iT m3 m2 hr3 (ae_reg_lab hA V₀ _ _) ?_) l2⟩
  rw [Measure.map_congr e1, Measure.map_congr e2]
  have f1 := AEMeasurable.map_map_of_aemeasurable (g := subM ξ (A.kD · (A.shift^[b] ω)) z j) hM.aemeasurable m1
  have f2 := AEMeasurable.map_map_of_aemeasurable (g := subM ξ (A.kD · (A.shift^[b] ω)) z j) hM.aemeasurable mw
  rw [l1, f2] at f1
  exact f1

/-- Universally measurable properties of the triple. -/
theorem transfer (hd : 3 ≤ d) (hξ : 0 ≤ ξ) (hA : IsScaleFamily K ξ A) {ω : O} (b : ℕ) (V' : A.Field K ω) (V : A.Field K (A.shift^[b] ω)) {T : Set (TC d)}
    (hT : ∀ (μ : Measure (TC d)) [IsFiniteMeasure μ], NullMeasurableSet T μ) {Q : TC d → Prop} (hQ : ∀ t, Reg t → (t ∈ T ↔ Q t)) :
    V.windowLaw b {p | ¬ Q (winC V ξ p)} = A.law ω {p | ¬ Q (labC V' ξ 0 b p)} := by
  obtain ⟨m1, l1⟩ := law_win hd hξ hA V' b Nor.isDyadic_zero V
  have := hA.isProbabilityMeasure ω
  have := isProbabilityMeasure_window hA V b
  have mw := aemeasurable_winC hξ hA V b
  have := Measure.isFiniteMeasure_map (V.windowLaw b) (winC V ξ)
  have e1 : V.windowLaw b {p | ¬ Q (winC V ξ p)} = V.windowLaw b (winC V ξ ⁻¹' Tᶜ) :=
    measure_congr ((ae_reg_win (ξ := ξ) hA V b).mono fun p h => propext (not_congr (hQ _ h).symm))
  have e2 : A.law ω {p | ¬ Q (labC V' ξ 0 b p)} = A.law ω (labC V' ξ 0 b ⁻¹' Tᶜ) :=
    measure_congr ((ae_reg_lab (ξ := ξ) hA V' 0 b).mono fun p h => propext (not_congr (hQ _ h).symm))
  rw [e1, e2, ← Measure.map_apply₀ mw (hT _).compl, ← Measure.map_apply₀ m1 (by rw [l1]; exact (hT _).compl), l1]

end NonposCharge.Proofs.Win
