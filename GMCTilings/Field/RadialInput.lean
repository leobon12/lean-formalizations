import GMCTilings.Field.Moments
import GMCTilings.Interfaces.Model

/-!
# The field half of `RadialLawInput`

The fields `movingAverage`, `lgf_prob`, `lgf_shift`, `lgf_sublinear` of `GMCTilings.RadialLawInput`, with the kernel `q_d`.

`IsTwoSidedBM` of `Interfaces/Model.lean` is only almost surely continuous and only a.e. measurable, so there is no measurable map into `C(ℝ, ℝ)` at hand. The bridge
restricts to a countable set of times: the discretization of the moving average uses rational shifts only, so it is a measurable function of that restriction, and the law of
the restriction is that of the canonical two-sided Wiener law.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace GMCTilings

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Two independent Gaussian processes are jointly Gaussian -/

lemma isGaussianProcess_sumElim {S T : Type*} {X : S → Ω → ℝ} {Y : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P)
    (hind : IndepFun (fun ω s => X s ω) (fun ω t => Y t ω) P) :
    IsGaussianProcess (Sum.elim X Y) P := by
  classical
  refine ⟨fun I => ?_⟩
  set J₁ := I.toLeft
  set J₂ := I.toRight
  have hG₁ := hX.hasGaussianLaw J₁
  have hG₂ := hY.hasGaussianLaw J₂
  have hind2 : IndepFun (fun ω => J₁.restrict (X · ω)) (fun ω => J₂.restrict (Y · ω)) P :=
    hind.comp (φ := fun x : S → ℝ => J₁.restrict x) (ψ := fun x : T → ℝ => J₂.restrict x)
      (Finset.measurable_restrict _) (Finset.measurable_restrict _)
  have hjoint := hind2.hasGaussianLaw hG₁ hG₂
  let L : ((J₁ → ℝ) × (J₂ → ℝ)) →L[ℝ] (I → ℝ) :=
    { toFun := fun x i => match i with
        | ⟨Sum.inl s, hs⟩ => x.1 ⟨s, by simpa [J₁] using hs⟩
        | ⟨Sum.inr s, hs⟩ => x.2 ⟨s, by simpa [J₂] using hs⟩
      map_add' := fun x y => by
        funext i; rcases i with ⟨s | s, hs⟩ <;> rfl
      map_smul' := fun c x => by
        funext i; rcases i with ⟨s | s, hs⟩ <;> rfl
      cont := by
        refine continuous_pi fun i => ?_
        rcases i with ⟨s | s, hs⟩
        · exact (continuous_apply _).comp continuous_fst
        · exact (continuous_apply _).comp continuous_snd }
  have heq : (fun ω => I.restrict (Sum.elim X Y · ω)) =
      L ∘ fun ω => (J₁.restrict (X · ω), J₂.restrict (Y · ω)) := by
    funext ω i
    rcases i with ⟨s | s, hs⟩ <;> rfl
  rw [heq]
  exact hjoint.map L

/-! ### The Gaussian structure of `IsTwoSidedBM` -/

section Bridge

variable {B : ℝ → Ω → ℝ}

lemma IsTwoSidedBM.isGaussianProcess_sum (hB : IsTwoSidedBM B P) :
    IsGaussianProcess (Sum.elim (fun (s : ℝ≥0) ω => B s ω) (fun (s : ℝ≥0) ω => B (-s) ω)) P :=
  isGaussianProcess_sumElim hB.forward.toIsPreBrownianReal.isGaussianProcess
    hB.backward.toIsPreBrownianReal.isGaussianProcess hB.indep

/-- `B` is a Gaussian process. -/
theorem IsTwoSidedBM.isGaussianProcess (hB : IsTwoSidedBM B P) : IsGaussianProcess B P := by
  refine hB.isGaussianProcess_sum.of_isGaussianProcess fun t => ?_
  by_cases h : 0 ≤ t
  · refine ⟨{Sum.inl t.toNNReal}, { toFun := fun x => x ⟨Sum.inl t.toNNReal, by simp⟩
                                    map_add' := fun x y => rfl
                                    map_smul' := fun c x => rfl
                                    cont := by fun_prop }, fun ω => ?_⟩
    show B t ω = B (t.toNNReal : ℝ) ω
    rw [Real.coe_toNNReal _ h]
  · refine ⟨{Sum.inr (-t).toNNReal}, { toFun := fun x => x ⟨Sum.inr (-t).toNNReal, by simp⟩
                                       map_add' := fun x y => rfl
                                       map_smul' := fun c x => rfl
                                       cont := by fun_prop }, fun ω => ?_⟩
    show B t ω = B (-((-t).toNNReal : ℝ)) ω
    rw [Real.coe_toNNReal _ (by linarith [not_le.1 h]), neg_neg]

lemma IsTwoSidedBM.integral_eq_zero (hB : IsTwoSidedBM B P) (t : ℝ) : ∫ ω, B t ω ∂P = 0 := by
  rcases le_total 0 t with h | h
  · have := hB.forward.toIsPreBrownianReal.integral_eval t.toNNReal
    rwa [Real.coe_toNNReal _ h] at this
  · have := hB.backward.toIsPreBrownianReal.integral_eval (-t).toNNReal
    rwa [Real.coe_toNNReal _ (by linarith), neg_neg] at this

/-- The covariance of `IsTwoSidedBM`. -/
theorem IsTwoSidedBM.covariance_eq (hB : IsTwoSidedBM B P) (s t : ℝ) :
    cov[B s, B t; P] = (|s| + |t| - |s - t|) / 2 := by
  have hf := hB.forward.toIsPreBrownianReal
  have hb := hB.backward.toIsPreBrownianReal
  have hP := hf.isGaussianProcess.isProbabilityMeasure
  have hind : ∀ a b : ℝ≥0, cov[fun ω => B a ω, fun ω => B (-(b : ℝ)) ω; P] = 0 := fun a b => by
    have h1 : IndepFun (fun ω => B a ω) (fun ω => B (-(b : ℝ)) ω) P :=
      hB.indep.comp (φ := fun x : ℝ≥0 → ℝ => x a) (ψ := fun x : ℝ≥0 → ℝ => x b)
        (measurable_pi_apply a) (measurable_pi_apply b)
    exact h1.covariance_eq_zero (hf.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
      (hb.isGaussianProcess.hasGaussianLaw_eval b).memLp_two
  have hsum := min_toNNReal_add s t
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · have := hf.covariance_fun_eval s.toNNReal t.toNNReal
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht] at this
    rw [show B s = fun ω => B s ω from rfl, show B t = fun ω => B t ω from rfl, this, ← hsum]
    have e1 : (-s).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
    simp [e1]
  · have := hind s.toNNReal (-t).toNNReal
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (by linarith), neg_neg] at this
    rw [show B s = fun ω => B s ω from rfl, show B t = fun ω => B t ω from rfl, this,
      abs_of_nonneg hs, abs_of_nonpos ht, abs_of_nonneg (by linarith : 0 ≤ s - t)]
    ring
  · have := hind t.toNNReal (-s).toNNReal
    rw [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (by linarith), neg_neg, covariance_comm] at this
    rw [show B s = fun ω => B s ω from rfl, show B t = fun ω => B t ω from rfl, this,
      abs_of_nonneg ht, abs_of_nonpos hs, abs_of_nonpos (by linarith : s - t ≤ 0)]
    ring
  · have := hb.covariance_fun_eval (-s).toNNReal (-t).toNNReal
    rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith), neg_neg, neg_neg] at this
    rw [show B s = fun ω => B s ω from rfl, show B t = fun ω => B t ω from rfl, this, ← hsum]
    have e1 : s.toNNReal = 0 := Real.toNNReal_of_nonpos hs
    simp [e1]

/-! ### Transfer through a countable set of times -/

/-- The rational grid point. -/
def gridQ (N j : ℕ) : ℚ := ((j : ℚ) + 1) / ((N : ℚ) + 1)

lemma gridQ_cast (N j : ℕ) : ((gridQ N j : ℚ) : ℝ) = gridPt N j := by
  simp [gridQ, gridPt]

/-- The countable index set of times. -/
abbrev TimeIdx (n : ℕ) := ℚ × Option (Fin n)

/-- The time of an index. -/
def timePt {n : ℕ} (t : Fin n → ℝ) : TimeIdx n → ℝ
  | (q, none) => q
  | (q, some i) => t i + q

/-- The discretized moving average at `t i`, as a measurable function of the restriction to the countable set of times. -/
noncomputable def partialSum (d : ℕ) {n : ℕ} (i : Fin n) (N : ℕ) (x : TimeIdx n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range ((N + 1) ^ 2), maWeight d N j * (x (-(gridQ N j), some i) - x (-(gridQ N j), none))

/-- The limit of the discretizations. -/
noncomputable def limFun (d : ℕ) {n : ℕ} (x : TimeIdx n → ℝ) (i : Fin n) : ℝ :=
  limsup (fun N => partialSum d i N x) atTop

lemma measurable_limFun (d : ℕ) {n : ℕ} : Measurable (limFun d (n := n)) := by
  have h : ∀ a : TimeIdx n, Measurable fun x : TimeIdx n → ℝ => x a := fun a => measurable_pi_apply a
  refine measurable_pi_iff.2 fun i => Measurable.limsup fun N => ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((h _).sub (h _)).const_mul _

/-- On a continuous path of polynomial growth, `limFun` is the moving average. -/
lemma limFun_restr (hd : 3 ≤ d) {n : ℕ} (t : Fin n → ℝ) {f : C(ℝ, ℝ)} (hf : PolyGrowth f) (i : Fin n) :
    limFun d (fun a => f (timePt t a)) i = Sd d f (t i) := by
  refine Tendsto.limsup_eq ?_
  have := tendsto_maApprox_path hd hf (t i)
  refine this.congr fun N => Finset.sum_congr rfl fun j _ => ?_
  have e1 : timePt t (-(gridQ N j), some i) = t i - gridPt N j := by
    show t i + ((-(gridQ N j) : ℚ) : ℝ) = _
    push_cast
    rw [gridQ_cast]; ring
  have e2 : timePt t (-(gridQ N j), none) = -gridPt N j := by
    show ((-(gridQ N j) : ℚ) : ℝ) = _
    push_cast
    rw [gridQ_cast]
  beta_reduce
  rw [e1, e2]

/-- The polynomial growth, on the rational times. -/
def polyQ (n : ℕ) : Set (TimeIdx n → ℝ) :=
  ⋃ C : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, {x | |x (q, none)| ≤ C * (1 + |(q : ℝ)|) ^ N}

lemma measurableSet_polyQ (n : ℕ) : MeasurableSet (polyQ n) := by
  refine MeasurableSet.iUnion fun C => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q => ?_
  exact measurableSet_le (measurable_pi_apply _).abs measurable_const

omit [MeasurableSpace Ω] in
lemma covariance_congr_ae {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- **The bridge**: `movingAverage` of `RadialLawInput`, for the kernel `q_d`. -/
theorem IsTwoSidedBM.map_integral_eq (hd : 3 ≤ d) (hB : IsTwoSidedBM B P) {n : ℕ} (t : Fin n → ℝ) :
    P.map (fun ω i => ∫ u in Ioi (0 : ℝ), qd d u * (B (t i - u) ω - B (-u) ω)) =
      (lgfRadialLaw d).map fun S i => S (t i) := by
  classical
  have hG := hB.isGaussianProcess
  have hP := hG.isProbabilityMeasure
  -- a measurable modification on the countable set of times
  have haem : ∀ a : TimeIdx n, AEMeasurable (B (timePt t a)) P := fun a => hG.aemeasurable _
  let U : TimeIdx n → Ω → ℝ := fun a => (haem a).mk _
  have hUm : ∀ a, Measurable (U a) := fun a => (haem a).measurable_mk
  have hUe : ∀ a, B (timePt t a) =ᵐ[P] U a := fun a => (haem a).ae_eq_mk
  have hUall : ∀ᵐ ω ∂P, ∀ a, B (timePt t a) ω = U a ω := ae_all_iff.2 hUe
  let R : Ω → TimeIdx n → ℝ := fun ω a => U a ω
  have hRm : Measurable R := measurable_pi_iff.2 hUm
  have hUG : IsGaussianProcess U P :=
    (hG.comp_right (timePt t)).congr fun a => hUe a
  have hU2 : ∀ a, MemLp (U a) 2 P := fun a => (hUG.hasGaussianLaw_eval a).memLp_two
  -- the canonical side
  let T := twoSidedWienerLaw
  have hT := isBMPath_id
  let Rest : C(ℝ, ℝ) → TimeIdx n → ℝ := fun f a => f (timePt t a)
  have hRest : Measurable Rest := measurable_pi_iff.2 fun a => (continuous_eval_const _).measurable
  -- equality of the laws of the restrictions
  have hlaw : P.map R = T.map Rest := by
    have : IsProbabilityMeasure (T.map Rest) :=
      (Measure.isProbabilityMeasure_map_iff hRest.aemeasurable).2 inferInstance
    refine IsProjectiveLimit.unique (P := fun I : Finset (TimeIdx n) => (T.map Rest).map I.restrict)
      (fun I => ?_) (fun _ => rfl)
    show (P.map R).map I.restrict = (T.map Rest).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hRm,
      Measure.map_map (Finset.measurable_restrict I) hRest]
    exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec
      (U := fun (a : I) ω => U a.1 ω) (V := fun (a : I) (f : C(ℝ, ℝ)) => f (timePt t a.1))
      (hUG.hasGaussianLaw I) ((hT.gaussian.comp_right (timePt t)).hasGaussianLaw I)
      (fun a => hUm a.1) (fun a => (continuous_eval_const _).measurable)
      (fun a => hU2 a.1) (fun a => hT.memLp_eval _)
      (fun a => by rw [← integral_congr_ae (hUe a.1)]; exact hB.integral_eq_zero _)
      (fun a => hT.centered _)
      (fun a b => by
        have h1 : cov[U a.1, U b.1; P] = cov[B (timePt t a.1), B (timePt t b.1); P] :=
          covariance_congr_ae (hUe a.1).symm (hUe b.1).symm
        rw [h1, hB.covariance_eq]
        exact (hT.covariance_eq _ _).symm)
  -- polynomial growth, under the two laws
  have hEt : ∀ᵐ x ∂(T.map Rest), x ∈ polyQ n := by
    refine (ae_map_iff hRest.aemeasurable (show MeasurableSet {x | x ∈ polyQ n} from measurableSet_polyQ n)).2 ?_
    filter_upwards [hT.ae_polyGrowth] with f hf
    obtain ⟨C, N, hC⟩ := hf
    obtain ⟨m, hm⟩ := exists_nat_ge C
    refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨N, mem_iInter.2 fun q => ?_⟩⟩
    exact (hC _).trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hEp : ∀ᵐ ω ∂P, R ω ∈ polyQ n := by
    have h1 := hEt
    rw [← hlaw] at h1
    exact (ae_map_iff hRm.aemeasurable (show MeasurableSet {x | x ∈ polyQ n} from measurableSet_polyQ n)).1 h1
  -- the two functions agree
  have hcont := hB.cont
  have hae : ∀ᵐ ω ∂P, (fun i => ∫ u in Ioi (0 : ℝ), qd d u * (B (t i - u) ω - B (-u) ω)) = limFun d (R ω) := by
    filter_upwards [hEp, hUall, hcont] with ω h1 h2 h3
    obtain ⟨C, hC⟩ := mem_iUnion.1 h1
    obtain ⟨N, hN⟩ := mem_iUnion.1 hC
    have hN' := mem_iInter.1 hN
    let f : C(ℝ, ℝ) := ⟨fun s => B s ω, h3⟩
    have hRf : R ω = fun a => f (timePt t a) := by
      funext a
      exact (h2 a).symm
    have hf : PolyGrowth f := by
      refine ⟨C, N, fun s => ?_⟩
      refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun s => |f s| ≤ C * (1 + |s|) ^ N) s
        (isClosed_le (continuous_abs.comp f.continuous) (by fun_prop)) fun q => ?_
      have := hN' q
      simp only [Set.mem_ofPred_eq, R] at this
      rw [← h2 (q, none)] at this
      exact this
    funext i
    rw [hRf, limFun_restr hd t hf i]
    rfl
  -- conclude
  rw [Measure.map_congr hae]
  have hc : (fun ω => limFun d (R ω)) = limFun d ∘ R := rfl
  rw [hc, ← Measure.map_map (measurable_limFun d) hRm, hlaw, Measure.map_map (measurable_limFun d) hRest]
  have hev : Measurable fun (S : C(ℝ, ℝ)) (i : Fin n) => S (t i) :=
    measurable_pi_iff.2 fun i => (continuous_eval_const _).measurable
  rw [← map_twoSidedWienerLaw_maPath hd, Measure.map_map hev (measurable_maPath d)]
  refine Measure.map_congr ?_
  filter_upwards [hT.ae_polyGrowth] with f hf
  have hf' : PolyGrowth f := hf
  funext i
  show limFun d (fun a => f (timePt t a)) i = maPath d f (t i)
  rw [limFun_restr hd t hf' i, maPath_apply hd hf']

end Bridge

/-! ### The field half of `RadialLawInput` -/

/-- `RadialLawInput.movingAverage`. -/
theorem radial_movingAverage (d : ℕ) (hd : 3 ≤ d) :
    ∃ q : ℝ → ℝ, IntegrableOn q (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), q u) = 1 ∧
      (∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → |q u| ≤ C * Real.exp (-2 * u)) ∧
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (B : ℝ → Ω → ℝ),
        IsTwoSidedBM B P → ∀ (n : ℕ) (t : Fin n → ℝ),
          P.map (fun ω i => ∫ u in Ioi (0 : ℝ), q u * (B (t i - u) ω - B (-u) ω)) =
            (lgfRadialLaw d).map fun S i => S (t i) := by
  refine ⟨qd d, integrableOn_qd hd, integral_qd hd, ⟨qdConst d 1, fun u hu => ?_⟩,
    fun Ω _ P _ B hB n t => hB.map_integral_eq hd t⟩
  rw [abs_of_pos (qd_pos hd (by linarith))]
  exact qd_le_of_le hd one_pos hu

/-- `RadialLawInput.lgf_prob`. -/
theorem radial_lgf_prob (d : ℕ) (hd : 3 ≤ d) : IsProbabilityMeasure (lgfRadialLaw d) :=
  isProbabilityMeasure_lgfRadialLaw (by omega)

/-- `RadialLawInput.lgf_shift`. -/
theorem radial_lgf_shift (d : ℕ) (hd : 3 ≤ d) (t : ℝ) :
    (lgfRadialLaw d).map (pathShift t) = lgfRadialLaw d :=
  map_pathShift_lgfRadialLaw hd t

/-- `Sublinear` gives the limit along the cocompact filter. -/
lemma Sublinear.tendsto_cocompact {S : ℝ → ℝ} (h : Sublinear S) :
    Tendsto (fun t : ℝ => S t / |t|) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop]
  refine Tendsto.sup ?_ ?_
  · have := h.2.neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht
    rw [abs_of_neg ht, div_neg]
  · refine h.1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [abs_of_pos ht]

/-- `RadialLawInput.lgf_sublinear`. -/
theorem radial_lgf_sublinear (d : ℕ) (hd : 3 ≤ d) :
    ∀ᵐ S : C(ℝ, ℝ) ∂lgfRadialLaw d, Tendsto (fun t : ℝ => S t / |t|) (cocompact ℝ) (𝓝 0) := by
  filter_upwards [ae_sublinear_lgfRadialLaw hd] with S hS using hS.tendsto_cocompact

end GMCTilings
