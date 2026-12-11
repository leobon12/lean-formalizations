import BouRabeeGwynne.BrownianContinuousLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import QuantumZipper.Proofs.LQG.WedgeRestriction

/-!
# Two-sided Brownian motion

`IsBMPath B P`: a random continuous path `B` on `ℝ`, centered Gaussian with `Cov(B_s, B_t) = (|s| + |t| - |s-t|)/2` and `B_0 = 0`.
Existence: `twoSidedWienerLaw`, from two independent copies of `BouRabeeGwynne.realWienerLaw`. Uniqueness of the law on `C(ℝ, ℝ)`.
(`GMCTilings.IsTwoSidedBM` of `Interfaces/Model.lean` is the same notion for a process that is only almost surely continuous; `Field/RadialInput.lean` is the bridge.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GMCTilings

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Standard two-sided Brownian motion** as a random element of `C(ℝ, ℝ)`. -/
structure IsBMPath (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) : Prop where
  measurable : Measurable B
  gaussian : IsGaussianProcess (fun (t : ℝ) ω => B ω t) P
  centered : ∀ t, ∫ ω, B ω t ∂P = 0
  zero : ∀ᵐ ω ∂P, B ω 0 = 0
  covariance_eq : ∀ s t, cov[fun ω => B ω s, fun ω => B ω t; P] = (|s| + |t| - |s - t|) / 2

/-- A law on `C(ℝ, ℝ)` is determined by its finite-dimensional marginals. -/
theorem ext_continuousMap_law {μ ν : Measure C(ℝ, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I : Finset ℝ, μ.map (fun f : C(ℝ, ℝ) => I.restrict f) = ν.map (fun f : C(ℝ, ℝ) => I.restrict f)) :
    μ = ν := by
  -- the coordinate map to the product space
  let c : C(ℝ, ℝ) → (ℝ → ℝ) := fun f => f
  have hc : Measurable c := measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have hmeas : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) ≤
      MeasurableSpace.comap c MeasurableSpace.pi := by
    show borel C(ℝ, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rw [← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
    exact (measurable_pi_apply t).comp (comap_measurable c)
  have : IsProbabilityMeasure (ν.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hmap : μ.map c = ν.map c := by
    refine IsProjectiveLimit.unique (P := fun I : Finset ℝ => (ν.map c).map I.restrict)
      (fun I => ?_) (fun _ => rfl)
    show (μ.map c).map I.restrict = (ν.map c).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hc, Measure.map_map (Finset.measurable_restrict I) hc]
    exact h I
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hmeas s hs
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht, hmap]

variable {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

namespace IsBMPath

lemma isProbabilityMeasure (hB : IsBMPath B P) : IsProbabilityMeasure P :=
  hB.gaussian.isProbabilityMeasure

lemma measurable_eval (hB : IsBMPath B P) (t : ℝ) : Measurable fun ω => B ω t :=
  (continuous_eval_const t).measurable.comp hB.measurable

lemma memLp_eval (hB : IsBMPath B P) (t : ℝ) : MemLp (fun ω => B ω t) 2 P :=
  (hB.gaussian.hasGaussianLaw_eval t).memLp_two

/-- `P.map B` is the canonical two-sided Brownian law. -/
theorem map_id (hB : IsBMPath B P) : IsBMPath (id : C(ℝ, ℝ) → C(ℝ, ℝ)) (P.map B) := by
  have hev : ∀ t : ℝ, Measurable fun f : C(ℝ, ℝ) => f t := fun t => (continuous_eval_const t).measurable
  have hAE : ∀ t : ℝ, AEStronglyMeasurable (fun f : C(ℝ, ℝ) => f t) (P.map B) := fun t =>
    (hev t).aestronglyMeasurable
  refine ⟨measurable_id, ⟨fun I => ⟨?_, ?_⟩⟩, fun t => ?_, ?_, fun s t => ?_⟩
  · exact (measurable_pi_iff.2 fun (i : I) => hev i.1).aemeasurable
  · have hm : Measurable fun f : C(ℝ, ℝ) => I.restrict (fun t => f t) :=
      measurable_pi_iff.2 fun i => hev i.1
    have := (hB.gaussian.hasGaussianLaw I).isGaussian_map
    show IsGaussian (Measure.map (fun f : C(ℝ, ℝ) => I.restrict fun t => f t) (Measure.map B P))
    rw [Measure.map_map hm hB.measurable]
    exact this
  · show ∫ f : C(ℝ, ℝ), f t ∂(P.map B) = 0
    rw [integral_map hB.measurable.aemeasurable (hAE t)]
    exact hB.centered t
  · show ∀ᵐ f : C(ℝ, ℝ) ∂(P.map B), f 0 = 0
    rw [ae_map_iff hB.measurable.aemeasurable (measurableSet_eq_fun (hev 0) measurable_const)]
    exact hB.zero
  · show cov[fun f : C(ℝ, ℝ) => f s, fun f : C(ℝ, ℝ) => f t; P.map B] = _
    rw [covariance_map (hAE s) (hAE t) hB.measurable.aemeasurable]
    exact hB.covariance_eq s t

/-- **Uniqueness of the law**. -/
theorem map_eq {Ω' : Type*} [MeasurableSpace Ω'] {B' : Ω' → C(ℝ, ℝ)} {P' : Measure Ω'}
    (hB : IsBMPath B P) (hB' : IsBMPath B' P') : P.map B = P'.map B' := by
  have := hB.isProbabilityMeasure
  have := hB'.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P'.map B') :=
    (Measure.isProbabilityMeasure_map_iff hB'.measurable.aemeasurable).2 inferInstance
  refine ext_continuousMap_law fun I => ?_
  have hm : Measurable fun f : C(ℝ, ℝ) => I.restrict (fun t => f t) :=
    measurable_pi_iff.2 fun i => (continuous_eval_const i.1).measurable
  rw [Measure.map_map hm hB.measurable, Measure.map_map hm hB'.measurable]
  exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec
    (U := fun (i : I) ω => B ω i.1) (V := fun (i : I) ω => B' ω i.1)
    (hB.gaussian.hasGaussianLaw I) (hB'.gaussian.hasGaussianLaw I)
    (fun i => hB.measurable_eval i.1) (fun i => hB'.measurable_eval i.1)
    (fun i => hB.memLp_eval i.1) (fun i => hB'.memLp_eval i.1)
    (fun i => hB.centered i.1) (fun i => hB'.centered i.1)
    (fun i j => by rw [hB.covariance_eq, hB'.covariance_eq])

end IsBMPath

/-! ### Existence -/

/-- The two-sided path from two one-sided paths, recentred so that it vanishes at `0` for every pair. -/
noncomputable def twoSidedPath (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => w.1 t.toNNReal - w.1 0 + (w.2 (-t).toNNReal - w.2 0), by
    have h1 := w.1.continuous.comp continuous_real_toNNReal
    have h2 := w.2.continuous.comp (continuous_real_toNNReal.comp continuous_neg)
    exact (h1.sub continuous_const).add (h2.sub continuous_const)⟩

lemma twoSidedPath_apply (w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (t : ℝ) :
    twoSidedPath w t = w.1 t.toNNReal - w.1 0 + (w.2 (-t).toNNReal - w.2 0) := rfl

lemma measurable_twoSidedPath : Measurable twoSidedPath := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [twoSidedPath_apply]
  have h1 : ∀ s : ℝ≥0, Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.1 s := fun s =>
    (continuous_eval_const s).measurable.comp measurable_fst
  have h2 : ∀ s : ℝ≥0, Measurable fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => w.2 s := fun s =>
    (continuous_eval_const s).measurable.comp measurable_snd
  exact ((h1 _).sub (h1 _)).add ((h2 _).sub (h2 _))

/-- The law of the standard two-sided Brownian motion on `C(ℝ, ℝ)`. -/
noncomputable def twoSidedWienerLaw : Measure C(ℝ, ℝ) :=
  (BouRabeeGwynne.realWienerLaw.prod BouRabeeGwynne.realWienerLaw).map twoSidedPath

/-- The product of two independent Wiener measures. -/
private noncomputable abbrev W2 : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :=
  BouRabeeGwynne.realWienerLaw.prod BouRabeeGwynne.realWienerLaw

private lemma map_fst_W2 : W2.map Prod.fst = BouRabeeGwynne.realWienerLaw := by
  simp [W2]

private lemma map_snd_W2 : W2.map Prod.snd = BouRabeeGwynne.realWienerLaw := by
  simp [W2]

/-- The pair of coordinate processes, indexed by a sum. -/
private def pairProc2 : ℝ≥0 ⊕ ℝ≥0 → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ :=
  Sum.elim (fun s w => w.1 s) (fun s w => w.2 s)

private lemma isGaussianProcess_pair : IsGaussianProcess pairProc2 W2 := by
  classical
  have hB := BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal.isGaussianProcess
  have hev : ∀ s : ℝ≥0, Measurable fun f : C(ℝ≥0, ℝ) => f s := fun s =>
    (continuous_eval_const s).measurable
  refine ⟨fun I => ?_⟩
  set J₁ := I.toLeft
  set J₂ := I.toRight
  have hm₁ : Measurable fun f : C(ℝ≥0, ℝ) => J₁.restrict (fun s => f s) :=
    measurable_pi_iff.2 fun i => hev i.1
  have hm₂ : Measurable fun f : C(ℝ≥0, ℝ) => J₂.restrict (fun s => f s) :=
    measurable_pi_iff.2 fun i => hev i.1
  have hG₁ : HasGaussianLaw (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => J₁.restrict (fun s => w.1 s)) W2 := by
    refine ⟨(hm₁.comp measurable_fst).aemeasurable, ?_⟩
    have e : W2.map (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => J₁.restrict (fun s => w.1 s)) =
        BouRabeeGwynne.realWienerLaw.map (fun f : C(ℝ≥0, ℝ) => J₁.restrict (fun s => f s)) := by
      conv_rhs => rw [← map_fst_W2]
      rw [Measure.map_map hm₁ measurable_fst]
      rfl
    rw [e]
    exact (hB.hasGaussianLaw J₁).isGaussian_map
  have hG₂ : HasGaussianLaw (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => J₂.restrict (fun s => w.2 s)) W2 := by
    refine ⟨(hm₂.comp measurable_snd).aemeasurable, ?_⟩
    have e : W2.map (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => J₂.restrict (fun s => w.2 s)) =
        BouRabeeGwynne.realWienerLaw.map (fun f : C(ℝ≥0, ℝ) => J₂.restrict (fun s => f s)) := by
      conv_rhs => rw [← map_snd_W2]
      rw [Measure.map_map hm₂ measurable_snd]
      rfl
    rw [e]
    exact (hB.hasGaussianLaw J₂).isGaussian_map
  have hind : IndepFun (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => J₁.restrict (fun s => w.1 s))
      (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => J₂.restrict (fun s => w.2 s)) W2 :=
    indepFun_prod hm₁ hm₂
  have hjoint := hind.hasGaussianLaw hG₁ hG₂
  -- the linear map onto the finite marginal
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
  have heq : (fun w : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => I.restrict (pairProc2 · w)) =
      L ∘ fun w => (J₁.restrict (fun s => w.1 s), J₂.restrict (fun s => w.2 s)) := by
    funext w i
    rcases i with ⟨s | s, hs⟩ <;> rfl
  rw [heq]
  exact hjoint.map L

private lemma memLp_pair (i : ℝ≥0 ⊕ ℝ≥0) : MemLp (pairProc2 i) 2 W2 :=
  (isGaussianProcess_pair.hasGaussianLaw_eval i).memLp_two

private lemma cov_pair_ll (a b : ℝ≥0) :
    cov[pairProc2 (Sum.inl a), pairProc2 (Sum.inl b); W2] = min a b := by
  have hB := BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal
  have := hB.covariance_fun_eval a b
  rw [← map_fst_W2, covariance_map (continuous_eval_const a).aestronglyMeasurable
    (continuous_eval_const b).aestronglyMeasurable measurable_fst.aemeasurable] at this
  exact this

private lemma cov_pair_rr (a b : ℝ≥0) :
    cov[pairProc2 (Sum.inr a), pairProc2 (Sum.inr b); W2] = min a b := by
  have hB := BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal
  have := hB.covariance_fun_eval a b
  rw [← map_snd_W2, covariance_map (continuous_eval_const a).aestronglyMeasurable
    (continuous_eval_const b).aestronglyMeasurable measurable_snd.aemeasurable] at this
  exact this

private lemma cov_pair_lr (a b : ℝ≥0) :
    cov[pairProc2 (Sum.inl a), pairProc2 (Sum.inr b); W2] = 0 := by
  have hev : ∀ s : ℝ≥0, Measurable fun f : C(ℝ≥0, ℝ) => f s := fun s =>
    (continuous_eval_const s).measurable
  have hind : IndepFun (pairProc2 (Sum.inl a)) (pairProc2 (Sum.inr b)) W2 :=
    indepFun_prod (hev a) (hev b)
  exact hind.covariance_eq_zero (memLp_pair _) (memLp_pair _)

private lemma integral_pair (i : ℝ≥0 ⊕ ℝ≥0) : ∫ w, pairProc2 i w ∂W2 = 0 := by
  have hB := BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal
  rcases i with a | a
  · have := hB.integral_eval a
    rw [← map_fst_W2, integral_map measurable_fst.aemeasurable
      (continuous_eval_const a).aestronglyMeasurable] at this
    exact this
  · have := hB.integral_eval a
    rw [← map_snd_W2, integral_map measurable_snd.aemeasurable
      (continuous_eval_const a).aestronglyMeasurable] at this
    exact this

lemma min_toNNReal_add (s t : ℝ) :
    ((min s.toNNReal t.toNNReal : ℝ≥0) : ℝ) + ((min (-s).toNNReal (-t).toNNReal : ℝ≥0) : ℝ) =
      (|s| + |t| - |s - t|) / 2 := by
  simp only [NNReal.coe_min, Real.coe_toNNReal']
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [max_eq_left hs, max_eq_left ht, max_eq_right (by linarith : -s ≤ 0),
      max_eq_right (by linarith : -t ≤ 0), abs_of_nonneg hs, abs_of_nonneg ht, min_self, add_zero]
    rcases le_total s t with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left hs, max_eq_right ht, max_eq_right (by linarith : -s ≤ 0),
      max_eq_left (by linarith : 0 ≤ -t), abs_of_nonneg hs, abs_of_nonpos ht,
      abs_of_nonneg (by linarith : 0 ≤ s - t), min_eq_right hs, min_eq_left (by linarith)]
    ring
  · rw [max_eq_right hs, max_eq_left ht, max_eq_left (by linarith : 0 ≤ -s),
      max_eq_right (by linarith : -t ≤ 0), abs_of_nonpos hs, abs_of_nonneg ht,
      abs_of_nonpos (by linarith : s - t ≤ 0), min_eq_left ht, min_eq_right (by linarith)]
    ring
  · rw [max_eq_right hs, max_eq_right ht, max_eq_left (by linarith : 0 ≤ -s),
      max_eq_left (by linarith : 0 ≤ -t), abs_of_nonpos hs, abs_of_nonpos ht, min_self, zero_add]
    rcases le_total s t with h | h
    · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring

/-- `twoSidedPath` under the product of two Wiener measures is a two-sided Brownian motion. -/
theorem isBMPath_twoSidedPath : IsBMPath twoSidedPath W2 := by
  classical
  -- the value at `t`, in terms of the pair process
  let f : ℝ → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun t w =>
    pairProc2 (Sum.inl t.toNNReal) w - pairProc2 (Sum.inl 0) w +
      (pairProc2 (Sum.inr (-t).toNNReal) w - pairProc2 (Sum.inr 0) w)
  have hf : ∀ t w, twoSidedPath w t = f t w := fun _ _ => rfl
  have hX := isGaussianProcess_pair
  have hG : IsGaussianProcess (fun (t : ℝ) w => twoSidedPath w t) W2 := by
    refine hX.of_isGaussianProcess fun t => ?_
    let J : Finset (ℝ≥0 ⊕ ℝ≥0) := {Sum.inl t.toNNReal, Sum.inl 0, Sum.inr (-t).toNNReal, Sum.inr 0}
    refine ⟨J, { toFun := fun x => x ⟨Sum.inl t.toNNReal, by simp [J]⟩ - x ⟨Sum.inl 0, by simp [J]⟩ +
        (x ⟨Sum.inr (-t).toNNReal, by simp [J]⟩ - x ⟨Sum.inr 0, by simp [J]⟩)
                 map_add' := fun x y => by simp only [Pi.add_apply]; ring
                 map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                 cont := by fun_prop }, fun w => rfl⟩
  have hLp := memLp_pair
  have hLp' : ∀ t, MemLp (fun w => twoSidedPath w t) 2 W2 := fun t =>
    (hG.hasGaussianLaw_eval t).memLp_two
  refine ⟨measurable_twoSidedPath, hG, fun t => ?_, ae_of_all _ fun w => ?_, fun s t => ?_⟩
  · simp only [hf, f]
    have I : ∀ i, Integrable (fun w => pairProc2 i w) W2 := fun i => (hLp i).integrable one_le_two
    have I2 : ∀ a b, Integrable (fun w => pairProc2 a w - pairProc2 b w) W2 := fun a b =>
      (I a).sub (I b)
    rw [integral_add (I2 _ _) (I2 _ _), integral_sub (I _) (I _), integral_sub (I _) (I _)]
    simp [integral_pair]
  · simp [twoSidedPath_apply]
  · -- a bilinear expansion
    have hzero : ∀ (i : ℝ≥0 ⊕ ℝ≥0), (i = Sum.inl 0 ∨ i = Sum.inr 0) → ∀ j,
        cov[pairProc2 i, pairProc2 j; W2] = 0 := by
      rintro i (rfl | rfl) (a | a)
      · rw [cov_pair_ll]; simp
      · exact cov_pair_lr _ _
      · rw [covariance_comm]; exact cov_pair_lr _ _
      · rw [cov_pair_rr]; simp
    have e : (fun w => twoSidedPath w s) = (pairProc2 (Sum.inl s.toNNReal) - pairProc2 (Sum.inl 0)) +
        (pairProc2 (Sum.inr (-s).toNNReal) - pairProc2 (Sum.inr 0)) := rfl
    have e' : (fun w => twoSidedPath w t) = (pairProc2 (Sum.inl t.toNNReal) - pairProc2 (Sum.inl 0)) +
        (pairProc2 (Sum.inr (-t).toNNReal) - pairProc2 (Sum.inr 0)) := rfl
    rw [e, e']
    rw [covariance_add_left ((hLp _).sub (hLp _)) ((hLp _).sub (hLp _))
      (((hLp _).sub (hLp _)).add ((hLp _).sub (hLp _))),
      covariance_add_right ((hLp _).sub (hLp _)) ((hLp _).sub (hLp _)) ((hLp _).sub (hLp _)),
      covariance_add_right ((hLp _).sub (hLp _)) ((hLp _).sub (hLp _)) ((hLp _).sub (hLp _))]
    simp only [covariance_sub_left (hLp _) (hLp _) ((hLp _).sub (hLp _)),
      covariance_sub_right (hLp _) (hLp _) (hLp _)]
    rw [hzero (Sum.inl 0) (Or.inl rfl), hzero (Sum.inl 0) (Or.inl rfl), hzero (Sum.inl 0) (Or.inl rfl),
      hzero (Sum.inl 0) (Or.inl rfl), hzero (Sum.inr 0) (Or.inr rfl), hzero (Sum.inr 0) (Or.inr rfl),
      hzero (Sum.inr 0) (Or.inr rfl), hzero (Sum.inr 0) (Or.inr rfl)]
    rw [covariance_comm (pairProc2 (Sum.inl s.toNNReal)) (pairProc2 (Sum.inl 0)),
      covariance_comm (pairProc2 (Sum.inr (-s).toNNReal)) (pairProc2 (Sum.inl 0)),
      covariance_comm (pairProc2 (Sum.inl s.toNNReal)) (pairProc2 (Sum.inr 0)),
      covariance_comm (pairProc2 (Sum.inr (-s).toNNReal)) (pairProc2 (Sum.inr 0)),
      hzero (Sum.inl 0) (Or.inl rfl), hzero (Sum.inl 0) (Or.inl rfl),
      hzero (Sum.inr 0) (Or.inr rfl), hzero (Sum.inr 0) (Or.inr rfl)]
    rw [cov_pair_ll, cov_pair_rr, cov_pair_lr]
    rw [covariance_comm (pairProc2 (Sum.inr (-s).toNNReal)) (pairProc2 (Sum.inl t.toNNReal)), cov_pair_lr]
    rw [← min_toNNReal_add s t]
    ring

/-- **Existence**: the canonical two-sided Brownian law. -/
theorem isBMPath_id : IsBMPath (id : C(ℝ, ℝ) → C(ℝ, ℝ)) twoSidedWienerLaw :=
  isBMPath_twoSidedPath.map_id

instance : IsProbabilityMeasure twoSidedWienerLaw := isBMPath_id.isProbabilityMeasure

end GMCTilings
