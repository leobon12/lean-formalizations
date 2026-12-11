import LBMHigherDim.GMC.Moments.GaussField

/-!
# Operations on centred Gaussian fields (blueprint L1, Lemma L1.15; L1B, Lemma L1B.2)

* `IsCGField.comp`: reparametrization `t ↦ X(f t)`;
* `IsCGField.const_mul`: `a X` has covariance `a² C`;
* `IsCGField.pi`: **independent juxtaposition** — on `(ι → Ω, ⊗ P)`, `Y ω' (k, u) = X (ω' k) u` is a centred Gaussian
  field on `ι × E` with covariance `[k = k'] C(u, u')` (the comparison fields with independent copies of Lemma L1B.2 and
  of the checkerboard decoupling in Thm L1.17).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {E : Type*} [MeasurableSpace E] {X : Ω → E → ℝ} {C : E → E → ℝ}

/-- A Gaussian law is preserved under precomposition with a measure-preserving map. -/
theorem hasGaussianLaw_comp_of_measurePreserving {Ω' F : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {Z : Ω → F}
    (hZ : HasGaussianLaw Z P) (hZm : Measurable Z) {e : Ω' → Ω} (he : MeasurePreserving e P' P) :
    HasGaussianLaw (Z ∘ e) P' where
  aemeasurable := (hZm.comp he.measurable).aemeasurable
  isGaussian_map := by
    rw [← Measure.map_map hZm he.measurable, he.map_eq]; exact hZ.isGaussian_map

namespace IsCGField

/-- Reparametrization. -/
theorem comp (hX : IsCGField P X C) {E' : Type*} [MeasurableSpace E'] {f : E' → E} (hf : Measurable f) :
    IsCGField P (fun ω t => X ω (f t)) (fun s t => C (f s) (f t)) where
  gaussian := hX.gaussian.comp_right f
  measurable := hX.measurable.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  centred t := hX.centred (f t)
  cov_eq s t := hX.cov_eq (f s) (f t)

/-- Scaling. -/
theorem const_mul (hX : IsCGField P X C) (a : ℝ) :
    IsCGField P (fun ω t => a * X ω t) (fun s t => a ^ 2 * C s t) where
  gaussian := by simpa [smul_eq_mul] using hX.gaussian.smul (fun _ => a)
  measurable := measurable_const.mul hX.measurable
  centred t := by rw [integral_const_mul, hX.centred, mul_zero]
  cov_eq s t := by
    rw [covariance_const_mul_left, covariance_const_mul_right, hX.cov_eq]; ring

/-- **Independent juxtaposition** of copies of a field over a finite index type. -/
theorem pi (hX : IsCGField P X C) {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] :
    IsCGField (Measure.pi fun _ : ι => P) (fun ω' (p : ι × E) => X (ω' p.1) p.2)
      (fun p p' => if p.1 = p'.1 then C p.2 p'.2 else 0) := by
  classical
  have hP := hX.isProbabilityMeasure
  have hpres : ∀ k : ι, MeasurePreserving (fun ω' : ι → Ω => ω' k) (Measure.pi fun _ : ι => P) P :=
    fun k => measurePreserving_eval (fun _ : ι => P) k
  have hmeasX : ∀ u, Measurable fun ω => X ω u := hX.measurable_eval
  -- the coordinates `ω' ↦ X (ω' k) u`
  have hint : ∀ k u, ∫ ω', X (ω' k) u ∂(Measure.pi fun _ : ι => P) = ∫ ω, X ω u ∂P := fun k u => by
    conv_rhs => rw [← (hpres k).map_eq]
    rw [integral_map (hpres k).measurable.aemeasurable (by rw [(hpres k).map_eq]; exact
      (hmeasX u).aestronglyMeasurable)]
  have hmemLp : ∀ k u, MemLp (fun ω' : ι → Ω => X (ω' k) u) 2 (Measure.pi fun _ : ι => P) := fun k u =>
    (hX.memLp_eval u).comp_measurePreserving (hpres k)
  refine ⟨⟨fun I => ?_⟩, ?_, ?_, ?_⟩
  · -- Gaussianity: a linear image of independent Gaussian blocks
    set J : Finset E := I.image Prod.snd
    let V : ι → (ι → Ω) → (J → ℝ) := fun k ω' u => X (ω' k) u
    have hVk : ∀ k, HasGaussianLaw (V k) (Measure.pi fun _ : ι => P) := fun k => by
      have h := hX.gaussian.hasGaussianLaw J
      exact hasGaussianLaw_comp_of_measurePreserving h (measurable_pi_iff.2 fun u => hmeasX u) (hpres k)
    have hindep : iIndepFun V (Measure.pi fun _ : ι => P) :=
      iIndepFun_pi (X := fun _ : ι => fun ω (u : J) => X ω u) fun k =>
        (measurable_pi_iff.2 fun (u : J) => hmeasX (u : E)).aemeasurable
    have hV := hindep.hasGaussianLaw hVk
    let L : (ι → (J → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun v p := v p.1.1 ⟨p.1.2, Finset.mem_image_of_mem Prod.snd p.2⟩
        map_add' v w := by ext; simp
        map_smul' m v := by ext; simp }
    exact hV.map L
  · -- joint measurability: a finite sum over `ι`
    have : (Function.uncurry fun ω' (p : ι × E) => X (ω' p.1) p.2) =
        fun q : (ι → Ω) × (ι × E) => ∑ k, (if q.2.1 = k then X (q.1 k) q.2.2 else 0) := by
      funext q
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      rfl
    rw [this]
    refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_eq_fun measurable_snd.fst measurable_const
    · exact hX.measurable.comp (show Measurable fun q : (ι → Ω) × (ι × E) => (q.1 k, q.2.2) from
        ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd.snd)
  · intro p; rw [hint, hX.centred]
  · intro p p'
    by_cases hk : p.1 = p'.1
    · simp only [hk, ↓reduceIte]
      obtain ⟨k, u⟩ := p
      obtain ⟨k', u'⟩ := p'
      simp only at hk ⊢
      subst hk
      have hc := covariance_map (X := fun ω => X ω u) (Y := fun ω => X ω u')
        (μ := Measure.pi fun _ : ι => P) (Z := fun ω' => ω' k)
        (by rw [(hpres k).map_eq]; exact (hmeasX u).aestronglyMeasurable)
        (by rw [(hpres k).map_eq]; exact (hmeasX u').aestronglyMeasurable) (hpres k).measurable.aemeasurable
      rw [(hpres k).map_eq] at hc
      rw [← hX.cov_eq, hc]
      rfl
    · simp only [hk, ↓reduceIte]
      have hind := (iIndepFun_pi (μ := fun _ : ι => P) (X := fun _ : ι => fun ω => (X ω p.2, X ω p'.2))
        fun k => ((hmeasX _).prodMk (hmeasX _)).aemeasurable).indepFun hk
      have h2 : IndepFun (fun ω' : ι → Ω => X (ω' p.1) p.2) (fun ω' : ι → Ω => X (ω' p'.1) p'.2)
          (Measure.pi fun _ : ι => P) :=
        hind.comp measurable_fst measurable_snd
      exact h2.covariance_eq_zero (hmemLp _ _) (hmemLp _ _)

end IsCGField

end LBMHigherDim
