import ThickPoints.QdAdapted

/-!
# Step M4: isometries which depend on the past do not change the law of independent white noises

`hasLaw_sum_adapted` is the general form: any finite index set with an injective rank, a whole family of vectors at once, vectors instead of isometries.
`isIsonormal_adapted`: the process `h ↦ Σ_l ξ_l(T_{l,σ_l} h_l)` is isonormal on the Hilbert sum.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace ThickPoints.Qd

/-- A measurable choice from finitely many measurable functions is measurable. -/
theorem measurable_choice {Ω S β : Type*} [MeasurableSpace Ω] [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace β] {f : Ω → S → β} {σ : Ω → S}
    (hf : ∀ s, Measurable fun ω => f ω s) (hσ : Measurable σ) : Measurable fun ω => f ω (σ ω) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × S => f p.1 p.2) hf).comp (measurable_id.prodMk hσ)

/-- The characteristic function of a centered Gaussian variable. -/
theorem integral_cexp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {w : ℝ} (hw : 0 ≤ w) (h : HasLaw Y (gaussianReal 0 w.toNNReal) P) (t : ℝ) :
    ∫ ω, Complex.exp (t * Y ω * Complex.I) ∂P = Complex.exp ((-(w * t ^ 2 / 2) : ℝ) : ℂ) := by
  have h1 := charFun_gaussianReal (μ := 0) (v := w.toNNReal) t
  rw [← h.map_eq, charFun_apply_real, integral_map h.aemeasurable (by fun_prop)] at h1
  rw [h1]
  simp [Real.coe_toNNReal _ hw]

section Law

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)} [∀ l, IsProbabilityMeasure (P l)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {ξ : ∀ l, 𝓗 → Ω l → ℝ} (hξ : ∀ l, Isonormal (P l) (ξ l))
  {r : ι → ℕ} (hr : Function.Injective r)
  {S : Type*} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S] {σ : ι → (∀ l, Ω l) → S} (hσ : ∀ l, Measurable (σ l))
  (had : ∀ l ω ω', (∀ i, r i < r l → ω i = ω' i) → σ l ω = σ l ω')
include hξ hσ

omit [Fintype ι] [∀ l, IsProbabilityMeasure (P l)] in
theorem measurable_term (l : ι) (v : S → 𝓗) : Measurable fun ω : ∀ l, Ω l => ξ l (v (σ l ω)) (ω l) := by
  refine measurable_choice (f := fun (ω : ∀ l, Ω l) s => ξ l (v s) (ω l)) (fun s => ?_) (hσ l)
  exact ((hξ l).measurable (v s)).comp (measurable_pi_apply l)

include hr had

/-- **M4 for families of vectors.** The coordinates are ordered by the rank `r`; the vectors `v l s a` (`a` in a finite set `A`) are chosen by the state `s = σ_l(ω)`, which depends only on the coordinates of smaller rank. If the norm of the combination with
the coefficients `c` does not depend on the state, the combination of the `Σ_l ξ_l(v l σ_l a)` has the law `N(0, Σ_l w_l)`. -/
theorem hasLaw_sum_adapted {A : Type} [Fintype A] (c : A → ℝ) (v : ι → S → A → 𝓗) (w : ι → ℝ) (hw : ∀ l s, ‖∑ a, c a • v l s a‖ ^ 2 = w l) :
    HasLaw (fun ω => ∑ a, c a * ∑ l, ξ l (v l (σ l ω) a) (ω l)) (gaussianReal 0 (∑ l, w l).toNNReal) (Measure.pi P) := by
  classical
  let Y : ι → (∀ l, Ω l) → ℝ := fun l ω => ∑ a, c a * ξ l (v l (σ l ω) a) (ω l)
  have hYm : ∀ l, Measurable (Y l) := fun l => Finset.measurable_sum _ fun a _ => (measurable_term hξ hσ l fun s => v l s a).const_mul _
  have hsum : (fun ω => ∑ a, c a * ∑ l, ξ l (v l (σ l ω) a) (ω l)) = fun ω => ∑ l, Y l ω := by
    funext ω; simp only [Y, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum]
  have hm : Measurable fun ω => ∑ l, Y l ω := Finset.measurable_sum _ fun l _ => hYm l
  have hne : Nonempty (∀ l, Ω l) := (Measure.pi P).nonempty_of_neZero
  obtain ⟨ω₀⟩ := hne
  have hw0 : ∀ l, 0 ≤ w l := fun l => hw l (σ l ω₀) ▸ sq_nonneg _
  refine ⟨hm.aemeasurable, ?_⟩
  have : IsProbabilityMeasure ((Measure.pi P).map fun ω => ∑ l, Y l ω) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hid : HasLaw id (gaussianReal 0 (∑ l, w l).toNNReal) (gaussianReal 0 (∑ l, w l).toNNReal) := ⟨aemeasurable_id, Measure.map_id⟩
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_apply_real]
  refine Eq.trans ?_ (integral_cexp_of_hasLaw (Finset.sum_nonneg fun l _ => hw0 l) hid t).symm
  have h1 : ∀ ω, Complex.exp (t * (∑ l, Y l ω : ℝ) * Complex.I) = ∏ l, Complex.exp (t * Y l ω * Complex.I) := by
    intro ω; rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  simp only [h1]
  rw [integral_prod_adapted P r hr (fun l ω => Complex.exp (t * Y l ω * Complex.I)) (fun l => Complex.exp ((-(w l * t ^ 2 / 2) : ℝ) : ℂ)) 1 ?_ ?_ ?_ ?_ Finset.univ]
  · rw [← Complex.exp_sum, ← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  · intro l; have := hYm l; fun_prop
  · intro l ω
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  · intro l ω ω' h
    have h2 : σ l ω = σ l ω' := had l ω ω' fun i hi => h i hi.le
    simp only [Y, h2, h l le_rfl]
  · intro l ω
    have h2 : ∀ y, σ l (Function.update ω l y) = σ l ω := fun y => had l _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact lt_irrefl _ hi) _ _
    simp only [Y, h2, Function.update_self]
    refine integral_cexp_of_hasLaw (hw0 l) ?_ t
    rw [← hw l (σ l ω)]
    exact (hξ l).hasLaw (fun a => v l (σ l ω) a) c

/-- **M4 as a statement on processes.** `h ↦ Σ_l ξ_l(T_{l,σ_l} h_l)` is an isonormal process of the Hilbert sum of copies of `𝓗'`. -/
theorem isIsonormal_adapted {𝓗' : Type*} [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] (T : ι → S → 𝓗' →ₗᵢ[ℝ] 𝓗) :
    Isonormal (Measure.pi P) (fun (h : PiLp 2 fun _ : ι => 𝓗') ω => ∑ l, ξ l (T l (σ l ω) (h l)) (ω l)) where
  measurable h := Finset.measurable_sum _ fun l _ => measurable_term hξ hσ l fun s => T l s (h l)
  hasLaw {A} _ f c := by
    have h := hasLaw_sum_adapted hξ hr hσ had c (fun l s a => T l s (f a l)) (fun l => ‖∑ a, c a • f a l‖ ^ 2) fun l s => by
      rw [← (T l s).norm_map (∑ a, c a • f a l)]; simp only [map_sum, map_smul]
    have e : ‖∑ a, c a • f a‖ ^ 2 = ∑ l, ‖∑ a, c a • f a l‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 2
      simp
    rw [e]; exact h

/-- **M4 for every finite index set with a rank, in every universe.** -/
theorem hasLaw_isometries {𝓗' : Type*} [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] (T : ι → S → 𝓗' →ₗᵢ[ℝ] 𝓗) (h : ι → 𝓗') :
    HasLaw (fun ω => ∑ l, ξ l (T l (σ l ω) (h l)) (ω l)) (gaussianReal 0 (∑ l, ‖h l‖ ^ 2).toNNReal) (Measure.pi P) := by
  simpa using hasLaw_sum_adapted hξ hr hσ had (A := Unit) (fun _ => 1) (fun l s _ => T l s (h l)) (fun l => ‖h l‖ ^ 2) fun l s => by simp

end Law

/-- **M4.** -/
theorem main_M4 : StM4 := by
  intro E E' _ _ _ _ n Ω _ P _ ξ hξ Q _ _ _ σ T hσ had h
  exact hasLaw_isometries hξ (r := fun l : Fin n => l.1) Fin.val_injective hσ had T h

end ThickPoints.Qd
