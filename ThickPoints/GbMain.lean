import ThickPoints.GbLaw

/-!
# Step G2: the theorem
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace ThickPoints.Gb

/-- G2 on the explicit probability space, in every universe and for every real `A`: `Z` and the independent noise `g` are the two coordinates, `H = Σ Z_{k,j} F_{k,j}(σ) + R_σ g`,
and the reflection is `(Z, g) ↦ (flip_A Z, -g)`. -/
theorem decomposition {n : ℕ} {J X S : Type*} [Fintype J] [Fintype X] [DecidableEq X] [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (A : ℝ) (q : ℝ → S) (hq : Measurable q) (C : Matrix X X ℝ) (hC : C.IsSymm) (F : Fin n → J → (Fin n → J → S) → X → ℝ)
    (hF : ∀ k j s s', (∀ i, i < k → s i = s' i) → F k j s = F k j s')
    (hb : ∀ s (a : X → ℝ), ∑ k, ∑ j, (∑ x, a x * F k j s x) ^ 2 ≤ ∑ x, ∑ y, a x * a y * C x y) :
    ∃ H : (Fin n → J → ℝ) × (X → ℝ) → X → ℝ, Measurable H ∧
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1).prod (Measure.pi fun _ : X => gaussianReal 0 1)).map (fun p => WithLp.toLp 2 (H p)) =
        multivariateGaussian 0 C ∧
      MeasurePreserving (fun p : (Fin n → J → ℝ) × (X → ℝ) => ((fun k j => flip A (p.1 k j)), fun x => -p.2 x))
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1).prod (Measure.pi fun _ : X => gaussianReal 0 1))
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1).prod (Measure.pi fun _ : X => gaussianReal 0 1)) ∧
      ∀ p x, H ((fun k j => flip A (p.1 k j)), fun x => -p.2 x) x + H p x =
        2 * ∑ k, ∑ j, cut A (p.1 k j) * F k j (fun i l => q (cut A (p.1 i l))) x := by
  choose R hR using fun s => exists_root C hC (fun k j => F k j s) (hb s)
  have hu : Measurable fun z => q (cut A z) := hq.comp (measurable_cut A)
  have hCp : C.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hC
    · by_cases hS : Nonempty (Fin n → J → S)
      · obtain ⟨s⟩ := hS
        have h0 : 0 ≤ ∑ x, ∑ y, a x * a y * C x y := le_trans (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (hb s a)
        have e : star a ⬝ᵥ (C.mulVec a) = ∑ x, ∑ y, a x * a y * C x y := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [e]; exact h0
      · exact absurd ⟨fun _ _ => q 0⟩ hS
  refine ⟨vec (fun z => q (cut A z)) F R, measurable_vec hu F R, map_vec hu C hCp F hF R hR, ?_, fun p x => ?_⟩
  · have hneg : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩
    have h1 : MeasurePreserving (fun (z : Fin n → J → ℝ) k j => flip A (z k j)) (Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1)
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1) :=
      measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => measurePreserving_flip A
    have h2 : MeasurePreserving (fun (g : X → ℝ) x => -g x) (Measure.pi fun _ : X => gaussianReal 0 1) (Measure.pi fun _ : X => gaussianReal 0 1) :=
      measurePreserving_pi _ _ fun _ => hneg
    exact h1.prod h2
  · have hs : hist (fun z => q (cut A z)) (fun k j => flip A (p.1 k j)) = hist (fun z => q (cut A z)) p.1 := by
      funext k j; simp only [hist, cut_flip]
    have hs' : (fun i l => q (cut A (p.1 i l))) = hist (fun z => q (cut A z)) p.1 := rfl
    simp only [vec, hs, hs', neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [show ∀ a b c : ℝ, a + -b + (c + b) = a + c by intros; ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, flip_add]; ring

/-- **Step G2.** -/
theorem main_G2 : StG2 := by
  intro n J X S _ _ _ _ _ _ A q C F _ hq hC hF hb
  obtain ⟨H, hH, hlaw, hι, hsum⟩ := decomposition A q hq C hC F (fun k j s s' h => hF k j s s' h) hb
  refine ⟨_, inferInstance, _, Prod.fst, H, _, inferInstance, measurable_fst, hH, hι, ?_, hlaw, fun ω k j => cut_flip A _, hsum⟩
  exact Measure.fst_prod

/-- The joint law in G2 says that the `Z_{k,j}` are independent `N(0,1)`. -/
theorem indep_of_map {n : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Fin n → J → ℝ) (hZ : Measurable Z)
    (h : P.map Z = Measure.pi (fun _ => Measure.pi fun _ => gaussianReal 0 1)) :
    iIndepFun (fun k ω => Z ω k) P ∧ ∀ k, iIndepFun (fun j ω => Z ω k j) P ∧ ∀ j, P.map (fun ω => Z ω k j) = gaussianReal 0 1 := by
  have hk : ∀ k, Measurable fun ω => Z ω k := fun k => (measurable_pi_apply k).comp hZ
  have hkj : ∀ k j, Measurable fun ω => Z ω k j := fun k j => (measurable_pi_apply j).comp (hk k)
  have h1 : ∀ k, P.map (fun ω => Z ω k) = Measure.pi fun _ => gaussianReal 0 1 := by
    intro k
    rw [← (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : J => gaussianReal 0 1) k).map_eq, ← h, Measure.map_map (measurable_pi_apply k) hZ]
    rfl
  have h2 : ∀ k j, P.map (fun ω => Z ω k j) = gaussianReal 0 1 := by
    intro k j
    rw [← (measurePreserving_eval (fun _ : J => gaussianReal 0 1) j).map_eq, ← h1 k, Measure.map_map (measurable_pi_apply j) (hk k)]
    rfl
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map fun k => (hk k).aemeasurable).2 ?_, fun k => ⟨(iIndepFun_iff_map_fun_eq_pi_map fun j => (hkj k j).aemeasurable).2 ?_, h2 k⟩⟩
  · simp only [h1]; exact h
  · simp only [h2]; exact h1 k

end ThickPoints.Gb
