import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import BouRabeeGwynne.LevyProkhorovMaps
import BouRabeeGwynne.PaperObjects

/-!
# Laplace transforms determine laws, and uniform convergence in the Lévy–Prokhorov distance

* `ext_of_forall_integral_eq_of_multiplicative`: a multiplicative point-separating family of bounded continuous
  functions determines finite Borel measures on a Polish space;
* `forall_eventually_levyProkhorovEDist_le_of_determining`: tightness and convergence of the integrals of a determining
  family give uniform convergence in the Lévy–Prokhorov distance;
* `measure_eq_of_integral_laplaceKernel_eq`: Paper Lemma 9.15 (Laplace transforms determine laws on `[-N,N]^d × [0,∞)`,
  stated on closed balls);
* `forall_eventually_levyProkhorovEDist_le_of_laplace`: Paper Lemma 9.16, for any index set;
  `tendsto_levyProkhorovEDist_of_laplace`: its one-point case.
-/

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

namespace ParameterizedWalk

section Abstract

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- A family of bounded continuous functions which is closed under products, contains `1` and separates points determines
finite Borel measures on a Polish space. This packages `MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish`
for the linear span of the family. -/
theorem ext_of_forall_integral_eq_of_multiplicative [PolishSpace S] {Λ : Type*} [AddMonoid Λ] (e : Λ → S →ᵇ ℝ)
    (he0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b) (hsep : ∀ x y : S, x ≠ y → ∃ a, e a x ≠ e a y)
    {P P' : Measure S} [IsFiniteMeasure P] [IsFiniteMeasure P'] (heq : ∀ a, ∫ x, e a x ∂P = ∫ x, e a x ∂P') :
    P = P' := by
  let M : Submonoid (S →ᵇ ℝ) :=
    { carrier := range e
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, hadd a b⟩
      one_mem' := ⟨0, he0⟩ }
  let A : StarSubalgebra ℝ (S →ᵇ ℝ) :=
    { Algebra.adjoin ℝ (M : Set (S →ᵇ ℝ)) with
      star_mem' := by
        intro f hf
        have : star f = f := by
          ext x
          simp
        rw [this]
        exact hf }
  have hspan : ∀ g ∈ A, g ∈ Submodule.span ℝ (M : Set (S →ᵇ ℝ)) := by
    intro g hg
    have hg' : g ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (M : Set (S →ᵇ ℝ))) := hg
    rw [Algebra.adjoin_eq_span] at hg'
    rwa [Submonoid.closure_eq] at hg'
  have hspanInt : ∀ g ∈ Submodule.span ℝ (M : Set (S →ᵇ ℝ)), ∫ x, g x ∂P = ∫ x, g x ∂P' := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, rfl⟩ := hf
      exact heq a
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable P) (g.integrable P), integral_add (f.integrable P') (g.integrable P'), hf, hg]
    | smul c f _ hf =>
      simp only [BoundedContinuousFunction.coe_smul]
      rw [integral_smul, integral_smul, hf]
  have hint : ∀ g ∈ A, ∫ x, (g : S → ℝ) x ∂P = ∫ x, (g : S → ℝ) x ∂P' := fun g hg => hspanInt g (hspan g hg)
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := A) ?_ hint
  rintro x y hxy
  obtain ⟨a, ha⟩ := hsep x y hxy
  refine ⟨e a, ⟨(toContinuousMapStarₐ ℝ) (e a), ⟨e a, ?_, rfl⟩, rfl⟩, ha⟩
  exact Algebra.subset_adjoin (⟨a, rfl⟩ : e a ∈ range e)

end Abstract

section AbstractMetric

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Uniform convergence from a determining family.** Tightness of all the measures involved and uniform convergence of
the integrals of a family of bounded continuous functions determining probability measures imply uniform convergence in
the Lévy–Prokhorov distance. (The proof of Paper Lemma 9.16.) -/
theorem forall_eventually_levyProkhorovEDist_le_of_determining [SecondCountableTopology S]
    {ι Λ : Type*} (Q : ℕ → ι → ProbabilityMeasure S) (Q' : ι → ProbabilityMeasure S)
    (htight : IsTightMeasureSet
      {m : Measure S | (∃ n α, m = (Q n α : Measure S)) ∨ ∃ α, m = (Q' α : Measure S)})
    (e : Λ → S →ᵇ ℝ)
    (hdet : ∀ P P' : ProbabilityMeasure S,
      (∀ a, ∫ x, e a x ∂(P : Measure S) = ∫ x, e a x ∂(P' : Measure S)) → P = P')
    (hconv : ∀ a, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ α,
      |∫ x, e a x ∂(Q n α : Measure S) - ∫ x, e a x ∂(Q' α : Measure S)| ≤ ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ α,
      levyProkhorovEDist (Q n α : Measure S) (Q' α : Measure S) ≤ ENNReal.ofReal η := by
  intro η hη
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  simp only [not_forall, not_le] at hφP
  choose α hα using hφP
  let T : Set (ProbabilityMeasure S) := {P | (∃ n a, P = Q n a) ∨ ∃ a, P = Q' a}
  have hT : IsCompact (closure T) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨P, (⟨n, a, rfl⟩ | ⟨a, rfl⟩), rfl⟩
    · exact Or.inl ⟨n, a, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  obtain ⟨ρ, -, ψ₁, hψ₁, hρ⟩ := hT.isSeqCompact (x := fun k => Q (φ k) (α k))
    (fun k => subset_closure (Or.inl ⟨_, _, rfl⟩))
  obtain ⟨ρ', -, ψ₂, hψ₂, hρ'⟩ := hT.isSeqCompact (x := fun k => Q' (α (ψ₁ k)))
    (fun k => subset_closure (Or.inr ⟨_, rfl⟩))
  have hρ₂ : Tendsto (fun k => Q (φ (ψ₁ (ψ₂ k))) (α (ψ₁ (ψ₂ k)))) atTop (𝓝 ρ) := hρ.comp hψ₂.tendsto_atTop
  have hsub : Tendsto (fun k => φ (ψ₁ (ψ₂ k))) atTop atTop :=
    hφ.tendsto_atTop.comp (hψ₁.tendsto_atTop.comp hψ₂.tendsto_atTop)
  have heq : ρ = ρ' := by
    refine hdet ρ ρ' fun a => ?_
    have h₁ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ₂) (e a)
    have h₂ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ') (e a)
    have h₃ : Tendsto (fun k => ∫ x, e a x ∂(Q (φ (ψ₁ (ψ₂ k))) (α (ψ₁ (ψ₂ k))) : Measure S)
        - ∫ x, e a x ∂(Q' (α (ψ₁ (ψ₂ k))) : Measure S)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have := (hconv a (ε / 2) (half_pos hε))
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hsub.eventually this)
      refine ⟨N, fun k hk => ?_⟩
      have := hN k hk (α (ψ₁ (ψ₂ k)))
      rw [Real.dist_eq, sub_zero]
      linarith
    have h₄ := tendsto_nhds_unique (h₁.sub h₂) h₃
    linarith
  subst heq
  have hLP : Continuous (LevyProkhorov.ofMeasure (α := ProbabilityMeasure S)) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure
  have hL₁ : Tendsto (fun k => edist (LevyProkhorov.ofMeasure (Q (φ (ψ₁ (ψ₂ k))) (α (ψ₁ (ψ₂ k)))))
      (LevyProkhorov.ofMeasure ρ)) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hLP.continuousAt.tendsto.comp hρ₂)
  have hL₂ : Tendsto (fun k => edist (LevyProkhorov.ofMeasure (Q' (α (ψ₁ (ψ₂ k)))))
      (LevyProkhorov.ofMeasure ρ)) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 (hLP.continuousAt.tendsto.comp hρ')
  have hsum := hL₁.add hL₂
  rw [add_zero] at hsum
  have hηpos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  obtain ⟨k, hk⟩ := (hsum.eventually (gt_mem_nhds hηpos)).exists
  have h := hα (ψ₁ (ψ₂ k))
  rw [LevyProkhorov.edist_probabilityMeasure_def, LevyProkhorov.edist_probabilityMeasure_def] at hk
  have htri := levyProkhorovEDist_triangle (Q (φ (ψ₁ (ψ₂ k))) (α (ψ₁ (ψ₂ k))) : Measure S) (ρ : Measure S)
    (Q' (α (ψ₁ (ψ₂ k))) : Measure S)
  rw [levyProkhorovEDist_comm (ρ : Measure S)] at htri
  exact absurd (h.trans_le (htri.trans hk.le)) (lt_irrefl _)

end AbstractMetric

section Concrete

open BouRabeeGwynne
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The Laplace kernel `e_λ(x,a) = exp(-(l·x + s a))` on `ℝ^d × [0,∞)`, `λ = (l,s)`. -/
noncomputable def laplaceKernel (l : Euc d) (s : ℝ≥0) (p : Euc d × ℝ≥0) : ℝ := Real.exp (-(⟪l, p.1⟫ + s * p.2))

lemma laplaceKernel_pos (l : Euc d) (s : ℝ≥0) (p : Euc d × ℝ≥0) : 0 < laplaceKernel l s p := Real.exp_pos _

lemma continuous_laplaceKernel (l : Euc d) (s : ℝ≥0) : Continuous (laplaceKernel l s) := by
  unfold laplaceKernel
  fun_prop

lemma laplaceKernel_le_of_norm_le {l : Euc d} {s : ℝ≥0} {N : ℝ} {p : Euc d × ℝ≥0} (hp : ‖p.1‖ ≤ N) :
    laplaceKernel l s p ≤ Real.exp (‖l‖ * N) := by
  refine Real.exp_le_exp.2 ?_
  have h₁ : -⟪l, p.1⟫ ≤ ‖l‖ * ‖p.1‖ := by
    have := abs_real_inner_le_norm l p.1
    linarith [neg_abs_le ⟪l, p.1⟫]
  have h₂ : ‖l‖ * ‖p.1‖ ≤ ‖l‖ * N := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have h₃ : 0 ≤ (s : ℝ) * (p.2 : ℝ) := by positivity
  linarith

/-- The closed subset `{|x| ≤ N} × [0,∞)` of `ℝ^d × [0,∞)`. -/
def ballTime (d : ℕ) (N : ℝ) : Set (Euc d × ℝ≥0) := {p | ‖p.1‖ ≤ N}

lemma isClosed_ballTime (N : ℝ) : IsClosed (ballTime d N) :=
  isClosed_le (by fun_prop) continuous_const

/-- The kernel as a bounded continuous function on `{|x| ≤ N} × [0,∞)`. -/
noncomputable def laplaceBCF (N : ℝ) (a : Euc d × ℝ≥0) : ballTime d N →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p : ballTime d N => laplaceKernel a.1 a.2 p)
    ((continuous_laplaceKernel a.1 a.2).comp continuous_subtype_val) (Real.exp (‖a.1‖ * N)) fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (laplaceKernel_pos _ _ _)]
      exact laplaceKernel_le_of_norm_le p.2

lemma laplaceBCF_apply (N : ℝ) (a : Euc d × ℝ≥0) (p : ballTime d N) :
    laplaceBCF N a p = laplaceKernel a.1 a.2 p := rfl

lemma laplaceBCF_zero (N : ℝ) : laplaceBCF (d := d) N 0 = 1 := by
  ext p
  simp [laplaceBCF_apply, laplaceKernel]

lemma laplaceBCF_add (N : ℝ) (a b : Euc d × ℝ≥0) :
    laplaceBCF N (a + b) = laplaceBCF N a * laplaceBCF N b := by
  ext p
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, laplaceBCF_apply, laplaceKernel, ← Real.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, inner_add_left, NNReal.coe_add]
  ring

lemma laplaceBCF_separates (N : ℝ) (p q : ballTime d N) (hpq : p ≠ q) : ∃ a, laplaceBCF N a p ≠ laplaceBCF N a q := by
  by_cases h : (p : Euc d × ℝ≥0).1 = (q : Euc d × ℝ≥0).1
  · refine ⟨(0, 1), ?_⟩
    have h₂ : (p : Euc d × ℝ≥0).2 ≠ (q : Euc d × ℝ≥0).2 := fun h₂ => hpq (Subtype.ext (Prod.ext h h₂))
    simp only [laplaceBCF_apply, laplaceKernel, inner_zero_left, NNReal.coe_one, zero_add, one_mul, ne_eq,
      Real.exp_eq_exp, neg_inj]
    exact fun h₃ => h₂ (NNReal.coe_injective h₃)
  · refine ⟨((p : Euc d × ℝ≥0).1 - (q : Euc d × ℝ≥0).1, 0), ?_⟩
    simp only [laplaceBCF_apply, laplaceKernel, NNReal.coe_zero, zero_mul, add_zero, ne_eq, Real.exp_eq_exp, neg_inj]
    intro h₃
    have h₄ : ⟪(p : Euc d × ℝ≥0).1 - (q : Euc d × ℝ≥0).1, (p : Euc d × ℝ≥0).1 - (q : Euc d × ℝ≥0).1⟫ = 0 := by
      rw [inner_sub_right, h₃, sub_self]
    exact h (sub_eq_zero.1 (inner_self_eq_zero.1 h₄))

/-- The restriction to the subtype, as a measure: the inverse of `Measure.map Subtype.val` on measures concentrated on
`ballTime d N`. -/
noncomputable def toBallTime (N : ℝ) (P : Measure (Euc d × ℝ≥0)) : Measure (ballTime d N) :=
  P.comap Subtype.val

lemma map_val_toBallTime {N : ℝ} {P : Measure (Euc d × ℝ≥0)} (hP : P (ballTime d N)ᶜ = 0) :
    (toBallTime N P).map Subtype.val = P := by
  rw [toBallTime, map_comap_subtype_coe (isClosed_ballTime N).measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hP)

lemma integral_toBallTime {N : ℝ} {P : Measure (Euc d × ℝ≥0)} (hP : P (ballTime d N)ᶜ = 0) (f : Euc d × ℝ≥0 → ℝ) :
    ∫ p, f p ∂(toBallTime N P) = ∫ p, f p ∂P := by
  conv_rhs => rw [← map_val_toBallTime hP]
  exact (MeasurableEmbedding.subtype_coe (isClosed_ballTime N).measurableSet).integral_map f |>.symm

instance isFiniteMeasure_toBallTime (N : ℝ) (P : Measure (Euc d × ℝ≥0)) [IsFiniteMeasure P] :
    IsFiniteMeasure (toBallTime N P) := by
  refine ⟨?_⟩
  rw [toBallTime, (MeasurableEmbedding.subtype_coe (isClosed_ballTime N).measurableSet).comap_apply]
  exact measure_lt_top _ _

/-- **Paper Lemma 9.15** (Laplace transforms determine laws): two finite measures on `ℝ^d × [0,∞)` concentrated on
`{|x| ≤ N} × [0,∞)` with the same integrals of `e^{-(l·x + s a)}` for all `(l,s) ∈ ℝ^d × [0,∞)` coincide. (The paper has
the box `[-N,N]^d`, contained in the ball of radius `N√d`.) -/
theorem measure_eq_of_integral_laplaceKernel_eq {N : ℝ} {P P' : Measure (Euc d × ℝ≥0)} [IsFiniteMeasure P]
    [IsFiniteMeasure P'] (hP : P (ballTime d N)ᶜ = 0) (hP' : P' (ballTime d N)ᶜ = 0)
    (heq : ∀ (l : Euc d) (s : ℝ≥0), ∫ p, laplaceKernel l s p ∂P = ∫ p, laplaceKernel l s p ∂P') : P = P' := by
  have : PolishSpace (ballTime d N) := (isClosed_ballTime N).polishSpace
  have h : toBallTime N P = toBallTime N P' := by
    refine ext_of_forall_integral_eq_of_multiplicative (laplaceBCF (d := d) N) (laplaceBCF_zero N) (laplaceBCF_add N)
      (laplaceBCF_separates N) fun a => ?_
    simp only [laplaceBCF_apply]
    rw [integral_toBallTime hP (laplaceKernel a.1 a.2), integral_toBallTime hP' (laplaceKernel a.1 a.2)]
    exact heq a.1 a.2
  rw [← map_val_toBallTime hP, ← map_val_toBallTime hP', h]

lemma isProbabilityMeasure_toBallTime {N : ℝ} {P : Measure (Euc d × ℝ≥0)} [IsProbabilityMeasure P]
    (hP : P (ballTime d N)ᶜ = 0) : IsProbabilityMeasure (toBallTime N P) := by
  refine ⟨?_⟩
  rw [toBallTime, (MeasurableEmbedding.subtype_coe (isClosed_ballTime N).measurableSet).comap_apply]
  simp only [image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  exact (prob_compl_eq_zero_iff (isClosed_ballTime N).measurableSet).1 hP

/-- **Paper Lemma 9.16** (uniform convergence in the Lévy–Prokhorov distance): if probability measures `ν n α`, `ν' α`
on `{|x| ≤ N} × [0,∞)` are tight (in the time coordinate; the space coordinate lives in a compact set) and their Laplace
transforms converge uniformly in `α`, then `d^Pr(ν n α, ν' α) → 0` uniformly in `α`. -/
theorem forall_eventually_levyProkhorovEDist_le_of_laplace {ι : Type*} {N : ℝ} (ν : ℕ → ι → Measure (Euc d × ℝ≥0))
    (ν' : ι → Measure (Euc d × ℝ≥0)) [∀ n α, IsProbabilityMeasure (ν n α)] [∀ α, IsProbabilityMeasure (ν' α)]
    (hν : ∀ n α, ν n α (ballTime d N)ᶜ = 0) (hν' : ∀ α, ν' α (ballTime d N)ᶜ = 0)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ α, (∀ n, ν n α {p | R < p.2} ≤ ε) ∧ ν' α {p | R < p.2} ≤ ε)
    (hconv : ∀ (l : Euc d) (s : ℝ≥0), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ α,
      |∫ p, laplaceKernel l s p ∂(ν n α) - ∫ p, laplaceKernel l s p ∂(ν' α)| ≤ ε) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ α, levyProkhorovEDist (ν n α) (ν' α) ≤ ENNReal.ofReal η := by
  have hemb := MeasurableEmbedding.subtype_coe (isClosed_ballTime (d := d) N).measurableSet
  have hps := fun n α => isProbabilityMeasure_toBallTime (hν n α)
  have hps' := fun α => isProbabilityMeasure_toBallTime (hν' α)
  let Q : ℕ → ι → ProbabilityMeasure (ballTime d N) := fun n α => ⟨toBallTime N (ν n α), hps n α⟩
  let Q' : ι → ProbabilityMeasure (ballTime d N) := fun α => ⟨toBallTime N (ν' α), hps' α⟩
  have hcompact : ∀ R : ℝ≥0, IsCompact {p : ballTime d N | (p : Euc d × ℝ≥0).2 ≤ R} := by
    intro R
    have hK : IsCompact (Metric.closedBall (0 : Euc d) N ×ˢ Iic R) :=
      (isCompact_closedBall _ _).prod (by rw [← Set.Icc_bot]; exact isCompact_Icc)
    refine ((isClosed_ballTime (d := d) N).isClosedEmbedding_subtypeVal.isCompact_preimage hK).of_isClosed_subset ?_ ?_
    · exact isClosed_le (by fun_prop) continuous_const
    · intro p hp
      exact ⟨by simpa using (show ‖(p : Euc d × ℝ≥0).1‖ ≤ N from p.2), hp⟩
  have hT : IsTightMeasureSet
      {m : Measure (ballTime d N) | (∃ n α, m = (Q n α : Measure _)) ∨ ∃ α, m = (Q' α : Measure _)} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨R, hR⟩ := htight ε hε
    refine ⟨_, hcompact R, ?_⟩
    have hcomap : ∀ P : Measure (Euc d × ℝ≥0), toBallTime N P {p | (p : Euc d × ℝ≥0).2 ≤ R}ᶜ ≤ P {p | R < p.2} := by
      intro P
      rw [toBallTime, hemb.comap_apply]
      refine measure_mono ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp' : ¬ (p : Euc d × ℝ≥0).2 ≤ R := hp
      exact not_le.1 hp'
    rintro _ (⟨n, α, rfl⟩ | ⟨α, rfl⟩)
    · exact (hcomap _).trans ((hR α).1 n)
    · exact (hcomap _).trans (hR α).2
  have : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ α,
      levyProkhorovEDist (Q n α : Measure (ballTime d N)) (Q' α : Measure _) ≤ ENNReal.ofReal η := by
    refine forall_eventually_levyProkhorovEDist_le_of_determining Q Q' hT (laplaceBCF (d := d) N) ?_ ?_
    · intro P P' h
      have : PolishSpace (ballTime d N) := (isClosed_ballTime N).polishSpace
      have hP := P.2
      have hP' := P'.2
      exact Subtype.ext (ext_of_forall_integral_eq_of_multiplicative (laplaceBCF (d := d) N) (laplaceBCF_zero N)
        (laplaceBCF_add N) (laplaceBCF_separates N) h)
    · intro a ε hε
      filter_upwards [hconv a.1 a.2 ε hε] with n hn α
      have h₁ := integral_toBallTime (hν n α) (laplaceKernel a.1 a.2)
      have h₂ := integral_toBallTime (hν' α) (laplaceKernel a.1 a.2)
      have := hn α
      rw [← h₁, ← h₂] at this
      exact this
  intro η hη
  filter_upwards [this η hη] with n hn α
  have hle := levyProkhorovEDist_map_le_of_lipschitz_one (X := ballTime d N) (Y := Euc d × ℝ≥0)
    (f := Subtype.val) (LipschitzWith.subtype_val _) measurable_subtype_coe (Q n α : Measure _) (Q' α : Measure _)
  have h₁ : (Q n α : Measure (ballTime d N)).map Subtype.val = ν n α := map_val_toBallTime (hν n α)
  have h₂ : (Q' α : Measure (ballTime d N)).map Subtype.val = ν' α := map_val_toBallTime (hν' α)
  rw [h₁, h₂] at hle
  exact hle.trans (hn α)

/-- The one-point case of Paper Lemma 9.16 (ruling W9, update 2), as used for the continuity of exit laws: tightness and
convergence of Laplace transforms imply convergence in the Lévy–Prokhorov distance. -/
theorem tendsto_levyProkhorovEDist_of_laplace {N : ℝ} (ν : ℕ → Measure (Euc d × ℝ≥0)) (ν' : Measure (Euc d × ℝ≥0))
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'] (hν : ∀ n, ν n (ballTime d N)ᶜ = 0)
    (hν' : ν' (ballTime d N)ᶜ = 0)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, (∀ n, ν n {p | R < p.2} ≤ ε) ∧ ν' {p | R < p.2} ≤ ε)
    (hconv : ∀ (l : Euc d) (s : ℝ≥0),
      Tendsto (fun n => ∫ p, laplaceKernel l s p ∂(ν n)) atTop (𝓝 (∫ p, laplaceKernel l s p ∂ν'))) :
    Tendsto (fun n => levyProkhorovEDist (ν n) ν') atTop (𝓝 0) := by
  have h := forall_eventually_levyProkhorovEDist_le_of_laplace (ι := Unit) (N := N) (fun n _ => ν n) (fun _ => ν')
    (fun n _ => hν n) (fun _ => hν') (fun ε hε => (htight ε hε).imp fun R hR _ => hR) (fun l s ε hε => by
      have := (Metric.tendsto_atTop.1 (hconv l s)) ε hε
      obtain ⟨M, hM⟩ := this
      filter_upwards [eventually_ge_atTop M] with n hn _
      exact (abs_sub_lt_iff.2 (abs_sub_lt_iff.1 (hM n hn))).le)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases htop : ε = ⊤
  · simp [htop]
  have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  filter_upwards [h ε.toReal hpos] with n hn
  rw [ENNReal.ofReal_toReal htop] at hn
  exact hn ()

end Concrete

end ParameterizedWalk
