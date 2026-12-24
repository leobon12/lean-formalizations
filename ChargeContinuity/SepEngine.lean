import HigherDimLQGMetric.ShellDec.CountableHolder
import LQGMetric.Field.MarkovGauss

/-!
# Gaussian blocks which are nearly orthogonal (the second half of the proof of Lemma 1.2)

`Y : T → Ω → ℝ` is a centered Gaussian process, `B i ⊆ T` are finitely many blocks. `SepBlocks x B K` says for the vectors `x t` of a Hilbert space (below `x t = Y t` in `L²`): the covariance is at most `K` times its block diagonal,
`‖∑ v i‖² ≤ K ∑ ‖v i‖²` for `v i` in the span of the block `i`.

`block_holder`: then `E ∏ F i ≤ ∏ (E (F i)^K)^{1/K}` for `F i` with values in `[0,1]` which are measurable for the block `i`. The blocks may be uncountable.
The finite-dimensional inequality (semigroup argument) is `HigherDimLQGMetric.Gauss.gaussianHolder_prob`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

namespace ChargeContinuity.Sep

/-- The covariance of the family `x` is at most `K` times its diagonal for the blocks `B i`. -/
def SepBlocks {H T ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] (x : T → H) (B : ι → Set T) (K : ℝ) : Prop :=
  ∀ v : ι → H, (∀ i, v i ∈ Submodule.span ℝ (x '' B i)) → ‖∑ i, v i‖ ^ 2 ≤ K * ∑ i, ‖v i‖ ^ 2

section Countable
variable {Ω T : Type*}

/-- the `σ`-algebra of a sequence -/
@[reducible] def seqSigma (Z : ℕ → Ω → ℝ) : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (k : ℕ) => Z k ω) MeasurableSpace.pi

theorem measurable_seqSigma (Z : ℕ → Ω → ℝ) (k : ℕ) : Measurable[seqSigma Z] (Z k) := by
  have h : Measurable[seqSigma Z] (fun ω (k : ℕ) => Z k ω) := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply k).comp h

theorem seqSigma_le {Z : ℕ → Ω → ℝ} {m : MeasurableSpace Ω} (h : ∀ k, Measurable[m] (Z k)) : seqSigma Z ≤ m := by
  apply Measurable.comap_le
  exact (@measurable_pi_iff _ _ _ m _ _).2 h

/-- `Z` consists of elements of the block `B` and of zeros. -/
def SeqIn (Y : T → Ω → ℝ) (B : Set T) (Z : ℕ → Ω → ℝ) : Prop := ∀ k, Z k = 0 ∨ ∃ t ∈ B, Z k = Y t

theorem exists_join {Y : T → Ω → ℝ} {B : Set T} (Z : ℕ → ℕ → Ω → ℝ) (hZ : ∀ n, SeqIn Y B (Z n)) :
    ∃ Z', SeqIn Y B Z' ∧ ∀ n, seqSigma (Z n) ≤ seqSigma Z' := by
  refine ⟨fun k => Z k.unpair.1 k.unpair.2, fun k => hZ _ _, fun n => seqSigma_le fun k => ?_⟩
  have h := measurable_seqSigma (fun k => Z k.unpair.1 k.unpair.2) (Nat.pair n k)
  simpa only [Nat.unpair_pair] using h

/-- An event of the block `B` depends on countably many elements only. -/
theorem exists_seq_set {Y : T → Ω → ℝ} {B : Set T} {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (t : B) => Y t ω) MeasurableSpace.pi] A) : ∃ Z, SeqIn Y B Z ∧ MeasurableSet[seqSigma Z] A := by
  have e : MeasurableSpace.comap (fun ω (t : B) => Y t ω) MeasurableSpace.pi = ⨆ t : B, MeasurableSpace.comap (Y t) inferInstance := by
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  rw [e, MeasurableSpace.measurableSet_iSup] at hA
  induction hA with
  | basic A hA =>
    obtain ⟨t, ht⟩ := hA
    refine ⟨fun _ => Y t, fun _ => Or.inr ⟨t, t.2, rfl⟩, ?_⟩
    exact (Measurable.comap_le (measurable_seqSigma (fun _ => Y t) 0)) A ht
  | empty => exact ⟨fun _ => 0, fun _ => Or.inl rfl, @MeasurableSet.empty _ (seqSigma _)⟩
  | compl A _ ih =>
    obtain ⟨Z, h1, h2⟩ := ih
    exact ⟨Z, h1, @MeasurableSet.compl _ _ (seqSigma Z) h2⟩
  | iUnion A _ ih =>
    choose Z h1 h2 using ih
    obtain ⟨Z', h3, h4⟩ := exists_join Z h1
    exact ⟨Z', h3, @MeasurableSet.iUnion _ _ (seqSigma Z') _ _ fun n => h4 n _ (h2 n)⟩

/-- A function of the block `B` depends on countably many elements only. -/
theorem exists_seq_fun {Y : T → Ω → ℝ} {B : Set T} {F : Ω → ℝ}
    (hF : Measurable[MeasurableSpace.comap (fun ω (t : B) => Y t ω) MeasurableSpace.pi] F) : ∃ Z, SeqIn Y B Z ∧ Measurable[seqSigma Z] F := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have h : ∀ n, ∃ Z, SeqIn Y B Z ∧ MeasurableSet[seqSigma Z] (F ⁻¹' Set.Iio (q n : ℝ)) := fun n => exists_seq_set (hF measurableSet_Iio)
  choose Z h1 h2 using h
  obtain ⟨Z', h3, h4⟩ := exists_join Z h1
  refine ⟨Z', h3, ?_⟩
  have e : Real.measurableSpace = MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iio (a : ℝ)}) :=
    BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat
  rw [e]
  refine @measurable_generateFrom _ _ (seqSigma Z') _ _ fun s hs => ?_
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨r, rfl⟩ := hs
  obtain ⟨n, rfl⟩ := hq r
  exact h4 n _ (h2 n)

end Countable

section Holder
open HigherDimLQGMetric LQGMetric.MarkovGauss
variable {Ω T ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]

/-- **The inequality for Gaussian blocks**, functions with values in `[0,1]`. -/
theorem block_holder {Y : T → Ω → ℝ} (hY : IsGaussianProcess Y P) (hYc : ∀ t, ∫ ω, Y t ω ∂P = 0) (hYm : ∀ t, Measurable (Y t)) (hY2 : ∀ t, MemLp (Y t) 2 P)
    {B : ι → Set T} {K : ℝ} (hK : 1 ≤ K) (hB : SepBlocks (fun t => (hY2 t).toLp (Y t)) B K)
    {F : ι → Ω → ℝ} (hF : ∀ i, Measurable[MeasurableSpace.comap (fun ω (t : B i) => Y t ω) MeasurableSpace.pi] (F i))
    (hF0 : ∀ i ω, 0 ≤ F i ω) (hF1 : ∀ i ω, F i ω ≤ 1) :
    ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ K ∂P) ^ K⁻¹ := by
  classical
  choose Z hZ hZF using fun i => exists_seq_fun (hF i)
  have hZm : ∀ i k, Measurable (Z i k) := by
    intro i k
    rcases hZ i k with h | ⟨t, -, h⟩ <;> rw [h]
    · exact measurable_const
    · exact hYm t
  have hZ2 : ∀ i k, MemLp (Z i k) 2 P := by
    intro i k
    rcases hZ i k with h | ⟨t, -, h⟩ <;> rw [h]
    · exact MemLp.zero
    · exact hY2 t
  let X : ι → ℕ → Lp ℝ 2 P := fun i k => (hZ2 i k).toLp (Z i k)
  have hXs : ∀ i k, X i k ∈ Submodule.span ℝ ((fun t => (hY2 t).toLp (Y t)) '' B i) := by
    intro i k
    rcases hZ i k with h | ⟨t, ht, h⟩
    · have : X i k = 0 := by
        simp only [X, h]
        exact MemLp.toLp_zero _
      rw [this]; exact Submodule.zero_mem _
    · have : X i k = (hY2 t).toLp (Y t) := by simp only [X, h]
      rw [this]; exact Submodule.subset_span ⟨t, ht, rfl⟩
  choose g hgm hgb hlim using fun i => shellBounded_martingale_factor (P := P) (Z i) (hZm i) (F i) (hZF i) (hF0 i) (hF1 i)
  let G : ℕ → ι → Ω → ℝ := fun m i ω => g i m fun k : Fin m => Z i k ω
  refine shellHolder_ae_limit hK G F (fun m i => (hgm i m).comp (measurable_pi_iff.2 fun k => hZm i k)) (fun m i ω => (hgb i m _).1) (fun m i ω => (hgb i m _).2) hlim fun m => ?_
  -- an orthonormal basis of the first `m` vectors of each block
  let dim : ι → ℕ := fun i => Module.finrank ℝ (shellFiniteSpan (X i) m)
  let E : (i : ι) → Fin (dim i) → Lp ℝ 2 P := fun i j => shellBasisVec (X i) m j
  have hEs : ∀ i j, E i j ∈ Submodule.span ℝ ((fun t => (hY2 t).toLp (Y t)) '' B i) := by
    intro i j
    have hle : shellFiniteSpan (X i) m ≤ Submodule.span ℝ ((fun t => (hY2 t).toLp (Y t)) '' B i) := by
      apply Submodule.span_le.2
      rintro _ ⟨k, rfl⟩
      exact hXs i k
    exact hle (shellFiniteBasis (X i) m j).property
  have hEo : ∀ i, Orthonormal ℝ (E i) := fun i => shellBasisVec_orthonormal (X i) m
  have hEg : ∀ i j, E i j ∈ gaussSpace Y hY2 := by
    intro i j
    refine Submodule.le_topologicalClosure _ (Submodule.span_mono ?_ (hEs i j))
    rintro _ ⟨t, -, rfl⟩
    exact ⟨t, rfl⟩
  have hgauss : IsGaussianProcess (fun p : (Σ i, Fin (dim i)) => (E p.1 p.2 : Ω → ℝ)) P :=
    isGaussianProcess_of_mem_gaussSpace hY hYc hY2 (fun p : (Σ i, Fin (dim i)) => E p.1 p.2) fun p => hEg p.1 p.2
  have hcent : ∀ i j, ∫ ω, (E i j : Ω → ℝ) ω ∂P = 0 := fun i j => (isCGauss_of_mem_gaussSpace hY hYc hY2 (hEg i j)).2
  have horth : ∀ i (k l : Fin (dim i)), ∫ ω, (E i k : Ω → ℝ) ω * (E i l : Ω → ℝ) ω ∂P = if k = l then 1 else 0 := by
    intro i k l
    have hi := orthonormal_iff_ite.1 (hEo i) k l
    rw [MeasureTheory.L2.inner_def] at hi
    simpa [mul_comm] using hi
  have hT : ∀ w : (i : ι) → Fin (dim i) → ℝ, ∫ ω, (∑ i, ∑ k, w i k * (E i k : Ω → ℝ) ω) ^ 2 ∂P ≤ K * ∑ i, ∑ k, w i k ^ 2 := by
    intro w
    let v : ι → Lp ℝ 2 P := fun i => ∑ k, w i k • E i k
    have hv : ∀ i, (v i : Ω → ℝ) =ᵐ[P] fun ω => ∑ k, w i k * (E i k : Ω → ℝ) ω := by
      intro i
      have ha := (Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (dim i))) fun k => w i k • E i k).trans <|
        eventuallyEq_sum fun k _ => Lp.coeFn_smul (w i k) (E i k)
      filter_upwards [ha] with ω hω
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hω
    have hs : ((∑ i, v i : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => ∑ i, ∑ k, w i k * (E i k : Ω → ℝ) ω := by
      have ha := (Lp.coeFn_finsetSum (Finset.univ : Finset ι) v).trans <| eventuallyEq_sum fun i _ => hv i
      filter_upwards [ha] with ω hω
      simpa [Finset.sum_apply] using hω
    have hn : ∀ i, ‖v i‖ ^ 2 = ∑ k, w i k ^ 2 := by
      intro i
      rw [← real_inner_self_eq_norm_sq]
      simp only [v]
      rw [(hEo i).inner_sum]
      simp [sq]
    calc
      _ = ∫ ω, ((∑ i, v i : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2 ∂P := integral_congr_ae (hs.fun_comp fun t => t ^ 2).symm
      _ = ‖∑ i, v i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        congr 1
        funext ω
        simp [Real.norm_eq_abs, sq_abs]
      _ ≤ K * ∑ i, ‖v i‖ ^ 2 := hB v fun i => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hEs i k)
      _ = _ := by simp only [hn]
  let f : (i : ι) → (Fin (dim i) → ℝ) → ℝ := fun i u => g i m fun k => ∑ j, shellBasisCoeff (X i) m k j * u j
  have hfm : ∀ i, Measurable (f i) := fun i =>
    (hgm i m).comp (measurable_pi_iff.2 fun k => Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j))
  have hmain := Gauss.gaussianHolder_prob (fun i k ω => (E i k : Ω → ℝ) ω) hgauss hcent horth hK hT f hfm (fun i u => (hgb i m _).1) (fun i u => (hgb i m _).2)
  have hae : ∀ i, (fun ω => f i fun j => (E i j : Ω → ℝ) ω) =ᵐ[P] G m i := by
    intro i
    have h1 : ∀ᵐ ω ∂P, ∀ k : Fin m, (X i k : Ω → ℝ) ω = ∑ j, shellBasisCoeff (X i) m k j * (E i j : Ω → ℝ) ω :=
      ae_all_iff.2 fun k => shellFiniteBasis_expand_ae (X i) m k
    have h2 : ∀ᵐ ω ∂P, ∀ k : Fin m, (X i k : Ω → ℝ) ω = Z i k ω := ae_all_iff.2 fun k => (hZ2 i k).coeFn_toLp
    filter_upwards [h1, h2] with ω h1 h2
    change g i m _ = g i m _
    congr 1
    funext k
    rw [← h1 k, h2 k]
  have hl : ∫ ω, ∏ i, f i (fun k => (E i k : Ω → ℝ) ω) ∂P = ∫ ω, ∏ i, G m i ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.2 hae] with ω hω
    exact Finset.prod_congr rfl fun i _ => hω i
  have hr : ∀ i, ∫ ω, f i (fun k => (E i k : Ω → ℝ) ω) ^ K ∂P = ∫ ω, G m i ω ^ K ∂P := by
    intro i
    apply integral_congr_ae
    filter_upwards [hae i] with ω hω
    exact congrArg (fun x : ℝ => x ^ K) hω
  simp only [hl, hr] at hmain
  exact hmain

end Holder

end ChargeContinuity.Sep
