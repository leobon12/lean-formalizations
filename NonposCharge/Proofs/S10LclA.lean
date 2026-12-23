import NonposCharge.Proofs.S10CanB
import NonposCharge.Proofs.S02Ind
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Proposition 10.5 (`prop:canonsystem`), (S4), first part: independence passes to limit laws

`iIndepFun_limit`: let `(W,X_n) → ν` in law, let `E_i` be pairwise disjoint sets, and let `u_{i,k}(X_n)` be functions of `W|_{E_i}` for large `n`, for continuous functions `u_{i,k}`. Then under `ν` the
families `(W|_{E_i}, (u_{i,k}(X))_k)` are independent. `iIndep_transfer` transfers independence to an image law under a map which is only almost everywhere measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Lcl
open S10Lim

/-- Finite measures on a finite product are equal if the integrals of all products of bounded continuous functions are. -/
theorem pi_ext {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, HasOuterApproxClosed (Y i)] {μ ν : Measure (∀ i, Y i)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ∀ i, Y i →ᵇ ℝ, ∫ x, ∏ i, f i (x i) ∂μ = ∫ x, ∏ i, f i (x i) ∂ν) : μ = ν := by
  have hm : Measurable fun x : ∀ i, Y i => (x, ()) := measurable_id.prodMk measurable_const
  have h1 : μ.map (fun x => (x, ())) = ν.map fun x => (x, ()) := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g => ?_
    have hF : Measurable fun p : (∀ i, Y i) × Unit => (∏ i, f i (p.1 i)) * g p.2 := by
      refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_) (g.continuous.measurable.comp measurable_snd)
      exact (f i).continuous.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
    rw [integral_map hm.aemeasurable hF.aestronglyMeasurable, integral_map hm.aemeasurable hF.aestronglyMeasurable]
    exact (integral_mul_const (g ()) _).trans ((congrArg (· * g ()) (h f)).trans (integral_mul_const (g ()) _).symm)
  have h2 := congrArg (Measure.map Prod.fst) h1
  rw [Measure.map_map measurable_fst hm, Measure.map_map measurable_fst hm] at h2
  simpa [Function.comp_def] using h2

section Limit

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(W|_E, (u_k(x))_k)` -/
def vec {X : Type*} [TopologicalSpace X] (E : Set (ℝ × Space d)) {κ : Type*} (u : κ → C(X, ℝ)) (p : Noise d × X) : supportedNoiseVectors E ⊕ κ → ℝ :=
  Sum.elim (fun v => p.1 v) fun k => u k p.2

theorem iIndepFun_limit {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (S : Setup K P) {f : ℕ → Ω → X}
    (hf : ∀ n, Measurable (f n)) {ν : NoiseLaw d X} (hlim : Tendsto (fun n => S.lawWith (f n)) atTop (𝓝 ν)) {ι : Type*}
    {E : ι → Set (ℝ × Space d)} (hE : Pairwise fun i j => Disjoint (E i) (E j)) {κ : ι → Type*} (u : ∀ i, κ i → C(X, ℝ))
    (hu : ∀ i k, ∀ᶠ n in atTop, Measurable[noiseBlockSigma P S.W (E i)] fun ω => u i k (f n ω)) :
    iIndepFun (fun i p => vec (E i) (u i) p) ν.toMeasure := by
  classical
  have := S.isProbabilityMeasure
  have hνP : IsProbabilityMeasure ν.toMeasure := isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith (hf n).aemeasurable) hlim
  have hvm : ∀ i j, Measurable fun p : Noise d × X => vec (E i) (u i) p j := fun i j => by
    rcases j with v | k
    · exact (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
    · exact (u i k).continuous.measurable.comp measurable_snd
  refine iIndepFun.iIndepFun_process (X := fun i j p => vec (E i) (u i) p j) hvm fun I J => ?_
  have hZ : ∀ i : I, Measurable fun (p : Noise d × X) (j : J i) => vec (E i) (u i) p j := fun i => measurable_pi_iff.2 fun j => hvm i j
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hZ i).aemeasurable]
  have hprob : ∀ i : I, IsProbabilityMeasure (ν.toMeasure.map fun (p : Noise d × X) (j : J i) => vec (E i) (u i) p j) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hZ i).aemeasurable).2 inferInstance
  have hZ' : Measurable fun (p : Noise d × X) (i : I) (j : J i) => vec (E i) (u i) p j := measurable_pi_iff.2 hZ
  refine pi_ext fun F => ?_
  have hFm : Measurable fun x : ∀ i : I, J i → ℝ => ∏ i, F i (x i) :=
    Finset.measurable_prod _ fun i _ => (F i).continuous.measurable.comp (measurable_pi_apply i)
  rw [integral_map hZ'.aemeasurable hFm.aestronglyMeasurable, integral_fintype_prod_eq_prod]
  have e1 : ∀ i : I, ∫ x, F i x ∂(ν.toMeasure.map fun (p : Noise d × X) (j : J i) => vec (E i) (u i) p j) =
      ∫ p, F i (fun j => vec (E i) (u i) p j) ∂ν.toMeasure := fun i =>
    integral_map (hZ i).aemeasurable (F i).continuous.measurable.aestronglyMeasurable
  simp only [e1]
  -- convergence of the integrals of products
  let W' : Ω → ℕ → Noise d × X := fun ω n => (fun v => S.W v ω, f n ω)
  have hWm : ∀ n, Measurable fun ω => W' ω n := fun n => (measurable_noise S).prodMk (hf n)
  let A := Σ i : I, J i
  let e := Fintype.equivFin A
  let c : A → WhiteNoiseIndex d := fun a => Sum.elim (fun v : supportedNoiseVectors (E a.1) => (v : WhiteNoiseIndex d)) (fun _ => 0) a.2.1
  let val : (Fin (Fintype.card A) → ℝ) × X → ∀ i : I, J i → ℝ := fun q i j => Sum.elim (fun _ => q.1 (e ⟨i, j⟩)) (fun k => u i k q.2) j.1
  have hval : Continuous val := continuous_pi fun i => continuous_pi fun j => by
    obtain ⟨j, hj⟩ := j
    rcases j with v | k
    · exact (continuous_apply (e ⟨i, ⟨Sum.inl v, hj⟩⟩)).comp continuous_fst
    · exact (u i k).continuous.comp continuous_snd
  have hvec : ∀ (p : Noise d × X) (i : I) (j : J i), val (fun a => p.1 (c (e.symm a)), p.2) i j = vec (E i) (u i) p j := fun p i j => by
    obtain ⟨j, hj⟩ := j
    rcases j with v | k
    · change p.1 (c (e.symm (e ⟨i, ⟨Sum.inl v, hj⟩⟩))) = p.1 v
      rw [Equiv.symm_apply_apply]; rfl
    · rfl
  have key : ∀ G : ∀ i : I, (J i → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ ω, ∏ i, G i (fun j => vec (E i) (u i) (W' ω n) j) ∂P) atTop
      (𝓝 (∫ p, ∏ i, G i (fun j => vec (E i) (u i) p j) ∂ν.toMeasure)) := fun G => by
    let Φ : (Fin (Fintype.card A) → ℝ) × X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun q => ∏ i, G i (val q i))
      (continuous_finsetProd _ fun i _ => (G i).continuous.comp ((continuous_apply i).comp hval)) (∏ i, ‖G i‖) fun q => by
        rw [norm_prod]
        gcongr with i
        exact (G i).norm_coe_le_norm _
    have h1 := noiseLaw_tendsto_iff.1 hlim _ (fun a => c (e.symm a)) Φ
    have e2 : ∀ p : Noise d × X, Φ (fun a => p.1 (c (e.symm a)), p.2) = ∏ i, G i (fun j => vec (E i) (u i) p j) := fun p =>
      Finset.prod_congr rfl fun i _ => congrArg (G i) (funext fun j => hvec p i j)
    simp only [e2] at h1
    refine h1.congr fun n => ?_
    exact integral_map (hWm n).aemeasurable (Finset.measurable_prod _ fun i _ => (G i).continuous.measurable.comp (hZ i)).aestronglyMeasurable
  have hone : ∀ i₀ : I, Tendsto (fun n => ∫ ω, F i₀ (fun j => vec (E i₀) (u i₀) (W' ω n) j) ∂P) atTop
      (𝓝 (∫ p, F i₀ (fun j => vec (E i₀) (u i₀) p j) ∂ν.toMeasure)) := fun i₀ => by
    have h1 := key fun i => if i = i₀ then F i else 1
    have e3 : ∀ p : Noise d × X, ∏ i : I, (if i = i₀ then F i else 1 : (J i → ℝ) →ᵇ ℝ) (fun j => vec (E i) (u i) p j) =
        F i₀ (fun j => vec (E i₀) (u i₀) p j) := fun p => by
      rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [ite_eq_right hi]; rfl) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    simp only [e3] at h1
    exact h1
  -- independence before the limit
  have hind := iIndep_noiseBlockSigma S.whiteNoise (fun i : I => E i) fun i j hij => hE fun h => hij (Subtype.ext h)
  have hev : ∀ᶠ n in atTop, ∀ a : A, Measurable[noiseBlockSigma P S.W (E a.1)] fun ω => vec (E a.1) (u a.1) (W' ω n) a.2 :=
    eventually_all.2 fun a => by
      obtain ⟨i, ⟨j, hj⟩⟩ := a
      rcases j with v | k
      · refine Eventually.of_forall fun n => ?_
        exact measurable_noiseBlockSigma (S.whiteNoise.measurable _) v.2 (ae_eq_refl _)
      · exact hu i k
  refine tendsto_nhds_unique (key F) ((tendsto_finsetProd Finset.univ fun i _ => hone i).congr' ?_)
  filter_upwards [hev] with n hn
  have hY : ∀ i : I, Measurable[noiseBlockSigma P S.W (E i)] fun ω => F i (fun j => vec (E i) (u i) (W' ω n) j) := fun i =>
    (F i).continuous.measurable.comp ((@measurable_pi_iff Ω _ _ (noiseBlockSigma P S.W (E i)) _ _).2 fun j => hn ⟨i, j⟩)
  have h2 : iIndepFun (fun (i : I) ω => F i (fun j => vec (E i) (u i) (W' ω n) j)) P :=
    iIndep_of_iIndep_of_le hind fun i => (hY i).comap_le
  exact (h2.integral_fun_prod_eq_prod_integral fun i => ((hY i).mono (wnsComplete_le _ _) le_rfl).aestronglyMeasurable).symm

end Limit

/-! ### Images -/

/-- The sets whose preimages are almost equal to sets in `m`. -/
@[instance_reducible] def pushSigma {A B : Type*} (m : MeasurableSpace A) [mA : MeasurableSpace A] [MeasurableSpace B] (ρ : Measure A) (f : A → B) : MeasurableSpace B where
  MeasurableSet' s := NullMeasurableSet s (ρ.map f) ∧ ∃ t, MeasurableSet[m] t ∧ f ⁻¹' s =ᵐ[ρ] t
  measurableSet_empty := ⟨MeasurableSet.empty.nullMeasurableSet, ∅, @MeasurableSet.empty _ m, by rw [preimage_empty]⟩
  measurableSet_compl s hs := by
    obtain ⟨h1, t, ht, h2⟩ := hs
    exact ⟨h1.compl, tᶜ, ht.compl, h2.compl⟩
  measurableSet_iUnion s hs := by
    choose h1 t ht h2 using hs
    exact ⟨NullMeasurableSet.iUnion h1, ⋃ i, t i, MeasurableSet.iUnion ht, by rw [preimage_iUnion]; exact EventuallyEqSet.countable_iUnion h2⟩

theorem iIndep_transfer {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B] {ρ : Measure A} {f : A → B} (hf : AEMeasurable f ρ)
    {m : ι → MeasurableSpace A} (h : iIndep m ρ) {m' : ι → MeasurableSpace B} (hle : ∀ i, m' i ≤ pushSigma (m i) ρ f) : iIndep m' (ρ.map f) := by
  classical
  refine (iIndep_iff _ _).2 fun s g hg => ?_
  choose! h1 t ht h2 using fun i (hi : i ∈ s) => hle i _ (hg i hi)
  have h3 := (iIndep_iff _ _).1 h s (f := t) ht
  rw [Measure.map_apply₀ hf (Finset.nullMeasurableSet_biInter s h1), Finset.prod_congr rfl fun i hi =>
    (Measure.map_apply₀ hf (h1 i hi)).trans (measure_congr (h2 i hi)), ← h3]
  refine measure_congr ?_
  rw [preimage_iInter₂]
  have h4 : ∀ᵐ a ∂ρ, ∀ i ∈ s, (a ∈ f ⁻¹' g i ↔ a ∈ t i) := (Finset.eventually_all s).2 fun i hi => (h2 i hi).mem_iff
  filter_upwards [h4] with a ha
  exact propext (by simp only [mem_iInter]; exact forall₂_congr ha)

/-- A function which is almost everywhere measurable, and whose composition with `f` is almost everywhere a function of `m`. -/
theorem comap_le_pushSigma {A B G : Type*} (m : MeasurableSpace A) [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G] {ρ : Measure A} {f : A → B}
    {g : B → G} (hg : AEMeasurable g (ρ.map f)) {r : A → G} (hr : Measurable[m] r) (h : ∀ᵐ a ∂ρ, g (f a) = r a) :
    MeasurableSpace.comap g inferInstance ≤ pushSigma m ρ f := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨hg.nullMeasurableSet_preimage hs, r ⁻¹' s, hr hs, ?_⟩
  filter_upwards [h] with a ha
  exact congrArg (· ∈ s) ha

theorem noise_le_pushSigma {d : ℕ} {A B : Type*} (m : MeasurableSpace A) [MeasurableSpace A] [MeasurableSpace B] {ρ : Measure A} {f : A → B} (hf : AEMeasurable f ρ)
    {W : WhiteNoiseIndex d → B → ℝ} {E : Set (ℝ × Space d)} (hr : ∀ v : supportedNoiseVectors E, Measurable[m] fun a => W v (f a)) :
    noiseBlockSigma (ρ.map f) W E ≤ pushSigma m ρ f := by
  rintro s ⟨hs, _, ⟨C, hC, rfl⟩, h⟩
  refine ⟨hs.nullMeasurableSet, (fun a (v : supportedNoiseVectors E) => W v (f a)) ⁻¹' C, ((@measurable_pi_iff _ _ _ m _ _).2 hr) hC, ?_⟩
  exact ae_of_ae_map hf h

end NonposCharge.Proofs.S10Lcl
