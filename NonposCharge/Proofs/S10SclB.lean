import NonposCharge.Proofs.S10CanD
import NonposCharge.Proofs.S10LocJ
import NonposCharge.Proofs.S10NorB
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Proposition 10.5, part `PartScaling`: independence of the noise at large scales

`indep_limit`: if `X_n` and the noise in `E₁` are independent of the noise in `E₂`, then this holds for limits in law. `indep_canon`: under `P_ω` the triple `(W|_{u ≤ 1}, D, E)` is independent of `W|_{u > 1}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Scl
open S10Loc S10Lim S10Can

variable {d : ℕ}

/-- The test integrals for a finite index set. -/
theorem tendsto_test {X κ : Type*} [TopologicalSpace X] [MeasurableSpace X] [Finite κ] {μ : ℕ → NoiseLaw d X} {ν : NoiseLaw d X}
    (h : Tendsto μ atTop (𝓝 ν)) (v : κ → WhiteNoiseIndex d) (Φ : (κ → ℝ) × X →ᵇ ℝ) :
    Tendsto (fun n => ∫ p, Φ (fun i => p.1 (v i), p.2) ∂(μ n).toMeasure) atTop (𝓝 (∫ p, Φ (fun i => p.1 (v i), p.2) ∂ν.toMeasure)) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have h1 := noiseLaw_tendsto_iff.1 h m (fun i => v (e.symm i)) (Φ.compContinuous ⟨fun q => (fun i => q.1 (e i), q.2), by fun_prop⟩)
  simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Equiv.symm_apply_apply] using h1

section Limit

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] [Nonempty X]

/-- Embedding into a space of sequences, with a Borel inverse. -/
theorem exists_code (X : Type*) [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] [Nonempty X] :
    ∃ (F : X → ℕ → ℝ) (G : (ℕ → ℝ) → X), Continuous F ∧ Measurable G ∧ ∀ x, G (F x) = x := by
  have := S10Lim.secondCountable_of_compact X
  let _ := metrizableSpaceMetric X
  obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let F' : X → ℕ → ℝ := fun x n => (F x n : ℝ)
  have hc : Continuous F' := continuous_pi fun n => continuous_subtype_val.comp ((continuous_apply n).comp hF.continuous)
  have hi : Function.Injective F' := fun x y h => hF.injective (funext fun n => Subtype.ext (congrFun h n))
  have he : MeasurableEmbedding F' := (hc.isClosedEmbedding hi).measurableEmbedding
  obtain ⟨G, hG, h⟩ := he.exists_measurable_extend (measurable_id (α := X)) fun _ => inferInstance
  exact ⟨F', G, hc, hG, fun x => congrFun h x⟩

theorem indep_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NeZero d] {K : NoiseKernel d} (S : Setup K P) {A : ℕ → Ω → X} (hA : ∀ n, Measurable (A n))
    {ν : NoiseLaw d X} (h : Tendsto (fun n => S.lawWith (A n)) atTop (𝓝 ν)) (E₁ E₂ : Set (WhiteNoiseIndex d))
    (hI : ∀ᶠ n in atTop, IndepFun (fun ω => ((fun v : E₁ => S.W v ω), A n ω)) (fun ω (v : E₂) => S.W v ω) P) :
    IndepFun (fun p : Noise d × X => ((fun v : E₁ => p.1 v), p.2)) (fun p (v : E₂) => p.1 v) ν.toMeasure := by
  have := S.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν.toMeasure :=
    isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith (hA n).aemeasurable) h
  have := S10Lim.secondCountable_of_compact X
  obtain ⟨F, G, hF, hG, hGF⟩ := exists_code X
  have hFm : ∀ n, Measurable fun x => F x n := fun n => ((continuous_apply n).comp hF).measurable
  -- all data are real processes
  let Z : E₁ ⊕ ℕ → Noise d × X → ℝ := fun i p => Sum.elim (fun v : E₁ => p.1 v) (fun n => F p.2 n) i
  have hZ : ∀ i, Measurable (Z i) := by
    rintro (v | n)
    · exact (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
    · exact (hFm n).comp measurable_snd
  have hY : ∀ v : E₂, Measurable fun p : Noise d × X => p.1 v := fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
  have key : IndepFun (fun p i => Z i p) (fun p (v : E₂) => p.1 v) ν.toMeasure := by
    refine IndepFun.process_indepFun_process hZ hY fun I J => ?_
    refine pi_indepFun_pi_of_bcf (fun i => (hZ i).aemeasurable) (fun j => (hY j).aemeasurable) fun f g => ?_
    let κ := I ⊕ J
    let v : κ → WhiteNoiseIndex d := Sum.elim (fun i => Sum.elim (fun v : E₁ => (v : WhiteNoiseIndex d)) (fun _ => 0) i.1) fun j => (j.1 : WhiteNoiseIndex d)
    let a : (κ → ℝ) × X → I → ℝ := fun q i => Sum.elim (fun _ => q.1 (Sum.inl i)) (fun n => F q.2 n) i.1
    let b : (κ → ℝ) × X → J → ℝ := fun q j => q.1 (Sum.inr j)
    have ha : Continuous a := continuous_pi fun i => by
      rcases i with ⟨v | n, hi⟩
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply n).comp (hF.comp continuous_snd)
    have hb : Continuous b := continuous_pi fun j => (continuous_apply _).comp continuous_fst
    have ea : ∀ p : Noise d × X, a (fun i => p.1 (v i), p.2) = fun i : I => Z i p := fun p => funext fun i => by
      rcases i with ⟨v | n, hi⟩ <;> rfl
    let f' := f.compContinuous ⟨a, ha⟩
    let g' := g.compContinuous ⟨b, hb⟩
    have h1 := tendsto_test h v (f' * g')
    have h2 := (tendsto_test h v f').mul (tendsto_test h v g')
    have e1 : ∀ p : Noise d × X, (f' * g') (fun i => p.1 (v i), p.2) = f (fun i : I => Z i p) * g fun j : J => p.1 j := fun p => by
      rw [BoundedContinuousFunction.mul_apply]
      exact congrArg (fun x => f x * _) (ea p)
    have e2 : ∀ p : Noise d × X, f' (fun i => p.1 (v i), p.2) = f fun i : I => Z i p := fun p => congrArg f (ea p)
    have e3 : ∀ p : Noise d × X, g' (fun i => p.1 (v i), p.2) = g fun j : J => p.1 j := fun p => rfl
    simp only [e1, e2, e3] at h1 h2
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hI] with n hn
    have hm : Measurable fun ω => ((fun v => S.W v ω, A n ω) : Noise d × X) := (measurable_noise S).prodMk (hA n)
    have hfm : Measurable fun p : Noise d × X => f fun i : I => Z i p := f.continuous.measurable.comp (measurable_pi_iff.2 fun i => hZ i)
    have hgm : Measurable fun p : Noise d × X => g fun j : J => p.1 j := g.continuous.measurable.comp (measurable_pi_iff.2 fun j => hY j)
    have hl : ∀ {φ : Noise d × X → ℝ}, Measurable φ → ∫ p, φ p ∂(S.lawWith (A n)).toMeasure = ∫ ω, φ (fun v => S.W v ω, A n ω) ∂P := fun hφ =>
      integral_map hm.aemeasurable hφ.aestronglyMeasurable
    have e4 := hl (hfm.mul hgm)
    simp only [Pi.mul_apply] at e4
    rw [hl hfm, hl hgm, e4]
    have h3 : IndepFun (fun ω => f fun i : I => Z i (fun v => S.W v ω, A n ω)) (fun ω => g fun j : J => S.W j ω) P := by
      refine hn.comp (φ := fun q : (E₁ → ℝ) × X => f fun i : I => Sum.elim (fun v => q.1 v) (fun n => F q.2 n) i.1) (ψ := fun q : E₂ → ℝ => g fun j : J => q j) ?_ ?_
      · refine f.continuous.measurable.comp (measurable_pi_iff.2 fun i => ?_)
        rcases i with ⟨v | n, hi⟩
        · exact (measurable_pi_apply v).comp measurable_fst
        · exact (hFm n).comp measurable_snd
      · exact g.continuous.measurable.comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
    exact (h3.integral_fun_mul_eq_mul_integral (hfm.comp hm).aestronglyMeasurable (hgm.comp hm).aestronglyMeasurable).symm
  have h4 := key.comp (φ := fun q : E₁ ⊕ ℕ → ℝ => ((fun v : E₁ => q (Sum.inl v)), G fun n => q (Sum.inr n))) (ψ := id)
    (Measurable.prodMk (measurable_pi_iff.2 fun v => measurable_pi_apply (Sum.inl v))
      (hG.comp (measurable_pi_iff.2 fun n => measurable_pi_apply (Sum.inr n) : Measurable fun (q : E₁ ⊕ ℕ → ℝ) (n : ℕ) => q (Sum.inr n)))) measurable_id
  refine h4.congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => rfl)
  exact Prod.ext rfl (hGF p.2)

end Limit

/-- Independence for an image measure. -/
theorem indepFun_map {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {F : α → β}
    (hF : AEMeasurable F μ) {f : β → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) (h : IndepFun (f ∘ F) (g ∘ F) μ) : IndepFun f g (μ.map F) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [Measure.map_apply_of_aemeasurable hF ((hf hs).inter (hg ht)), Measure.map_apply_of_aemeasurable hF (hf hs), Measure.map_apply_of_aemeasurable hF (hg ht)]
  exact h s t hs ht

/-! ### The approximations -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `{u ≤ 1}` and `{u > 1}`. -/
abbrev lowS (d : ℕ) : Set (ℝ × Space d) := Ioc (0 : ℝ) 1 ×ˢ univ

abbrev highS (d : ℕ) : Set (ℝ × Space d) := Ioi (1 : ℝ) ×ˢ univ

omit [NeZero d] in
theorem measurable_of_values {Z : Type*} [MeasurableSpace Z] {g : Z → C(Space d, ℝ)} (h : ∀ x, Measurable fun a => g a x) : Measurable g :=
  ContinuousMap.measurable_iff_eval.2 h

theorem measurable_sharp_low (S : Setup K P) (t : ℝ≥0) : Measurable[noiseBlockSigma P S.W (lowS d)] (S.sharp t) := by
  refine @measurable_of_values d Ω (noiseBlockSigma P S.W (lowS d)) _ fun x => ?_
  refine measurable_noiseBlockSigma (S.measurable_H t.2 x) (f := HigherDimLFPP.bandVec K.1 ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) x) ?_ ((S.band_le t.2).ae_eq x)
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 (scaleOf t).2 ((2 : ℝ) ^ (-(0 : ℝ))) x] with p hp hpn
  refine hp.trans (indicator_of_notMem (fun ht => hpn ⟨⟨(scaleOf t).2.trans ht.1, ?_⟩, mem_univ _⟩) _)
  have := ht.2.le
  rwa [neg_zero, Real.rpow_zero] at this

theorem indep_approx (S : Setup K P) (hξ : 0 ≤ ξ) (t s : ℝ≥0) :
    IndepFun (fun ω => ((fun v : supportedNoiseVectors (lowS d) => S.W v ω), ((S.dMet ξ t ω).fam, (S.dMet ξ s ω).fam)))
      (fun ω (v : supportedNoiseVectors (highS d)) => S.W v ω) P := by
  have hle : ∀ E, MeasurableSpace.comap (fullNoiseRestriction S.W E) MeasurableSpace.pi ≤ noiseBlockSigma P S.W E := fun E =>
    HigherDimLQGMetric.le_wnsComplete (Measurable.comap_le (measurable_pi_iff.2 fun v => S.whiteNoise.measurable _))
  have h1 := (iIndep_noiseBlockSigma S.whiteNoise (fun b : Bool => if b then lowS d else highS d) fun i j hij => by
    have h : Disjoint (lowS d) (highS d) := disjoint_left.2 fun p h1 h2 => not_lt.2 h1.1.2 h2.1
    cases i <;> cases j <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false] at hij ⊢ <;>
      first | exact h | exact h.symm).indep (show (true : Bool) ≠ false by decide)
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1
  refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 (hle _)) ?_)
  have hd : ∀ t : ℝ≥0, Measurable[noiseBlockSigma P S.W (lowS d)] fun ω => (S.dMet ξ t ω).fam := fun t =>
    (continuous_dMet_fam _ hξ).measurable.comp (measurable_sharp_low S t)
  exact Measurable.comap_le (Measurable.prodMk ((comap_measurable (fullNoiseRestriction S.W (lowS d))).mono (hle _) le_rfl) ((hd t).prodMk (hd s)))

/-- Almost every point of the law of a coordinate of a limit is a limit of values at outcomes along which `d_{t_n}` is good. The exceptional set is null for the image law. -/
theorem ae_good_map.{u} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MetrizableSpace E] [TopologicalSpace E'] [MeasurableSpace E'] {X : ℕ → Ω → E'} (hX : ∀ n, Measurable (X n))
    {ν : NoiseLaw d E'} (h : Tendsto (fun n => S.lawWith (X n)) atTop (𝓝 ν)) {g : E' → E} (hg : Continuous g) (hgm : Measurable g) :
    ∀ᵐ x ∂ν.toMeasure.map (fun p => g p.2), ∃ (n : ℕ → ℕ) (ω : ℕ → Ω), Tendsto n atTop atTop ∧ Good (fun k => S.dMet ξ (t (n k)) (ω k)) ∧
      Tendsto (fun k => g (X (n k) (ω k))) atTop (𝓝 x) := by
  have := S.isProbabilityMeasure
  have hν : IsProbabilityMeasure ν.toMeasure :=
    isProbabilityMeasure_of_tendsto (fun n => S.isProbabilityMeasure_lawWith (hX n).aemeasurable) h
  obtain ⟨Lc, Λ, hLc, hG⟩ := goodEvt_prob.{u} hd K hξ hq
  have hgs : Measurable fun p : Noise d × E' => g p.2 := hgm.comp measurable_snd
  have hm : IsProbabilityMeasure (ν.toMeasure.map fun p => g p.2) := (Measure.isProbabilityMeasure_map_iff hgs.aemeasurable).2 inferInstance
  have hlim : ∀ φ : E →ᵇ ℝ, Tendsto (fun n => ∫ ω, φ (g (X n ω)) ∂P) atTop (𝓝 (∫ x, φ x ∂ν.toMeasure.map fun p => g p.2)) := fun φ => by
    have h1 := noiseLaw_tendsto_iff.1 h 0 Fin.elim0 (φ.compContinuous ⟨fun q => g q.2, hg.comp continuous_snd⟩)
    rw [integral_map hgs.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    refine h1.congr fun n => ?_
    exact integral_map ((measurable_noise S).prodMk (hX n)).aemeasurable (φ.continuous.measurable.comp hgs).aestronglyMeasurable
  rw [ae_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  rw [zero_add]
  obtain ⟨J₀, v, hG2⟩ := hG ε hε.ne'
  refine le_trans (measure_mono fun x hx => ?_) (compl_limit_le (fun n => hgm.comp (hX n)) hlim (G := fun n => goodEvt S ξ Lc Λ J₀ v (t n)) fun n => hG2 S (t n))
  rintro ⟨n, ω, h1, h2, h3⟩
  exact hx ⟨n, ω, tendsto_atTop_mono h1 tendsto_id, good_of_mem hd hξ hLc S (ht.comp (tendsto_atTop_mono h1 tendsto_id)) h2, h3⟩

/-- `M ↦ inf_F M^F` is almost everywhere measurable for the law of a coordinate of a limit. -/
theorem aemeasurable_famMet_map (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    {E' : Type*} [TopologicalSpace E'] [MeasurableSpace E'] {X : ℕ → Ω → E'} (hX : ∀ n, Measurable (X n))
    {ν : NoiseLaw d E'} (h : Tendsto (fun n => S.lawWith (X n)) atTop (𝓝 ν)) {g : E' → FamLSC d} (hg : Continuous g) (hgm : Measurable g)
    (hgX : ∀ n ω, g (X n ω) = (S.dMet ξ (t n) ω).fam) : AEMeasurable (famMet : FamLSC d → _) (ν.toMeasure.map fun p => g p.2) := by
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  refine aemeasurable_famMet (m := id) measurable_id ?_
  filter_upwards [ae_good_map hd K hξ hq S ht hX h hg hgm] with M hM
  obtain ⟨n, ω, -, hD, hlim⟩ := hM
  simp only [hgX] at hlim
  have hM := tendsto_pi_nhds.1 hlim
  exact ⟨hD.isLocallyRegular hM, S10Loc.famMet_fam (hD.isLocallyRegular hM) (hD.isOuterLimit hM)⟩

/-- Under `P_ω` the triple `(W|_{u ≤ 1}, D, E)` is independent of `W|_{u > 1}`. -/
theorem indep_canon (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) :
    IndepFun (fun p : Triple d => (lowNoise p.1, p.2)) (fun p (v : supportedNoiseVectors (highS d)) => p.1 v) ((S.canon ξ).law ω) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have hF := aemeasurable_canon hd hξ hq S ω.2
  obtain ⟨t, s, ht, hs, h⟩ := ω.2
  have h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 (ω.1.2.2 0)) := by
    have h1 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto ω.1).comp h
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h1
  have hX : ∀ n, Measurable fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam) := fun n =>
    (measurable_dMet_fam S hξ.le (t n)).prodMk (measurable_dMet_fam S hξ.le (s n))
  have : Nonempty (FamLSC d × FamLSC d) := ⟨((pathMet 1 0).fam, (pathMet 1 0).fam)⟩
  have h2 := indep_limit S hX h0 (supportedNoiseVectors (lowS d)) (supportedNoiseVectors (highS d)) (Eventually.of_forall fun n => indep_approx S hξ.le (t n) (s n))
  -- the map `inf_F`
  have hlow : Measurable fun p : Noise d × FamLSC d × FamLSC d => ((fun v : supportedNoiseVectors (lowS d) => p.1 v), p.2) :=
    Measurable.prodMk (measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst) measurable_snd
  have hhigh : Measurable fun (p : Noise d × FamLSC d × FamLSC d) (v : supportedNoiseVectors (highS d)) => p.1 v :=
    measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
  have hφ : AEMeasurable (fun q : LowNoise d × FamLSC d × FamLSC d => (q.1, famMet q.2.1, famMet q.2.2))
      ((ω.1.2.2 0).toMeasure.map fun p => ((fun v : supportedNoiseVectors (lowS d) => p.1 v), p.2)) := by
    refine measurable_fst.aemeasurable.prodMk (AEMeasurable.prodMk ?_ ?_)
    · have h3 := aemeasurable_famMet_map hd hξ hq S ht hX h0 (g := Prod.fst) continuous_fst measurable_fst fun _ _ => rfl
      refine AEMeasurable.comp_measurable (g := (famMet : FamLSC d → _)) (f := fun q : LowNoise d × FamLSC d × FamLSC d => q.2.1) ?_ (measurable_fst.comp measurable_snd)
      have e := Measure.map_map (μ := (ω.1.2.2 0).toMeasure) (measurable_fst.comp measurable_snd : Measurable fun q : LowNoise d × FamLSC d × FamLSC d => q.2.1) hlow
      exact (congrArg (fun m : Measure (FamLSC d) => AEMeasurable (famMet : FamLSC d → _) m) e).mpr h3
    · have h3 := aemeasurable_famMet_map hd hξ hq S hs hX h0 (g := Prod.snd) continuous_snd measurable_snd fun _ _ => rfl
      refine AEMeasurable.comp_measurable (g := (famMet : FamLSC d → _)) (f := fun q : LowNoise d × FamLSC d × FamLSC d => q.2.2) ?_ (measurable_snd.comp measurable_snd)
      have e := Measure.map_map (μ := (ω.1.2.2 0).toMeasure) (measurable_snd.comp measurable_snd : Measurable fun q : LowNoise d × FamLSC d × FamLSC d => q.2.2) hlow
      exact (congrArg (fun m : Measure (FamLSC d) => AEMeasurable (famMet : FamLSC d → _) m) e).mpr h3
  have h3 := h2.comp₀ hlow.aemeasurable hhigh.aemeasurable hφ measurable_id.aemeasurable
  have hl : Measurable fun p : Triple d => (lowNoise p.1, p.2) := Nor.measurable_low
  have hh : Measurable fun (p : Triple d) (v : supportedNoiseVectors (highS d)) => p.1 v :=
    measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
  exact indepFun_map hF hl hh h3

end NonposCharge.Proofs.S10Scl
