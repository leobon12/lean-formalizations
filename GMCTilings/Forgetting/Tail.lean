import GMCTilings.Forgetting.Past
import QuantumZipper.Proofs.Probability.GermZeroOne

/-!
# Lemma 2.1: the tails of `S` are trivial

`muP R`, `muF R` are the laws of the path stopped at `R` and of the increments after `R`, under the two-sided Wiener law. An event `C` of the future tail of `S = S_d(ω)` has, given
the past `π`, a conditional probability that does not depend on `π` (by `tv_state`, letting the horizon tend to `∞`). So `C` is independent of every `σ(π)`, hence of itself.
This replaces the martingale convergence of T2's proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open QuantumZipper.GermZeroOne (IsTrivialSigma)

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-- The law of the path stopped at `R`. -/
noncomputable def muP (R : ℝ) : Measure C(ℝ, ℝ) := twoSidedWienerLaw.map (stopAt R)

/-- The law of the increments after `R`. -/
noncomputable def muF (R : ℝ) : Measure C(ℝ, ℝ) := twoSidedWienerLaw.map (futAt R)

instance isProb_W2 : IsProbabilityMeasure twoSidedWienerLaw := isBMPath_id.isProbabilityMeasure

instance (R : ℝ) : IsProbabilityMeasure (muP R) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_stopAt R).aemeasurable).2 inferInstance

instance (R : ℝ) : IsProbabilityMeasure (muF R) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_futAt R).aemeasurable).2 inferInstance

lemma isFutBM_W2 (R : ℝ) : IsFutBM (futAt R) twoSidedWienerLaw := isFutBM_futAt isBMPath_id R

lemma map_pair {R : ℝ} (hR : 0 ≤ R) :
    twoSidedWienerLaw.map (fun ω => (stopAt R ω, futAt R ω)) = (muP R).prod (muF R) :=
  (indepFun_iff_map_prod_eq_prod_map_map (measurable_stopAt R).aemeasurable (measurable_futAt R).aemeasurable).1
    (indepFun_stopAt_futAt isBMPath_id hR)

lemma measurable_pair (R : ℝ) : Measurable fun ω => (stopAt R ω, futAt R ω) :=
  (measurable_stopAt R).prodMk (measurable_futAt R)

lemma ae_muP (R : ℝ) : ∀ᵐ pa ∂muP R, IsStopped R pa ∧ PolyGrowth pa := by
  have hm : MeasurableSet {pa : C(ℝ, ℝ) | IsStopped R pa ∧ PolyGrowth pa} := (measurableSet_isStopped R).inter measurableSet_polyGrowth
  rw [muP, ae_map_iff (measurable_stopAt R).aemeasurable hm]
  filter_upwards [isBMPath_id.ae_polyGrowth] with ω hω
  exact ⟨isStopped_stopAt R ω, polyGrowth_stopAt hω R⟩

lemma ae_muF (R : ℝ) : ∀ᵐ y ∂muF R, IsFlat y ∧ PolyGrowth y := by
  have hm : MeasurableSet {y : C(ℝ, ℝ) | IsFlat y ∧ PolyGrowth y} := measurableSet_isFlat.inter measurableSet_polyGrowth
  rw [muF, ae_map_iff (measurable_futAt R).aemeasurable hm]
  filter_upwards [isBMPath_id.ae_polyGrowth] with ω hω
  exact ⟨isFlat_futAt R ω, polyGrowth_futAt hω R⟩

/-- **The conditional law.** `W(E ∩ {π ∈ G}) = ∫_G μ_F{y : glue π y ∈ E} μ_P(dπ)`. -/
theorem measure_inter_stopAt {R : ℝ} (hR : 0 ≤ R) {E G : Set C(ℝ, ℝ)} (hE : MeasurableSet E) (hG : MeasurableSet G) :
    twoSidedWienerLaw (E ∩ stopAt R ⁻¹' G) = ∫⁻ pa in G, muF R {y | glue R pa y ∈ E} ∂muP R := by
  have hS : MeasurableSet {p : C(ℝ, ℝ) × C(ℝ, ℝ) | glue R p.1 p.2 ∈ E ∧ p.1 ∈ G} :=
    ((measurable_glue R) hE).inter (measurable_fst hG)
  have e1 : E ∩ stopAt R ⁻¹' G = (fun ω => (stopAt R ω, futAt R ω)) ⁻¹' {p | glue R p.1 p.2 ∈ E ∧ p.1 ∈ G} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, glue_stopAt_futAt]
  rw [e1, ← Measure.map_apply (measurable_pair R) hS, map_pair hR, Measure.prod_apply hS, ← lintegral_indicator hG]
  refine lintegral_congr fun pa => ?_
  by_cases hpa : pa ∈ G
  · rw [indicator_of_mem hpa]
    congr 1
    ext y
    simp [hpa]
  · rw [indicator_of_notMem hpa]
    have : Prod.mk pa ⁻¹' {p : C(ℝ, ℝ) × C(ℝ, ℝ) | glue R p.1 p.2 ∈ E ∧ p.1 ∈ G} = ∅ := by
      ext y
      simp [hpa]
    rw [this, measure_empty]

/-! ### Measurability of the state -/

lemma measurable_Mt_eval (R r : ℝ) : Measurable fun pa : C(ℝ, ℝ) => Mt d pa R r := by
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => qd d (r + p.2) * (p.1 (R - p.2) - p.1 R) := by
    refine (measurable_qd.comp (measurable_const.add measurable_snd)).mul (Measurable.sub ?_ ?_)
    · exact (continuous_eval.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).measurable
    · exact (continuous_eval_const R).measurable.comp measurable_fst
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma measurable_pastNorm_etaP (R : ℝ) : Measurable fun pa : C(ℝ, ℝ) => pastNorm (etaP R pa) := by
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => exp (-2 * p.2) * |p.1 (R - p.2) - p.1 R| := by
    refine Measurable.mul (by fun_prop) (Measurable.abs (Measurable.sub ?_ ?_))
    · exact (continuous_eval.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).measurable
    · exact (continuous_eval_const R).measurable.comp measurable_fst
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma measurable_stateNorm (R : ℝ) : Measurable (stateNorm d R) := by
  unfold stateNorm
  exact (((measurable_Sd_eval d R).abs.add (measurable_Mt_eval R 0).abs).add
    (continuous_supBack.measurable.comp (measurable_maPath d))).add (measurable_pastNorm_etaP R)

lemma measurable_futG (R t u : ℝ) (pa : C(ℝ, ℝ)) : Measurable (futG d R t u pa) :=
  measurable_pi_iff.2 fun s => (measurable_Lam _).const_add _

lemma measurable_futG_comp (R t u : ℝ) (pa : C(ℝ, ℝ)) {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) :
    MeasurableSet {y : C(ℝ, ℝ) | futG d R t u pa y ∈ B} := measurable_futG R t u pa hB

/-- The conditional probability of the future. -/
noncomputable def futProb (d : ℕ) (R t u : ℝ) (pa : C(ℝ, ℝ)) (B : Set (ℝ≥0 → ℝ)) : ℝ≥0∞ := muF R {y | futG d R t u pa y ∈ B}

/-- `tv_state`, in `ℝ≥0∞` and on `muF`. -/
theorem futProb_le (hd : 3 ≤ d) {u : ℝ} (hu : 3 ≤ u) (R : ℝ) {pa pa' : C(ℝ, ℝ)} (h : PolyGrowth pa) (h' : PolyGrowth pa')
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) :
    futProb d R t u pa B ≤ futProb d R t' u pa' B + ENNReal.ofReal (Delta d u (stateNorm d R pa + stateNorm d R pa')) := by
  have key := tv_state hd (isFutBM_W2 R) hu R h h' ht ht' hB
  have e : ∀ (a : C(ℝ, ℝ)) (τ : ℝ), twoSidedWienerLaw.real {ω | futG d R τ u a (futAt R ω) ∈ B} =
      (futProb d R τ u a B).toReal := fun a τ => by
    simp only [futProb, muF, Measure.real]
    rw [Measure.map_apply (measurable_futAt R) (measurable_futG_comp R τ u a hB)]
    rfl
  rw [e, e] at key
  have h1 : futProb d R t u pa B ≠ ⊤ := measure_ne_top _ _
  have h2 : futProb d R t' u pa' B ≠ ⊤ := measure_ne_top _ _
  have h3 : 0 ≤ Delta d u (stateNorm d R pa + stateNorm d R pa') := Delta_nonneg _ _ _
  have h4 := (abs_le.1 key).2
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h3]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The future of `S_d(glue π y)`, in the form of `futG`. -/
lemma maPath_glue_eq (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) {pa y : C(ℝ, ℝ)} (hpa : IsStopped R pa) (hy : IsFlat y)
    (hpaG : PolyGrowth pa) (hyG : PolyGrowth y) {t T : ℝ} (ht : 0 ≤ t) (hT : R + t ≤ T) (s : ℝ≥0) :
    maPath d (glue R pa y) (T - t + s) - maPath d (glue R pa y) (-t) = futG d R t (T - t - R) pa y s := by
  have hω : PolyGrowth (glue R pa y) := polyGrowth_glue hpaG hyG R
  have hw : 0 ≤ T - t - R + s := by
    have := NNReal.coe_nonneg s
    linarith
  have := Sd_glue_future hd hR hpa hy hpaG hyG ht hw
  rw [maPath_apply hd hω, maPath_apply hd hω]
  rw [show R + (T - t - R + s) = T - t + s by ring] at this
  rw [this]
  rfl

/-! ### The future tail -/

/-- `σ(S_v : v ≥ T)`. -/
@[instance_reducible] def tailP (T : ℝ) : MeasurableSpace C(ℝ, ℝ) := MeasurableSpace.comap (fun S (s : ℝ≥0) => S (T + s)) MeasurableSpace.pi

/-- `σ(S_v : v ≤ -T)`. -/
@[instance_reducible] def tailM (T : ℝ) : MeasurableSpace C(ℝ, ℝ) := MeasurableSpace.comap (fun S (s : ℝ≥0) => S (-T - s)) MeasurableSpace.pi

lemma measurable_coordP (T : ℝ) : Measurable fun (S : C(ℝ, ℝ)) (s : ℝ≥0) => S (T + s) :=
  measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _

lemma measurable_coordM (T : ℝ) : Measurable fun (S : C(ℝ, ℝ)) (s : ℝ≥0) => S (-T - s) :=
  measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _

lemma tailP_le (T : ℝ) : tailP T ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) := (measurable_coordP T).comap_le

lemma tailM_le (T : ℝ) : tailM T ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) := (measurable_coordM T).comap_le

lemma tailP_anti {T T' : ℝ} (h : T ≤ T') : tailP T' ≤ tailP T := by
  rintro _ ⟨A, hA, rfl⟩
  have hs : ∀ s : ℝ≥0, 0 ≤ T' - T + s := fun s => by
    have := NNReal.coe_nonneg s
    linarith
  let sh : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f s => f ⟨T' - T + s, hs s⟩
  have hsh : Measurable sh := measurable_pi_iff.2 fun s => measurable_pi_apply _
  refine ⟨sh ⁻¹' A, hsh hA, ?_⟩
  ext S
  have e : sh (fun s => S (T + s)) = fun s : ℝ≥0 => S (T' + s) := by
    funext s
    show S (T + (T' - T + s)) = S (T' + s)
    congr 1
    ring
  show sh (fun s => S (T + s)) ∈ A ↔ _
  rw [e]
  rfl

lemma tailM_anti {T T' : ℝ} (h : T ≤ T') : tailM T' ≤ tailM T := by
  rintro _ ⟨A, hA, rfl⟩
  have hs : ∀ s : ℝ≥0, 0 ≤ T' - T + s := fun s => by
    have := NNReal.coe_nonneg s
    linarith
  let sh : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f s => f ⟨T' - T + s, hs s⟩
  have hsh : Measurable sh := measurable_pi_iff.2 fun s => measurable_pi_apply _
  refine ⟨sh ⁻¹' A, hsh hA, ?_⟩
  ext S
  have e : sh (fun s => S (-T - s)) = fun s : ℝ≥0 => S (-T' - s) := by
    funext s
    show S (-T - (T' - T + s)) = S (-T' - s)
    congr 1
    ring
  show sh (fun s => S (-T - s)) ∈ A ↔ _
  rw [e]
  rfl

/-- **The conditional probability of a tail event does not depend on the past.** -/
theorem futTail_const (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) {C : Set C(ℝ, ℝ)} (hC : ∀ n : ℕ, MeasurableSet[tailP n] C)
    {pa pa' : C(ℝ, ℝ)} (hpa : IsStopped R pa ∧ PolyGrowth pa) (hpa' : IsStopped R pa' ∧ PolyGrowth pa') :
    muF R {y | maPath d (glue R pa y) ∈ C} = muF R {y | maPath d (glue R pa' y) ∈ C} := by
  have htend : Tendsto (fun n : ℕ => Delta d ((n : ℝ) - R) (stateNorm d R pa + stateNorm d R pa')) atTop (𝓝 0) :=
    (tendsto_Delta d _).comp (tendsto_atTop_add_const_right _ (-R) tendsto_natCast_atTop_atTop)
  have hrepr : ∀ (a : C(ℝ, ℝ)), (IsStopped R a ∧ PolyGrowth a) → ∀ (n : ℕ) (B : Set (ℝ≥0 → ℝ)), MeasurableSet B →
      C = (fun S (s : ℝ≥0) => S ((n : ℝ) + s)) ⁻¹' B → R ≤ n →
      muF R {y | maPath d (glue R a y) ∈ C} = futProb d R 0 ((n : ℝ) - R) a B := by
    intro a ha n B _ hCB hn
    refine measure_congr ?_
    filter_upwards [ae_muF R] with y hy
    have hω := polyGrowth_glue ha.2 hy.2 R
    have : (fun (s : ℝ≥0) => maPath d (glue R a y) ((n : ℝ) + s)) = futG d R 0 ((n : ℝ) - R) a y := by
      funext s
      have := maPath_glue_eq hd hR ha.1 hy.1 ha.2 hy.2 le_rfl (by linarith : R + 0 ≤ (n : ℝ)) s
      rw [sub_zero, neg_zero, maPath_apply hd hω 0, Sd_zero, sub_zero] at this
      rw [this]
    refine propext ?_
    show maPath d (glue R a y) ∈ C ↔ futG d R 0 ((n : ℝ) - R) a y ∈ B
    rw [hCB, mem_preimage, this]
  refine le_antisymm ?_ ?_
  all_goals
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n : ℕ, R + 3 ≤ n ∧ R ≤ n ∧ Delta d ((n : ℝ) - R) (stateNorm d R pa + stateNorm d R pa') < ε := by
      have h1 := htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε from by exact_mod_cast hε))
      have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_ge_atTop (R + 3))
      obtain ⟨n, hn, hn'⟩ := (h1.and h2).exists
      exact ⟨n, hn', by linarith, hn⟩
    obtain ⟨B, hB, hCB⟩ := hC n
    replace hCB := hCB.symm
    have hu : 3 ≤ (n : ℝ) - R := by linarith
    rw [hrepr pa hpa n B hB hCB hn2, hrepr pa' hpa' n B hB hCB hn2]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    first
    | have := futProb_le hd hu R hpa.2 hpa'.2 h0 h0 hB
      refine this.trans (add_le_add le_rfl ?_)
      rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
      simpa using hn3.le
    | have := futProb_le hd hu R hpa'.2 hpa.2 h0 h0 hB
      refine this.trans (add_le_add le_rfl ?_)
      rw [add_comm, ENNReal.ofReal_le_iff_le_toReal (by simp)]
      simpa using hn3.le

/-! ### The zero-one law -/

lemma stopAt_stopAt {r r' : ℝ} (h : r ≤ r') (ω : C(ℝ, ℝ)) : stopAt r (stopAt r' ω) = stopAt r ω := by
  ext t
  show ω (min (min t r) r') = ω (min t r)
  rw [min_eq_left ((min_le_right t r).trans h)]

/-- An event independent of every `σ(ω|_{(-∞, r]})` is trivial. -/
theorem zero_one_of_indep_past {E : Set C(ℝ, ℝ)} (hE : MeasurableSet E)
    (h : ∀ (r : ℕ) (G : Set C(ℝ, ℝ)), MeasurableSet G →
      twoSidedWienerLaw (E ∩ stopAt r ⁻¹' G) = twoSidedWienerLaw E * twoSidedWienerLaw (stopAt r ⁻¹' G)) :
    twoSidedWienerLaw E = 0 ∨ twoSidedWienerLaw E = 1 := by
  let p : Set (Set C(ℝ, ℝ)) := {s | ∃ (r : ℕ) (G : Set C(ℝ, ℝ)), MeasurableSet G ∧ s = stopAt r ⁻¹' G}
  have hpi : IsPiSystem p := by
    rintro _ ⟨r₁, G₁, h₁, rfl⟩ _ ⟨r₂, G₂, h₂, rfl⟩ -
    refine ⟨max r₁ r₂, stopAt r₁ ⁻¹' G₁ ∩ stopAt r₂ ⁻¹' G₂,
      (measurable_stopAt _ h₁).inter (measurable_stopAt _ h₂), ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    rw [stopAt_stopAt (by exact_mod_cast le_max_left r₁ r₂), stopAt_stopAt (by exact_mod_cast le_max_right r₁ r₂)]
  have hgen : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) = MeasurableSpace.generateFrom p := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · show borel C(ℝ, ℝ) ≤ _
      rw [ContinuousMap.borel_eq_iSup_comap_eval]
      refine iSup_le fun t => ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨r, hr⟩ := exists_nat_ge t
      refine MeasurableSpace.measurableSet_generateFrom ⟨r, _, (ContinuousMap.measurable_eval t) hA, ?_⟩
      ext ω
      show ω t ∈ A ↔ ω (min t r) ∈ A
      rw [min_eq_left hr]
    · rintro _ ⟨r, G, hG, rfl⟩
      exact measurable_stopAt _ hG
  have hmeas : twoSidedWienerLaw.restrict E = twoSidedWienerLaw E • twoSidedWienerLaw := by
    refine ext_of_generate_finite p hgen hpi ?_ ?_
    · rintro _ ⟨r, G, hG, rfl⟩
      have hm := measurable_stopAt (r : ℝ) hG
      rw [Measure.restrict_apply hm, inter_comm, h r G hG]
      rfl
    · simp
  have := congrArg (fun ν : Measure C(ℝ, ℝ) => ν E) hmeas
  simp only [Measure.restrict_apply hE, inter_self, Measure.smul_apply, smul_eq_mul] at this
  by_cases h0 : twoSidedWienerLaw E = 0
  · exact Or.inl h0
  · exact Or.inr ((ENNReal.mul_eq_left h0 (measure_ne_top _ _)).1 this.symm)

/-- **Lemma 2.1, the future tail.** -/
theorem isTrivial_tailP (hd : 3 ≤ d) : IsTrivialSigma (⨅ n : ℕ, tailP n) (lgfRadialLaw d) := by
  intro C hC
  have hCn : ∀ n : ℕ, MeasurableSet[tailP n] C := fun n => (MeasurableSpace.measurableSet_iInf.1 hC) n
  have hCm : MeasurableSet C := tailP_le _ _ (hCn 0)
  set E := maPath d ⁻¹' C with hEdef
  have hE : MeasurableSet E := measurable_maPath d hCm
  have e0 : lgfRadialLaw d C = twoSidedWienerLaw E := by
    rw [← map_twoSidedWienerLaw_maPath hd, Measure.map_apply (measurable_maPath d) hCm]
  rw [e0]
  refine zero_one_of_indep_past hE fun r G hG => ?_
  have hR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨pa₀, hpa₀⟩ := (ae_muP (r : ℝ)).exists
  set a₀ := muF r {y | maPath d (glue r pa₀ y) ∈ C} with ha₀
  have hconst : ∀ᵐ pa ∂muP r, muF r {y | glue r pa y ∈ E} = a₀ := by
    filter_upwards [ae_muP (r : ℝ)] with pa hpa
    exact futTail_const hd hR hCn hpa hpa₀
  have hint : ∀ {G : Set C(ℝ, ℝ)}, MeasurableSet G → twoSidedWienerLaw (E ∩ stopAt r ⁻¹' G) = a₀ * muP r G := fun {G} hG => by
    rw [measure_inter_stopAt hR hE hG, setLIntegral_congr_fun_ae hG (hconst.mono fun pa h _ => h),
      setLIntegral_const]
  have h1 := hint (G := univ) MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at h1
  rw [hint hG, h1, muP, Measure.map_apply (measurable_stopAt _) hG]

/-- **Lemma 2.1, the remote-past tail.** -/
theorem isTrivial_tailM (hd : 3 ≤ d) : IsTrivialSigma (⨅ n : ℕ, tailM n) (lgfRadialLaw d) := by
  intro C hC
  have hCn : ∀ n : ℕ, MeasurableSet[tailM n] C := fun n => (MeasurableSpace.measurableSet_iInf.1 hC) n
  have hCm : MeasurableSet C := tailM_le _ _ (hCn 0)
  have e0 : lgfRadialLaw d C = lgfRadialLaw d (pathRev ⁻¹' C) := by
    conv_lhs => rw [← map_pathRev_lgfRadialLaw hd]
    rw [Measure.map_apply measurable_pathRev hCm]
  rw [e0]
  refine isTrivial_tailP hd _ (MeasurableSpace.measurableSet_iInf.2 fun n => ?_)
  obtain ⟨B, hB, hCB⟩ := hCn n
  have hneg : Measurable fun (f : ℝ≥0 → ℝ) (s : ℝ≥0) => -f s :=
    measurable_pi_iff.2 fun s => (measurable_pi_apply s).neg
  refine ⟨_, hneg hB, ?_⟩
  rw [← hCB]
  ext S
  show (fun s : ℝ≥0 => -S ((n : ℝ) + s)) ∈ B ↔ (fun s : ℝ≥0 => pathRev S (-(n : ℝ) - s)) ∈ B
  have : (fun s : ℝ≥0 => pathRev S (-(n : ℝ) - s)) = fun s : ℝ≥0 => -S ((n : ℝ) + s) := by
    funext s
    show -S (-(-(n : ℝ) - s)) = _
    congr 2
    ring
  rw [this]

/-- A completed tail of a decreasing sequence agrees with the tail, modulo null sets (limsup). -/
theorem zero_one_of_ae_mem {α : Type*} [m0 : MeasurableSpace α] {μ : Measure α} {m : ℕ → MeasurableSpace α} (hanti : Antitone m)
    (hT : IsTrivialSigma (⨅ n, m n) μ) {A : Set α} (hA : ∀ n, ∃ A', MeasurableSet[m n] A' ∧ A =ᵐ[μ] A') : μ A = 0 ∨ μ A = 1 := by
  choose A' hA'm hA'e using hA
  set L : Set α := ⋂ N, ⋃ k, A' (N + k) with hL
  have hLm : MeasurableSet[⨅ n, m n] L := by
    refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
    have e : L = ⋂ N, ⋃ k, A' (n + N + k) := by
      ext x
      simp only [hL, mem_iInter, mem_iUnion]
      constructor
      · intro h N
        exact h (n + N)
      · intro h N
        obtain ⟨k, hk⟩ := h N
        exact ⟨n + k, by rwa [show N + (n + k) = n + N + k by ring]⟩
    rw [e]
    refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k => ?_
    exact hanti (show n ≤ n + N + k by omega) _ (hA'm _)
  have hae : A =ᵐ[μ] L := by
    have h1 : ∀ᵐ x ∂μ, ∀ n, x ∈ A ↔ x ∈ A' n := by
      rw [ae_all_iff]
      intro n
      filter_upwards [(hA'e n).mem_iff] with x hx using hx
    filter_upwards [h1] with x hx
    refine propext ?_
    show x ∈ A ↔ x ∈ L
    simp only [hL, mem_iInter, mem_iUnion]
    constructor
    · intro h N
      exact ⟨0, (hx _).1 h⟩
    · intro h
      obtain ⟨k, hk⟩ := h 0
      exact (hx _).2 hk
  rw [measure_congr hae]
  exact hT L hLm

end GMCTilings.Forgetting
