import NonposCharge.Proofs.S05MtaClu

/-!
# Lemma 5.5 (`lem:Mtail`): the tail of the events `𝓡_k`

The labels have a finite range (`finiteRange_locSig`) and are bad with small probability (`label_prob`). Only vertices near `Ω` can be bad, so the cluster tail gives the bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Perc (Zd LAdj WithinInf IsClosedCluster)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge.Proofs.S05Mta

variable {d : ℕ}

/-- A cluster of large diameter gives the event of the cluster tail. -/
theorem mem_large {Ω : Type*} {B : Zd d → Set Ω} {O : Ω → Set (Zd d)} (hB : ∀ z ω, ω ∈ B z ↔ z ∉ O ω) {A : Finset (Zd d)} (hA : ∀ ω z, z ∉ O ω → z ∈ A)
    {k : ℕ} {ω : Ω} (h : ¬ ∀ C, IsClosedCluster (O ω) C → ∀ x ∈ C, ∀ y ∈ C, WithinInf (((k : ℤ) + 1) ^ 2) x y) :
    ω ∈ largeBadComponent B A (((k : ℝ) + 1) ^ 2) := by
  push Not at h
  obtain ⟨C, hC, x, hx, y, hy, hxy⟩ := h
  have e : {w | ω ∉ B w} = O ω := by ext w; rw [mem_ofPred_eq, hB, not_not]
  refine mem_largeBadComponent_iff.2 ⟨C, by rwa [e], ⟨x, hA ω x (hC.2.1 hx), hx⟩, x, hx, y, hy, ?_⟩
  unfold WithinInf at hxy
  push Not at hxy
  obtain ⟨i, hi⟩ := hxy
  exact ⟨i, by exact_mod_cast hi.le⟩

variable [NeZero d]

/-- **The tail of `𝓡_k`.** -/
theorem tail_R (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₀ : ℝ, C₁ ≤ C₀ → ∀ (G : Geometry d) (P₀ : Polynomial ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (m₀ : ℕ) {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) {Θ : Set ℝ≥0} {K₀ : ℝ} {B : ℝ≥0 → ℝ}, IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ k : ℕ, (k : ℝ≥0) ≤ t →
        P {ω | ¬ (X.labels ⟨G, C₀, P₀, m₀, B⟩ t ω).eventR k} ≤ ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2))) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have hR0 : 0 ≤ R := zero_le_one.trans hR.1
  obtain ⟨p₀, c, C, hp₀, -, hc, hC, hclu⟩ := finite_range_cluster_tail hd (labRange d R) (by have := qLab_nonneg hd hR0; unfold labRange; linarith)
  obtain ⟨C₁, hC₁, hprob⟩ := label_prob hd K hξ hq hp₀
  refine ⟨C₁, hC₁, fun C₀ hC₀ G P₀ => ?_⟩
  obtain ⟨N, hN⟩ := exists_geo_bound G
  obtain ⟨C', hC', habs⟩ := absorb (half_pos hc) (C := 2 * C * (2 * N + 5) ^ d) (q := d * Real.log 2) (by positivity)
    (mul_nonneg d.cast_nonneg (Real.log_nonneg one_le_two))
  refine ⟨c / 2 / 2, C', by positivity, hC', fun m₀ {Ω _ P S} X {Θ K₀ B} hB t ht k hkt => ?_⟩
  have := S.isProbabilityMeasure
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  have hcov := fun z => covers_lab hd D hR0 t k z
  let Bg : Zd d → Set Ω := fun z => {ω | z ∉ (X.labels D t ω).good k}
  let Bn : Zd d → Set Ω := fun z => {ω | z ∉ (X.labels D t ω).nice k}
  have hg : ∀ z, MeasurableSet[locSig X (labBox R t k z) (labIdx k z)] (Bg z) := fun z =>
    MeasurableSet.compl (measurableSet_good hd hξ X hR D hkt (hcov z).1)
  have hn : ∀ z, MeasurableSet[locSig X (labBox R t k z) (labIdx k z)] (Bn z) := fun z =>
    MeasurableSet.compl (measurableSet_nice hd hξ X hR D hkt (hcov z).1 (fun _ => (hcov z).2.1) fun _ => (hcov z).2.2)
  have hdE := disjoint_labBox hd R t k
  have hdJ := disjoint_labIdx hd hR0 k
  have key : ∀ B' : Zd d → Set Ω, (∀ z, MeasurableSet[locSig X (labBox R t k z) (labIdx k z)] (B' z)) → (∀ z, P (B' z) ≤ ENNReal.ofReal p₀) →
      P (largeBadComponent B' (bigBox d N k) (((k : ℝ) + 1) ^ 2)) ≤
        ENNReal.ofReal (C * (2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k) * Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2))) := fun B' hm hp => by
    have h1 := hclu Ω P B' (fun z => locSig_le X _ _ _ (hm z)) (finiteRange_locSig X hdE hdJ hm)
      (fun z => ENNReal.toReal_le_of_le_ofReal hp₀.le (hp z)) (bigBox d N k) (((k : ℝ) + 1) ^ 2) (by positivity)
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h1.trans ?_)
    have h2 : Real.exp (-c * ((k : ℝ) + 1) ^ 2) ≤ Real.exp (-(c / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) :=
      (Real.exp_le_exp.2 (by have := k.cast_nonneg (α := ℝ); nlinarith)).trans (sq_tail_le hc k)
    exact mul_le_mul (by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_left (card_bigBox d N k) hC.le) h2 (Real.exp_pos _).le (by positivity)
  have hsub : {ω | ¬ (X.labels D t ω).eventR k} ⊆ largeBadComponent Bg (bigBox d N k) (((k : ℝ) + 1) ^ 2) ∪ largeBadComponent Bn (bigBox d N k) (((k : ℝ) + 1) ^ 2) :=
    fun ω hω => by
    rcases not_and_or.1 (show ¬ (_ ∧ _) from hω) with h | h
    · exact Or.inl (mem_large (O := fun ω => (X.labels D t ω).good k) (fun _ _ => Iff.rfl) (fun ω z hz => bad_mem_bigBox hd (G := G) rfl hN (Or.inl hz)) h)
    · exact Or.inr (mem_large (O := fun ω => (X.labels D t ω).nice k) (fun _ _ => Iff.rfl) (fun ω z hz => bad_mem_bigBox hd (G := G) rfl hN (Or.inr hz)) h)
  have hpr := fun z => hprob C₀ hC₀ G P₀ m₀ X hB t ht k hkt z
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (key Bg hg fun z => (hpr z).1) (key Bn hn fun z => (hpr z).2)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (habs k))
  ring

end NonposCharge.Proofs.S05Mta
