import PositiveQMetric.Prelim.E24Source

/-!
# E-24: Lemma 2.9 with a prescribed success fraction

The printed Lemma 2.9 asks for at least half successes. Later parts of the
paper (§13.4, Lemma 13.14, Lemma 13.29, Proposition 13.40, Lemma 13.44) use the
same argument with any prescribed success fraction `1 - q`, `q > 0`; the
cross-blueprint audit XR-1 records this as the contract
`lemma-2.9#prescribed-density`. The proof is the printed one with the
quarter thresholds replaced by `q/2`: the fine failure probability and the
coarse threshold are chosen in terms of `q` and the rate `B`.

Every existing E-24 statement is unchanged; this file only adds the
fraction-parametrized versions.
-/

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP Set Classical TopologicalSpace

namespace PositiveQMetric

private theorem e24_subset_tail_frac {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (bad : ι → Set Ω)
    {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hsub : ∀ s : Finset ι,
      P.real (⋂ i ∈ s, bad i) ≤ Real.exp (-((B + 1) / q) * s.card)) :
    P.real {ω | q * Fintype.card ι ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ≤
      Real.exp (-B * Fintype.card ι) := by
  classical
  let choices := (Finset.univ : Finset ι).powerset.filter
    (fun s => q * Fintype.card ι ≤ (s.card : ℝ))
  have hcover : {ω | q * Fintype.card ι ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ⊆
      ⋃ s ∈ choices, ⋂ i ∈ s, bad i := by
    intro ω hω
    refine Set.mem_iUnion.2 ⟨Finset.univ.filter (fun i => ω ∈ bad i),
      Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hω⟩
    · simp only [Set.mem_iInter]
      exact fun i hi => (Finset.mem_filter.1 hi).2
  have hterm (s : Finset ι) (hs : s ∈ choices) :
      P.real (⋂ i ∈ s, bad i) ≤ Real.exp (-(B + 1) * Fintype.card ι) := by
    refine (hsub s).trans (Real.exp_le_exp.2 ?_)
    have hc : q * Fintype.card ι ≤ (s.card : ℝ) := (Finset.mem_filter.1 hs).2
    have hB1 : (0 : ℝ) ≤ B + 1 := by linarith
    have h1 : (B + 1) * Fintype.card ι ≤ (B + 1) / q * s.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq]
      have := mul_le_mul_of_nonneg_left hc hB1
      linarith
    linarith
  have hc : choices.card ≤ 2 ^ Fintype.card ι := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_powerset, Finset.card_univ])
  have hpow : (2 : ℝ) ^ Fintype.card ι ≤ Real.exp (Fintype.card ι : ℝ) := by
    calc
      (2 : ℝ) ^ Fintype.card ι ≤ (Real.exp 1) ^ Fintype.card ι := by
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (Fintype.card ι : ℝ) := by rw [← Real.exp_nat_mul]; simp
  calc
    P.real _ ≤ P.real (⋃ s ∈ choices, ⋂ i ∈ s, bad i) :=
      measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ s ∈ choices, P.real (⋂ i ∈ s, bad i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ choices, Real.exp (-(B + 1) * Fintype.card ι) :=
      Finset.sum_le_sum hterm
    _ = (choices.card : ℝ) * Real.exp (-(B + 1) * Fintype.card ι) := by
      simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Fintype.card ι * Real.exp (-(B + 1) * Fintype.card ι) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_nonneg _)
    _ ≤ Real.exp (Fintype.card ι : ℝ) *
        Real.exp (-(B + 1) * Fintype.card ι) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = Real.exp (-B * Fintype.card ι) := by rw [← Real.exp_add]; congr 1; ring

/-- Fine labels with a prescribed failure fraction `q > 0`: if the independent
fine failure probabilities are at most `exp(-(B+1)/q)`, then at least `qN`
fine failures has probability at most `exp(-BN)`. -/
theorem e24_fine_failure_tail_frac {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (bad : ι → Set Ω)
    (hind : iIndepSet bad P) {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hp : ∀ i, P.real (bad i) ≤ Real.exp (-((B + 1) / q))) :
    P.real {ω | q * Fintype.card ι ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ≤
      Real.exp (-B * Fintype.card ι) := by
  classical
  apply e24_subset_tail_frac P bad hq hB
  intro s
  rw [Measure.real, hind.meas_biInter s, ENNReal.toReal_prod]
  calc
    ∏ i ∈ s, (P (bad i)).toReal ≤ ∏ _i ∈ s, Real.exp (-((B + 1) / q)) :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => hp i)
    _ = Real.exp (-((B + 1) / q) * s.card) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring

/-- Correlated Gaussian coarse blocks with a prescribed failure fraction
`q > 0`: the deterministic threshold `(C + √(2V(B+1)))/q` makes at least `qN`
coarse failures have probability at most `exp(-BN)`. No independence of the
coarse fields is used. -/
theorem e24_coarse_failure_tail_frac {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι × T → Ω → ℝ)
    (hX : IsGaussianProcess X P) (h0 : ∀ i t, ∫ ω, X (i, t) ω ∂P = 0)
    (hc : ∀ i ω, Continuous (fun t => X (i, t) ω))
    (hI : ∀ i, Integrable (fun ω => ⨆ t, X (i, t) ω) P)
    (hnonneg : ∀ i ω, 0 ≤ ⨆ t, X (i, t) ω)
    {C V B q : ℝ} (hC : 0 ≤ C) (hV : 0 < V) (hB : 0 ≤ B) (hq : 0 < q)
    (hmean : ∀ i, ∫ ω, (⨆ t, X (i, t) ω) ∂P ≤ C)
    (K : ι → ι → ℝ)
    (hcov : ∀ i j t u, cov[X (i, t), X (j, u); P] ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j ≤ V) :
    P.real {ω | q * Fintype.card ι ≤
      ((Finset.univ.filter (fun i =>
        (C + Real.sqrt (2 * V * (B + 1))) / q < ⨆ t, X (i, t) ω)).card : ℝ)} ≤
      Real.exp (-B * Fintype.card ι) := by
  classical
  by_cases hn : Fintype.card ι = 0
  · simp only [hn, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  let d := Real.sqrt (2 * V * (B + 1))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = 2 * V * (B + 1) := Real.sq_sqrt (by positivity)
  have hthreshold : 0 ≤ (C + d) / q := by positivity
  have hsub : {ω | q * Fintype.card ι ≤
      ((Finset.univ.filter (fun i => (C + d) / q < ⨆ t, X (i, t) ω)).card : ℝ)} ⊆
      {ω | C * Fintype.card ι + d * Fintype.card ι ≤ ∑ i, ⨆ t, X (i, t) ω} := by
    intro ω hω
    let s := Finset.univ.filter (fun i => (C + d) / q < ⨆ t, X (i, t) ω)
    have hs : (C + d) / q * (s.card : ℝ) ≤ ∑ i, ⨆ t, X (i, t) ω := by
      calc
        (C + d) / q * (s.card : ℝ) = ∑ _i ∈ s, (C + d) / q := by
          simp [nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ s, ⨆ t, X (i, t) ω :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
        _ ≤ ∑ i, ⨆ t, X (i, t) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => hnonneg i ω)
    have hmul := mul_le_mul_of_nonneg_left hω hthreshold
    have hq' : (C + d) / q * (q * Fintype.card ι) = (C + d) * Fintype.card ι := by
      field_simp
    change C * Fintype.card ι + d * Fintype.card ι ≤ _
    change (C + d) / q * (s.card : ℝ) ≤ _ at hs
    change (C + d) / q * (q * Fintype.card ι) ≤ (C + d) / q * (s.card : ℝ) at hmul
    nlinarith
  have ht := e24_coarse_sum_tail P X hX h0 hc hI hV.le hmean K hcov hrow
    (u := d * Fintype.card ι) (by positivity)
  have he : -(d * Fintype.card ι) ^ 2 / (2 * (V * Fintype.card ι)) =
      -(B + 1) * Fintype.card ι := by
    rw [mul_pow, hd2]
    field_simp
  rw [he] at ht
  calc
    P.real _ ≤ P.real {ω | C * Fintype.card ι + d * Fintype.card ι ≤
        ∑ i, ⨆ t, X (i, t) ω} := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Real.exp (-(B + 1) * Fintype.card ι) := ht
    _ ≤ Real.exp (-B * Fintype.card ι) := Real.exp_le_exp.2 (by nlinarith)

private theorem e24_failure_split_frac {Ω ι : Type*} [Fintype ι]
    (bad full : ι → Set Ω) (f : ι → Ω → ℝ) (M q : ℝ)
    (htransfer : ∀ i ω, ω ∉ bad i → f i ω ≤ M → ω ∈ full i) :
    {ω | ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) <
      (1 - q) * Fintype.card ι} ⊆
      {ω | q / 2 * Fintype.card ι ≤
        ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ)} ∪
      {ω | q / 2 * Fintype.card ι ≤
        ((Finset.univ.filter (fun i => M < f i ω)).card : ℝ)} := by
  classical
  intro ω hω
  have hsub : Finset.univ.filter (fun i => ω ∉ full i) ⊆
      (Finset.univ.filter (fun i => ω ∈ bad i)) ∪
        (Finset.univ.filter (fun i => M < f i ω)) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    by_cases hb : ω ∈ bad i
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
    · have hf : M < f i ω := lt_of_not_ge fun hm => hi' (htransfer i ω hb hm)
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => ω ∈ full i)
  simp only [Finset.card_univ] at hsum
  have hr : (((Finset.univ.filter (fun i => ω ∉ full i)).card : ℝ)) ≤
      ((Finset.univ.filter (fun i => ω ∈ bad i)).card : ℝ) +
        ((Finset.univ.filter (fun i => M < f i ω)).card : ℝ) := by exact_mod_cast hcard
  have hs : ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) +
      ((Finset.univ.filter (fun i => ω ∉ full i)).card : ℝ) = Fintype.card ι := by
    exact_mod_cast hsum
  simp only [mem_union, mem_ofPred_eq]
  by_contra hn
  push Not at hn
  change ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) < _ at hω
  linarith

/-- The finite-label conclusion of Lemma 2.9 with a prescribed success fraction
`1 - q`: fewer than `(1-q)N` full successes has probability at most
`2 exp(-BN)` once the fine failure probability is at most `exp(-2(B+1)/q)`
and the coarse threshold is `2(C + √(2V(B+1)))/q`. -/
theorem e24_annular_density_frac {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace T] [CompactSpace T] [SeparableSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι × T → Ω → ℝ)
    (hX : IsGaussianProcess X P) (h0 : ∀ i t, ∫ ω, X (i, t) ω ∂P = 0)
    (hc : ∀ i ω, Continuous (fun t => X (i, t) ω))
    (hI : ∀ i, Integrable (fun ω => ⨆ t, X (i, t) ω) P)
    (hnonneg : ∀ i ω, 0 ≤ ⨆ t, X (i, t) ω)
    {C V B q : ℝ} (hC : 0 ≤ C) (hV : 0 < V) (hB : 0 ≤ B) (hq : 0 < q)
    (hmean : ∀ i, ∫ ω, (⨆ t, X (i, t) ω) ∂P ≤ C)
    (K : ι → ι → ℝ)
    (hcov : ∀ i j t u, cov[X (i, t), X (j, u); P] ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j ≤ V)
    (bad full : ι → Set Ω) (hind : iIndepSet bad P)
    (hp : ∀ i, P.real (bad i) ≤ Real.exp (-((B + 1) / (q / 2))))
    (htransfer : ∀ i ω, ω ∉ bad i →
      (⨆ t, X (i, t) ω) ≤ (C + Real.sqrt (2 * V * (B + 1))) / (q / 2) → ω ∈ full i) :
    P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full i)).card : ℝ) <
      (1 - q) * Fintype.card ι} ≤ 2 * Real.exp (-B * Fintype.card ι) := by
  have hq2 : 0 < q / 2 := by positivity
  have hsplit := e24_failure_split_frac bad full (fun i ω => ⨆ t, X (i, t) ω)
    ((C + Real.sqrt (2 * V * (B + 1))) / (q / 2)) q htransfer
  have hf := e24_fine_failure_tail_frac P bad hind hq2 hB hp
  have hg := e24_coarse_failure_tail_frac P X hX h0 hc hI hnonneg hC hV hB hq2 hmean K
    hcov hrow
  exact (measureReal_mono hsplit (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

/-- Source-facing finite estimate of Lemma 2.9 with a prescribed success
fraction `1 - q`, for the actual white-noise coarse increments. As in
`e24_source_density`, covariance, mean, Gaussianity and fine-label
independence are proved, not assumed; θ and M are chosen from `q` and `B`
before the number, radii, centers and allowed cutoffs. -/
theorem e24_source_density_frac {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R : ℝ} (hR : 0 ≤ R) (U : Set (Rd d)) (δ : ℝ)
    (Cutoff : Scale → Type*) (mollifier : ∀ r, Cutoff r → ProbabilityMeasure (Rd d))
    (G : ∀ r, Cutoff r → Rd d → Rd d → Ω → ℝ)
    (hG : ∀ r η z, E24IsCoarseIncrement P W K (e24SplitScale γ r) (mollifier r η) z (G r η z))
    (bad : Θ → ∀ r, Cutoff r → Rd d → Set Ω)
    (full : Θ → ℝ → ∀ r, Cutoff r → Rd d → Set Ω)
    (hquant : ∀ p : ℝ, 0<p → ∃ θ, ∀ r μ z, P.real (bad θ r μ z) ≤ p)
    (htransfer : ∀ θ M r μ z ω, ω ∉ bad θ r μ z →
      (∀ u v : Osc.box (0 : Rd d) R,
        |G r μ z (z+r.1 • (u : Rd d)) ω-G r μ z (z+r.1 • (v : Rd d)) ω| ≤ M) →
      ω ∈ full θ M r μ z)
    {q : ℝ} (hq : 0 < q) (B : ℝ) :
    ∃ θ M, 0<M ∧ ∀ {N : ℕ} (r : Fin N → Scale) (z : Fin N → Rd d)
      (μ : ∀ i, Cutoff (r i)),
      (∀ i j, i<j → (r j).1 ≤ (1/2:ℝ)^(j.val-i.val)*(r i).1) →
      Pairwise (fun i j => Disjoint (e24Footprint U δ (z i) (r i))
        (e24Footprint U δ (z j) (r j))) →
      E24PermittedLabels P W (fun i => e24Footprint U δ (z i) (r i))
        (fun i => e24SplitScale γ (r i)) (fun i => bad θ (r i) (μ i) (z i)) →
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full θ M (r i) (μ i) (z i))).card : ℝ) <
        (1 - q) * N} ≤ 2*Real.exp (-B*N) := by
  obtain ⟨C,hC,hmean⟩ := e24_coarse_uniform_mean K γ hR
  obtain ⟨A,hA,hcov⟩ := e24_actual_covariance_decay K γ hR
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  obtain ⟨θ,hθ⟩ := hquant (Real.exp (-((B'+1)/(q/2)))) (Real.exp_pos _)
  let M := (C+Real.sqrt (2*(4*A)*(B'+1)))/(q/2)
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨θ,2*M,by positivity,?_⟩
  intro N r z μ hdec hS hperm
  let T := Osc.box (0 : Rd d) R
  have : Nonempty T := ⟨⟨0,by simpa [T,Osc.box] using fun _ : Fin d => hR⟩⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp (Osc.isCompact_box 0 R)
  let Y : Fin N × T → Ω → ℝ := fun p ω =>
    G (r p.1) (μ p.1) (z p.1) (z p.1+(r p.1).1 • (p.2 : Rd d)) ω
  let X : Fin N × (T ⊕ T) → Ω → ℝ := fun p ω => e24Signed (fun t => Y (p.1,t) ω) p.2
  have hY : IsGaussianProcess Y P :=
    (e24_coarse_joint_gaussian hW K (fun i => e24SplitScale γ (r i))
      (fun i => mollifier (r i) (μ i)) z
      (fun i => G (r i) (μ i) (z i)) (fun i => hG _ _ _)).comp_right
        (fun p : Fin N × T => (p.1,z p.1+(r p.1).1 • (p.2 : Rd d)))
  have hYc (i : Fin N) (ω : Ω) : Continuous (fun t : T => Y (i,t) ω) :=
    ((hG (r i) (μ i) (z i)).1 ω).comp
      ((continuous_const : Continuous (fun _ : T => z i)).add
        (continuous_subtype_val.const_smul (r i).1))
  have he (i : Fin N) (ω : Ω) : (⨆ t, X (i,t) ω) = ⨆ t : T, |Y (i,t) ω| :=
    e24_signed_sup _ (hYc i ω)
  have h0 (i : Fin N) (t : T ⊕ T) : ∫ ω, X (i,t) ω ∂P = 0 := by
    have hz (u : T) : ∫ ω, Y (i,u) ω ∂P = 0 :=
      (integral_congr_ae ((hG _ _ _).2.2.2 _)).trans (hW.integral_eq_zero _)
    cases t with
    | inl u => exact hz u
    | inr u => simpa [X,e24Signed,integral_neg] using congrArg Neg.neg (hz u)
  have hI (i : Fin N) : Integrable (fun ω => ⨆ t, X (i,t) ω) P := by
    simp_rw [he]
    exact (hmean P W hW (r i) (mollifier (r i) (μ i)) (z i) _ (hG _ _ _)).1
  have hm (i : Fin N) : ∫ ω, (⨆ t, X (i,t) ω) ∂P ≤ C := by
    simp_rw [he]
    exact (hmean P W hW (r i) (mollifier (r i) (μ i)) (z i) _ (hG _ _ _)).2
  have hn (i : Fin N) (ω : Ω) : 0 ≤ ⨆ t, X (i,t) ω := by
    rw [he]
    exact (abs_nonneg _).trans (le_ciSup (isCompact_range (hYc i ω).abs).bddAbove
      (Classical.choice inferInstance))
  have hc (i j : Fin N) (u v : T ⊕ T) :
      cov[X (i,u),X (j,v);P] ≤ A*(1/2:ℝ)^Nat.dist i.val j.val := by
    have hh (u v : T) := hcov P W hW r z (fun i => mollifier (r i) (μ i))
      (fun i => G (r i) (μ i) (z i)) (fun i => hG _ _ _) hdec i j u v
    have habs : |cov[X (i,u),X (j,v);P]| ≤ A*(1/2:ℝ)^Nat.dist i.val j.val := by
      cases u <;> cases v <;>
        simpa [X,Y,e24Signed,covariance_neg_left,covariance_neg_right] using hh _ _
    exact (le_abs_self _).trans habs
  have ht := e24_annular_density_frac P X (e24_signed_gaussian hY) h0
    (fun i ω => e24_signed_continuous (hYc i ω)) hI hn hC.le
    (by positivity : 0<4*A) hB' hq hm (fun i j => A*(1/2:ℝ)^Nat.dist i.val j.val) hc
    (fun i => e24_half_distance_fin_row i hA.le)
    (fun i => bad θ (r i) (μ i) (z i)) (fun i => full θ (2*M) (r i) (μ i) (z i))
    (e24_permitted_labels_independent hW _ _ hS _ hperm) (fun i => hθ _ _ _)
    (fun i ω hb hs => htransfer θ (2*M) _ _ _ ω hb
      (fun u v => e24_oscillation_of_sup (hYc i ω) (by simpa only [← he] using hs) u v))
  simp only [Fintype.card_fin] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (by simpa only [neg_mul] using (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (Nat.cast_nonneg N))))) (by norm_num))

end PositiveQMetric
