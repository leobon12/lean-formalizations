import AlmostSureLFPP.BorPath

/-! # Step C11: the relations in the limit coupling of one stage, for a general cutoff (after `L6Rel`) -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology Metric TopologicalSpace
open scoped ENNReal

namespace AlmostSureLFPP.Bor

open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2 SupercriticalLQGUniqueness.B2.PfeLocal
open LQGMetric LQGMetric.Blueprint LQGMetric.DFGPS LQGMetric.DFGPS.L217 LQGMetric.GM.Bilip
open LQGMetric.LFPP PfeWeyl
open Uniqueness.Toolkit.CompactPathInfimum

/-- **The relations in the limit coupling of one stage.** -/
theorem b6_stage_rel {ξ : ℝ} (hξ : 0 ≤ ξ) (a : ℕ → Set.Ioi (0 : ℝ)) (J : ℕ → DistC → C(ℂ, ℝ))
    (e : ℕ → Set.Ioi (0 : ℝ)) (hJ : Cutoff J e) (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    {μ : Measure DistC} [IsProbabilityMeasure μ] (hμ : IsNormalizedWPGFF id μ)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h' : Ω' → DistC} (hh'm : Measurable h') (hh'law : P'.map h' = μ)
    {hN : ℕ → Ω' → DistC} (hNm : ∀ n, Measurable (hN n)) (hNlaw : ∀ n, P'.map (hN n) = μ)
    (hpair : ∀ φ : TestC, ∀ᵐ ω ∂P', Tendsto (fun n => hN n ω φ) atTop (𝓝 (h' ω φ)))
    {L : Ω' → LSCMetric} (hL : Measurable L)
    (hconv : ∀ᵐ ω ∂P', Tendsto (fun n => normalizedLFPPMetric ξ (a n) (J n (hN n ω)))
      atTop (𝓝 (L ω)))
    (hsmall : ∀ᵐ ω ∂P', Sand (fun n => normalizedLFPPMetric ξ (a n) (J n (hN n ω))) (L ω))
    (S : L6Geo) {g₀ : L6S → DistC} (hg₀ : Measurable g₀)
    (hind : ∀ n, Indep ((l6G S).comap (pairJ ⊤) ⊔
        MeasurableSpace.comap (b6An ξ a J e S n) inferInstance)
      ((l6H S g₀).comap (pairJ ⊤) ⊔ MeasurableSpace.comap (b6Bn ξ a J e S g₀ n) inferInstance)
      μ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (μs : ℕ → ProbabilityMeasure (L6Lam S.R × L6Y))
      (ρ : ProbabilityMeasure (L6Lam S.R × L6Y)),
      (∀ n, (μs n : Measure (L6Lam S.R × L6Y)) = P'.map fun ω =>
        (l6Λ S ξ g₀ h' L ω, l6Yn hN (b6An ξ a J e S) (b6Bn ξ a J e S g₀) (ψ n) ω)) ∧
      Tendsto μs atTop (𝓝 ρ) ∧
      (ρ : Measure (L6Lam S.R × L6Y)).map Prod.fst = P'.map (l6Λ S ξ g₀ h' L) ∧
      Indep ((l6G S).comap (fun p : L6Lam S.R × L6Y => p.2.1) ⊔
          MeasurableSpace.comap (fun p : L6Lam S.R × L6Y => p.2.2.1) inferInstance)
        ((l6H S g₀).comap (fun p : L6Lam S.R × L6Y => p.2.1) ⊔
          MeasurableSpace.comap (fun p : L6Lam S.R × L6Y => p.2.2.2) inferInstance)
        (ρ : Measure (L6Lam S.R × L6Y)) ∧
      ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), l6GoodA S p ∧ l6GoodB S ξ p ∧ p.2.1 = p.1.1 := by
  -- the errors and the extraction
  have hpairJ := l6_ae_tendsto_pairJ hpair
  have hrecwp := (isNormalizedAt_recenter hμ.1 S.hr S.z).1
  have hN2m : Measurable (S.N2 g₀) :=
    (isGFFPlusBddCont_sub_ofCont hrecwp (S.measurable_Fb hg₀) (S.bound_Fb g₀)).1
  have hB := l6_prob_of_ae (E := fun n g => b6ErrB S J n g₀ g)
    (fun n => measurable_b6ErrB S n (hJ.meas n) hg₀ hN2m) (Eventually.of_forall fun g => b6_errB_tendsto hJ S g₀ g) hNm hNlaw
  have hC := l6_prob_comp hh'm hh'law hNm hNlaw hpairJ S.cA S.measurable_cA
  have hU := l6_prob_comp hh'm hh'law hNm hNlaw hpairJ (S.u g₀) (S.measurable_u hg₀)
  have hE := l6_tendsto_measure_add (l6_tendsto_measure_add hB hC) hU
  obtain ⟨ψ₀, hψ₀, hE0⟩ := l6_exists_subseq_ae hE
  -- the coupling
  have hΛ := measurable_l6Λ S ξ hg₀ hh'm hL
  obtain ⟨ψ₁, hψ₁, μs, ρ, hμs, hlim, hmarg, hindρ⟩ := l6_exists_coupling hΛ
    (hN := fun n => hN (ψ₀ n)) (fun n => hNm _) (fun n => hNlaw _)
    (An := fun n => b6An ξ a J e S (ψ₀ n)) (Bn := fun n => b6Bn ξ a J e S g₀ (ψ₀ n))
    (fun n => measurable_b6An _ _ _ hJ _ _)
    (fun n => (measurable_b6ObsFn _ _ _ _ (hJ.meas _) _).comp hN2m)
    ⟨l6G S, l6G_le S⟩ ⟨l6H S g₀, l6H_le S hg₀⟩ (fun n => hind (ψ₀ n))
  set ψ : ℕ → ℕ := fun n => ψ₀ (ψ₁ n) with hψdef
  have hψ : StrictMono ψ := hψ₀.comp hψ₁
  refine ⟨ψ, hψ, μs, ρ, hμs, hlim, hmarg, hindρ, ?_⟩
  -- measurability of the sequence
  have hYm : ∀ n, Measurable fun ω =>
      (l6Λ S ξ g₀ h' L ω, l6Yn hN (b6An ξ a J e S) (b6Bn ξ a J e S g₀) (ψ n) ω) := fun n =>
    hΛ.prodMk (((measurable_pairJ ⊤).comp (hNm _)).prodMk
      (((measurable_b6An _ _ _ hJ _ _).comp (hNm _)).prodMk
        (((measurable_b6ObsFn _ _ _ _ (hJ.meas _) _).comp hN2m).comp (hNm _))))
  -- the pathwise good set
  have hgood : ∀ᵐ ω ∂P',
      Tendsto (fun n => normalizedLFPPMetric ξ (a (ψ n)) (J (ψ n) (hN (ψ n) ω))) atTop
        (𝓝 (L ω)) ∧
      Sand (fun n => normalizedLFPPMetric ξ (a (ψ n)) (J (ψ n) (hN (ψ n) ω))) (L ω) ∧
      Tendsto (fun n => b6ErrB S J (ψ n) g₀ (hN (ψ n) ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => S.cA (hN (ψ n) ω)) atTop (𝓝 (S.cA (h' ω))) ∧
      Tendsto (fun n => S.u g₀ (hN (ψ n) ω)) atTop (𝓝 (S.u g₀ (h' ω))) ∧
      Tendsto (fun n => pairJ ⊤ (hN (ψ n) ω)) atTop (𝓝 (pairJ ⊤ (h' ω))) := by
    filter_upwards [hconv, hsmall, hE0, hpairJ] with ω h1 h2 h3 h4
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    have hψ₁t : Tendsto ψ₁ atTop atTop := hψ₁.tendsto_atTop
    have h3' := h3.comp hψ₁t
    have hsq : ∀ {b c d' : ℕ → ℝ}, (∀ n, 0 ≤ b n) → (∀ n, 0 ≤ c n) →
        (∀ n, 0 ≤ d' n) → Tendsto (fun n => b n + c n + d' n) atTop (𝓝 0) →
        Tendsto b atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) ∧
          Tendsto d' atTop (𝓝 0) := by
      intro b c d' hb hc hd h
      refine ⟨?_, ?_, ?_⟩ <;>
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => ?_)
          (fun n => ?_) <;> simp only [] <;>
        linarith [hb n, hc n, hd n]
    obtain ⟨hB', hC', hU'⟩ := hsq (fun n => norm_nonneg _)
      (fun n => norm_nonneg _) (fun n => norm_nonneg _) h3'
    refine ⟨h1.comp hψt, h2.comp hψt, hB', ?_, ?_,
      h4.comp hψt⟩
    · exact tendsto_iff_norm_sub_tendsto_zero.2 hC'
    · exact tendsto_iff_norm_sub_tendsto_zero.2 hU'
  have hJψ := hJ.comp hψ.tendsto_atTop
  have heψ : Tendsto (fun n => (e (ψ n) : ℝ)) atTop (𝓝 0) := he.comp hψ.tendsto_atTop
  -- R0: the field coordinates
  have hR0 : ∀ c : CoordJ, ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), p.2.1 c - p.1.1 c = 0 :=
    fun c => l6_ae_eq_zero_of_tendsto hYm hμs hlim
      ((continuous_apply c).comp (continuous_fst.comp continuous_snd) |>.sub
        ((continuous_apply c).comp (continuous_fst.comp continuous_fst)))
      (by
        filter_upwards [hgood] with ω hω
        have := (continuous_apply c).continuousAt.tendsto.comp hω.2.2.2.2.2
        simpa [l6Yn, l6Λ] using this.sub_const (pairJ ⊤ (h' ω) c))
  -- A side
  have hA1 : ∀ d : L5Code, l5Rect d.1 ⊆ (S.V₁ : Set ℂ) →
      ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), p.1 ∈ univ → p.1.2.2.1 d ≤ p.2.2.1 d := by
    intro d hd
    refine l6_ae_ge_of_liminf hYm hμs hlim
      ((continuous_apply d).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      ((continuous_apply d).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      isOpen_univ ?_
    filter_upwards [hgood] with ω hω _
    exact b6_pathA_lower hJψ heψ S hω.1 hω.2.2.2.1 hd
  have hA2 : ∀ (c : L5Code) (k : ℕ), l5Rect (l6Enlarge c k).1 ⊆ (S.V₁ : Set ℂ) →
      ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), p.1 ∈ univ →
        p.2.2.1 (l6Enlarge c k) ≤ p.1.2.2.1 (l6Enlarge c (k + 1)) := by
    intro c k hd
    refine l6_ae_le_of_limsup hYm hμs hlim
      ((continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      ((continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      isOpen_univ ?_
    filter_upwards [hgood] with ω hω _
    exact b6_pathA_upper hJψ heψ S hω.1 hω.2.1 hω.2.2.2.1 c hd
  -- B side
  have hB1 : ∀ (d : L5Code) (j : ℕ) (q : ℚ), l5Rect d.1 ⊆ (S.U₁ : Set ℂ) →
      ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)),
        p.1 ∈ {l : L6Lam S.R | ‖l6Res S.R (l6W S.R j) - l.2.2.2‖ < q} →
          ENNReal.ofReal (Real.exp (-(ξ * q))) * p.1.2.1 d ≤ p.2.2.2 (d, j) := by
    intro d j q hd
    refine l6_ae_ge_of_liminf hYm hμs hlim
      ((continuous_apply (d, j)).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top |>.comp
        ((continuous_apply d).comp (continuous_fst.comp continuous_snd)))
      (isOpen_lt (continuous_const.sub (continuous_snd.comp (continuous_snd.comp
        continuous_snd))).norm continuous_const) ?_
    filter_upwards [hgood] with ω hω hq
    exact b6_pathB_lower hξ heψ S hω.1 hω.2.2.1 hω.2.2.2.2.1 hd j hq
  have hB2 : ∀ (c : L5Code) (k j : ℕ) (q : ℚ), l5Rect (l6Enlarge c k).1 ⊆ (S.U₁ : Set ℂ) →
      ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)),
        p.1 ∈ {l : L6Lam S.R | ‖l6Res S.R (l6W S.R j) - l.2.2.2‖ < q} →
          p.2.2.2 (l6Enlarge c k, j) ≤
            ENNReal.ofReal (Real.exp (ξ * q)) * p.1.2.1 (l6Enlarge c (k + 1)) := by
    intro c k j q hd
    refine l6_ae_le_of_limsup hYm hμs hlim
      ((continuous_apply (l6Enlarge c k, j)).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top |>.comp
        ((continuous_apply _).comp (continuous_fst.comp continuous_snd)))
      (isOpen_lt (continuous_const.sub (continuous_snd.comp (continuous_snd.comp
        continuous_snd))).norm continuous_const) ?_
    filter_upwards [hgood] with ω hω hq
    exact b6_pathB_upper hξ heψ S hω.1 hω.2.1 hω.2.2.1 hω.2.2.2.2.1 c hd j hq
  -- collect
  have hR0' : ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), ∀ c : CoordJ, p.2.1 c - p.1.1 c = 0 :=
    ae_all_iff.2 hR0
  have hA1' : ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), ∀ d : L5Code,
      l5Rect d.1 ⊆ (S.V₁ : Set ℂ) → p.1.2.2.1 d ≤ p.2.2.1 d := by
    refine ae_all_iff.2 fun d => ?_
    by_cases hd : l5Rect d.1 ⊆ (S.V₁ : Set ℂ)
    · filter_upwards [hA1 d hd] with p hp _ using hp (mem_univ _)
    · exact Eventually.of_forall fun p h => absurd h hd
  have hA2' : ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), ∀ (c : L5Code) (k : ℕ),
      l5Rect (l6Enlarge c k).1 ⊆ (S.V₁ : Set ℂ) →
        p.2.2.1 (l6Enlarge c k) ≤ p.1.2.2.1 (l6Enlarge c (k + 1)) := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun k => ?_
    by_cases hd : l5Rect (l6Enlarge c k).1 ⊆ (S.V₁ : Set ℂ)
    · filter_upwards [hA2 c k hd] with p hp _ using hp (mem_univ _)
    · exact Eventually.of_forall fun p h => absurd h hd
  have hB1' : ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), ∀ (d : L5Code) (j : ℕ) (q : ℚ),
      l5Rect d.1 ⊆ (S.U₁ : Set ℂ) → ‖l6Res S.R (l6W S.R j) - p.1.2.2.2‖ < q →
        ENNReal.ofReal (Real.exp (-(ξ * q))) * p.1.2.1 d ≤ p.2.2.2 (d, j) := by
    refine ae_all_iff.2 fun d => ae_all_iff.2 fun j => ae_all_iff.2 fun q => ?_
    by_cases hd : l5Rect d.1 ⊆ (S.U₁ : Set ℂ)
    · filter_upwards [hB1 d j q hd] with p hp _ hq using hp hq
    · exact Eventually.of_forall fun p h => absurd h hd
  have hB2' : ∀ᵐ p ∂(ρ : Measure (L6Lam S.R × L6Y)), ∀ (c : L5Code) (k j : ℕ) (q : ℚ),
      l5Rect (l6Enlarge c k).1 ⊆ (S.U₁ : Set ℂ) → ‖l6Res S.R (l6W S.R j) - p.1.2.2.2‖ < q →
        p.2.2.2 (l6Enlarge c k, j) ≤
          ENNReal.ofReal (Real.exp (ξ * q)) * p.1.2.1 (l6Enlarge c (k + 1)) := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun k => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun q => ?_
    by_cases hd : l5Rect (l6Enlarge c k).1 ⊆ (S.U₁ : Set ℂ)
    · filter_upwards [hB2 c k j q hd] with p hp _ hq using hp hq
    · exact Eventually.of_forall fun p h => absurd h hd
  filter_upwards [hR0', hA1', hA2', hB1', hB2'] with p h0 h1 h2 h3 h4
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, funext fun c => sub_eq_zero.1 (h0 c)⟩

end AlmostSureLFPP.Bor
