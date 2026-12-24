/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Supplement.WalkInfLocal
import InteractingSLE.Spec.Supplement.WalkInfChart
import InteractingSLE.Spec.Supplement.WalkSideDom

/-!
# Theorem 1.4's walk leaves: `WalkPrefixSideStatement` from Theorems 1.2–1.3

Packet PROVE-T14-WALKINF. PROVE-T14-WALKSIDE reduced `WalkBdry.WalkPrefixSideStatement θ right` to two inputs about the
capped program of the walk (`WalkSide.walkPrefixSideStatement_of_prefix`). Its proof (`WalkSide.ae_prefix_limit`) uses
input (A) only at the instructions `ℓ` that are unstopped angle-`θ` flows of the walk. Here:

* `ae_prefix_limit_on`, `walkPrefixSideStatement_of_on`: `WalkSide.ae_prefix_limit` and
  `WalkSide.walkPrefixSideStatement_of_inputs` verbatim, with input (A) in the restricted form
  `PrefixMarkedLocalOnStatement` (proved, `prefixMarkedLocalOnStatement_of_thm12_thm13`);
* **`walkPrefixSideStatement_of_thm12_thm13`**: `WalkBdry.WalkPrefixSideStatement θ right` for every `θ ∈ [−π/2, π/2]`
  from Theorems 1.2 (parametric) and 1.3 alone (R48: Theorem 1.4 only): (A) by
  `prefixMarkedLocalOnStatement_of_thm12_thm13`,
  (B) by `prefixChartVersionStatement_of_mem`, the chart-domain statement by `WalkSide.prefixChartDomStatement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Metric
open scoped NNReal ENNReal
open QuantumZipper (H chiC)
open LQGMetric (TestOn DistOn)

universe u

namespace InteractingSLE.Theorem14.WalkInf

open Exist.StagedLaw Exist.Staged Restart LocalSets WalkSide

section Prefix

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {Ω : Type u} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens}
  {E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞} {u₀ : ℂ → ℝ} {A : Ω → Set ℂ} {g : Ω → DistOn upperHalfPlaneOpens}

/-- **The walk's mean through the prefix chart, for one instruction `ℓ` and one rational time `τ`.** Almost surely on
the capped launch event, the record of the piece stopped at `τ` is good and, for every harmonic representative `v` of
the walk's mean, `v + 𝔥₀ + χ ℓ` read through the prefix chart tends at every real point `y` off the jumps of the stop
word (whose landing point `p` is a point of the prefix or real, near which the walk is the prefix) to the stop word at
`y`. -/
theorem ae_prefix_limit_on (h12p : Exist.Staged.Theorem12ParamStatement.{u}) (h13 : Exist.Theorem13Statement.{u})
    {θ : ℝ} (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) {right : Bool}
    (hA : PrefixMarkedLocalOnStatement.{u} θ right) (hB : PrefixChartVersionStatement.{u} θ right)
    (hC : PrefixChartDomStatement) (hκ : 0 < κ) (hκ4 : κ < 4) (hb : IsPiecewiseConstantBoundaryData b jumps)
    (hh : IsGFFWithBoundaryData P h b jumps)
    (hE : ∀ spec : ExplSpec, IsBoundaryContinuedProgram spec.2.2 → IsStagedHistory κ b jumps P h spec (E spec))
    (hR : ∀ spec : ExplSpec, IsBoundaryContinuedProgram spec.2.2 → StagedPiecesRegular κ b jumps P spec (E spec))
    (hreg : ∀ (spec : ExplSpec) (k : ℕ) (ω : Ω), IsRegularDriver (E spec k ω))
    (hu₀ : IsBoundedHarmonicExtension b jumps u₀) (hAm : Measurable[mΩ, hittingSigma] A)
    (hAae : ∀ᵐ ω ∂P, A ω = WalkLaw.walkSet κ b jumps (boundaryWalkSpec b jumps θ right)
      (E (boundaryWalkSpec b jumps θ right)) ω)
    (hg : IsLocalSetMean A (WholeField.centredField h u₀) P g) (ℓ : ℕ) (τ : ℚ≥0) :
    ∃ β : Ω → BoundaryWord, ∀ᵐ ω ∂P,
      ω ∈ capEvent κ b jumps (boundaryWalkSpec b jumps θ right) (E (boundaryWalkSpec b jumps θ right)) ℓ τ →
      LocalExt.IsDrvGood (recHist (recOf ((τ : ℝ≥0) : ℝ≥0∞) (E (boundaryWalkSpec b jumps θ right) ℓ ω))) ∧
      ∀ v : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd v (H \ A ω) →
        (∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ A ω → g ω φ = ∫ z, v z * φ z) →
        ∀ (y : ℝ) (p : ℂ),
          y ∉ (stopWord κ (β ω, θ, recOf ((τ : ℝ≥0) : ℝ≥0∞) (E (boundaryWalkSpec b jumps θ right) ℓ ω))).jumps →
          Tendsto (ExplState.run κ b jumps (capSpec (boundaryWalkSpec b jumps θ right) ℓ θ ((τ : ℝ≥0) : ℝ≥0∞))
            (fun j => E (boundaryWalkSpec b jumps θ right) j ω) (ℓ + 1)).2.2.2.2.1.2.1 (𝓝[H] (y : ℂ)) (𝓝 p) →
          p ∈ WalkLaw.stageSet κ b jumps (capSpec (boundaryWalkSpec b jumps θ right) ℓ θ ((τ : ℝ≥0) : ℝ≥0∞))
            (E (boundaryWalkSpec b jumps θ right)) (ℓ + 1) ω ∪ {z : ℂ | z.im = 0} →
          (∃ r > 0, WalkLaw.walkSet κ b jumps (boundaryWalkSpec b jumps θ right)
            (E (boundaryWalkSpec b jumps θ right)) ω ∩ ball p r ⊆
              WalkLaw.stageSet κ b jumps (capSpec (boundaryWalkSpec b jumps θ right) ℓ θ ((τ : ℝ≥0) : ℝ≥0∞))
                (E (boundaryWalkSpec b jumps θ right)) (ℓ + 1) ω) →
          Tendsto (fun ξ =>
              v ((ExplState.run κ b jumps (capSpec (boundaryWalkSpec b jumps θ right) ℓ θ ((τ : ℝ≥0) : ℝ≥0∞))
                (fun j => E (boundaryWalkSpec b jumps θ right) j ω) (ℓ + 1)).2.2.2.2.1.2.1 ξ) +
              u₀ ((ExplState.run κ b jumps (capSpec (boundaryWalkSpec b jumps θ right) ℓ θ ((τ : ℝ≥0) : ℝ≥0∞))
                (fun j => E (boundaryWalkSpec b jumps θ right) j ω) (ℓ + 1)).2.2.2.2.1.2.1 ξ) +
              chiC κ * (ExplState.run κ b jumps (capSpec (boundaryWalkSpec b jumps θ right) ℓ θ ((τ : ℝ≥0) : ℝ≥0∞))
                (fun j => E (boundaryWalkSpec b jumps θ right) j ω) (ℓ + 1)).2.2.2.2.1.2.2
                ((ExplState.run κ b jumps (capSpec (boundaryWalkSpec b jumps θ right) ℓ θ ((τ : ℝ≥0) : ℝ≥0∞))
                  (fun j => E (boundaryWalkSpec b jumps θ right) j ω) (ℓ + 1)).2.2.2.2.1.2.1 ξ))
            (𝓝[H] (y : ℂ))
            (𝓝 ((stopWord κ (β ω, θ, recOf ((τ : ℝ≥0) : ℝ≥0∞) (E (boundaryWalkSpec b jumps θ right) ℓ ω))).fn y)) := by
  classical
  set w := boundaryWalkSpec b jumps θ right with hwdef
  have hw : IsBoundaryContinuedProgram w.2.2 := isBoundaryContinuedProgram_boundaryWalkSpec b jumps hθ right
  -- the instruction must be an unstopped angle-`θ` flow of the walk, otherwise the event is empty
  by_cases hcond : ℓ < w.2.2.length ∧ w.2.2[ℓ]? = some (Sum.inl (θ, ⊤))
  swap
  · refine ⟨fun _ => default, Eventually.of_forall fun ω hω => absurd ?_ hcond⟩
    obtain ⟨⟨c, θ'⟩, hl⟩ := Option.ne_none_iff_exists'.1 hω.1
    obtain ⟨hins, -, -⟩ := eq_launch_of_launches (κ := κ) (b := b) (jumps := jumps) w _ hl
    obtain ⟨rfl, ht⟩ := WalkLeaf.boundaryWalkSpec_inl hins
    rw [ht] at hins
    exact ⟨(List.getElem?_eq_some_iff.1 hins).1, hins⟩
  obtain ⟨hℓ, hwℓ⟩ := hcond
  set w' := capSpec w ℓ θ ((τ : ℝ≥0) : ℝ≥0∞) with hw'
  have hEw := hE w hw
  have hRw := hR w hw
  have hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens (WholeField.centredField h u₀) P :=
    Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  -- the walk: marked locality; the given version is local
  obtain ⟨hWev, hWo, hWloc⟩ := WalkLeaf.walkMarkedLocalRegAEStatement_of_thm12_thm13 h12p h13 hθ right
    κ hκ hκ4 b jumps hb P h hh E hE hR hreg u₀ hu₀
  have hAc : ∀ᵐ ω ∂P, A ω ⊆ H ∧ IsOpen (H \ A ω) := by
    filter_upwards [hAae, hWo] with ω h1 h2
    rw [h1]
    exact ⟨WalkLaw.walkSet_subset_H _ _ _ _ _ ω, h2⟩
  have hAmark := WalkLaw.isHistoryAvoidanceLocal_congr_ae (hAae.mono fun ω h => h.symm) hWloc
  have hAloc : IsLocalSet A (WholeField.centredField h u₀) P :=
    ((isLocalSet_tfae hh0 hAm hAc).out 1 4).1 hAmark.isAvoidanceLocal
  have hAJ : MeasurableSpace.comap A hittingSigma ≤ aeSigma (pastSigma κ b jumps w (E w) w.2.2.length) P :=
    WalkBdry.hitting_comap_le_aeSigma (WalkBdry.avoid_aeSigma_congr hAae hWev)
  -- the prefix: a version, local and marked for the capped past, and its mean
  have hS' : IsStagedHistory κ b jumps P h w' (E w) := isStagedHistory_capSpec hb hEw (hreg w) hℓ hwℓ
  have h𝓗 : pastSigma κ b jumps w' (E w) (ℓ + 1) ≤ mΩ := hS'.2.1 (ℓ + 1)
  obtain ⟨hBev, hBo, hBloc0⟩ := hA κ hκ hκ4 b jumps hb P h hh E hE hR hreg u₀ hu₀ ℓ τ hℓ hwℓ
  obtain ⟨B, hBH, hBae, hBm⟩ := WalkLaw.exists_version_of_aeSigma
    (fun ω => WalkLaw.stageSet_subset_H κ b jumps w' (E w) (ℓ + 1) ω) hBo hBev
  have hBmp : Measurable[pastSigma κ b jumps w' (E w) (ℓ + 1), hittingSigma] B :=
    WalkMean.measurable_hitting_of_avoid (mΩ := pastSigma κ b jumps w' (E w) (ℓ + 1)) le_rfl hBm
  have hBm' : Measurable[mΩ, hittingSigma] B := hBmp.mono h𝓗 le_rfl
  have hBc : ∀ᵐ ω ∂P, B ω ⊆ H ∧ IsOpen (H \ B ω) := by
    filter_upwards [hBae, hBo] with ω h1 h2
    exact ⟨hBH ω, h1 ▸ h2⟩
  have hBmark := WalkLaw.isHistoryAvoidanceLocal_congr_ae (hBae.mono fun ω h => h.symm) hBloc0
  have hBloc : IsLocalSet B (WholeField.centredField h u₀) P :=
    ((isLocalSet_tfae hh0 hBm' hBc).out 1 4).1 hBmark.isAvoidanceLocal
  obtain ⟨gB, hgB⟩ := IsLocalSet.exists_isLocalSetMean hh0 hBm' hBloc
  -- the chart version and the domain
  obtain ⟨c', hc'c, hc'l, hc'h, hdom, hfwd, hCm, hliftm, hc'eq⟩ := hB κ hκ hκ4 b jumps hb P h hh E hE hR hreg ℓ τ
  have hPR := hRw.ae_pieceRegular
  have hAD : ∀ᵐ ω ∂P, ω ∈ capEvent κ b jumps w (E w) ℓ τ →
      ((c' ω).dom : Set ℂ) ⊆ H \ B ω ∧ IsOpen ((H \ B ω) \ (c' ω).dom) := by
    filter_upwards [hc'eq, hBae, hPR, hBo] with ω hcω hBω hPRω hBoω hω
    have hreg' := pieceRegular_capSpec (fun j => E w j ω) hℓ.le hwℓ hPRω (τ : ℝ≥0)
    have hcc := (GW1RestartFinal.chart_boundaryRange_run w' (fun j => E w j ω) hreg' (ℓ + 1)).1
    have hdis := hC κ b jumps w (fun j => E w j ω) ℓ θ τ hℓ hwℓ hω.1 hω.2 hPRω
    rw [hcω hω, hBω]
    refine ⟨fun z hz => ⟨hcc.dom_subset hz, fun hzB => Set.disjoint_left.1 hdis hz hzB.1⟩, ?_⟩
    refine isOpen_diff_dom hBoω fun z hzH hzcl hzD => ?_
    exact WalkLeaf.mem_stageSet_of_frontier w' (E w) ω hreg' (ℓ + 1) z hzH hzcl hzD
  -- the prefix's own mean
  obtain ⟨β, hgood, hmean⟩ := ae_capMean hκ hb hh hEw (hreg w) hℓ hwℓ (τ : ℝ≥0) hu₀ hBm' hBloc hBmark hc'c hc'l
    hdom hfwd hCm hliftm hc'eq hAD hgB
  have hbumps : ∀ᵐ ω ∂P, ∀ i : ℚ × ℚ × ℚ, ω ∈ capEvent κ b jumps w (E w) ℓ τ →
      tsupport (ratBump i) ⊆ (c' ω).dom →
      gB ω (ratBump i) = (∫ z, ((stopWord κ (β ω, θ, recOf ((τ : ℝ≥0) : ℝ≥0∞) (E w ℓ ω))).mean ((c' ω).1 z) -
        chiC κ * (c' ω).2.2 z) * ratBump i z) - ∫ z, u₀ z * ratBump i z :=
    ae_all_iff.2 fun i => hmean (ratBump i)
  -- the comparison of the walk's mean with the prefix's
  have hBsub : ∀ᵐ ω ∂P, B ω ⊆ A ω := by
    filter_upwards [hBae, hAae] with ω h1 h2
    rw [h1, h2]
    exact stageSet_capSpec_subset_walkSet (E w) ω hℓ hwℓ (hreg w ℓ ω) (τ : ℝ≥0)
  have hmarked : WholeField.IsHistoryAvoidanceLocal
      (MeasurableSpace.comap A hittingSigma ⊔ MeasurableSpace.comap B hittingSigma) (fun ω => A ω ∪ B ω)
      (WholeField.centredField h u₀) P := by
    have hU : ∀ᵐ ω ∂P, WalkLaw.walkSet κ b jumps w (E w) ω = A ω ∪ B ω := by
      filter_upwards [hAae, hBsub] with ω h1 h2
      rw [union_eq_left.2 h2, h1]
    refine WalkMean.isHistoryAvoidanceLocal_of_le_aeSigma (sup_le hAJ ?_)
      (WalkLaw.isHistoryAvoidanceLocal_congr_ae hU hWloc)
    refine le_trans hBmp.comap_le (le_trans ?_ (le_aeSigma _ P))
    exact le_trans (pastSigma_capSpec_le (E w) hℓ.le hwℓ τ) (pastSigma_mono w (E w) (by omega))
  have hAunb : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (A ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (A ω)) z) := by
    filter_upwards [hAae, hPR] with ω h1 h2
    rw [h1, WalkLaw.walkSet_eq_stageSet]
    exact not_isBounded_lowerUnion_stageSet w (E w) ω h2 _
  have hBunb : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (B ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (B ω)) z) := by
    filter_upwards [hBae, hPR] with ω h1 h2
    rw [h1]
    exact not_isBounded_lowerUnion_stageSet w' (E w) ω
      (pieceRegular_capSpec (fun j => E w j ω) hℓ.le hwℓ h2 (τ : ℝ≥0)) _
  have hcmp := Sec7.PocketStopSide.ae_tendsto_sub_of_marked_union hh0 hAm hBm' hAloc hBloc hmarked hAunb hBunb hg hgB
  -- pathwise
  refine ⟨β, ?_⟩
  filter_upwards [hgood, hbumps, hcmp, hc'eq, hAD, hBae, hAae, hgB.2.1, hBsub] with
    ω hgω hbω hcmpω hcω hADω hBω hAω hgBω hBAω
  intro hω
  refine ⟨hgω hω, fun v hv hvg y p hy hT hp hloc => ?_⟩
  obtain ⟨vB, hvB, hvBg⟩ := hgBω
  obtain ⟨hdomB, -⟩ := hADω hω
  have hβs := isSorted_stopWord κ (β ω, θ, recOf ((τ : ℝ≥0) : ℝ≥0∞) (E w ℓ ω))
  set β' := stopWord κ (β ω, θ, recOf ((τ : ℝ≥0) : ℝ≥0∞) (E w ℓ ω)) with hβ'
  have hcm := harmonicOnNhd_chartMean (hc'c ω) (hc'h ω) hβs hu₀.1 (chiC κ)
  have hdH : ((c' ω).dom : Set ℂ) ⊆ H := (hc'c ω).dom_subset
  have hu₀c : ContinuousOn u₀ (c' ω).dom := fun z hz => (hu₀.1 z (hdH hz)).1.continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun z => β'.mean ((c' ω).1 z) - chiC κ * (c' ω).2.2 z) (c' ω).dom := by
    have h1 : ContinuousOn (fun z => β'.mean ((c' ω).1 z) - chiC κ * (c' ω).2.2 z - u₀ z) (c' ω).dom :=
      fun z hz => (hcm z hz).1.continuousAt.continuousWithinAt
    refine (h1.add hu₀c).congr fun z _ => ?_
    simp only [Pi.add_apply]
    ring
  have heq : EqOn vB (fun z => β'.mean ((c' ω).1 z) - chiC κ * (c' ω).2.2 z - u₀ z) (c' ω).dom := by
    refine eqOn_of_ratBump (c' ω).dom.isOpen hdH (hvB.mono hdomB) hcm fun i hi => ?_
    have hiB : tsupport (ratBump i) ⊆ H \ B ω := hi.trans hdomB
    rw [← hvBg _ hiB, hbω i hω hi, ← integral_sub (WholeField.integrable_mul_testOn hfc _ hi)
      (WholeField.integrable_mul_testOn hu₀c _ hi)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  have hpB : p ∈ B ω ∪ {z : ℂ | z.im = 0} := by rw [hBω]; exact hp
  have hpA : p ∈ A ω ∪ {z : ℂ | z.im = 0} := hpB.imp_left fun hz => hBAω hz
  obtain ⟨r, hr, hr'⟩ := hloc
  have hAB : A ω ∩ ball p r ⊆ B ω := by rw [hAω, hBω]; exact hr'
  have hlim := hcmpω v vB hv hvg hvB hvBg p hpA hpB ⟨1, one_pos, fun z hz => hBAω hz.1⟩ ⟨r, hr, hAB⟩
  have hTc : Tendsto (c' ω).2.1 (𝓝[H] (y : ℂ)) (𝓝 p) := by rw [hcω hω]; exact hT
  have key := tendsto_side_of_eqOn (hc'c ω) hdomB hβs heq hlim hy hTc hr hAB
  rw [hcω hω] at key
  exact key

end Prefix

/-! ### The statement -/

/-- **`WalkBdry.WalkPrefixSideStatement θ right` from the restricted prefix input (A) and input (B)** (and the
deterministic chart-domain statement); `WalkSide.walkPrefixSideStatement_of_inputs` with input (A) asked only at the
unstopped flow instructions of the walk, for an angle in `[−π/2, π/2]`. Theorems 1.2–1.3 enter through the walk's
marked locality
(`WalkLeaf.walkMarkedLocalRegAEStatement_of_thm12_thm13`); R48: Theorem 1.4 only. -/
theorem walkPrefixSideStatement_of_on (h12p : Exist.Staged.Theorem12ParamStatement.{u})
    (h13 : Exist.Theorem13Statement.{u}) {θ : ℝ} (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) {right : Bool}
    (hA : PrefixMarkedLocalOnStatement.{u} θ right) (hB : PrefixChartVersionStatement.{u} θ right)
    (hC : PrefixChartDomStatement) : WalkBdry.WalkPrefixSideStatement.{u} θ right := by
  intro κ hκ hκ4 b jumps hb Ω mΩ hSB P hP h hh W' ζ' hcf hζ' E hE hR hreg u₀ hu₀ A hAm hAae g hg
  set w := boundaryWalkSpec b jumps θ right with hwdef
  have key := fun lt : ℕ × ℚ≥0 =>
    ae_prefix_limit_on h12p h13 hθ hA hB hC hκ hκ4 hb hh hE hR hreg hu₀ hAm hAae hg lt.1 lt.2
  choose β hβ using key
  filter_upwards [ae_all_iff.2 hβ] with ω hω
  intro v hv hvg pre post pc hrun τ hτ y p hT hp hloc
  obtain ⟨ℓ, hℓn, θ', hl, hpre, hpc⟩ := exists_launch_of_pieces_eq w (fun j => E w j ω) w.2.2.length hrun
  obtain ⟨hins, -, -⟩ := eq_launch_of_launches (κ := κ) (b := b) (jumps := jumps) w _ hl
  obtain ⟨hθ', hT'⟩ := WalkLeaf.boundaryWalkSpec_inl hins
  rw [hT', hθ'] at hins
  rw [hT'] at hpc
  subst hpc hpre
  have hτζ : ((τ : ℝ≥0) : ℝ≥0∞) < (E w ℓ ω).2 := by
    have := hτ
    simp only [recPiece, le_top, min_eq_right] at this
    exact this
  have hτ' : ((τ : ℝ≥0) : ℝ≥0∞) < min ⊤ (E w ℓ ω).2 := by rwa [min_eq_right le_top]
  have hcap : ω ∈ capEvent κ b jumps w (E w) ℓ τ := ⟨by rw [hl]; exact Option.some_ne_none _, hτζ⟩
  obtain ⟨hgood, hlim⟩ := hω (ℓ, τ) hcap
  have hchart := prefixChart_eq_chart (E w) ω hℓn.le hins hl (hreg w ℓ ω) hτ'
  have hset := prefixSet_eq_stageSet (E w) ω hℓn.le hins hl (hreg w ℓ ω) hτ'
  rw [hset] at hp hloc
  rw [hchart] at hT ⊢
  refine ⟨fun hside => ?_, fun hside => ?_⟩
  · obtain ⟨hval, hnj⟩ := stopWord_leftSide θ (β (ℓ, τ) ω) _ (hreg w ℓ ω) hτ' hgood hside
    have h1 := hlim v hv hvg y p hnj hT hp hloc
    rwa [hval] at h1
  · obtain ⟨hval, hnj⟩ := stopWord_rightSide θ (β (ℓ, τ) ω) _ (hreg w ℓ ω) hτ' hgood hside
    have h1 := hlim v hv hvg y p hnj hT hp hloc
    rwa [hval] at h1


/-- **`WalkBdry.WalkPrefixSideStatement θ right` from Theorems 1.2 (parametric) and 1.3** (R48: Theorem 1.4 only), for
every angle `θ ∈ [−π/2, π/2]`: PROVE-T14-WALKSIDE's two inputs are proved here
(`prefixMarkedLocalOnStatement_of_thm12_thm13`
at the instructions used, `prefixChartVersionStatement_of_mem`). -/
theorem walkPrefixSideStatement_of_thm12_thm13 (h12p : Exist.Staged.Theorem12ParamStatement.{u})
    (h13 : Exist.Theorem13Statement.{u}) {θ : ℝ} (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (right : Bool) :
    WalkBdry.WalkPrefixSideStatement.{u} θ right :=
  walkPrefixSideStatement_of_on h12p h13 hθ (prefixMarkedLocalOnStatement_of_thm12_thm13 h12p h13 hθ right)
    (prefixChartVersionStatement_of_mem hθ right) prefixChartDomStatement

/-- The right walk (`θ = −π/2`): the leaf `hSR`. -/
theorem walkPrefixSideStatement_right_of_thm12_thm13 (h12p : Exist.Staged.Theorem12ParamStatement.{u})
    (h13 : Exist.Theorem13Statement.{u}) : WalkBdry.WalkPrefixSideStatement.{u} (-(Real.pi / 2)) true :=
  walkPrefixSideStatement_of_thm12_thm13 h12p h13 ⟨le_rfl, by linarith [Real.pi_pos]⟩ true

/-- The left walk (`θ = π/2`): the leaf `hSL`. -/
theorem walkPrefixSideStatement_left_of_thm12_thm13 (h12p : Exist.Staged.Theorem12ParamStatement.{u})
    (h13 : Exist.Theorem13Statement.{u}) : WalkBdry.WalkPrefixSideStatement.{u} (Real.pi / 2) false :=
  walkPrefixSideStatement_of_thm12_thm13 h12p h13 ⟨by linarith [Real.pi_pos], le_rfl⟩ false

end InteractingSLE.Theorem14.WalkInf
