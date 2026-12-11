import LBMHigherDim.LBM.CoordClock

/-!
# Target (a9)(iii): the LBM under the coordinate change (Proposition 5.2)

On `Λ*` for both clocks, `F'_s = F_{c² s}` gives `C_t = c² C'_t`, so `ϕ^{-1}(X_t) = B'_{C'_t} = X'_t`
(`lbmPath_simPullPath_of_mem`). `B' ∈ Λ*[µ']` a.s.: `Λ[µ']` from Brownian scaling (`bm_map_scalePath`) and the covariance
of `Λ` under rotations (`clockExists_isoPath_iff`); strict increase and divergence from the identity. The annealed form
uses the measurable event `coordEvent ∩ Λ* ∩ (B' ∈ Λ*')`. Strict increase and divergence of `F` itself are Theorem 5.12
(B3), (B4) (`ClockIncreaseInput`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `Λ*[M x]` is jointly measurable in `(x, b)`. -/
theorem measurableSet_tcGoodSet_family {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)} (hM : Measurable M)
    (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) :
    MeasurableSet {p : X × BrownianPath d | p.2 ∈ tcGoodSet (M p.1)} := by
  have e : {p : X × BrownianPath d | p.2 ∈ tcGoodSet (M p.1)} =
      {p | GMCTilings.ClockExists (M p.1) p.2} ∩
      (⋂ q : ℚ, ⋂ q' : ℚ, {p | 0 ≤ q → q < q' →
        pcafClock (M p.1) p.2 (q : ℝ).toNNReal < pcafClock (M p.1) p.2 (q' : ℝ).toNNReal}) ∩
      (⋂ n : ℕ, ⋃ m : ℕ, {p | (n : ℝ≥0∞) < pcafClock (M p.1) p.2 m}) := by
    ext p
    have := hlf p.1
    simp only [tcGoodSet, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, strictMono_pcafClock_iff,
      tendsto_pcafClock_iff, and_assoc]
  rw [e]
  refine ((measurableSet_clockExists_family hM hlf).inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' =>
    GMCTilings.measurableSet_imp_const _ (GMCTilings.measurableSet_imp_const _ ?_))).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_)
  · exact measurableSet_lt (measurable_pcafClock_family hM hlf _) (measurable_pcafClock_family hM hlf _)
  · exact measurableSet_lt measurable_const (measurable_pcafClock_family hM hlf _)

/-- **Proposition 5.2, pathwise.** -/
theorem lbmPath_simPullPath_of_mem {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ν']
    {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) {b : BrownianPath d}
    (hb : b ∈ tcGoodSet ν) (hb' : simPullPath c U z b ∈ tcGoodSet ν')
    (hid : ∀ s, pcafClock ν' (simPullPath c U z b) s = pcafClock ν b (c ^ 2 * s)) (t : ℝ≥0) :
    (c : ℝ)⁻¹ • U.symm ((GMCTilings.lbmPath ν b).path t - z) =
      (GMCTilings.lbmPath ν' (simPullPath c U z b)).path t := by
  rw [lbmPath_path_eq_of_mem hb, lbmPath_path_eq_of_mem hb',
    invClock_eq_mul_of_scale (A := pcafClock ν) (A' := pcafClock ν') hc hid t, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
  rfl

theorem simPullPath_mem_tcGoodSet {ν ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ν']
    {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) {b : BrownianPath d} (hb : b ∈ tcGoodSet ν)
    (hcl : GMCTilings.ClockExists ν' (simPullPath c U z b))
    (hid : ∀ s, pcafClock ν' (simPullPath c U z b) s = pcafClock ν b (c ^ 2 * s)) :
    simPullPath c U z b ∈ tcGoodSet ν' := by
  have hc2 : (0 : ℝ≥0) < c ^ 2 := pow_pos hc 2
  refine ⟨hcl, fun s s' hss' => ?_, ?_⟩
  · rw [hid, hid]; exact hb.2.1 (mul_lt_mul_of_pos_left hss' hc2)
  · have e : pcafClock ν' (simPullPath c U z b) = pcafClock ν b ∘ fun s => c ^ 2 * s := funext hid
    rw [e]
    exact hb.2.2.comp (tendsto_id.const_mul_atTop hc2)

theorem ae_clockExists_simPullPath {γ : ℝ} (hγ : Subcritical d γ) {c : ℝ≥0} (hc : 0 < c)
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) {g : DistRd d} (hg : CoordGood d γ c U z g) (x : Euc d) :
    ∀ᵐ b ∂(bm x), GMCTilings.ClockExists
      (lbmGMC d γ (addConst (simComp c U z g) (GMCTilings.coupling d γ * Real.log c))) (simPullPath c U z b) := by
  have hd := hγ.two_le
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hS := isKatoPB_scaleMeasure hd hg.1 z hc'
  have h1 := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hS ((c : ℝ)⁻¹ • (x - z))
  rw [← bm_map_scalePath z x hc] at h1
  filter_upwards [ae_of_ae_map (measurable_scalePath z c).aemeasurable h1] with b hb
  rw [scalePath_eq_isoPath_simPullPath c U z b, clockExists_isoPath_iff] at hb
  unfold PCAF.isoMeasure at hb
  unfold lbmGMC at hb ⊢
  rwa [map_scaleMeasure_canonGMC hγ.alpha_mul_coupling' hc U z hg.2.1 hg.2.2] at hb

section Annealed

variable {γ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Target (a9)(iii)** (Proposition 5.2), annealed under `P ⊗ P_x`, given (B3), (B4). -/
theorem lbm_a9_path (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hinc : ClockIncreaseInput d γ) {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z x : Euc d)
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ q ∂(P.prod (bm x)), ∀ t : ℝ≥0,
      (c : ℝ)⁻¹ • U.symm ((GMCTilings.lbmPath (lbmGMC d γ (h q.1)) q.2).path t - z) =
        (GMCTilings.lbmPath (lbmGMC d γ (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c)))
          (simPullPath c U z q.2)).path t := by
  have hd := hγ.two_le
  have hm := hh.1.measurable
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  have hpull : Measurable fun q : Ω × BrownianPath d => (q.1, simPullPath c U z q.2) :=
    measurable_fst.prodMk ((measurable_simPullPath c U z).comp measurable_snd)
  set E : Set (Ω × BrownianPath d) := coordEvent d γ c U z h ∩
    {q | q.2 ∈ tcGoodSet (lbmGMC d γ (h q.1))} ∩
    (fun q : Ω × BrownianPath d => (q.1, simPullPath c U z q.2)) ⁻¹'
      {p | p.2 ∈ tcGoodSet (lbmGMC d γ (addConst (simComp c U z (h p.1)) (GMCTilings.coupling d γ * Real.log c)))}
    with hEdef
  have hEm : MeasurableSet E :=
    ((measurableSet_coordEvent hd hm c U z).inter
      (measurableSet_tcGoodSet_family (M := fun ω => lbmGMC d γ (h ω)) (measurable_lbmGMC_comp hm) fun ω => hlf _)).inter
      (hpull (measurableSet_tcGoodSet_family (measurable_lbmGMC_addConst_simComp hm c U z measurable_const)
        fun ω => hlf _))
  have hEae : ∀ᵐ q ∂(P.prod (bm x)), q ∈ E := by
    rw [Measure.ae_prod_iff_ae_ae (p := fun q => q ∈ E) hEm]
    filter_upwards [ae_coordGood hγ hF hL1 hc U z hh, ae_of_normLGFLaw hd hh hinc] with ω hω hiω
    filter_upwards [ae_clock_coord hγ hc U z hω x,
      PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hω.1 x, hiω x,
      ae_clockExists_simPullPath hγ hc U z hω x] with b hb hcl hsi hcl'
    have := hlf (h ω)
    have := hlf (addConst (simComp c U z (h ω)) (GMCTilings.coupling d γ * Real.log c))
    have hgood : b ∈ tcGoodSet (lbmGMC d γ (h ω)) := ⟨hcl, hsi.1, hsi.2⟩
    exact ⟨⟨⟨mem_iInter.2 fun r => hb _, hcl⟩, hgood⟩,
      simPullPath_mem_tcGoodSet hc U z hgood hcl' fun s => (hb s).1.symm⟩
  filter_upwards [hEae] with q hq t
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  have := hlf (h q.1)
  have := hlf (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c))
  exact lbmPath_simPullPath_of_mem hc U z hq2 hq3 (fun s => (coord_of_mem_coordEvent hd hq1 s).1.symm) t

end Annealed

end LBMHigherDim
