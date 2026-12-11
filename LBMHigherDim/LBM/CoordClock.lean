import LBMHigherDim.LBM.Coordinate

/-!
# Target (a9)(ii): the coordinate change of the clock (Lemma L2.14 = Proposition 5.1′), annealed

`ae_clock_coord` is the pathwise statement for one good field (`P_x`-a.s.); `lbm_a9_clock` is the annealed one under
`P ⊗ P_x`, through the measurable event `coordEvent` (identities at rational times and `Λ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Lemma L2.14, pathwise**, for a good field: `P_x`-a.s. for all `t`,
`F_h[B](c² t) = F_{h∘ϕ + Q log c}[B'](t) = c^{αQ} e^{αh_c(z)} F_{h∘ϕ − h_c(z)}[B'](t)`. -/
theorem ae_clock_coord {γ : ℝ} (hγ : Subcritical d γ) {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d)
    {g : DistRd d} (hg : CoordGood d γ c U z g) (x : Euc d) :
    ∀ᵐ b ∂(bm x), ∀ t : ℝ≥0,
      pcafClock (lbmGMC d γ g) b (c ^ 2 * t) =
        pcafClock (lbmGMC d γ (addConst (simComp c U z g) (GMCTilings.coupling d γ * Real.log c)))
          (simPullPath c U z b) t ∧
      pcafClock (lbmGMC d γ g) b (c ^ 2 * t) =
        ENNReal.ofReal ((c : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg g c z)) *
        pcafClock (lbmGMC d γ (addConst (simComp c U z g) (-sphereAvg g c z))) (simPullPath c U z b) t := by
  have hd := hγ.two_le
  filter_upwards [kato_scale hd hg.1 hc z x] with b hb t
  have h1 : pcafClock (lbmGMC d γ g) b (c ^ 2 * t) =
      pcafClock (lbmGMC d γ (addConst (simComp c U z g) (GMCTilings.coupling d γ * Real.log c)))
        (simPullPath c U z b) t := by
    rw [hb t, scalePath_eq_isoPath_simPullPath c U z b, pcafClock_isoPath]
    unfold lbmGMC
    rw [map_scaleMeasure_canonGMC hγ.alpha_mul_coupling' hc U z hg.2.1 hg.2.2]
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold lbmGMC
  rw [canonGMC_g1_eq_smul _ _ hc U z hg.2.2, pcafClock_smul ENNReal.ofReal_ne_top]

section Annealed

variable {γ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

theorem measurable_lbmGMC_comp (hh : Measurable h) : Measurable fun ω => lbmGMC d γ (h ω) :=
  Measurable.comp (g := canonGMC (GMCTilings.alpha d γ)) (f := h) (measurable_canonGMC' _) hh

theorem measurable_sphereAvg_comp (hh : Measurable h) (c : ℝ) (z : Rd d) : Measurable fun ω => sphereAvg (h ω) c z :=
  Measurable.comp (g := fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2) (f := fun ω => (ω, c, z))
    (measurable_sphereAvg_uncurry hh) (measurable_id.prodMk measurable_const)

theorem measurable_lbmGMC_addConst_simComp (hh : Measurable h) (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d)
    {a : Ω → ℝ} (ha : Measurable a) : Measurable fun ω => lbmGMC d γ (addConst (simComp c U z (h ω)) (a ω)) := by
  have h1 : Measurable fun ω => simComp (c : ℝ) U z (h ω) :=
    Measurable.comp (g := simComp (c : ℝ) U z) (f := h) (measurable_simComp _ U z) hh
  exact Measurable.comp (g := canonGMC (GMCTilings.alpha d γ)) (f := fun ω => addConst (simComp c U z (h ω)) (a ω))
    (measurable_canonGMC' _) (Measurable.addConst h1 ha)

/-- The clock of the right-hand side of (a9)(ii), as a function of `(ω, b)`. -/
noncomputable def coordR1 (d : ℕ) (γ : ℝ) (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) (h : Ω → DistRd d)
    (q : Ω × BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c)))
    (simPullPath c U z q.2) t

noncomputable def coordR2 (d : ℕ) (γ : ℝ) (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) (h : Ω → DistRd d)
    (q : Ω × BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((c : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
    Real.exp (GMCTilings.alpha d γ * sphereAvg (h q.1) c z)) *
  pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (-sphereAvg (h q.1) c z))) (simPullPath c U z q.2) t

/-- The measurable event of (a9)(ii): the identities at rational times, and `Λ` for the left clock. -/
def coordEvent (d : ℕ) (γ : ℝ) (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) (h : Ω → DistRd d) :
    Set (Ω × BrownianPath d) :=
  (⋂ r : ℚ, {q | pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * (r : ℝ).toNNReal) = coordR1 d γ c U z h q (r : ℝ).toNNReal ∧
    pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * (r : ℝ).toNNReal) = coordR2 d γ c U z h q (r : ℝ).toNNReal}) ∩
  {q | GMCTilings.ClockExists (lbmGMC d γ (h q.1)) q.2}

theorem measurableSet_coordEvent (hd : 2 ≤ d) (hm : Measurable h) (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) :
    MeasurableSet (coordEvent d γ c U z h) := by
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  have hpull : Measurable fun q : Ω × BrownianPath d => (q.1, simPullPath c U z q.2) :=
    measurable_fst.prodMk ((measurable_simPullPath c U z).comp measurable_snd)
  have hL : ∀ t, Measurable fun q : Ω × BrownianPath d => pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) := fun t =>
    measurable_pcafClock_family (M := fun ω => lbmGMC d γ (h ω)) (measurable_lbmGMC_comp hm) (fun ω => hlf _) _
  have hR1 : ∀ t, Measurable fun q : Ω × BrownianPath d => coordR1 d γ c U z h q t := fun t =>
    Measurable.comp (g := fun p : Ω × BrownianPath d =>
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h p.1)) (GMCTilings.coupling d γ * Real.log c))) p.2 t)
      (f := fun q : Ω × BrownianPath d => (q.1, simPullPath c U z q.2))
      (measurable_pcafClock_family (measurable_lbmGMC_addConst_simComp hm c U z measurable_const)
        (fun ω => hlf _) t) hpull
  have hK : Measurable fun q : Ω × BrownianPath d => ENNReal.ofReal ((c : ℝ) ^ (GMCTilings.alpha d γ *
      GMCTilings.coupling d γ) * Real.exp (GMCTilings.alpha d γ * sphereAvg (h q.1) c z)) :=
    ((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_sphereAvg_comp hm c z).comp measurable_fst))))).ennreal_ofReal
  have hR2 : ∀ t, Measurable fun q : Ω × BrownianPath d => coordR2 d γ c U z h q t := fun t =>
    hK.mul (Measurable.comp (g := fun p : Ω × BrownianPath d =>
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h p.1)) (-sphereAvg (h p.1) c z))) p.2 t)
      (f := fun q : Ω × BrownianPath d => (q.1, simPullPath c U z q.2))
      (measurable_pcafClock_family (measurable_lbmGMC_addConst_simComp hm c U z
        (measurable_sphereAvg_comp hm c z).neg) (fun ω => hlf _) t) hpull)
  exact (MeasurableSet.iInter fun r => (measurableSet_eq_fun (hL _) (hR1 _)).inter
    (measurableSet_eq_fun (hL _) (hR2 _))).inter
    (measurableSet_clockExists_family (M := fun ω => lbmGMC d γ (h ω)) (measurable_lbmGMC_comp hm) fun ω => hlf _)

/-- On the event, the identities hold at every time (continuity of the left side, monotonicity of the right). -/
theorem coord_of_mem_coordEvent (hd : 2 ≤ d) {c : ℝ≥0} {U : Euc d ≃ₗᵢ[ℝ] Euc d} {z : Euc d}
    {q : Ω × BrownianPath d} (hq : q ∈ coordEvent d γ c U z h) (t : ℝ≥0) :
    pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) = coordR1 d γ c U z h q t ∧
      pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) = coordR2 d γ c U z h q t := by
  obtain ⟨hrat, hcl⟩ := hq
  have hlf : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  have := hlf (h q.1)
  have hcont : Continuous fun s : ℝ≥0 => pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * s) := by
    rw [pcafClock_eq_coe_clock hcl]
    exact ENNReal.continuous_coe.comp ((GMCTilings.ClockExists.continuous hcl).comp (continuous_const.mul continuous_id))
  have hmono1 : Monotone (coordR1 d γ c U z h q) := by
    have := hlf (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c))
    exact PCAF.monotone_pcafClock _
  have hmono2 : Monotone (coordR2 d γ c U z h q) := by
    have := hlf (addConst (simComp c U z (h q.1)) (-sphereAvg (h q.1) c z))
    intro s s' hss'
    unfold coordR2
    gcongr
    exact PCAF.monotone_pcafClock _ hss'
  have hrat' := mem_iInter.1 hrat
  exact ⟨eq_of_monotone_of_eqOn_rat hcont hmono1 (fun r => (hrat' r).1) t,
    eq_of_monotone_of_eqOn_rat hcont hmono2 (fun r => (hrat' r).2) t⟩

theorem ae_mem_coordEvent (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z x : Euc d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ q ∂(P.prod (bm x)), q ∈ coordEvent d γ c U z h := by
  have hd := hγ.two_le
  rw [Measure.ae_prod_iff_ae_ae (p := fun q => q ∈ coordEvent d γ c U z h)
    (measurableSet_coordEvent (γ := γ) hd hh.1.measurable c U z)]
  filter_upwards [ae_coordGood hγ hF hL1 hc U z hh] with ω hω
  filter_upwards [ae_clock_coord hγ hc U z hω x,
    PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hω.1 x] with b hb hcl
  exact ⟨mem_iInter.2 fun r => hb _, hcl⟩

/-- **Target (a9)(ii)** (Lemma L2.14), annealed under `P ⊗ P_x`. -/
theorem lbm_a9_clock (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z x : Euc d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ q ∂(P.prod (bm x)), ∀ t : ℝ≥0,
      pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) =
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c)))
          (simPullPath c U z q.2) t ∧
      pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) =
        ENNReal.ofReal ((c : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg (h q.1) c z)) *
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (-sphereAvg (h q.1) c z)))
          (simPullPath c U z q.2) t := by
  filter_upwards [ae_mem_coordEvent hγ hF hL1 hc U z x hh] with q hq t
  exact coord_of_mem_coordEvent hγ.two_le hq t

end Annealed

end LBMHigherDim
