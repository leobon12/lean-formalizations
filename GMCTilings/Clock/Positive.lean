import GMCTilings.Clock.FieldMoments
import GMCTilings.Clock.ZeroOne
import GMCTilings.Prototype.Field

/-!
# Positivity of the clock from almost every start (block E; T4 Proposition 5.B(b), T7 Lemma 7.8.G, request Q20)

* `ae_zeroEvent_null`: for the normalized field `H` and almost every path from any start, `P_H(ZeroEvent) = 0`: the event is invariant under adding continuous functions, so it has probability
  `0` or `1` (`IsWholeSpaceLGF.measure_eq_zero_or_one`), and two moments exclude `1`;
* `measure_preimage_zeroEvent_cone`: for a path off `0` on `[0, q]`, the cone gives the event the same probability, through the spherical part;
* `ae_cone_clock_pos`: for almost every cone field, from almost every start, almost surely, the clock is positive at all positive rational times.

The proof uses neither the chaos of the spherical part (T4 Proposition 5.B), nor the annular basis (T4 Lemma 5.A), nor the identification of T5 Lemma 6.O.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- The mass of `pathKernel`. -/
theorem integral_pathKernel (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (z : BrownianPath d) (q : ℝ≥0) : ∫ y, pathKernel ε z q y = q := by
  have hint : Integrable (pathKernel ε z q) := (continuous_pathKernel hε z q).integrable_of_hasCompactSupport (hasCompactSupport_pathKernel hε z q)
  have hA : Measurable fun p : ℝ × Euc d => mollKer ε z p.1 p.2 := by
    unfold mollKer
    exact (continuous_mollTest_path hε z).measurable.ennreal_ofReal
  have h1 : ENNReal.ofReal (∫ y, pathKernel ε z q y) = ENNReal.ofReal q := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (pathKernel_nonneg hε z q))]
    have e : ∀ y, ENNReal.ofReal (pathKernel ε z q y) = ∫⁻ u in Set.Ioc (0 : ℝ) q, mollKer ε z u y := by
      intro y
      unfold mollKer
      exact ofReal_pathKernel hε z q y
    simp_rw [e]
    rw [lintegral_lintegral_swap (f := fun (y : Euc d) (u : ℝ) => mollKer ε z u y) (hA.comp measurable_swap).aemeasurable]
    have e2 : ∀ u : ℝ, ∫⁻ y, mollKer ε z u y = 1 := fun u => by
      unfold mollKer
      exact lintegral_ofReal_mollTest hε _
    simp_rw [e2]
    simp
  have h0 : 0 ≤ ∫ y, pathKernel ε z q y := integral_nonneg (pathKernel_nonneg hε z q)
  exact (ENNReal.ofReal_eq_ofReal_iff h0 q.coe_nonneg).1 h1

/-- A common bound for the supports of the path kernels. -/
theorem exists_pathKernel_support_bound (z : BrownianPath d) (q : ℝ≥0) :
    ∃ R : ℝ, ∀ ε, 0 < ε → ε ≤ 1 → ∀ x, pathKernel ε z q x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_pathNbhd 1 z q).isBounded.subset_closedBall (0 : Euc d)
  refine ⟨R, fun ε hε hε1 x hx => ?_⟩
  have hmem : x ∈ pathNbhd ε z q := by
    by_contra hn
    exact hx (pathKernel_eq_zero hε z q hn)
  have := hR (cthickening_mono hε1 _ hmem)
  rwa [mem_closedBall_zero_iff] at this

/-- The limit along the dyadic scales. -/
noncomputable def localLimit (β : ℝ) (q : ℝ≥0) (p : DistRd d × BrownianPath d) : ℝ≥0∞ :=
  liminf (fun k : ℕ => localClock β p.1 ((1 / 2) ^ k) p.2 q) atTop

/-- The event that the dyadic limit exists. -/
def LocalConv (β : ℝ) (q : ℝ≥0) : Set (DistRd d × BrownianPath d) :=
  {p | liminf (fun k : ℕ => localClock β p.1 ((1 / 2) ^ k) p.2 q) atTop = limsup (fun k : ℕ => localClock β p.1 ((1 / 2) ^ k) p.2 q) atTop}

theorem measurableSet_localConv (β : ℝ) (q : ℝ≥0) : MeasurableSet (LocalConv β q : Set (DistRd d × BrownianPath d)) :=
  measurableSet_eq_fun (Measurable.liminf fun k => measurable_localClock β (dyadic_pos k) q)
    (Measurable.limsup fun k => measurable_localClock β (dyadic_pos k) q)

/-- The limit exists along paths on which the clock of a GMC exists. -/
theorem mem_localConv {β : ℝ} {f : DistRd d} {ν : Measure (Euc d)} (hf : IsGMCLimit β f ν) {z : BrownianPath d} (q : ℝ≥0)
    (hz : ∀ _ : IsLocallyFiniteMeasure ν, ClockExists ν z) : (f, z) ∈ LocalConv β q := by
  haveI := hf.1
  have ht : Tendsto (fun k : ℕ => localClock β f ((1 / 2) ^ k) z q) atTop (𝓝 (ENNReal.ofReal (clock ν z q))) := by
    refine (ENNReal.tendsto_ofReal ((hz hf.1).tendsto q)).congr fun k => ?_
    exact (localClock_of_isGMCLimit hf (dyadic_pos k) z q).symm
  exact ht.liminf_eq.trans ht.limsup_eq.symm

theorem measurable_localClock_left (β : ℝ) {ε : ℝ} (hε : 0 < ε) (z : BrownianPath d) (q : ℝ≥0) :
    Measurable fun f : DistRd d => localClock β f ε z q :=
  Measurable.limsup fun j => (measurable_gmcInt β (invScale_pos j) _ (continuous_pathKernel hε z q).measurable).ennreal_ofReal

theorem tendsto_of_mem_localConv {β : ℝ} {q : ℝ≥0} {p : DistRd d × BrownianPath d} (hp : p ∈ (LocalConv β q : Set (DistRd d × BrownianPath d))) :
    Tendsto (fun k : ℕ => localClock β p.1 ((1 / 2) ^ k) p.2 q) atTop (𝓝 (liminf (fun k : ℕ => localClock β p.1 ((1 / 2) ^ k) p.2 q) atTop)) :=
  tendsto_of_liminf_eq_limsup rfl (Eq.symm hp)

/-- **For a fixed path of finite energy, the zero event is not almost sure.** -/
theorem not_ae_mem_zeroEvent (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) (z : BrownianPath d) {q : ℝ≥0} (hq : 0 < q)
    (hE : pathEnergy (β ^ 2) z q < ⊤) (hc : ∀ᵐ f ∂normLGFLaw d, (f, z) ∈ (LocalConv β q : Set (DistRd d × BrownianPath d))) :
    ¬ ∀ᵐ f ∂normLGFLaw d, f ∈ ZeroEvent β z q := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hprob, hlgf, -⟩ := normLGFLaw_spec d hd2
  have hcov : IsCovField id (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 hlgf
  have hgmc : ∀ᵐ f ∂normLGFLaw d, IsGMCLimit β f (gmc β f) := by
    filter_upwards [hcov.ae_exists_isGMCLimit hd hβ] with f hf
    exact gmc_isGMCLimit hf
  have hXm : ∀ k : ℕ, Measurable fun f : DistRd d => localClock β f ((1 / 2) ^ k) z q := fun k =>
    measurable_localClock_left β (dyadic_pos k) z q
  have hlim : ∀ᵐ f ∂normLGFLaw d, Tendsto (fun k : ℕ => localClock β f ((1 / 2) ^ k) z q) atTop
      (𝓝 (liminf (fun k : ℕ => localClock β f ((1 / 2) ^ k) z q) atTop)) := by
    filter_upwards [hc] with f hf
    exact tendsto_of_mem_localConv (p := (f, z)) hf
  obtain ⟨R, hR⟩ := exists_pathKernel_support_bound z q
  have hscale : ∀ k : ℕ, ((1 / 2 : ℝ)) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hXeq : ∀ k : ℕ, ∀ᵐ f ∂normLGFLaw d,
      localClock β f ((1 / 2) ^ k) z q = ENNReal.ofReal (∫ y, pathKernel ((1 / 2) ^ k) z q y ∂(gmc β f)) := by
    intro k
    filter_upwards [hgmc] with f hf
    have := hf.1
    rw [localClock_of_isGMCLimit hf (dyadic_pos k), clockApprox_eq_integral_pathKernel _ (dyadic_pos k)]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc0 : 0 < ENNReal.ofReal (Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * (2 ^ d + Real.log (R + 2))) * q) := by
    rw [ENNReal.ofReal_pos]
    positivity
  have h1m : ∀ k : ℕ, ENNReal.ofReal (Real.exp (β ^ 2 * kappaSphere d - β ^ 2 * (2 ^ d + Real.log (R + 2))) * q) ≤
      ∫⁻ f, localClock β f ((1 / 2) ^ k) z q ∂normLGFLaw d := by
    intro k
    rw [lintegral_congr_ae (hXeq k)]
    have hm := hcov.le_lintegral_integral_gmc hd hβ (continuous_pathKernel (dyadic_pos k) z q) (hasCompactSupport_pathKernel (dyadic_pos k) z q)
      (pathKernel_nonneg (dyadic_pos k) z q) (hR _ (dyadic_pos k) (hscale k))
    rw [integral_pathKernel hd1 (dyadic_pos k)] at hm
    exact hm
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_lintegral_moll_rzE_le hd1 (sq_nonneg β) (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith)
  have h2m : ∀ k : ℕ, ∫⁻ f, localClock β f ((1 / 2) ^ k) z q ^ 2 ∂normLGFLaw d ≤
      ENNReal.ofReal (Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (cPotUp d + Real.log 2))) *
        (ENNReal.ofReal C₀ * pathEnergy (β ^ 2) z q) := by
    intro k
    have hre : (fun f => localClock β f ((1 / 2) ^ k) z q ^ 2) =ᵐ[normLGFLaw d]
        fun f => ENNReal.ofReal ((∫ y, pathKernel ((1 / 2) ^ k) z q y ∂(gmc β f)) ^ 2) := by
      filter_upwards [hXeq k] with f hf
      rw [hf, ENNReal.ofReal_pow (integral_nonneg (pathKernel_nonneg (dyadic_pos k) z q))]
    rw [lintegral_congr_ae hre]
    have hm := hcov.lintegral_sq_integral_gmc_le hd hβ (continuous_pathKernel (dyadic_pos k) z q) (hasCompactSupport_pathKernel (dyadic_pos k) z q)
      (pathKernel_nonneg (dyadic_pos k) z q) (hR _ (dyadic_pos k) (hscale k))
    refine hm.trans ?_
    gcongr
    exact lintegral_pathKernel_rzE_le hC₀ (dyadic_pos k) z q
  have hCT : ENNReal.ofReal (Real.exp (3 * β ^ 2 * kappaSphere d + 4 * β ^ 2 * (2 ^ d + Real.log (R + 2)) + β ^ 2 * (cPotUp d + Real.log 2))) *
      (ENNReal.ofReal C₀ * pathEnergy (β ^ 2) z q) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne)
  exact pos_of_moments (P := normLGFLaw d) hXm hlim hc0 ENNReal.ofReal_ne_top hCT h1m h2m

/-- **The field: the zero event is null, for almost every path, from every start.** -/
theorem ae_zeroEvent_null (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) (hβ1 : β ^ 2 < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hdec : ∀ᵐ f ∂normLGFLaw d, IsLocallyDecaying δ (gmc β f)) (x : Euc d) {q : ℝ≥0} (hq : 0 < q) :
    ∀ᵐ ω ∂euclideanWienerLaw d, normLGFLaw d (ZeroEvent β (pathFrom x ω) q) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hprob, hlgf, -⟩ := normLGFLaw_spec d hd2
  have hcov : IsCovField id (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 hlgf
  have hconv1 : ∀ᵐ f ∂normLGFLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, (f, pathFrom x ω) ∈ (LocalConv β q : Set (DistRd d × BrownianPath d)) := by
    filter_upwards [hcov.ae_exists_isGMCLimit hd hβ, hdec] with f hf1 hf2
    have hg := gmc_isGMCLimit hf1
    have hlf : IsLocallyFiniteMeasure (gmc β f : Measure (Euc d)) := hg.1
    filter_upwards [ae_clockExists hd2 hδ0 hf2 x] with ω hω
    exact mem_localConv hg q fun _ => hω
  have hCvm2 : MeasurableSet {z : DistRd d × BrownianPath d | (z.1, pathFrom x z.2) ∈ (LocalConv β q : Set (DistRd d × BrownianPath d))} :=
    (measurable_fst.prodMk ((measurable_pathFrom x).comp measurable_snd)) (measurableSet_localConv β q)
  have hconv : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ᵐ f ∂normLGFLaw d, (f, pathFrom x ω) ∈ (LocalConv β q : Set (DistRd d × BrownianPath d)) :=
    (Measure.ae_ae_comm (p := fun f ω => (f, pathFrom x ω) ∈ (LocalConv β q : Set (DistRd d × BrownianPath d))) hCvm2).1 hconv1
  filter_upwards [hconv, ae_pathEnergy_lt_top hd1 (sq_nonneg β) hβ1 x q] with ω hωc hωE
  have hZm : MeasurableSet (ZeroEvent β (pathFrom x ω) q) := measurableSet_zeroEvent_path β _ q
  have h01 := GMCTilings.IsWholeSpaceLGF.measure_eq_zero_or_one hd1 hlgf.1 hZm (fun F g => addFun_mem_zeroEvent_iff F g _ q)
  simp only [preimage_id] at h01
  rcases h01 with h0 | h1
  · exact h0
  exfalso
  refine not_ae_mem_zeroEvent hd hβ (pathFrom x ω) hq hωE hωc ?_
  have hcompl : normLGFLaw d (ZeroEvent β (pathFrom x ω) q)ᶜ = 0 := (prob_compl_eq_zero_iff hZm).2 h1
  rw [ae_iff]
  exact hcompl

/-- **The cone gives the zero event the same probability as the field**, for a path off `0` on `[0, q]`: both are the probability for the spherical part. -/
theorem measure_preimage_zeroEvent_cone (hd : 2 ≤ d) {α κ β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d α κ h P) {z : BrownianPath d} {q : ℝ≥0} (hq : z '' Set.Iic q ⊆ {0}ᶜ) :
    P (h ⁻¹' ZeroEvent β z q) = normLGFLaw d (ZeroEvent β z q) := by
  have hZm : MeasurableSet (ZeroEvent β z q) := measurableSet_zeroEvent_path β z q
  have h1 : P (h ⁻¹' ZeroEvent β z q) = P ((fun ω => sphericalPart (h ω)) ⁻¹' ZeroEvent β z q) := by
    refine measure_congr ?_
    filter_upwards [H.continuous_radial] with ω hω
    exact propext (mem_zeroEvent_sphericalPart_iff hω hq)
  have hsm : Measurable (sphericalPart : DistRd d → DistRd d) := Cone.measurable_sphericalPart
  have h2 : normLGFLaw d (ZeroEvent β z q) = normLGFLaw d (sphericalPart ⁻¹' ZeroEvent β z q) := by
    refine measure_congr ?_
    filter_upwards [Cone.ae_isRegularField_normLGFLaw hd] with f hf
    exact propext (mem_zeroEvent_sphericalPart_iff hf.continuous hq)
  have h3 : P ((fun ω => sphericalPart (h ω)) ⁻¹' ZeroEvent β z q) = (P.map fun ω => sphericalPart (h ω)) (ZeroEvent β z q) :=
    (Measure.map_apply (hsm.comp H.measurable) hZm).symm
  have h4 : normLGFLaw d (sphericalPart ⁻¹' ZeroEvent β z q) = ((normLGFLaw d).map sphericalPart) (ZeroEvent β z q) :=
    (Measure.map_apply hsm hZm).symm
  rw [h1, h2, h3, h4, H.spherical_law]
  rfl

/-- A Fubini step for a null event of three variables. -/
theorem ae_ae_ae_of_forall {G E B : Type*} [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace B] {m : Measure G} {ν₁ : Measure E} {ν₂ : Measure B}
    [SFinite m] [SFinite ν₁] [SFinite ν₂] {S : Set (G × E × B)} (hS : MeasurableSet S)
    (h : ∀ y, ∀ᵐ w ∂ν₂, ∀ᵐ g ∂m, (g, y, w) ∉ S) : ∀ᵐ g ∂m, ∀ᵐ y ∂ν₁, ∀ᵐ w ∂ν₂, (g, y, w) ∉ S := by
  have hmeas : Measurable fun z : E × B => m ((fun g => (g, z)) ⁻¹' S) := measurable_measure_prodMk_right hS
  have hset : MeasurableSet {z : E × B | ∀ᵐ g ∂m, (g, z) ∉ S} := by
    have : {z : E × B | ∀ᵐ g ∂m, (g, z) ∉ S} = (fun z : E × B => m ((fun g => (g, z)) ⁻¹' S)) ⁻¹' {0} := by
      ext z
      simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff, measure_eq_zero_iff_ae_notMem]
    rw [this]
    exact hmeas (measurableSet_singleton 0)
  have h1 : ∀ᵐ z ∂(ν₁.prod ν₂), ∀ᵐ g ∂m, (g, z) ∉ S :=
    (Measure.ae_prod_iff_ae_ae hset).2 (ae_of_all _ fun y => h y)
  have h2 : ∀ᵐ g ∂m, ∀ᵐ z ∂(ν₁.prod ν₂), (g, z) ∉ S :=
    (Measure.ae_ae_comm (p := fun g z => (g, z) ∉ S) hS.compl).2 h1
  filter_upwards [h2] with g hg
  exact Measure.ae_ae_of_ae_prod hg

/-- `{(g, y, w) : g ∈ ZeroEvent (y + w) q, q < the exit of y + w from {0}ᶜ}`. -/
def BadEvent (β : ℝ) (q : ℝ≥0) : Set (DistRd d × Euc d × BrownianPath d) :=
  {p | p.1 ∈ ZeroEvent β (pathFrom p.2.1 p.2.2) q ∧ (q : ℝ≥0∞) < pathExitTime {0}ᶜ (pathFrom p.2.1 p.2.2)}

theorem measurableSet_badEvent (β : ℝ) (q : ℝ≥0) : MeasurableSet (BadEvent β q : Set (DistRd d × Euc d × BrownianPath d)) := by
  have hpath : Measurable fun p : DistRd d × Euc d × BrownianPath d => pathFrom p.2.1 p.2.2 :=
    measurable_pathFrom_uncurry.comp measurable_snd
  have h1 : MeasurableSet {p : DistRd d × Euc d × BrownianPath d | p.1 ∈ ZeroEvent β (pathFrom p.2.1 p.2.2) q} :=
    (measurable_fst.prodMk hpath) (measurableSet_zeroEvent β q)
  have h2 : MeasurableSet {p : DistRd d × Euc d × BrownianPath d | (q : ℝ≥0∞) < pathExitTime {0}ᶜ (pathFrom p.2.1 p.2.2)} :=
    measurableSet_lt measurable_const ((measurable_pathExitTime isOpen_compl_singleton).comp hpath)
  exact h1.inter h2

/-- **For almost every cone field, from almost every start, the clock is positive at positive times.** -/
theorem ae_cone_clock_pos (hd : 3 ≤ d) {α κ δ : ℝ} (hβ : α ^ 2 + 2 < d) (hβ1 : α ^ 2 < 1) (hδ0 : 0 < δ)
    (hdec : ∀ᵐ f ∂normLGFLaw d, IsLocallyDecaying δ (gmc α f)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (H : IsAlphaQuantumCone d α κ h P) (hgmc : ∀ᵐ ω ∂P, IsGMCLimit α (h ω) (gmc α (h ω)))
    (hdecC : ∀ᵐ ω ∂P, IsLocallyDecaying δ (gmc α (h ω))) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂refLaw d, ∀ᵐ w ∂euclideanWienerLaw d, ∀ q : ℚ, 0 < q → 0 < clock (gmc α (h ω)) (pathFrom y w) (q : ℝ).toNNReal := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hclaim : ∀ q : ℝ≥0, 0 < q → ∀ y : Euc d, ∀ᵐ w ∂euclideanWienerLaw d, ∀ᵐ g ∂(P.map h), (g, y, w) ∉ (BadEvent α q : Set (DistRd d × Euc d × BrownianPath d)) := by
    intro q hq y
    filter_upwards [ae_zeroEvent_null hd hβ hβ1 hδ0 hdec y hq] with w hw
    by_cases hτ : (q : ℝ≥0∞) < pathExitTime {0}ᶜ (pathFrom y w)
    · have hsub : pathFrom y w '' Set.Iic q ⊆ {0}ᶜ := by
        rintro _ ⟨u, hu, rfl⟩
        exact mem_of_lt_pathExitTime ((ENNReal.coe_le_coe.2 hu).trans_lt hτ)
      have hZm : MeasurableSet (ZeroEvent α (pathFrom y w) q) := measurableSet_zeroEvent_path α _ q
      have h0 : (P.map h) (ZeroEvent α (pathFrom y w) q) = 0 := by
        rw [Measure.map_apply H.measurable hZm, measure_preimage_zeroEvent_cone hd2 H hsub]
        exact hw
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with g hg hS
      exact hg hS.1
    · exact ae_of_all _ fun g hS => hτ hS.2
  have hg : ∀ q : ℚ, ∀ᵐ g ∂(P.map h), ∀ᵐ y ∂refLaw d, ∀ᵐ w ∂euclideanWienerLaw d, 0 < q →
      (g, y, w) ∉ (BadEvent α (q : ℝ).toNNReal : Set (DistRd d × Euc d × BrownianPath d)) := by
    intro q
    by_cases hq : 0 < q
    · have hqR : 0 < (q : ℝ).toNNReal := by simpa using hq
      filter_upwards [ae_ae_ae_of_forall (ν₁ := refLaw d) (measurableSet_badEvent α _) (hclaim _ hqR)] with g hg
      filter_upwards [hg] with y hy
      filter_upwards [hy] with w hw _
      exact hw
    · exact ae_of_all _ fun g => ae_of_all _ fun y => ae_of_all _ fun w hq' => absurd hq' hq
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ᵐ y ∂refLaw d, ∀ᵐ w ∂euclideanWienerLaw d, 0 < q →
      (h ω, y, w) ∉ (BadEvent α (q : ℝ).toNNReal : Set (DistRd d × Euc d × BrownianPath d)) :=
    ae_all_iff.2 fun q => ae_of_ae_map H.measurable.aemeasurable (hg q)
  filter_upwards [hall, hgmc, hdecC] with ω hω hgω hdω
  have hlf : IsLocallyFiniteMeasure (gmc α (h ω) : Measure (Euc d)) := hgω.1
  filter_upwards [ae_all_iff.2 hω, ae_refLaw_ne_zero hd1] with y hy hy0
  filter_upwards [ae_all_iff.2 hy, ae_clockExists hd2 hδ0 hdω y, ae_startAt_zero y] with w hw hex hw0 q hq
  have hz0 : pathFrom y w 0 = y := by
    have := hw0
    simpa [startAt_apply] using this
  obtain ⟨t, ht, hle⟩ := exists_pos_le_pathExitTime (W := {0}ᶜ) isOpen_compl_singleton (f := pathFrom y w) (by
    rw [hz0]
    exact hy0)
  have hmin : (0 : ℝ) < min (q : ℝ) t := lt_min (by exact_mod_cast hq) (by exact_mod_cast ht)
  obtain ⟨q', hq'0, hq'⟩ := exists_rat_btwn hmin
  have hq'pos : 0 < q' := by exact_mod_cast hq'0
  have h1 := hw q' hq'pos
  have hq'le : (q' : ℝ).toNNReal ≤ (q : ℝ).toNNReal :=
    Real.toNNReal_le_toNNReal (hq'.le.trans (min_le_left _ _))
  have hq't : (((q' : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime {0}ᶜ (pathFrom y w) := by
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ?_) hle
    rw [Real.toNNReal_lt_iff_lt_coe hq'0.le]
    exact hq'.trans_le (min_le_right _ _)
  have hnot : h ω ∉ ZeroEvent α (pathFrom y w) (q' : ℝ).toNNReal := fun hmem => h1 ⟨hmem, hq't⟩
  have ht2 : Tendsto (fun k : ℕ => localClock α (h ω) ((1 / 2) ^ k) (pathFrom y w) (q' : ℝ).toNNReal) atTop
      (𝓝 (ENNReal.ofReal (clock (gmc α (h ω)) (pathFrom y w) (q' : ℝ).toNNReal))) := by
    refine (ENNReal.tendsto_ofReal (hex.tendsto _)).congr fun k => ?_
    exact (localClock_of_isGMCLimit hgω (dyadic_pos k) _ _).symm
  have hne : clock (gmc α (h ω)) (pathFrom y w) (q' : ℝ).toNNReal ≠ 0 := by
    intro h0
    refine hnot ?_
    show liminf _ atTop = 0
    rw [ht2.liminf_eq, h0]
    simp
  exact (pos_iff_ne_zero.2 hne).trans_le (hex.monotone hq'le)

end GMCTilings
