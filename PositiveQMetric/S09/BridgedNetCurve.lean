import PositiveQMetric.S09.BridgedNetSurgery
import PositiveQMetric.S08.Prop82Actual
import PositiveQMetric.S06.GraphPath
import HigherDimLQGMetric.DGZ.Crossing
import HigherDimLQGMetric.Metric.Partition

/-!
# Polygonal crossing arms as §8 curves (bridged)

§8's net clause (`proposition_8_2_borel_actual`) quantifies over curves `Parm : ℝ → Space d` of the
prelimit metric `D` (continuous in `D`, finite `D`-length, in the test band, from the inner to the outer
boundary). §9's surgery produces polygonal crossing arms (`IsBandCrossing`). This file turns an arm into
such a curve whose `D`-length is at most the arm's mass, for every extended metric `D` dominated by the
LFPP distance of the field:

* `len_le_lfppLength_of_le`: `D.len γ 0 1 ≤ lfppLength ξ φ γ` and `D`-continuity for every piecewise `C¹`
  path `γ` (sub-path bound `lfppDistOn_le_integral`, partition sums telescoped);
* `s08_curve_of_bandCrossing`: the arm-to-curve adapter (`exists_lfppPath_le_mass` of §6).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- A function whose increments are controlled by those of a continuous real function is continuous. -/
theorem continuousOn_of_edist_le_abs {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E} {F : ℝ → ℝ}
    {S : Set ℝ} (hF : ContinuousOn F S)
    (h : ∀ s ∈ S, ∀ t ∈ S, edist (f s) (f t) ≤ ENNReal.ofReal |F s - F t|) : ContinuousOn f S := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun y => ENNReal.ofReal |F y - F x|) (𝓝[S] x) (𝓝 0) := by
    have h1 : Tendsto (fun y => |F y - F x|) (𝓝[S] x) (𝓝 |F x - F x|) :=
      ((hF x hx).sub tendsto_const_nhds).abs
    rw [sub_self, abs_zero] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y hy x hx

/-- **`D`-length and `D`-continuity of a piecewise `C¹` path**, for an extended metric dominated by the
LFPP distance of a continuous field. -/
theorem len_le_lfppLength_of_le (D : ExtMetric (Space d)) {ξ : ℝ} {φ : Space d → ℝ}
    (hφ : Continuous φ)
    (hD : ∀ a b, D (a, b) ≤ ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ φ univ a b))
    {γ : ℝ → Space d} {x y : Space d} (hγ : HigherDimLFPP.IsPcwC1Path γ x y) :
    D.IsCurve γ 0 1 ∧ D.len γ 0 1 ≤ ENNReal.ofReal (HigherDimLFPP.lfppLength ξ φ γ) := by
  have hint : IntervalIntegrable (HigherDimLFPP.lfppIntegrand ξ φ γ) volume 0 1 :=
    hγ.intervalIntegrable_lfppIntegrand hφ ξ
  have hsub : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      IntervalIntegrable (HigherDimLFPP.lfppIntegrand ξ φ γ) volume u v := fun u v hu huv hv =>
    hint.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hu hv)
  have hstep : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      D (γ u, γ v) ≤ ENNReal.ofReal (∫ t in u..v, HigherDimLFPP.lfppIntegrand ξ φ γ t) :=
    fun u v hu huv hv => (hD _ _).trans (ENNReal.ofReal_le_ofReal
      (HigherDimLQGMetric.DGZ.lfppDistOn_le_integral hγ hu huv hv fun _ _ => mem_univ _))
  refine ⟨⟨zero_le_one, ?_⟩, ?_⟩
  · -- continuity through the primitive
    set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, HigherDimLFPP.lfppIntegrand ξ φ γ s with hFdef
    have hF : ContinuousOn F (Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hint |>.mono_set
          (by rw [uIcc_of_le zero_le_one]))
      rwa [uIcc_of_le zero_le_one] at h
    refine continuousOn_of_edist_le_abs hF fun s hs t ht => ?_
    simp only [Function.comp, ExtMetric.edist_pt]
    have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v →
        D (γ u, γ v) ≤ ENNReal.ofReal |F u - F v| := by
      intro u hu v hv huv
      refine (hstep u v hu.1 huv hv.2).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : F v - F u = ∫ t in u..v, HigherDimLFPP.lfppIntegrand ξ φ γ t :=
        intervalIntegral.integral_interval_sub_left (hsub 0 v le_rfl hv.1 hv.2)
          (hsub 0 u le_rfl hu.1 hu.2)
      rw [abs_sub_comm, ← heq]
      exact le_abs_self _
    rcases le_total s t with hst | hts
    · exact key s hs t ht hst
    · rw [show D (γ s, γ t) = D (γ t, γ s) from by
        rw [← ExtMetric.edist_pt, ← ExtMetric.edist_pt, edist_comm], abs_sub_comm]
      exact key t ht s hs hts
  · -- partition sums telescope to the length
    unfold ExtMetric.len
    rw [← HigherDimLQGMetric.curveLengthWith_edist]
    refine HigherDimLQGMetric.partitionSup_le fun p => ?_
    simp only [HigherDimLQGMetric.IccPartition.sum, Function.comp, ExtMetric.edist_pt]
    have hmem : ∀ i ≤ p.n, 0 ≤ p.t i ∧ p.t i ≤ 1 := by
      intro i hi
      constructor
      · calc (0 : ℝ) = p.t 0 := p.zero.symm
          _ ≤ p.t i := p.le_t (Nat.zero_le i) hi
      · calc p.t i ≤ p.t p.n := p.le_t hi le_rfl
          _ = 1 := p.last
    have hle : ∀ i < p.n, p.t i ≤ p.t (i + 1) := fun i hi => p.le_t (Nat.le_succ i) hi
    calc ∑ i ∈ Finset.range p.n, D (γ (p.t i), γ (p.t (i + 1)))
        ≤ ∑ i ∈ Finset.range p.n,
            ENNReal.ofReal (∫ t in p.t i..p.t (i + 1), HigherDimLFPP.lfppIntegrand ξ φ γ t) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          exact hstep _ _ (hmem i hi'.le).1 (hle i hi') (hmem (i + 1) hi').2
      _ = ENNReal.ofReal (∑ i ∈ Finset.range p.n,
            ∫ t in p.t i..p.t (i + 1), HigherDimLFPP.lfppIntegrand ξ φ γ t) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i hi
          have hi' := Finset.mem_range.mp hi
          exact intervalIntegral.integral_nonneg (hle i hi')
            fun t _ => HigherDimLFPP.lfppIntegrand_nonneg ξ φ γ t
      _ = ENNReal.ofReal (HigherDimLFPP.lfppLength ξ φ γ) := by
          rw [intervalIntegral.sum_integral_adjacent_intervals (fun i hi =>
            hsub _ _ (hmem i hi.le).1 (hle i hi) (hmem (i + 1) hi).2), p.zero, p.last]
          rfl

/-- Points of the closed band `cbox 0 r₁ \ obox 0 r₀` are in §8's test band. -/
theorem mem_s08TestBand_of_band {r₀ r₁ : ℝ} {y : Space d}
    (hy : y ∈ cbox (0 : Space d) r₁ \ obox (0 : Space d) r₀) : y ∈ s08TestBand r₀ r₁ := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨fun i => by simpa using h1 i, ?_⟩
  by_contra hno
  push Not at hno
  exact h2 fun i => by simpa using hno i

/-- **A polygonal crossing arm as a §8 curve.** For an extended metric `D` dominated by the LFPP
distance of a continuous field `φ`, every crossing arm of `cbox 0 r₁ \ obox 0 r₀` carries a curve with
the properties §8's net clause asks for, inside the arm, of `D`-length at most the arm's mass in the
density `e^{ξ φ}`. -/
theorem s08_curve_of_bandCrossing (D : ExtMetric (Space d)) {ξ : ℝ} {φ : Space d → ℝ}
    (hφ : Continuous φ)
    (hD : ∀ a b, D (a, b) ≤ ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ φ univ a b))
    {r₀ r₁ : ℝ} {P : PolygonalTrace (Space d)} (hP : IsBandCrossing (0 : Space d) r₀ r₁ P) :
    ∃ Parm : ℝ → Space d, D.IsCurve Parm 0 1 ∧ D.len Parm 0 1 ≠ ⊤ ∧
      ContinuousOn Parm (Icc 0 1) ∧ MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) ∧
      (∀ i, |Parm 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parm 1 i|) ∧ MapsTo Parm (Icc 0 1) P.trace ∧
      D.len Parm 0 1 ≤ P.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
  obtain ⟨hPc, hPband, ⟨a, haP, hain⟩, ⟨b, hbP, hbout⟩⟩ := hP
  obtain ⟨γ, hγ, hγP, hγm⟩ := P.exists_lfppPath_le_mass hPc.isPreconnected ξ hφ haP hbP
  obtain ⟨hcurve, hlen⟩ := len_le_lfppLength_of_le D hφ hD hγ
  have hlen' : D.len γ 0 1 ≤ P.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
    refine hlen.trans (le_of_eq_of_le ?_ hγm)
    exact (HigherDimLQGMetric.lfppLen_eq_ofReal hφ hγ).symm
  refine ⟨γ, hcurve, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen, hγ.continuousOn,
    fun t ht => mem_s08TestBand_of_band (hPband (hγP ht)), ?_, ?_, hγP, hlen'⟩
  · intro i
    rw [hγ.source]
    simpa using hain.1 i
  · rw [hγ.target]
    by_contra hno
    push Not at hno
    exact hbout.2 fun i => by simpa using hno i

/-- **§8's net clause gives `NetAttaches`.** If a connected core in `A` has, for every finite family of
§8 curves, a connected net in `A` containing it, meeting every curve, of mass `≤ coef · Σ D-lengths +
Kmass`, then it has the net form consumed by §9's surgery (`NetAttaches`) for polygonal arms. -/
theorem netAttaches_of_s08 (D : ExtMetric (Space d)) {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ)
    (hD : ∀ a b, D (a, b) ≤ ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ φ univ a b))
    {r₀ r₁ : ℝ} {A : Set (Space d)} {core : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hcore : IsConnected core.trace) (hcoreA : core.trace ⊆ A)
    (hnet : ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, D.IsCurve (Parms j) 0 1 ∧
        D.len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
        MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁) ∧ (∀ i, |Parms j 0 i| ≤ r₀) ∧
        (∃ i, r₁ ≤ |Parms j 1 i|)) →
      ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ core.trace ⊆ net.trace ∧
        net.trace ⊆ A ∧ (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
        net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
          coef * ∑ j, D.len (Parms j) 0 1 + Kmass) :
    NetAttaches (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) (0 : Space d) r₀ r₁ A core coef
      Kmass := by
  refine ⟨hcore, hcoreA, fun k P hP => ?_⟩
  have hcurve := fun j => s08_curve_of_bandCrossing D hφ hD (hP j)
  choose Parm hPc hPl hPcont hPband hP0 hP1 hPP hPm using hcurve
  obtain ⟨net, hnc, hcn, hnA, hnP, hnm⟩ :=
    hnet k Parm fun j => ⟨hPc j, hPl j, hPcont j, hPband j, hP0 j, hP1 j⟩
  refine ⟨net, hnc, hcn, hnA, fun j => ?_, hnm.trans ?_⟩
  · obtain ⟨s, hs, hsn⟩ := hnP j
    exact ⟨Parm j s, hsn, hPP j hs⟩
  · gcongr with j
    exact hPm j

/-- The prelimit metric is the global LFPP distance of the mollified field. -/
theorem s08PrelimitMetric_le_lfppDistOn {Ω : Type*} (ξ : ℝ) (ρ : Mollifier d)
    (Fd : Ω → Distribution d) (N : ℕ) (ω : Ω) (a b : Space d) :
    s08PrelimitMetric ξ ρ Fd N ω (a, b) ≤
      ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ (sourceStationary ρ Fd (N : ℝ≥0) ω) univ a b) := by
  refine le_of_eq ?_
  change lfppDistance ξ ρ (dyadicScale (N : ℝ≥0)) (Fd ω) a b = _
  exact weightedDistanceIn_eq_ofReal ξ (sourceStationary ρ Fd (N : ℝ≥0) ω).continuous
    (HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ a) (mem_univ b))

/-- **Proposition 8.2 for the actual convolution fields, in §9's net form.** `proposition_8_2_borel_actual`
(no named input) with its net clause turned into `NetAttaches` for polygonal crossing arms of
`cbox 0 r₁ \ obox 0 r₀`, in the density `e^{ξ X_N}`: coefficient `3 C R_N 2^{-cL}`, core budget
`B_N Y`. The core and `Y` are local functionals of the fields near the band. -/
theorem proposition_8_2_net_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (E : ℕ → ℕ → Set Ω) (core : ℕ → ℕ → Ω → PolygonalTrace (Space d))
      (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N j, MeasurableSet (E N j)) ∧ (∀ N L, CountablyBorel (core N L)) ∧
      (∀ N L ω ω', L₀ ≤ L → (∀ j, ω ∈ E N j ↔ ω' ∈ E N j) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ),
          (sourceStationary ρ Fd) N ω z = (sourceStationary ρ Fd) N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ),
          (sourceSharp Hs fun k => (hH k).continuous) t ω z =
            (sourceSharp Hs fun k => (hH k).continuous) t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω ∧
        NetAttaches (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z)))
          (0 : Space d) r₀ r₁ (s08Band (r₀ - η) (r₁ + η)) (core N L ω)
          (ENNReal.ofReal (3 * C * recordRatio (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
              Real.exp (-(c * Real.log 2) * L)))
          (ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, E, core, Y, hE, hcoreB, hloc, _, hYm, hmom, hω⟩ :=
    proposition_8_2_borel_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁
      hθ1 hθ hpSmall hsmall hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, E, core, Y, hE, hcoreB, hloc, hYm, hmom, fun N L ω hL => ?_⟩
  obtain ⟨hcc, hcband, hcm, _, hnet, _⟩ := hω N L ω hL
  exact ⟨hcm, netAttaches_of_s08 (s08PrelimitMetric ξ ρ Fd N ω)
    (sourceStationary ρ Fd (N : ℝ≥0) ω).continuous
    (s08PrelimitMetric_le_lfppDistOn ξ ρ Fd N ω) hcc hcband hnet⟩

end PositiveQMetric

#print axioms PositiveQMetric.len_le_lfppLength_of_le
#print axioms PositiveQMetric.s08_curve_of_bandCrossing
#print axioms PositiveQMetric.netAttaches_of_s08
#print axioms PositiveQMetric.proposition_8_2_net_actual
