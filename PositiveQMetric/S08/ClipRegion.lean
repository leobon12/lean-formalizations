import PositiveQMetric.S08.ClipCoreExcess

/-!
# Core excess of general regions from templates (PR-SV-08, round 5)

Two tools for clipped working sets (round 5's blocked target `T131MPrelimitCoreMoments` and any
clipped form of (13.1)):

* **`s08_regionCoreExcess_actual`**: the core excess of ANY working set `Kr` that contains the closed
  enlarged band of a template, with hole inside `cbox 0 r₀` and outer set containing `obox 0 r₁`, is
  dominated by the template's `B_N Y_{N,L}`, with one `L₀ C c Y` for all such regions. For the clipped
  unit annulus of T13-1M (hole `cbox 0 1`, outer `obox 0 64`, buffered by `δ`), every clip whose capped
  annulus contains a centred band `1 + δ ≤ r₀ - η < r₁ + η ≤ 64 - δ` is covered by this;
* **`s08_connection_chain`**: connections along a finite chain of sets (cores linked to their
  successors) give a connection between any two of their points, at the total cost — the
  deterministic step that chains template cores across a clip.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces
open Metric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)

variable {d : ℕ}

/-- **Chaining.** For sets `G 0, …, G n` inside one working set, each internally connected at cost
`m i` and each linked to the next at cost `ℓ i`, any point of `G 0` and any point of `G n` are
connected at cost `Σ_{i ≤ n} m i + Σ_{i < n} ℓ i`. -/
theorem s08_connection_chain {D : ExtMetric (Space d)} {K : Set (Space d)}
    (G : ℕ → Set (Space d)) (m ℓ : ℕ → ℝ≥0∞)
    (hG : ∀ i, ∀ x ∈ G i, ∀ y ∈ G i, NetworkConnection D K x y (m i))
    (hlink : ∀ i, ∃ x ∈ G i, ∃ y ∈ G (i + 1), NetworkConnection D K x y (ℓ i)) :
    ∀ n : ℕ, ∀ x ∈ G 0, ∀ y ∈ G n, NetworkConnection D K x y
      (∑ i ∈ Finset.range (n + 1), m i + ∑ i ∈ Finset.range n, ℓ i) := by
  intro n
  induction n with
  | zero =>
    intro x hx y hy
    simpa using hG 0 x hx y hy
  | succ n ih =>
    intro x hx y hy
    obtain ⟨u, hu, v, hv, huv⟩ := hlink n
    have h1 := ih x hx u hu
    have h2 := (h1.trans huv).trans (hG (n + 1) v hv y hy)
    refine s08_connection_mono h2 subset_rfl (le_of_eq ?_)
    rw [Finset.sum_range_succ m (n + 1), Finset.sum_range_succ ℓ n]
    ring

/-- **Domination of any region's core excess by one band template, actual fields.** For every
working set `Kr` containing the closed enlarged band `s08BandK r₀ r₁ η`, with hole inside `cbox 0 r₀`
and outer set containing `obox 0 r₁` (so that every arm of `Kr` crosses the template's test band), the
core excess of `Kr` for the prelimit metric `D_N(ω)` is at most `B_N Y_{N,L}(ω)` whenever
`2 C R_N 2^{-cL} ≤ ε`. One `L₀ C c Y` serves every such region. -/
theorem s08_regionCoreExcess_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) {ε : ℝ} :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Ω → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (Kr hole outer : Set (Space d)), s08BandK r₀ r₁ η ⊆ Kr → hole ⊆ cbox (0 : Space d) r₀ →
        obox (0 : Space d) r₁ ⊆ outer → ∀ (N L : ℕ) (ω : Ω), L₀ ≤ L →
        2 * (C * recordRatio (s08SrcA P ξ p ρ Fd)
          (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
            Real.exp (-(c * Real.log 2) * L)) ≤ ε →
        localCoreExcess (localRho (s08PrelimitMetric ξ ρ Fd N ω) Kr) Kr hole outer ε 1 ≤
          ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
            (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, hω⟩ :=
    proposition_8_2_actual hd P hW K hF ρ hH hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, fun Kr hole outer hKr hhole houter N L ω hL hcoef =>
    ?_⟩
  obtain ⟨hcc, hcband, hcm, -, harm⟩ := hω N L ω hL
  set D := s08PrelimitMetric ξ ρ Fd N ω with hDdef
  set φ : C(Space d, ℝ) := sourceStationary ρ Fd (N : ℝ≥0) ω with hφdef
  have hD := s08PrelimitMetric_le_lfppDistOn ξ ρ Fd N ω
  have hbandK : s08Band (d := d) (r₀ - η) (r₁ + η) ⊆ Kr :=
    (s08Band_subset_BandK (d := d) r₀ r₁ η).trans hKr
  set Kmass := ENNReal.ofReal (combinedEnvelope (s08SrcA P ξ p ρ Fd)
    (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N) * Y N L ω with hKmass
  refine s08_coreExcess_le_of_attach D (G := (core N L ω).trace) (Kmass := Kmass) ?_ ?_
  · -- two core points are joined inside the core at cost at most its mass
    intro x hx y hy
    obtain ⟨γ, hγ, hγP, hγm⟩ := (core N L ω).exists_lfppPath_le_mass hcc.isPreconnected ξ
      φ.continuous hx hy
    obtain ⟨hcurve, hlen⟩ := len_le_lfppLength_of_le D φ.continuous hD hγ
    have hlen' : D.len γ 0 1 ≤ (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) := by
      refine hlen.trans (le_of_eq_of_le ?_ hγm)
      exact (HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous hγ).symm
    have hconn := s08_connection_of_curve D hcurve (fun t ht => hbandK (hcband (hγP ht)))
    rw [hγ.source, hγ.target] at hconn
    exact s08_connection_mono hconn subset_rfl (hlen'.trans hcm)
  · -- every arm code is attached to the core
    intro Pc M hPc hlip
    obtain ⟨Parm, hcurve, hlen, hcont, hband, hstart, hend, hpts, hlenle⟩ :=
      s08_trim_code D hr (hhole hPc.2.1) (fun h => hPc.2.2 (houter h)) hlip
    have hb := harm Parm hcurve hlen hcont hband hstart hend
    set Cb : ℝ := C * recordRatio (s08SrcA P ξ p ρ Fd)
      (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
        Real.exp (-(c * Real.log 2) * L) with hCb
    have hCb0 : 0 < Cb := by
      have := recordRatio_pos (s08SrcA P ξ p ρ Fd)
        (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N
      positivity
    -- the arm's length is positive
    have hne : Parm 0 ≠ Parm 1 := by
      intro h
      obtain ⟨i, hi⟩ := hend
      have := hstart i
      rw [h] at this
      linarith
    have hLpos : 0 < D.len Parm 0 1 := by
      have hDpos : 0 < D (Parm 0, Parm 1) := by
        rw [pos_iff_ne_zero]
        intro h0
        exact hne ((D.eq_zero_iff _ _).mp h0)
      exact lt_of_lt_of_le hDpos (D.le_len Parm zero_le_one)
    have hlt : D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
        {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
        {y | (y : Space d) ∈ (core N L ω).trace} <
          ENNReal.ofReal ε * codeLen (localRho D Kr) Pc := by
      have hbL : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlen
      have hbL0 : ENNReal.ofReal Cb * D.len Parm 0 1 ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hCb0).ne' hLpos.ne'
      calc _ ≤ ENNReal.ofReal Cb * D.len Parm 0 1 := hb
        _ < ENNReal.ofReal Cb * D.len Parm 0 1 + ENNReal.ofReal Cb * D.len Parm 0 1 :=
          ENNReal.lt_add_right hbL hbL0
        _ = ENNReal.ofReal (2 * Cb) * D.len Parm 0 1 := by
          rw [two_mul, ENNReal.ofReal_add hCb0.le hCb0.le, add_mul]
        _ ≤ ENNReal.ofReal ε * codeLen (localRho D Kr) Pc :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) hlenle
    obtain ⟨x, ⟨s, hs, hxs⟩, y, hy, hxy⟩ := s08_connection_of_internalSetDist D hlt
    obtain ⟨t, ht⟩ := hpts s hs
    refine ⟨t, y, hy, ?_⟩
    rw [← ht, ← hxs]
    exact s08_connection_mono hxy hbandK le_rfl

end PositiveQMetric

#print axioms PositiveQMetric.s08_connection_chain
#print axioms PositiveQMetric.s08_regionCoreExcess_actual
