import PositiveQMetric.S08.VertexBranch
import PositiveQMetric.S08.Prop82Actual

/-!
# T08-VX: Proposition 8.2 in vertex form at one fixed depth

The capped form of Proposition 8.2 that SV-10.13/10.14 needs does not have to follow the first
successful depth: the success event at a FIXED depth `m` fails with probability at most
`C e^{-c m²/log(m+2)}` uniformly in `N > m` (`s08Success_tail`), so one deterministic depth `m`
(chosen from the target probability) serves every `N > m`. On the success event at `m`,
`s08v_good_branch_vertex` gives the connected core, its mass bound, and the eligible lattice
vertices of mesh `2^{-m}` (a deterministic finite index set `s08Cells (r₁ + η) m`) to which every
arm attaches.

* `s08v_vertex_depth`: the generic statement, under the named inputs of `proposition_8_2` that
  the good branch and the success tail use ((2.10), symmetry, fine restriction, (5.5), (2.14) for
  `H` and `X`) and the point-quantile consequence of (7.4); (7.3) and Lemma 2.5(1) are not needed
  at a fixed depth.
* `s08v_vertex_depth_actual`: the same for the actual convolution fields, every input discharged
  exactly as in `proposition_8_2_actual` (the point-quantile bound from (7.4) by
  `pointQuantile_le_envelope`);
* `s08v_vertex_depth_actualA`: the actual fields with the crossing envelope `C = s08SrcC` and a free
  upper sequence `A` in `R_N`, given the point-quantile bound in units `B_n = R_n C_n`.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- `armDepthRate m ≥ m - 1`. -/
theorem s08v_armDepthRate_ge (m : ℕ) : (m : ℝ) - 1 ≤ armDepthRate m := by
  unfold armDepthRate
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl0 : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
  have hl1 : Real.log ((m : ℝ) + 2) ≤ (m : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 2)
    linarith
  have h1 : (m : ℝ) ^ 2 / ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hl0 hl1
  have h2 : (m : ℝ) - 1 ≤ (m : ℝ) ^ 2 / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- The success tail at one depth is as small as wanted for a deep enough depth. -/
theorem s08v_exists_depth_tail {C c δ : ℝ} (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) (L : ℕ) :
    ∃ m : ℕ, L ≤ m ∧ C * Real.exp (-c * armDepthRate m) ≤ δ := by
  set t : ℝ := max 0 (Real.log (C / δ) / c) with ht
  refine ⟨max L (⌈t⌉₊ + 1), le_max_left _ _, ?_⟩
  set m := max L (⌈t⌉₊ + 1) with hm
  have hmt : t ≤ armDepthRate m := by
    have h1 := s08v_armDepthRate_ge m
    have h2 : ((⌈t⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
    have h3 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    push_cast at h2
    linarith
  have hlog : Real.log (C / δ) ≤ c * armDepthRate m := by
    have : Real.log (C / δ) / c ≤ armDepthRate m := (le_max_right _ _).trans hmt
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hexp : Real.exp (-c * armDepthRate m) ≤ δ / C := by
    have h1 : Real.exp (-c * armDepthRate m) ≤ Real.exp (-Real.log (C / δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
    exact h1
  calc C * Real.exp (-c * armDepthRate m) ≤ C * (δ / C) :=
        mul_le_mul_of_nonneg_left hexp hC.le
    _ = δ := by field_simp

set_option maxHeartbeats 800000 in
/-- **Proposition 8.2, vertex form at one fixed depth** (generic §8 inputs). There are constants
`C_rel, c` and a point level `q` such that for every target failure probability `δp` and every
lower depth `L` there is one depth `m ≥ L` serving every `N > m`: off an event of probability
`≤ δp`, a connected core of mass at most its good-depth bound, eligible lattice vertices of mesh
`2^{-m}` on it (indices in `s08Cells (r₁ + η) m`), and every arm attached to one of them. -/
theorem s08v_vertex_depth (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    (hX : ∀ t, Measurable (X t)) (hFm : ∀ p, Measurable (F p))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (hquant : ∀ q : ℝ, 0 < q → q < 1 → ∃ Kq : ℝ, 0 < Kq ∧
      ∀ n, pointQuantile P (fun k => X k) ξ q n ≤ Kq * combinedEnvelope Am Cn n)
    (h55 : S08InverseCrossingTailInput P (fun n => X n) ξ Cn)
    (h214H : E21PolynomialOscillationInput P (fun m x ω => H m ω x))
    (h214X : E21PolynomialOscillationInput P (fun m x ω => X m ω x))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ Crel c q : ℝ, 0 < Crel ∧ 0 < c ∧ 0 < q ∧ q < 1 ∧
    ∀ δp : ℝ, 0 < δp → ∀ L : ℕ, ∃ m : ℕ, L ≤ m ∧ 2 ≤ m ∧ ∀ N : ℕ, m < N →
      ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal δp ∧ ∀ ω ∈ G,
      ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∃ (Gc : PolygonalTrace (Space d)) (E : Finset (Space d)), IsConnected Gc.trace ∧
        Gc.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        Gc.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
            (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
            Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)))) ∧
        E.Nonempty ∧ (∀ u ∈ E, u ∈ Gc.trace) ∧
        (∀ u ∈ E, ∃ z ∈ s08Cells (d := d) (r₁ + η) m, u = latPt (rscale m) z) ∧
        ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ E,
            weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η)) (Parm s) u ≤
            ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
              D.len Parm 0 1 := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε : ℝ := min 1 (Real.log 2 / 4) with hεdef
  set δ : ℝ := Real.log 2 / (4 * ξ) with hδdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hδ0 : 0 < δ := by positivity
  have hθ : ε + ξ * δ < Real.log 2 := by
    have h1 : ε ≤ Real.log 2 / 4 := min_le_right _ _
    have h2 : ξ * δ = Real.log 2 / 4 := by rw [hδdef]; field_simp
    linarith
  set Aosc := s08OscConst d Rρ 1 with hAosc
  have hAosc0 : 0 < Aosc := by
    rw [hAosc]; unfold s08OscConst chainTubeConstant
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    push_cast; positivity
  have hRw0 : (0 : ℝ) < r₁ + 2 * η := by linarith
  obtain ⟨q₀, hq₀, hq₀1, htailq⟩ := s08Success_tail hd P hW h210 hsym hX hloc 0 (r₁ + η + 1) ξ Cn
    hCn h55 h214H h214X 1 one_pos hRw0 hε0 hε1 hδ0 hAosc0 hFm
  set q := (q₀ + 1) / 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hqq : q₀ < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  obtain ⟨Ct, ct, Lt, hCt, hct, htail⟩ := htailq q hqq hq1
  obtain ⟨Crel, cg, hCrel, hcg, hgood⟩ := s08v_good_branch_vertex hd P ρ H X F hX hξ hq0 hq1 hRρ
    hρ Am Cn hCn (hquant q hq0 hq1) hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos hε0 hδ0 hθ
  have hΛ0 : 0 ≤ s08Lambda Rρ 1 := by unfold s08Lambda chainTubeConstant; push_cast; linarith
  obtain ⟨Ls, hLs2, hLs⟩ := exists_small_depth hΛ0
    (lt_min (by positivity : (0 : ℝ) < η / 4) (by linarith : (0 : ℝ) < (r₁ - r₀) / 64))
  refine ⟨Crel, cg, q, hCrel, hcg, hq0, hq1, fun δp hδp L => ?_⟩
  obtain ⟨m, hm, hmtail⟩ := s08v_exists_depth_tail hCt hct hδp (max (max L Lt) Ls)
  have hLm : L ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hLtm : Lt ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hLsm : Ls ≤ m := (le_max_right _ _).trans hm
  refine ⟨m, hLm, hLs2.trans hLsm, fun N hmN => ?_⟩
  obtain ⟨hmeas, hfail⟩ := htail N m hLtm hmN
  refine ⟨_, hmeas, hfail.trans (ENNReal.ofReal_le_ofReal hmtail), fun ω hω D hDlow => ?_⟩
  obtain ⟨Gc, E, h1, h2, h3, -, h5, h6, h7, h8⟩ :=
    hgood N m ω (hLs2.trans hLsm) hmN (hLs m hLsm) hω D hDlow
  exact ⟨Gc, E, h1, h2, h3, h5, h6, h7, h8⟩

set_option maxHeartbeats 800000 in
/-- **Proposition 8.2, vertex form at one fixed depth, for the actual convolution fields**, with no
named input: `s08v_vertex_depth` with `H = sourceSharp Hs _`, `X = sourceStationary ρ Fd`,
`F = sourceFine ρ Fd Hs _` and the literal §7 envelopes `A = s08SrcA`, `C = s08SrcC` at
`Q = annularQ K ξ`; the inputs are discharged as in `proposition_8_2_actual`. -/
theorem s08v_vertex_depth_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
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
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ Crel c q : ℝ, 0 < Crel ∧ 0 < c ∧ 0 < q ∧ q < 1 ∧
    ∀ δp : ℝ, 0 < δp → ∀ L : ℕ, ∃ m : ℕ, L ≤ m ∧ 2 ≤ m ∧ ∀ N : ℕ, m < N →
      ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal δp ∧ ∀ ω ∈ G,
      ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ
        ((sourceStationary ρ Fd) N ω) x y) ≤ D (x, y)) →
      ∃ (Gc : PolygonalTrace (Space d)) (E : Finset (Space d)), IsConnected Gc.trace ∧
        Gc.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        Gc.mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
          ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
            (2 * rscale m * pointQuantile P (fun k => (sourceStationary ρ Fd) k) ξ q (N - m)) *
            Real.exp (ξ * sSup (((sourceSharp Hs fun k => (hH k).continuous) m ω) ''
              cbox 0 (r₁ + η + Rρ)))) ∧
        E.Nonempty ∧ (∀ u ∈ E, u ∈ Gc.trace) ∧
        (∀ u ∈ E, ∃ z ∈ s08Cells (d := d) (r₁ + η) m, u = latPt (rscale m) z) ∧
        ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ E,
            weightedDistanceIn ξ ((sourceStationary ρ Fd) N ω) (s08Band (r₀ - η) (r₁ + η))
              (Parm s) u ≤
            ENNReal.ofReal (Crel * recordRatio (s08SrcA P ξ p ρ Fd)
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
              Real.exp (-(c * Real.log 2) * m)) * D.len Parm 0 1 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  have hCn : ∀ n, 0 < s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd n :=
    crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _
  obtain ⟨Kq0, hKq0, hquant⟩ := pointQuantile_le_envelope hd P (fun k => (sourceStationary ρ Fd) k)
    (fun k => measurable_sourceStationary ρ hF.measurable k) hp
    (fun n => combinedEnvelope_pos hCn n)
    (s08ReferenceUpperMomentInput_conv hd hW K hF ρ hH hK hRK hRρ hρ hξ hRpos hη₇ hp hp0 hp1
      hθ1 hpSmall hθ hp8 hpξ)
  exact s08v_vertex_depth hd P hW
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (measurable_sourceStationary ρ hF.measurable)
    (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
      (fun k => (hH k).measurable))
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hRρ hρ hξ
    (s08SrcA P ξ p ρ Fd) (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) hCn
    (fun q hq0 hq1 => ⟨_, mul_pos (Real.rpow_pos_of_pos hKq0 _)
      (Real.rpow_pos_of_pos (by linarith) _), hquant q hq0 hq1⟩)
    (s08InverseCrossingTailInput_conv hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall
      (annularQ K ξ) η₇)
    (e21PolynomialOscillationInput_source hW K hH)
    (s08_stationary_polynomial_oscillation_pairs hW K ρ hF)
    hr₀ hr hη hηr

set_option maxHeartbeats 800000 in
/-- **Proposition 8.2, vertex form at one fixed depth, actual fields, free upper envelope.** As
`s08v_vertex_depth_actual`, with the crossing envelope `C = s08SrcC` (so (5.5) is §5's) but any
positive upper sequence `A` in the record ratio, provided the point quantiles of `X_n` are
`≲ B_n = R_n C_n` (the only use of (7.4)). With `A_n = a_{2^{-n}}` this puts §8 in pinned units. -/
theorem s08v_vertex_depth_actualA [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {R : ℕ} (hR : 0 < R) (η₇ : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    (Am : ℕ → ℝ)
    (hquant : ∀ q : ℝ, 0 < q → q < 1 → ∃ Kq : ℝ, 0 < Kq ∧ ∀ n,
      pointQuantile P (fun k => (sourceStationary ρ Fd) k) ξ q n ≤
        Kq * combinedEnvelope Am (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) n)
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) :
    ∃ Crel c q : ℝ, 0 < Crel ∧ 0 < c ∧ 0 < q ∧ q < 1 ∧
    ∀ δp : ℝ, 0 < δp → ∀ L : ℕ, ∃ m : ℕ, L ≤ m ∧ 2 ≤ m ∧ ∀ N : ℕ, m < N →
      ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal δp ∧ ∀ ω ∈ G,
      ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ
        ((sourceStationary ρ Fd) N ω) x y) ≤ D (x, y)) →
      ∃ (Gc : PolygonalTrace (Space d)) (E : Finset (Space d)), IsConnected Gc.trace ∧
        Gc.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        Gc.mass (fun z => ENNReal.ofReal (Real.exp (ξ * (sourceStationary ρ Fd) N ω z))) ≤
          ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
            (2 * rscale m * pointQuantile P (fun k => (sourceStationary ρ Fd) k) ξ q (N - m)) *
            Real.exp (ξ * sSup (((sourceSharp Hs fun k => (hH k).continuous) m ω) ''
              cbox 0 (r₁ + η + Rρ)))) ∧
        E.Nonempty ∧ (∀ u ∈ E, u ∈ Gc.trace) ∧
        (∀ u ∈ E, ∃ z ∈ s08Cells (d := d) (r₁ + η) m, u = latPt (rscale m) z) ∧
        ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ E,
            weightedDistanceIn ξ ((sourceStationary ρ Fd) N ω) (s08Band (r₀ - η) (r₁ + η))
              (Parm s) u ≤
            ENNReal.ofReal (Crel * recordRatio Am
              (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd) N *
              Real.exp (-(c * Real.log 2) * m)) * D.len Parm 0 1 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp0 : 0 < ENNReal.ofReal p₀ := ENNReal.ofReal_pos.mpr hp₀
  have hp1 : ENNReal.ofReal p₀ < 1 := ENNReal.ofReal_lt_one.mpr hp₁
  exact s08v_vertex_depth hd P hW
    (convolutionDecompositionInput_source hW K hF ρ hH)
    (convolutionSymmetryInput_source hW K hF ρ)
    (measurable_sourceStationary ρ hF.measurable)
    (measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous)
      (fun k => (hH k).measurable))
    (fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ) hRρ hρ hξ
    Am (s08SrcC P ξ (annularQ K ξ) R η₇ (ENNReal.ofReal p₀) ρ Fd)
    (crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos hp0 hp1) _) hquant
    (s08InverseCrossingTailInput_conv hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall
      (annularQ K ξ) η₇)
    (e21PolynomialOscillationInput_source hW K hH)
    (s08_stationary_polynomial_oscillation_pairs hW K ρ hF)
    hr₀ hr hη hηr

end PositiveQMetric

#print axioms PositiveQMetric.s08v_vertex_depth
#print axioms PositiveQMetric.s08v_vertex_depth_actual
#print axioms PositiveQMetric.s08v_vertex_depth_actualA
