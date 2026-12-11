import PositiveQMetric.S10.B2_ThinShell
import PositiveQMetric.S10.BoundedComparison

/-!
# Theorem 10.3 and SV-10.8 for the actual stationary convolution field

Packet PR-SV-10-B2. §10's SV-10.7 (`s10_theorem_10_3`, `S10/BoundedComparison.lean`, Theorem
10.3 / (10.3), text lines 2020–2070, PDF pp. 37–38) and SV-10.8
(`s10_integer_normalizer_ratios`, Theorem 11.1(1) / (11.1) at integer cutoffs, text lines
2093–2107) are instantiated for the **actual** fields of the paper (F-0): the stationary
convolution field `X_n = sourceStationary ρ Fd n = srcX ρ Fd n`, the sharp fields
`H_k = sourceSharp Hs`, the reference distance `D_n(x,y;B₂) = lfppDistOn ξ X_n (cube d) x y`,
the moment `A_n` of (7.1), §7's crossing quantile `c_n` at a natural shell radius `R`, the crossing
envelope `C_n` with slope `χ - η` (`χ = 1 - ξQ`), and the point quantile `b_n` at level `q`.

Premises discharged here from landed results:
* Proposition 7.4 / (7.6) (`S07SimultaneousRecordsInput`), Lemma 7.5 / (7.7)
  (`S07ShortBridgeInput`), Lemma 7.1 / (7.2) (`S07CrossingLargeGapInput`): §7's bridged
  actual-field forms `bridged_conv_simultaneousRecordsInput`, `bridged_conv_shortBridgeInput`,
  `bridged_conv_crossingLargeGapInput` (`S07/BridgedConvolution.lean`);
* (5.1) (`S05PointCrossingComparisonInput`): §5's `low_crossing_quantile_le_point_conv`
  (no input; budget `2(1-q) ≤ 1-p₀`);
* the identities `A_n^p = E D_n(0,e₁)^p`, `A_n > 0`, integrability, measurability, the
  triangle inequality on the reference cube, positivity of `c_n`.

Premises **carried** (named, owned by other sections): the §4/§6 inputs of §7's bridged forms
(`S04WeightedErasureInput`, `S04AnnularQuantileRateInput`, `S04RawCoreConstructionInput`,
`S06ReferenceMomentInput`, `S06PointMomentRateInput`), and `S10B2VanishingInput`: the
SV-10.6 output (the vanishing bridge along a hypothetical record sequence) for these actual
objects, whose own premises are (9.8) (§9), Lemma 5.5 in §7 units (SV-07.8), (7.4) at order
`2p`, the §6 objective (SV-06.7, SV-06.15) and SV-10.4 — see the module docstring of
`S10/B2_Interfaces.lean` and the report for the reduction status.

**Pitfall met (IMPRECISE in §10's abstract statement).** `s10_theorem_10_3` asks for the
triangle inequality of `D` at *all* points of `E`, but `lfppDistOn ξ X (cube d) x y` is the
real infimum over an empty set (`= 0`) when `x` or `y` leaves the cube, so the global
triangle inequality fails for the literal distance. The proof only uses it at points of a
compact neighbourhood inside `U`. We feed `s10_theorem_10_3` the projected distance
`D'(x,y) = D(π x, π y)` with `π x = x` on the cube and `π x = 0` outside (`s10b2Proj`):
it satisfies the global triangle inequality, coincides with `D` on the cube, and every
other premise transfers verbatim.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

section Objects

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The reference point moment `A_n` of (7.1) for the actual field (order `p`). -/
def s10b2A (P : Measure Ω) (ρ : Mollifier d) (Fd : Ω → Distribution d) (ξ p : ℝ) : ℕ → ℝ :=
  referencePointMoment P ξ p (fun n x ω => srcX ρ Fd n ω x)

/-- §7's literal low crossing quantile `c_n` of the shell `[R,2R]` at level `p₀`. -/
def s10b2c (P : Measure Ω) (ρ : Mollifier d) (Fd : Ω → Distribution d) (ξ : ℝ) (R : ℕ)
    (p₀ : ℝ) : ℕ → ℝ :=
  s07CrossingQuantile P (srcX ρ Fd) ξ R (ENNReal.ofReal p₀)

/-- The crossing envelope `C_n` of (5.2)/(7.1) with slope `χ - η`, `χ = 1 - ξQ`. -/
def s10b2C (P : Measure Ω) (ρ : Mollifier d) (Fd : Ω → Distribution d) (ξ Q η : ℝ) (R : ℕ)
    (p₀ : ℝ) : ℕ → ℝ :=
  crossingEnvelope (s10b2c P ρ Fd ξ R p₀) (1 - ξ * Q - η)

/-- The stationary point quantile `b_t` (every real cutoff `t ≥ 0`): the lower `q`-quantile of
`D_t(0,e₁;B₂)`, `B₂ = (-2,2)^d = obox 0 2`. -/
def s10b2b (P : Measure Ω) (ρ : Mollifier d) (Fd : Ω → Distribution d) (ξ q : ℝ) (t : ℝ≥0) :
    ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistOn ξ (sourceStationary ρ Fd t ω)
    (obox (0 : Space d) 2) 0 (HigherDimLFPP.e₁ d)) (ENNReal.ofReal q)

/-- The actual reference-domain distance `D_n(x,y;B₂)`. -/
def s10b2D (ρ : Mollifier d) (Fd : Ω → Distribution d) (ξ : ℝ) (n : ℕ) (ω : Ω)
    (x y : Space d) : ℝ :=
  HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y

/-- **The SV-10.6 output for the actual field** (named input of this file). Along every
hypothetical record sequence of Proposition 7.4 (`R_n → ∞`, contacts `C_n = c_n`,
`A_n/B_n ≥ c_*`), for every radius `δ < 1/2` there are deterministic centers within `δ` of
`0, e₁` whose normalized bridge `E (D_n(z₀,z₁;B₂)/B_n)^p` tends to zero (text lines
2027–2064, (10.4)–(10.6)). This is exactly the `vanish` premise of `s10_theorem_10_3` for the
actual objects; §10 proves it abstractly (`s10_vanishing_bridge_moments`,
`s10_vanishingBridge_of_targets`) from (9.8) (§9), SV-06.7/SV-06.15 (§6), Lemma 5.5 in §7
units (SV-07.8), (7.4) at order `2p` (SV-07.7) and SV-10.4. -/
def S10B2VanishingInput (P : Measure Ω) (ρ : Mollifier d) (Fd : Ω → Distribution d)
    (ξ p Q η : ℝ) (R : ℕ) (p₀ : ℝ) : Prop :=
  ∀ cstar : ℝ, 0 < cstar → ∀ ns : ℕ → ℕ, StrictMono ns →
    Tendsto (fun i => recordRatio (s10b2A P ρ Fd ξ p) (s10b2C P ρ Fd ξ Q η R p₀) (ns i))
      atTop atTop →
    (∀ i, s10b2C P ρ Fd ξ Q η R p₀ (ns i) = s10b2c P ρ Fd ξ R p₀ (ns i) ∧
      cstar ≤ s10b2A P ρ Fd ξ p (ns i) /
        combinedEnvelope (s10b2A P ρ Fd ξ p) (s10b2C P ρ Fd ξ Q η R p₀) (ns i)) →
    S10VanishingBridge P (s10b2D ρ Fd ξ)
      (combinedEnvelope (s10b2A P ρ Fd ξ p) (s10b2C P ρ Fd ξ Q η R p₀)) 0 (HigherDimLFPP.e₁ d)
      p (1 / 2) ns

end Objects

/-! ### The projected distance -/

/-- Projection onto the reference cube: identity on the cube, `0` outside. -/
def s10b2Proj (x : Space d) : Space d := by
  classical
  exact if x ∈ HigherDimLFPP.cube d then x else 0

theorem s10b2Proj_mem (x : Space d) : s10b2Proj x ∈ HigherDimLFPP.cube d := by
  classical
  unfold s10b2Proj
  split_ifs with h
  · exact h
  · exact HigherDimLFPP.zero_mem_cube d

theorem s10b2Proj_of_mem {x : Space d} (hx : x ∈ HigherDimLFPP.cube d) : s10b2Proj x = x := by
  classical
  unfold s10b2Proj
  simp [hx]

theorem s10b2_e₁_mem_cube : HigherDimLFPP.e₁ d ∈ HigherDimLFPP.cube d := by
  have h := HigherDimLFPP.pcwJoined_cube d
  obtain ⟨γ, hγ, hmaps⟩ := h
  have h1 := hmaps (right_mem_Icc.mpr zero_le_one)
  rwa [hγ.target] at h1

/-- Points within `1/2` (Euclidean) of `0` or of `e₁` lie in the reference cube. -/
theorem s10b2_mem_cube_of_near {x c : Space d} (hc : ∀ i, |c i| ≤ 1) (hx : ‖x - c‖ ≤ 1 / 2) :
    x ∈ HigherDimLFPP.cube d := by
  rw [HigherDimLFPP.DGZ.cube_eq_obox]
  intro i
  simp only [PiLp.zero_apply, sub_zero]
  have h1 : |x i - c i| ≤ ‖x - c‖ := by
    have h := PiLp.norm_apply_le (x - c) i
    rwa [Real.norm_eq_abs, PiLp.sub_apply] at h
  calc |x i| = |(x i - c i) + c i| := by ring_nf
    _ ≤ |x i - c i| + |c i| := abs_add_le _ _
    _ ≤ 1 / 2 + 1 := add_le_add (h1.trans hx) (hc i)
    _ < 2 := by norm_num

theorem s10b2_abs_e₁_le (hd : 0 < d) (i : Fin d) : |HigherDimLFPP.e₁ d i| ≤ 1 := by
  have h := PiLp.norm_apply_le (HigherDimLFPP.e₁ d) i
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  exact HigherDimLFPP.Lower.norm_e₁ hd

/-! ### Theorem 10.3 for the actual field -/

/-- **Theorem 10.3 / SV-10.7 for the actual stationary convolution field.** With the §4/§6
inputs of §7's bridged forms and the SV-10.6 output `S10B2VanishingInput` for the actual
objects: the record ratio `R_n` of (7.1) (slope `χ - η`) is bounded, `f b_n ≤ A_n`, and
`κ b_n ≤ c_n` for every `n` (10.3). -/
theorem s10b2_theorem_10_3_source [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hErase : S04WeightedErasureInput d)
    {ξ Q p η : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hη : 0 < η) (hp : 0 < p) (hp8 : p < 1 / 8)
    (hpQ : 8 * p * ξ < Q)
    {R : ℕ} (hR : 0 < R) {p₀ : ℝ} {θ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hθ1 : θ ≤ 1)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 d R RK Rρ)
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1 - ξ * Q)
      (ENNReal.ofReal p₀))
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) ξ Q)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3 / 2)) 0 (HigherDimLFPP.e₁ d))
    (hvanish : S10B2VanishingInput P ρ Fd ξ p Q η R p₀)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∃ KR : ℝ, 1 ≤ KR ∧ ∀ n, recordRatio (s10b2A P ρ Fd ξ p) (s10b2C P ρ Fd ξ Q η R p₀) n ≤ KR) ∧
    (∃ f : ℝ, 0 < f ∧ ∀ n : ℕ, f * s10b2b P ρ Fd ξ q n ≤ s10b2A P ρ Fd ξ p n) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, κ * s10b2b P ρ Fd ξ q n ≤ s10b2c P ρ Fd ξ R p₀ n := by
  classical
  have hd0 : 0 < d := by omega
  have hp1 : p ≤ 1 := by linarith
  -- the §7 parameter `δ0`
  have hgap : 0 < ξ * Q - 2 * p * ξ ^ 2 := by
    have : 2 * p * ξ ^ 2 < ξ * Q := by nlinarith
    linarith
  set δ0 := (ξ * Q - 2 * p * ξ ^ 2) / 2 with hδ0
  have hδ0p : 0 < δ0 := by positivity
  have hδ0' : δ0 < ξ * Q - 2 * p * ξ ^ 2 := by rw [hδ0]; linarith
  -- objects
  set D := s10b2D ρ Fd ξ (Ω := Ω) with hDdef
  set D' : ℕ → Ω → Space d → Space d → ℝ :=
    fun n ω x y => D n ω (s10b2Proj x) (s10b2Proj y) with hD'def
  have hcube := HigherDimLFPP.isOpen_cube d
  have hcvx := HigherDimLFPP.convex_cube d
  have hXm : ∀ n, ∀ x, Measurable (fun ω => srcX ρ Fd n ω x) := measX hF
  have hD0 : ∀ n ω x y, 0 ≤ D' n ω x y := fun n ω x y =>
    HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _
  have hDm : ∀ n x y, Measurable fun ω => D' n ω x y := fun n x y =>
    HigherDimLFPP.measurable_lfppDistOn (H := fun z ω => srcX ρ Fd n ω z)
      (fun ω => (srcX ρ Fd n ω).continuous) (fun z => hXm n z) hcube ξ _ _
  have htri : ∀ n ω x y z, D' n ω x z ≤ D' n ω x y + D' n ω y z := by
    intro n ω x y z
    exact HigherDimLFPP.lfppDistOn_triangle (srcX ρ Fd n ω).continuous
      (HigherDimLFPP.PcwJoined.of_convex hcvx (s10b2Proj_mem x) (s10b2Proj_mem y))
      (HigherDimLFPP.PcwJoined.of_convex hcvx (s10b2Proj_mem y) (s10b2Proj_mem z))
  have hx₀ : (0 : Space d) ∈ HigherDimLFPP.cube d := HigherDimLFPP.zero_mem_cube d
  have hx₁ : HigherDimLFPP.e₁ d ∈ HigherDimLFPP.cube d := s10b2_e₁_mem_cube
  have hD'D : ∀ n ω x y, x ∈ HigherDimLFPP.cube d → y ∈ HigherDimLFPP.cube d →
      D' n ω x y = D n ω x y := fun n ω x y hx hy => by
    simp only [hD'def, s10b2Proj_of_mem hx, s10b2Proj_of_mem hy]
  have hD'ref : ∀ n ω, D' n ω 0 (HigherDimLFPP.e₁ d) =
      HigherDimLFPP.lfppDistance d ξ (fun x => srcX ρ Fd n ω x) := fun n ω => by
    rw [hD'D n ω _ _ hx₀ hx₁, HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    rfl
  -- `A_n`
  set A := s10b2A P ρ Fd ξ p with hAdef
  have hint : ∀ n, Integrable (fun ω => D' n ω 0 (HigherDimLFPP.e₁ d) ^ p) P := fun n => by
    simp only [hD'ref]
    exact hMoment.1 n
  have hApow : ∀ n, A n ^ p = ∫ ω, D' n ω 0 (HigherDimLFPP.e₁ d) ^ p ∂P := by
    intro n
    simp only [hD'ref, hAdef, s10b2A, referencePointMoment]
    rw [one_div, Real.rpow_inv_rpow (integral_nonneg fun ω => Real.rpow_nonneg
      (HigherDimLFPP.lfppDistance_pos hd0 (srcX ρ Fd n ω).continuous).le _) hp.ne']
  have hApos : ∀ n, 0 < A n := by
    intro n
    have hI : 0 < ∫ ω, D' n ω 0 (HigherDimLFPP.e₁ d) ^ p ∂P := by
      rw [integral_pos_iff_support_of_nonneg (fun ω => Real.rpow_nonneg (hD0 _ _ _ _) _)
        (hint n)]
      have hsupp : Function.support (fun ω => D' n ω 0 (HigherDimLFPP.e₁ d) ^ p) = univ := by
        ext ω
        simp only [Function.mem_support, mem_univ, iff_true]
        rw [hD'ref]
        exact (Real.rpow_pos_of_pos (HigherDimLFPP.lfppDistance_pos hd0
          (srcX ρ Fd n ω).continuous) p).ne'
      rw [hsupp, measure_univ]
      exact one_pos
    have hA0 : 0 ≤ A n := by
      simp only [hAdef, s10b2A, referencePointMoment]
      exact Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg
        (HigherDimLFPP.lfppDistance_pos hd0 (srcX ρ Fd n ω).continuous).le _) _
    rcases hA0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hApow n
      rw [← h, Real.zero_rpow hp.ne'] at this
      linarith
  -- `c_n`
  set c := s10b2c P ρ Fd ξ R p₀ with hcdef
  have hc : ∀ n, 0 < c n := by
    intro n
    rw [hcdef, s10b2c, s10b2_crossingQuantile_eq]
    exact lowCrossingQuantile_pos hd0 P (convField ρ Fd) (measurable_convField hF ρ) ξ hp₀ hp₁
      hR n
  -- §7's bridged inputs
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hrec := bridged_conv_simultaneousRecordsInput hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ
    hRr hη hp (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ
    hRate hQ hp8 hpQ hδ0p hδ0' hRaw hMoment hSharp
  have hbr := bridged_conv_shortBridgeInput hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ
    hRr hη hp (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ
    hRate hQ hp8 hδ0p hδ0' hRaw hMoment
  have hbr' : S07ShortBridgeInput P D'
      (combinedEnvelope A (crossingEnvelope c (1 - ξ * Q - η))) (HigherDimLFPP.cube d) p := by
    intro V0 hV0 hsub
    obtain ⟨M, β, hM, hβ, h⟩ := hbr V0 hV0 hsub
    refine ⟨M, β, hM, hβ, fun n x hx y hy => ?_⟩
    rw [show (fun ω => (D' n ω x y / combinedEnvelope A (crossingEnvelope c (1 - ξ * Q - η)) n)
        ^ p) = (fun ω => (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y /
          s07Envelope P (srcX ρ Fd) ξ p Q R η (ENNReal.ofReal p₀) n) ^ p) from
      funext fun ω => by rw [hD'D n ω x y (hsub hx) (hsub hy)]; rfl]
    exact h n x hx y hy
  have hvan : ∀ cstar : ℝ, 0 < cstar → ∀ ns : ℕ → ℕ, StrictMono ns →
      Tendsto (fun i => recordRatio A (crossingEnvelope c (1 - ξ * Q - η)) (ns i)) atTop atTop →
      (∀ i, crossingEnvelope c (1 - ξ * Q - η) (ns i) = c (ns i) ∧
        cstar ≤ A (ns i) / combinedEnvelope A (crossingEnvelope c (1 - ξ * Q - η)) (ns i)) →
      S10VanishingBridge P D' (combinedEnvelope A (crossingEnvelope c (1 - ξ * Q - η)))
        0 (HigherDimLFPP.e₁ d) p (1 / 2) ns := by
    intro cstar hcstar ns hns hR hrecs δ hδ hδ₀
    obtain ⟨z₀, z₁, hz, hzi, hzt⟩ := hvanish cstar hcstar ns hns hR hrecs δ hδ hδ₀
    have hz₀ : ∀ j, z₀ j ∈ HigherDimLFPP.cube d := fun j =>
      s10b2_mem_cube_of_near (c := 0) (fun i => by simp) (by
        rw [sub_zero]; have := (hz j).1; rw [sub_zero] at this; linarith)
    have hz₁ : ∀ j, z₁ j ∈ HigherDimLFPP.cube d := fun j =>
      s10b2_mem_cube_of_near (c := HigherDimLFPP.e₁ d) (s10b2_abs_e₁_le hd0) (by
        have := (hz j).2; linarith)
    refine ⟨z₀, z₁, hz, fun j => ?_, ?_⟩
    · simp only [hD'D _ _ _ _ (hz₀ j) (hz₁ j)]
      exact hzi j
    · simp only [hD'D _ _ _ _ (hz₀ _) (hz₁ _)]
      exact hzt
  obtain ⟨hKR, ⟨f, hf, hfb⟩, κ, hκ, hκb⟩ := s10_theorem_10_3 D' hD0 hDm htri
    (HigherDimLFPP.cube d) hcube 0 (HigherDimLFPP.e₁ d) hx₀ hx₁ hp hp1 A c hc
    (1 - ξ * Q - η) hApow hApos hint hrec hbr' (by norm_num) hvan hq0 hq1
  -- the point quantile
  have hb : ∀ n : ℕ, LQGMetric.lowerQuantile (P.map fun ω => D' n ω 0 (HigherDimLFPP.e₁ d))
      (ENNReal.ofReal q) = s10b2b P ρ Fd ξ q n := fun n => by
    simp only [s10b2b]
    congr 2
    funext ω
    rw [hD'D n ω _ _ hx₀ hx₁, ← HigherDimLFPP.DGZ.cube_eq_obox]
    rfl
  exact ⟨hKR, ⟨f, hf, fun n => (hb n) ▸ hfb n⟩, κ, hκ, fun n => (hb n) ▸ hκb n⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_theorem_10_3_source
