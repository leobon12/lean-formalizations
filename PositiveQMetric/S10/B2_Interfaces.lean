import PositiveQMetric.S10.B2_Normalizers
import PositiveQMetric.S04.B2_Erasure
import PositiveQMetric.S05.B_SharpAssembly2
import PositiveQMetric.S06.BridgedLemma54
import PositiveQMetric.Interfaces.I03Inputs
import PositiveQMetric.Interfaces.I05Close
import PositiveQMetric.Interfaces.I06Close

/-!
# IF-05's `I05Section10Input` and IF-06's `I06Section10Input` from §10 for the actual field

Packet PR-SV-10-B2. The bundles that the closed interfaces take (`I05Close.lean`,
`I06Close.lean`) are proved here from §10's actual-field instantiations
(`B2_Theorem103.lean`, `B2_Normalizers.lean`, `B2_ThinShell.lean`, `B2_E21.lean`), as far as
these reach.

**Discharged** (for the actual field of every white noise, kernel, fine and sharp versions):
* Lemma 5.2 for every cubical annulus (§10's `S05InverseCrossingTailInput`; §5's input-free
  `crossing_inverse_tail_conv`);
* Lemma 2.5(1) at real depth (§10's `E21RealDepthSupMomentInput`; E-21);
* SV-10.8 (`b_n ≤ K C_n`, `b_n ≍ C_n`, integer ratios (11.1)) and SV-10.10 (two-sided
  fractional bridge), from Theorem 10.3 for the actual field, with §7's bridged Proposition 7.4,
  Lemma 7.5, Lemma 7.1, (7.4) on the dilated reference family, (5.1) at all real cutoffs
  (§5), (2.10) (F-0), and Lemma 4.3 (`S04.B2.s04WeightedErasureInput_holds`, §4);
* Proposition 4.4's rate for the sharp crossing quantile at `χ = 1 - ξQ`
  (`S04AnnularQuantileRateInput`), from §5's `annularQuantileRate_sharp` and the identification
  `Q_a = Q` (`S06AnnularQIdentificationInput`, IF-03's named input: Proposition 6.2 with
  SV-04.12).

**Carried** (`S10B2Inputs`): at each realization, §4's raw core construction (SV-04.14,
`S04RawCoreConstructionInput`), §6's Corollary 6.3 at the reference geometry for the
convolution field and at `(0,e₁;(-3/2,3/2)^d)` for the sharp field (`S06ReferenceMomentInput`,
`S06PointMomentRateInput`), and the SV-10.6 output for the actual objects
(`S10B2VanishingInput`), for every admissible crossing level `p₀`; plus IF-03's
`S06AnnularQIdentificationInput`. For I06 also SV-10.12 for the actual field
(`S10B2EndpointInput`; §10's forward prover's `S10/EndpointConcrete.lean`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-! ### The carried inputs -/

/-- **The inputs carried at one realization** (actual fields `X = srcX ρ Fd`,
`H = srcH Hs`, crossing shell `[R,2R]`): §4's raw core construction (SV-04.14), one moment
order `p_m` in the range of §7 with §6's Corollary 6.3 for the convolution reference distance
and for the sharp distance on `(-3/2,3/2)^d`, and — for one admissible crossing level `p₀`
of §§5, 7 at shell radius `R` (support radii `R_K, R_ρ`, `θ`, smallness `7^d p₀ ≤ θ^{N₇}`,
`p₀ ≤ θ^{N₅}`, `p₀ ≤ 1/2`) — the SV-10.6 output `S10B2VanishingInput` for every small
envelope slack. The crossing parameters are existential, as in the paper (§5: "the choices of
`k₀, p₀, q` are made once"). -/
def S10B2RealizationInputs {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : NoiseKernel d) (ρ : Mollifier d) (Fd : Ω → Distribution d)
    (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω) (ξ Q : ℝ)
    (R : ℕ) : Prop :=
  S04RawCoreConstructionInput P (srcH Hs hc) (srcX ρ Fd) ξ Q ∧
  ∃ pm : ℝ, 0 < pm ∧ pm < 1 / 8 ∧ 8 * pm * ξ < Q ∧
    S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ pm Q ∧
    S06PointMomentRateInput P (srcH Hs hc) ξ pm Q (obox (0 : Space d) (3 / 2)) 0
      (HigherDimLFPP.e₁ d) ∧
    ∃ (RK Rρ p₀ : ℝ) (θ : ℝ≥0∞), (∀ v, RK ≤ ‖v‖ → K.1 v = 0) ∧ 0 ≤ RK ∧ 0 ≤ Rρ ∧
      tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ ∧ 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ θ ≤ 1 ∧
      (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ ∧
      (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 d R RK Rρ ∧
      ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → S10B2VanishingInput P ρ Fd ξ pm Q η R p₀

/-- **The carried inputs at the `Parameters` level**: under `Q > 0` and I02, for every
kernel there is one natural crossing-shell radius `R` (the paper's fixed `R`, chosen from the
law only; Lemma 10.1 needs it large) such that, for the actual fields of every white noise,
fine version and family of sharp versions, `S10B2RealizationInputs` holds at `ξ`, `Q = Q p`
and `R`. -/
def S10B2Inputs (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ExponentStatement p → ∀ K : NoiseKernel p.d, ∃ R : ℕ, 0 < R ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d)
      (Hs : ℝ≥0 → Space p.d → Ω → ℝ), IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd →
      ∀ hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      S10B2RealizationInputs P K p.ρ Fd Hs (fun k => (hH k).continuous) p.ξ.1 (Q p) R

/-- **SV-10.12 for the actual field, carried for I06** (producer: §10's forward prover,
`S10/EndpointConcrete.lean`): for every fine version and point level `q ∈ [3/4,1)`, the
stationary endpoint moments (11.2) in units of the point quantile `b_t = s10b2b`. -/
def S10B2EndpointInput (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ExponentStatement p →
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (K : NoiseKernel p.d) (F : Ω → Distribution p.d),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F → ∀ q : ℝ, 3 / 4 ≤ q → q < 1 →
      S10StationaryEndpointMoments p P F (s10b2b P p.ρ F p.ξ.1 q)

/-! ### Helpers -/

/-- A nonnegative support radius for the kernel. -/
theorem s10b2_kernel_radius (K : NoiseKernel d) :
    ∃ RK : ℝ, 0 ≤ RK ∧ ∀ v : Space d, RK ≤ ‖v‖ → K.1 v = 0 := by
  obtain ⟨R, hR⟩ := s06_kernel_radius K
  exact ⟨max R 0, le_max_right _ _, fun v hv => hR v ((le_max_left _ _).trans hv)⟩

/-- A nonnegative radius of a closed ball containing the support of the mollifier. -/
theorem s10b2_mollifier_radius (ρ : Mollifier d) :
    ∃ Rρ : ℝ, 0 ≤ Rρ ∧ tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    ρ.1.hasCompactSupport.isCompact.isBounded
  exact ⟨max R 0, le_max_right _ _,
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

/-- Proposition 4.4 for the sharp crossing quantile at `χ = 1 - ξQ`, from §5's
`annularQuantileRate_sharp` and `Q_a = Q`. -/
theorem s10b2_annularRate_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQa : annularQ K ξ = Q) {R : ℕ} (hR : 0 < R) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) :
    S04AnnularQuantileRateInput P (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
      ξ R (1 - ξ * Q) (ENNReal.ofReal p₀) := by
  have h := annularQuantileRate_sharp hd hW K hH hξ hR hp₀ hp₁
  rw [hQa] at h
  unfold AnnularQuantileRateInput at h
  unfold S04AnnularQuantileRateInput
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h2 := h.mul_const (Real.log 2)
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp only [lowCrossingQuantile, sharpX, Bridges.natSharp, srcH]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · field_simp

/-! ### The realization-level assembly -/

/-- **§10 for the actual field at one realization**: with `Q_a = Q` and the carried inputs,
there is one envelope `C_n` (§7's crossing envelope) with Lemma 5.2 for every cubical annulus,
`b_n ≤ K C_n`, the integer ratios (11.1) and the two-sided fractional bridge, for the point
quantile `b_t = s10b2b` at any level `q` with `(R+1)(1-q) ≤ 1/2`. -/
theorem s10b2_section10_source [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hQa : annularQ K ξ = Q) {R : ℕ} (hR : 0 < R)
    (hin : S10B2RealizationInputs P K ρ Fd Hs (fun k => (hH k).continuous) ξ Q R)
    {q : ℝ} (hq : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 / 2) (hq1 : q < 1) :
    ∃ Cn : ℕ → ℝ, (∀ n, 0 < Cn n) ∧
      (∀ (z : Space d) (ρo ρi : ℝ), 0 ≤ ρi → ρi < ρo → S05InverseCrossingTailInput P
        (fun n ω => acrossDist ξ (sourceStationary ρ Fd n ω) z ρo ρi) Cn) ∧
      (∃ Kc : ℝ, 0 < Kc ∧ ∀ n : ℕ, s10b2b P ρ Fd ξ q n ≤ Kc * Cn n) ∧
      (∀ η' : ℝ, 0 < η' → ∃ clo chi : ℝ, 0 < clo ∧ 0 < chi ∧ ∀ s t : ℕ, s ≤ t →
        clo * (2 : ℝ) ^ ((1 - ξ * Q - η') * ((t : ℝ) - s)) ≤
            s10b2b P ρ Fd ξ q s / s10b2b P ρ Fd ξ q t ∧
          s10b2b P ρ Fd ξ q s / s10b2b P ρ Fd ξ q t ≤
            chi * (2 : ℝ) ^ ((1 - ξ * Q + η') * ((t : ℝ) - s))) ∧
      (∃ kf Kf : ℝ, 0 < kf ∧ 0 < Kf ∧ ∀ (n : ℕ) (θ' : ℝ≥0), θ' ≤ 1 →
        kf * s10b2b P ρ Fd ξ q n ≤ s10b2b P ρ Fd ξ q ((n : ℝ≥0) + θ') ∧
          s10b2b P ρ Fd ξ q ((n : ℝ≥0) + θ') ≤ Kf * s10b2b P ρ Fd ξ q n) := by
  obtain ⟨hRaw, pm, hpm, hpm8, hpmQ, hMoment, hSharp, RK, Rρ, p₀, θ, hK, hRK, hRρ, hρ, hp₀,
    hp₀h, hθ1, hθ, hpSmall, hsmall5, η₀, hη₀, hvanish⟩ := hin
  have hp₁ : p₀ < 1 := by linarith
  have hErase : S04WeightedErasureInput d := S04.B2.s04WeightedErasureInput_holds
  have hRate := s10b2_annularRate_sharp hd hW K hH hξ hQa hR hp₀ hp₁
  obtain ⟨⟨k, K', hk, hK', hbC⟩, hratio⟩ := s10b2_integer_normalizers_source hd hW K hF ρ hH hK
    hRK hRρ hρ hErase hξ hQ hη₀ hpm hpm8 hpmQ hR hp₀ hp₀h hθ1 hpSmall hθ hRate hRaw hMoment
    hSharp hvanish hq hq1
  have hfrac := s10b2_fractional_bridge_source hd hW K hF ρ hH hK hRK hRρ hρ hErase hξ hQ hη₀
    hpm hpm8 hpmQ hR hp₀ hp₀h hθ1 hpSmall hsmall5 hθ hRate hRaw hMoment hSharp
    (hvanish η₀ hη₀ le_rfl) hq hq1
  have hd0 : 0 < d := by omega
  have hc : ∀ n, 0 < s10b2c P ρ Fd ξ R p₀ n := by
    intro n
    rw [s10b2c, s10b2_crossingQuantile_eq]
    exact lowCrossingQuantile_pos hd0 P (convField ρ Fd) (measurable_convField hF ρ) ξ hp₀ hp₁
      hR n
  refine ⟨s10b2C P ρ Fd ξ Q η₀ R p₀, crossingEnvelope_pos hc _, fun z ρo ρi h0 h1 =>
    s10b2_crossingTail_source P hW K hF ρ hH hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ hsmall5
      (1 - ξ * Q) η₀ z h0 h1, ⟨K', hK', fun n => (hbC n).2⟩, hratio, hfrac⟩

/-- The point level used for the interfaces: `q_R = 1 - 1/(4(R+1))`. -/
def s10b2Level (R : ℕ) : ℝ := 1 - 1 / (4 * ((R + 1 : ℕ) : ℝ))

theorem s10b2Level_spec {R : ℕ} (hR : 0 < R) :
    ((R + 1 : ℕ) : ℝ) * (1 - s10b2Level R) ≤ 1 / 2 ∧ s10b2Level R < 1 ∧
      7 / 8 ≤ s10b2Level R := by
  have h2 : (2 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast; linarith
  unfold s10b2Level
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_sub_cancel, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have : 0 < 1 / (4 * ((R + 1 : ℕ) : ℝ)) := by positivity
    linarith
  · have : 1 / (4 * ((R + 1 : ℕ) : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-! ### IF-06 -/

/-- Positivity of the point quantile at every real cutoff. -/
theorem s10b2b_pos [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Fd : Ω → Distribution d} (hFm : Measurable Fd) (ρ : Mollifier d)
    (ξ : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ≥0) : 0 < s10b2b P ρ Fd ξ q t := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hXm : ∀ x, Measurable (fun ω => sourceStationary ρ Fd t ω x) := fun x =>
    (ContinuousMap.measurable_eval x).comp (measurable_sourceStationary ρ hFm t)
  refine HigherDimLFPP.Conc.lowerQuantile_map_pos ?_ (Eventually.of_forall fun ω => ?_)
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  · exact (HigherDimLFPP.measurable_lfppDistOn (H := fun z ω => sourceStationary ρ Fd t ω z)
      (fun ω => (sourceStationary ρ Fd t ω).continuous) hXm
      (HigherDimLFPP.DGZ.isOpen_obox _ _) ξ _ _).aemeasurable
  · rw [← HigherDimLFPP.DGZ.cube_eq_obox, ← HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    exact HigherDimLFPP.lfppDistance_pos hd0 (sourceStationary ρ Fd t ω).continuous

/-- **IF-06's `I06Section10Input`, proved** from IF-03's `S06AnnularQIdentificationInput`, the
carried `S10B2Inputs` and SV-10.12 for the actual field (`S10B2EndpointInput`). The normalizer
is the stationary point quantile `b_t = s10b2b` at level `q_R = 1 - 1/(4(R+1))`
(`s10b2Level`, `R` the crossing-shell radius of the carried inputs), the envelope §7's crossing
envelope. -/
theorem s10b2_i06Section10Input (p : Parameters) (hQa : S06AnnularQIdentificationInput p)
    (hin : S10B2Inputs p) (hend : S10B2EndpointInput p) : I06Section10Input p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ hexp Ω _ P W hW K F Hs hF hH
  have hP := hW.isProbabilityMeasure
  refine ⟨s10b2_e21RealDepthSupMoment_source hW K hH, ?_⟩
  obtain ⟨R, hR, hinR⟩ := hin hQ hexp K
  obtain ⟨hq, hq1, hq78⟩ := s10b2Level_spec hR
  obtain ⟨Cn, hCn, htail, hbC, hrat, hfrac⟩ := s10b2_section10_source p.dimension hW K hF p.ρ
    hH p.ξ.2 hQ (hQa K hQ) hR (hinR hW F Hs hF hH) hq hq1
  refine ⟨s10b2b P p.ρ F p.ξ.1 (s10b2Level R), Cn, s10b2b_pos hF.measurable p.ρ p.ξ.1
    (by linarith) hq1, hCn, fun A₁ A₂ h0 h1 => htail 0 A₁ A₂ h0.le h1, hbC, ?_, ?_,
    hend hQ hexp hW K F hF (s10b2Level R) (by linarith) hq1⟩
  · intro η hη
    obtain ⟨clo, chi, hclo, hchi, h⟩ := hrat η hη
    exact ⟨clo, chi, hclo, hchi, fun s t hst => h s t hst⟩
  · obtain ⟨kf, Kf, hkf, hKf, h⟩ := hfrac
    exact ⟨kf, Kf, hkf, hKf, h⟩

/-- **I06 (Theorem 11.1 items 1–3, pinned) from the remaining named inputs**: IF-06's
`i06_holds_closed` with `I06Section10Input` discharged by `s10b2_i06Section10Input`. -/
theorem s10b2_i06_holds (p : Parameters) (hQ : 0 < Q p) (hQa : S06AnnularQIdentificationInput p)
    (hin : S10B2Inputs p) (hend : S10B2EndpointInput p) : QuantitativeOutputStatement p :=
  i06_holds_closed p hQ (s10b2_i06Section10Input p hQa hin hend)

/-! ### IF-05 -/

/-- The I05 point quantile of a version `X` of the stationary integral equals `b_t`. -/
theorem s10b2_i05PointQuantile_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Space d → Ω → ℝ} {ρ : Mollifier d} {Fd : Ω → Distribution d} {ξ : ℝ} (q : ℝ)
    (t : ℝ≥0) (hXae : ∀ᵐ ω ∂P, (fun x => X t x ω) = ⇑(sourceStationary ρ Fd t ω)) :
    i05PointQuantile ξ P X q t = s10b2b P ρ Fd ξ q t := by
  unfold i05PointQuantile s10b2b
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [hXae] with ω hω
  rw [hω, HigherDimLFPP.lfppDistance_eq_lfppDistOn, HigherDimLFPP.DGZ.cube_eq_obox]

/-- Lemma 5.2's tail transfers between almost surely equal versions. -/
theorem s10b2_tail_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {T T' : ℕ → Ω → ℝ} (hT : ∀ n, T n =ᵐ[P] T' n) {C : ℕ → ℝ}
    (h : S05InverseCrossingTailInput P T' C) : S05InverseCrossingTailInput P T C := by
  obtain ⟨CA, hCA, cA, hcA, tA, htA, hb⟩ := h
  refine ⟨CA, hCA, cA, hcA, tA, htA, fun n t ht => le_of_eq_of_le ?_ (hb n t ht)⟩
  apply measureReal_congr
  filter_upwards [hT n] with ω hω
  rw [hω]

/-- **IF-05's `I05Section10Input`, proved** from IF-03's `S06AnnularQIdentificationInput` and
the carried `S10B2Inputs`, at the point level `q_R = 1 - 1/(4(R+1)) ≥ 7/8` (`s10b2Level`). For each white noise the F-0 fine
field and sharp versions are built on it; the given continuous version `X` agrees with the
stationary field almost surely as a function (`i05_versions_ae_eq`), so every law used is the
law for the actual field. -/
theorem s10b2_i05Section10Input (p : Parameters) (hQa : S06AnnularQIdentificationInput p)
    (hin : S10B2Inputs p) : I05Section10Input p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hexp hQ K
  obtain ⟨R, hR, hinR⟩ := hin hQ hexp K
  obtain ⟨hq, hq1, hq78⟩ := s10b2Level_spec hR
  refine ⟨s10b2Level R, by linarith, hq1, ?_⟩
  intro Ω _ P W hW X hXc hXm hXeq
  have hP := hW.isProbabilityMeasure
  obtain ⟨Fd, -, hF, -, -, -, -⟩ := exists_joint_fine_coarse hW K
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have hXae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (fun x => X t x ω) = ⇑(sourceStationary p.ρ Fd t ω) := by
    intro t
    apply i05_versions_ae_eq (hXc t) (fun ω => (sourceStationary p.ρ Fd t ω).continuous)
    intro x
    refine (hXeq t x).trans ?_
    exact (stationaryField_ae_eq_integral K p.ρ t (P := P) (Hfine := Fd)
      (fun φ => by simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ) x).symm
  obtain ⟨Cn, hCn, htail, ⟨Kc, hKc, hbC⟩, -, ⟨kf, Kf, -, hKf, hfrac⟩⟩ :=
    s10b2_section10_source p.dimension hW K hF p.ρ hHs p.ξ.2 hQ (hQa K hQ) hR
      (hinR hW Fd Hs hF hHs) hq hq1
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2' : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hTcongr : ∀ (A₁ A₂ : ℝ) (n : ℕ),
      (fun ω => acrossDist p.ξ.1 (fun x => X n x ω) 0 A₁ A₂) =ᵐ[P]
        (fun ω => acrossDist p.ξ.1 (sourceStationary p.ρ Fd n ω) 0 A₁ A₂) := by
    intro A₁ A₂ n
    filter_upwards [hXae n] with ω hω
    simp only [hω]
  refine ⟨Cn, hCn, ⟨?_, ?_⟩, ⟨Kc, hKc, fun n => ?_⟩, ⟨Kf, hKf, fun n θ hθ => ?_⟩⟩
  · exact s10b2_tail_congr (hTcongr _ _) (htail 0 _ _ (by positivity) (by nlinarith))
  · exact s10b2_tail_congr (hTcongr _ _) (htail 0 _ _ (by norm_num) (by nlinarith))
  · rw [s10b2_i05PointQuantile_eq _ _ (hXae n)]
    exact hbC n
  · rw [s10b2_i05PointQuantile_eq _ _ (hXae _), s10b2_i05PointQuantile_eq _ _ (hXae n)]
    exact (hfrac n θ hθ).2

/-- **I05 (bounded comparison, pinned) from the remaining named inputs**: IF-05's
`i05_holds_closed` with `I05Section10Input` discharged by `s10b2_i05Section10Input`. -/
theorem s10b2_i05_holds (p : Parameters) (hQ : 0 < Q p) (exponent : ExponentStatement p)
    (hQa : S06AnnularQIdentificationInput p) (hin : S10B2Inputs p) :
    BoundedComparisonStatement p :=
  i05_holds_closed p hQ exponent (s10b2_i05Section10Input p hQa hin)

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_annularRate_sharp
#print axioms PositiveQMetric.s10b2_section10_source
#print axioms PositiveQMetric.s10b2_i06Section10Input
#print axioms PositiveQMetric.s10b2_i06_holds
#print axioms PositiveQMetric.s10b2_i05Section10Input
#print axioms PositiveQMetric.s10b2_i05_holds
