import PositiveQMetric.S10.B2_VanishingAux
import PositiveQMetric.S10.B2_Final
import PositiveQMetric.S10.VanishingBridge
import PositiveQMetric.S10.LocalizedLowEvent
import PositiveQMetric.S07.Final
import PositiveQMetric.S06.ExponentEquality
import PositiveQMetric.S06.BridgedContacts
import PositiveQMetric.S05.B_ConvContacts
import PositiveQMetric.Prelim.E21StationaryMoment
import PositiveQMetric.S10.Lemma101

/-!
# SV-10.6 for the actual field: the vanishing bridge from its external premises

Packet PR-SV-10-B2. §10's SV-10.6 (`s10_vanishing_bridge_moments`, proof of Theorem 10.3, text
lines 2027–2064, (10.4)–(10.6)) is instantiated for the actual stationary convolution field
`X_n = srcX ρ Fd n` with the sharp barrier fields `H_k = srcH Hs k`, the §6 objective
`F = s06_fieldF` (6.2) with envelope `C_n` (§7's crossing envelope at shell radius `R`), and
the reference distance `D_n(x,y;B₂)`. The conclusion is exactly `S10B2VanishingInput`, the
only §10 input left by `B2_Final.lean`.

**Discharged here** (with `Q = annularQ K ξ`, standing assumption `Q > 0`):
* SV-06.7 (`hFm, hF2, hFi`): §6's `measurable_s06_fieldF`, `networkF_ge_two`,
  `integrable_log_s06_fieldF_of_compactSup` with E-21's `stationary_field_exp_sup_abs` and the
  sharp band suprema;
* SV-06.15 (`hext`): §6's `s06_extract_attachment_points`, on the reference cube;
* Lemma 5.5 in §7 units (`hattach`): §7's `s07_final_conv_tame_attachment` (no input);
* (7.4) at order `2p` on the centers (`hmom`): §7's `s07_final_conv_normalized_point_moment`
  on the buffered center-pair family `s10b2PairFamily`;
* the record data: `s = 1 + log R_n`, `B = e^{s-1} C`, `s → ∞`, and `s = o(n)` from equal rates of
  `A_n` (§7's `s07_referenceMomentInput_conv`) and `C_n` (§5's `annularQuantileRate_conv`,
  §6's `s06_crossingEnvelopeExponent_of_rate`), `s10b2_log_recordRatio_div`;
* SV-10.4 (`hlow`): §10's `s10_localized_low_event` and `s10_low_event_along_sequences`, from
  the contact crossing and the localized Lemmas 5.3–5.4 below;
* (9.8)'s side condition `m ≤ n`: from `log R_n ≤ a + n` (`s10b2_log_recordRatio_linear`) by
  shrinking `κ₀`.

**Carried** (named inputs; producers in their docstrings):
* `S10B2ContactCrossingInput`: SV-10.3 (Lemma 10.1 at contact indices) at the shell radius `R`
  (§10's `s10_contact_crossing` proves it for `R ≥ 2^{k₁}`, `k₁` from Lemma 10.1, with its own
  smallness of `p₀`);
* `S10B2LocalizedInput`: for every barrier slope `α`, tolerance `ε` and radius `δ`, the
  deterministic target menus of Lemma 5.3 for the slab geometry localized at `0, e₁` at scale
  `δ` (SV-10.4), the cheap arms of Lemma 5.4 for it (§5, `S05TargetMenuInput`,
  `S05CheapArmsInput`), and Proposition 9.3 / (9.8) for the actual convolution objective on
  these menus (§9, `S10B2NetworkBernsteinInput`, the conclusion form of
  `network_bernstein_bridged`).

The distance `D` used for SV-10.6 is the projected distance of `B2_Theorem103.lean`
(`D(π x, π y)`), for the global triangle inequality the abstract theorem asks for; all points
where it is evaluated lie in the reference cube, where it equals `D_n(x,y;B₂)`.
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

/-! ### Named inputs -/

/-- The SV-10.4 crossing predicate at scale `δ`: start near `0`, end near `e₁`. -/
def s10b2Crosses (δ : ℝ) (γ : ℝ → Space d) : Prop :=
  γ 0 ∈ obox (0 : Space d) (δ / 8) ∧ γ 1 ∈ obox (HigherDimLFPP.e₁ d) (δ / 8)

/-- The positive scale `C_n` (with a harmless default where `C_n ≤ 0`). -/
def s10b2Scale (C : ℕ → ℝ) (n : ℕ) : Scale :=
  if h : 0 < C n then ⟨C n, h⟩ else ⟨1, one_pos⟩

theorem s10b2Scale_eq {C : ℕ → ℝ} {n : ℕ} (h : 0 < C n) : s10b2Scale C n = ⟨C n, h⟩ := by
  unfold s10b2Scale
  simp [h]

/-- Producing step **SV-09.23**, Proposition 9.3 / (9.8) (text lines 1853–1905): the
Bernstein-type concentration of `log F_{n,m,λ}` with variance proxy `s_n + λ² + t`,
`s_n = 1 + log R_n`, for `m ≤ κ₀ s_n`, on a family of deterministic network geometries.
This is literally the conclusion of §9's `network_bernstein_bridged` (`S09/BridgedBernstein.lean`)
for the fields `H, X`, scales `Cs` and record ratios `Rr`. -/
def S10B2NetworkBernsteinInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ α : ℝ)
    (H X : ℕ → Ω → C(Space d, ℝ)) (Cs : ℕ → Scale) (Rr : ℕ → ℝ)
    (InFamily : ℕ → NetworkGeometry d → Prop) : Prop :=
  ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
    ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
      InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (Rr n)) →
      ∀ t : ℝ, 0 ≤ t →
        P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (X n ω) m n (Cs n) lam) -
            ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (X n ω') m n (Cs n) lam) ∂P|} ≤
          ENNReal.ofReal (C * Real.exp (-c * t ^ 2 / (1 + Real.log (Rr n) + lam.val ^ 2 + t)))

/-- **The localized network data of SV-10.4 at scale `δ`** (text lines 1998–2018): a
deterministic menu of Lemma 5.3 for the slab geometry localized at `0, e₁` (ambient the
reference cube, centers in the cubes `cbox(0,δ/2)` resp. `cbox(e₁,δ/2)` (sup-norm, as the slabs
covering the shells of radii `δ/4, δ/2`), target radii `≤ C_W 2^{-m}` with `C_W ≤ 1`), the cheap arms of Lemma 5.4 for every cost `L` with the crossing predicate
`s10b2Crosses δ` (producer §5: SV-05.9, SV-05.13 at this geometry), and Proposition 9.3 for the
objective on these menus (producer §9: SV-09.23). -/
def S10B2LocalizedInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ α ε δ : ℝ)
    (H X : ℕ → Ω → C(Space d, ℝ)) (Cn : ℕ → ℝ) (Rr : ℕ → ℝ) : Prop :=
  ∃ (Menu : ℕ → Finset (NetworkGeometry d)) (Kwork : Set (Space d)) (Am CW cI : ℝ) (C₀ : ℕ),
    S05TargetMenuInput (HigherDimLFPP.cube d) Kwork Menu Am CW cI ∧ CW ≤ 1 ∧
    (∀ z ∈ Kwork, z ∈ cbox (0 : Space d) (δ / 2) ∨ z ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2)) ∧
    (∀ m, ∀ T ∈ Menu m, T.center 0 ∈ cbox (0 : Space d) (δ / 2) ∧
      T.center 1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2)) ∧
    (∀ L : ℝ, 0 ≤ L →
      S05CheapArmsInput P ξ α ε L H X (HigherDimLFPP.cube d) (s10b2Crosses δ) Cn Menu C₀) ∧
    S10B2NetworkBernsteinInput P ξ α H X (s10b2Scale Cn) Rr (fun m T => T ∈ Menu m)

/-- **SV-10.3 at the shell radius `R`** (Lemma 10.1 / (10.1) in path form at contact indices,
text lines 1960–1997): the conclusion of §10's `s10_contact_crossing` for the actual field. -/
def S10B2ContactCrossingInput {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ρ : Mollifier d)
    (Fd : Ω → Distribution d) (ξ : ℝ) (R : ℕ) (p₀ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ L' : ℝ, 0 < L' ∧ ∃ p' : ℝ, 0 < p' ∧
    ∀ (Cn : ℕ → ℝ) (N : ℕ → ℕ),
      (∀ j, Cn (N j) = LQGMetric.lowerQuantile
        (P.map (fun ω => S07.shellCrossing ξ R (sourceStationary ρ Fd (N j) ω)))
        (ENNReal.ofReal p₀)) →
      ∀ j, ENNReal.ofReal p' ≤ P {ω | ∃ (γ : ℝ → Space d) (y z : Space d),
        (γ 0 ∈ obox (0 : Space d) (δ / 8) ∧ γ 1 ∈ obox (HigherDimLFPP.e₁ d) (δ / 8)) ∧
        HigherDimLQGMetric.IsPiecewiseC1Path γ y z ∧
        MapsTo γ (Icc 0 1) (obox (0 : Space d) 2) ∧
        weightedLength ξ (sourceStationary ρ Fd (N j) ω) γ < ENNReal.ofReal (L' * Cn (N j))}

/-! ### Helpers -/

theorem s10b2A_pos [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Mollifier d} {Fd : Ω → Distribution d} {ξ p : ℝ}
    (hint : ∀ n, Integrable (fun ω =>
      (HigherDimLFPP.lfppDistance d ξ (fun x => srcX ρ Fd n ω x)) ^ p) P) (n : ℕ) :
    0 < s10b2A P ρ Fd ξ p n := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpos : ∀ ω, 0 < HigherDimLFPP.lfppDistance d ξ (fun x => srcX ρ Fd n ω x) := fun ω =>
    HigherDimLFPP.lfppDistance_pos hd0 (srcX ρ Fd n ω).continuous
  have hI : 0 < ∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => srcX ρ Fd n ω x)) ^ p ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => Real.rpow_nonneg (hpos ω).le _) (hint n)]
    have hsupp : Function.support (fun ω =>
        (HigherDimLFPP.lfppDistance d ξ (fun x => srcX ρ Fd n ω x)) ^ p) = univ := by
      ext ω
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (Real.rpow_pos_of_pos (hpos ω) p).ne'
    rw [hsupp, measure_univ]
    exact one_pos
  exact Real.rpow_pos_of_pos hI _

/-- The supremum of `|X_n|` on a fixed cube is integrable (E-21). -/
theorem s10b2_integrable_sup_X [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    Integrable (fun ω => ⨆ x : cbox (0 : Space d) r, |srcX ρ Fd n ω x|) P := by
  obtain ⟨C, -, hC⟩ := stationary_field_exp_sup_abs K ρ hW hF (cbox (0 : Space d) r)
    (isCompact_cbox _ _).isBounded 1 one_pos
  have hexp := (hC n).1
  have : CompactSpace (cbox (0 : Space d) r) := isCompact_iff_compactSpace.mp (isCompact_cbox _ _)
  have hne : Nonempty (cbox (0 : Space d) r) :=
    ⟨⟨0, fun i => by simp only [PiLp.zero_apply, sub_zero, abs_zero]; exact hr⟩⟩
  have hm : Measurable (fun ω => ⨆ x : cbox (0 : Space d) r, |srcX ρ Fd n ω x|) :=
    LQGMetric.DDDF.measurable_iSup_of_continuous (X := fun (x : cbox (0 : Space d) r) ω =>
      |srcX ρ Fd n ω x|)
      (fun ω => ((srcX ρ Fd n ω).continuous.comp continuous_subtype_val).abs)
      (fun x => ((ContinuousMap.measurable_eval (x : Space d)).comp
        (measurable_sourceStationary ρ hF.measurable n)).abs)
  refine hexp.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have h0 : 0 ≤ ⨆ x : cbox (0 : Space d) r, |srcX ρ Fd n ω x| :=
    le_ciSup_of_le (isCompact_range ((srcX ρ Fd n ω).continuous.comp
      continuous_subtype_val).abs).bddAbove hne.some (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg h0, one_mul]
  have := Real.add_one_le_exp (⨆ x : cbox (0 : Space d) r, |srcX ρ Fd n ω x|)
  exact le_trans (by linarith) this

/-! ### SV-10.6 for the actual field -/

set_option maxHeartbeats 1000000 in
/-- **SV-10.6 for the actual stationary convolution field** (`S10B2VanishingInput` at
`Q = annularQ K ξ`), from SV-10.3 at the shell radius `R` and the localized SV-10.4 data
(Lemmas 5.3–5.4 at scale `δ` and Proposition 9.3 on those menus); every other premise of §10's
`s10_vanishing_bridge_moments` is discharged here from §§5–7 and E-21. Parameters follow the
paper: `max(0,Q-1/ξ) < α < Q`, `τ = min(1/32, Q log 2/64)`, `ε₁ = ξQ log 2/8`, `ε = τ/8`. -/
theorem s10b2_vanishingInput_of_localized [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ p η : ℝ} (hξ : 0 < ξ) (hQ : 0 < annularQ K ξ) (hη : 0 < η) (hp : 0 < p)
    (hp8 : p < 1 / 8) (hpQ : 8 * p * ξ < annularQ K ξ)
    {R : ℕ} (hR : 0 < R) {p₀ : ℝ} {θ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hθ1 : θ ≤ 1)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 d R RK Rρ)
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hcross : S10B2ContactCrossingInput P ρ Fd ξ R p₀)
    (hloc : ∀ α ε δ : ℝ, max 0 (annularQ K ξ - 1 / ξ) < α → α < annularQ K ξ → 0 < ε →
      0 < δ → δ < 1 / 2 →
      S10B2LocalizedInput P ξ α ε δ (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd)
        (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀)
        (recordRatio (s10b2A P ρ Fd ξ p) (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀))) :
    S10B2VanishingInput P ρ Fd ξ p (annularQ K ξ) η R p₀ := by
  classical
  have hd0 : 0 < d := by omega
  set Q := annularQ K ξ with hQdef
  set hc' : ∀ k ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous with hc'def
  set A := s10b2A P ρ Fd ξ p with hAdef
  set c := s10b2c P ρ Fd ξ R p₀ with hcdef
  set C := s10b2C P ρ Fd ξ Q η R p₀ with hCdef
  set B := combinedEnvelope A C with hBdef
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hc : ∀ n, 0 < c n := by
    intro n
    rw [hcdef, s10b2c, s10b2_crossingQuantile_eq]
    exact lowCrossingQuantile_pos hd0 P (convField ρ Fd) (measurable_convField hF ρ) ξ hp₀ hp₁
      hR n
  have hCpos : ∀ n, 0 < C n := crossingEnvelope_pos hc _
  have hBpos : ∀ n, 0 < B n := combinedEnvelope_pos hCpos
  have hpQ2 : p < 2 * Q / ξ := by
    rw [lt_div_iff₀ hξ]; nlinarith
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- rates: `s = o(n)` and the linear bound
  have hMoment := s07_referenceMomentInput_conv hd hW K hF ρ hH hξ hQ hp hpQ2
  have hApos : ∀ n, 0 < A n := s10b2A_pos hMoment.1
  have hrate : AnnularQuantileRateInput c (1 - ξ * Q) := by
    rw [hcdef, s10b2c, s10b2_crossingQuantile_eq]
    exact annularQuantileRate_conv hd hW K hH hF ρ hξ hR hp₀ hp₁
  have hCrate := s06_crossingEnvelopeExponent_of_rate hc hη hrate
  have hlogR := s10b2_log_recordRatio_div hApos hCpos hMoment.2 hCrate
  obtain ⟨a, ha0, hlin⟩ := s10b2_log_recordRatio_linear hlogR
  -- measurability data
  have hXm : ∀ n, Measurable (srcX ρ Fd n) := fun n =>
    measurable_sourceStationary ρ hF.measurable n
  have hHm : ∀ k, Measurable (srcH Hs hc' k) := fun k =>
    ContinuousMap.measurable_iff_eval.mpr (fun x => (hH (k : ℝ≥0)).measurable x)
  have hcube_sub : HigherDimLFPP.cube d ⊆ cbox (0 : Space d) 2 := by
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    exact HigherDimLFPP.DGZ.obox_subset_cbox _ _
  have hcvx := HigherDimLFPP.convex_cube d
  -- the vanishing statement
  intro cstar hcstar ns hns hRtend hrecs δ hδ hδ₀
  -- parameters in the source order
  set α : ℝ := (max 0 (Q - 1 / ξ) + Q) / 2 with hαdef
  have hmax : max 0 (Q - 1 / ξ) < Q := by
    rcases max_choice 0 (Q - 1 / ξ) with h | h <;> rw [h]
    · exact hQ
    · have : 0 < 1 / ξ := by positivity
      linarith
  have hαlow : max 0 (Q - 1 / ξ) < α := by rw [hαdef]; linarith
  have hαQ : α < Q := by rw [hαdef]; linarith
  have hα0 : 0 < α := lt_of_le_of_lt (le_max_left _ _) hαlow
  set τ : ℝ := min (1 / 32) (Q * Real.log 2 / 64) with hτdef
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
  have hτQ : τ < Q * Real.log 2 / 32 :=
    (min_le_right _ _).trans_lt (by have : 0 < Q * Real.log 2 := by positivity
                                    linarith)
  set ε₁ : ℝ := ξ * Q * Real.log 2 / 8 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁s : ε₁ < ξ * Q * Real.log 2 / 4 := by
    rw [hε₁def]; have : 0 < ξ * Q * Real.log 2 := by positivity
    linarith
  set ε : ℝ := τ / 8 with hεdef
  have hε : 0 < ε := by positivity
  have hετ : ε < τ / 4 := by rw [hεdef]; linarith
  -- the localized data at scale `δ' = δ/d` (sup-norm cubes of radius `δ'/2` lie in the
  -- Euclidean balls of radius `δ/2`)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  set δ' : ℝ := δ / d with hδ'def
  have hδ' : 0 < δ' := by positivity
  have hδ'δ : δ' ≤ δ := div_le_self hδ.le hdR
  have hdδ' : (d : ℝ) * (δ' / 2) = δ / 2 := by
    rw [hδ'def]; field_simp
  obtain ⟨Menu, Kwork, Am, CW, cI, C₀, hmenu, hCW1, hKw, hcent', harms, hbern⟩ :=
    hloc α ε δ' hαlow hαQ hε hδ' (lt_of_le_of_lt hδ'δ hδ₀)
  have hmenu' := hmenu.2
  have hcent : ∀ m, ∀ T ∈ Menu m, ‖T.center 0‖ ≤ δ / 2 ∧
      ‖T.center 1 - HigherDimLFPP.e₁ d‖ ≤ δ / 2 := by
    intro m T hT
    obtain ⟨h0, h1⟩ := hcent' m T hT
    have e0 := s06_norm_sub_le_of_box (by positivity) (show T.center 0 ∈
      HigherDimLFPP.Osc.box (0 : Space d) (δ' / 2) from h0)
    have e1 := s06_norm_sub_le_of_box (by positivity) (show T.center 1 ∈
      HigherDimLFPP.Osc.box (HigherDimLFPP.e₁ d) (δ' / 2) from h1)
    rw [sub_zero, hdδ'] at e0
    rw [hdδ'] at e1
    exact ⟨e0, e1⟩
  -- SV-10.3 at contact indices
  obtain ⟨L', hL', p', hp', hcr⟩ := hcross δ' hδ' (by linarith)
  have hcrN : ∃ p₀' : ℝ, 0 < p₀' ∧ ∀ j : ℕ, ENNReal.ofReal p₀' ≤ P {ω | ∃ (γ : ℝ → Space d)
      (x y : Space d), s10b2Crosses δ' γ ∧ HigherDimLQGMetric.IsPiecewiseC1Path γ x y ∧
      MapsTo γ (Icc 0 1) (HigherDimLFPP.cube d) ∧
      weightedLength ξ (srcX ρ Fd (ns j) ω) γ < ENNReal.ofReal (L' * C (ns j))} := by
    refine ⟨p', hp', fun j => ?_⟩
    have h := hcr C ns (fun j => (hrecs j).1) j
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    exact h
  -- SV-10.4
  obtain ⟨m₀, c₀, hc₀, hlow0⟩ := s10_localized_low_event P ξ α ε hε (srcH Hs hc') (srcX ρ Fd)
    (HigherDimLFPP.cube d) Kwork (s10b2Crosses δ') C hCpos ns Menu Am CW cI C₀ hmenu hL'.le
    hcrN (harms L' hL'.le)
  -- the index type of deterministic data
  let Θ := s10b2Theta d δ
  have hmemΘ : ∀ m (T : NetworkGeometry d), T ∈ Menu m →
      T.ambient = HigherDimLFPP.cube d ∧ ‖T.center 0‖ ≤ δ / 2 ∧
        ‖T.center 1 - HigherDimLFPP.e₁ d‖ ≤ δ / 2 := fun m T hT =>
    ⟨((hmenu' m).2 T hT).1, hcent m T hT⟩
  have : Nonempty Θ := by
    obtain ⟨T, hT, -⟩ := hlow0 (m₀ + C₀) m₀ le_rfl (hns.id_le _)
    exact ⟨⟨T, hmemΘ m₀ T hT⟩⟩
  -- points of the targets and centers lie in the reference cube
  have hcenter_cube : ∀ (T : Θ) (i : Fin 2), T.1.center i ∈ HigherDimLFPP.cube d := by
    intro T i
    have hmem : T.1.center i ∈ HigherDimLFPP.Osc.box (T.1.center i) (T.1.halfSide i) :=
      fun k => by simp [(T.1.halfSide_pos i).le]
    have h := T.1.target_subset i hmem
    rwa [T.2.1] at h
  have htarget_cube : ∀ (T : Θ) (i : Fin 2), ∀ x ∈ T.1.target i, x ∈ HigherDimLFPP.cube d := by
    intro T i x hx
    have h := T.1.target_subset i hx
    rwa [T.2.1] at h
  -- the objective
  let adm : ℕ → Θ → Prop := fun m T => T.1 ∈ Menu m
  let F : Θ → ℕ → ℕ → ℝ → Ω → ℝ := fun T n m lam ω =>
    s06_fieldF T.1 ξ α (fun k => srcH Hs hc' k ω) (srcX ρ Fd n ω) m n ⟨C n, hCpos n⟩
      (s06_penaltyParam lam)
  have hFm : ∀ T n m lam, Measurable (F T n m lam) := fun T n m lam =>
    measurable_s06_fieldF T.1 (hXm n) hHm ξ α m n _ _
  have hF2 : ∀ T n m lam ω, 2 * C n ≤ F T n m lam ω := fun T n m lam ω =>
    networkF_ge_two T.1 (s06_fieldDensity ξ (srcX ρ Fd n ω))
      (fun i => s06_fieldBarrier (fun k => srcH Hs hc' k ω) m n (T.1.center i) α)
      ⟨C n, hCpos n⟩ (s06_penaltyParam lam)
  have hFpos : ∀ T n m lam ω, 0 < F T n m lam ω := fun T n m lam ω => by
    have := hF2 T n m lam ω; have := hCpos n; linarith
  have hHsup : ∀ k, Integrable (fun ω => ⨆ x : cbox (0 : Space d) 2, |srcH Hs hc' k ω x|) P :=
    fun k => HigherDimLFPP.IsBandVersion.integrable_iSup_abs_of_isCompact K.property hW
      (dyadicScale (k : ℝ≥0)).property (hH (k : ℝ≥0)) (isCompact_cbox _ _)
  have hFi : ∀ T n m lam, adm m T →
      Integrable (fun ω => Real.log (F T n m lam ω / C n)) P := fun T n m lam _ =>
    integrable_log_s06_fieldF_of_compactSup T.1 (isCompact_cbox _ _)
      (by rw [T.2.1]; exact hcube_sub) (hXm n) hHm
      (s10b2_integrable_sup_X hW K hF ρ 2 (by norm_num) n) hHsup ξ α m n _ _
  -- (9.8), with `m ≤ n` from the linear bound on `log R`
  obtain ⟨Cb, cb, κb, hCb, hcb, hκb, hb⟩ := hbern
  set κ₀ : ℝ := min κb (1 / (2 * (a + 2))) with hκ₀def
  have hκ₀ : 0 < κ₀ := lt_min hκb (by positivity)
  set s : ℕ → ℝ := fun j => 1 + Real.log (recordRatio A C (ns j)) with hsdef
  have hs0 : ∀ j, 1 ≤ s j := fun j => by
    have := Real.log_nonneg (one_le_recordRatio A C (ns j)); simp only [hsdef]; linarith
  have hconc : ∀ (j : ℕ) (T : Θ) (m : ℕ) (lam : ℝ), adm m T → (m : ℝ) ≤ κ₀ * s j → 1 ≤ lam →
      ∀ u : ℝ, 0 ≤ u →
        P {ω | u < |Real.log (F T (ns j) m lam ω / C (ns j)) -
          ∫ ω', Real.log (F T (ns j) m lam ω' / C (ns j)) ∂P|} ≤
          ENNReal.ofReal (max Cb 1 * Real.exp (-cb * u ^ 2 / (s j + lam ^ 2 + u))) := by
    intro j T m lam hT hm hlam u hu
    set n := ns j with hn
    have hsj : s j ≤ 1 + a + n := by
      have := hlin n; simp only [hsdef]; linarith
    have hmn : m ≤ n := by
      have h1 : (m : ℝ) ≤ 1 / (2 * (a + 2)) * s j :=
        hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [hs0 j]))
      have h2 : 1 / (2 * (a + 2)) * s j ≤ 1 / (2 * (a + 2)) * (1 + a + n) :=
        mul_le_mul_of_nonneg_left hsj (by positivity)
      have h3 : 1 / (2 * (a + 2)) * (1 + a + n) < (n : ℝ) + 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have : (m : ℝ) < n + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hmκ : (m : ℝ) ≤ κb * (1 + Real.log (recordRatio A C n)) :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [hs0 j]))
    have hbound := hb n m T.1 (s06_penaltyParam lam) hT hmn hmκ u hu
    have hval : (s06_penaltyParam lam).val = lam := max_eq_left hlam
    rw [hval, s10b2Scale_eq (hCpos n)] at hbound
    -- `log(F/C) - E log(F/C) = log F - E log F`
    have hint := hFi T n m lam hT
    have hlogF : ∀ ω, Real.log (F T n m lam ω / C n) =
        Real.log (F T n m lam ω) - Real.log (C n) := fun ω =>
      Real.log_div (hFpos T n m lam ω).ne' (hCpos n).ne'
    have hintF : Integrable (fun ω => Real.log (F T n m lam ω)) P := by
      have e : (fun ω => Real.log (F T n m lam ω)) =
          fun ω => Real.log (F T n m lam ω / C n) + Real.log (C n) := by
        funext ω; rw [hlogF]; ring
      rw [e]
      exact hint.add (integrable_const _)
    have hE : ∫ ω', Real.log (F T n m lam ω' / C n) ∂P =
        (∫ ω', Real.log (F T n m lam ω') ∂P) - Real.log (C n) := by
      simp only [hlogF]
      rw [integral_sub hintF (integrable_const _), integral_const, probReal_univ, one_smul]
    have hset : {ω | u < |Real.log (F T n m lam ω / C n) -
        ∫ ω', Real.log (F T n m lam ω' / C n) ∂P|} =
        {ω | u < |Real.log (s06_fieldF T.1 ξ α (fun k => srcH Hs hc' k ω) (srcX ρ Fd n ω) m n
          ⟨C n, hCpos n⟩ (s06_penaltyParam lam)) -
          ∫ ω', Real.log (s06_fieldF T.1 ξ α (fun k => srcH Hs hc' k ω') (srcX ρ Fd n ω') m n
            ⟨C n, hCpos n⟩ (s06_penaltyParam lam)) ∂P|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hE, hlogF ω]
      have e : Real.log (F T n m lam ω) - Real.log (C n) -
          ((∫ ω', Real.log (F T n m lam ω') ∂P) - Real.log (C n)) =
          Real.log (F T n m lam ω) - ∫ ω', Real.log (F T n m lam ω') ∂P := by ring
      rw [e]
    rw [hset]
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hsdef]
    apply mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  -- SV-10.4 along every slowly growing depth sequence
  have hlow : ∀ mSeq : ℕ → ℕ, Tendsto mSeq atTop atTop →
      Tendsto (fun j => (mSeq j : ℝ) / ns j) atTop (𝓝 0) →
      ∀ᶠ j in atTop, ∃ t : Θ, adm (mSeq j) t ∧ ∀ lam : ℝ, 1 ≤ lam →
        ENNReal.ofReal (Real.exp (-c₀ * mSeq j)) ≤
          P {ω | F t (ns j) (mSeq j) lam ω ≤
            C (ns j) * (L' + 2 * Real.exp (lam * ε * mSeq j))} := by
    refine s10_low_event_along_sequences (fun j m (t : Θ) => adm m t ∧ ∀ lam : ℝ, 1 ≤ lam →
        ENNReal.ofReal (Real.exp (-c₀ * m)) ≤
          P {ω | F t (ns j) m lam ω ≤ C (ns j) * (L' + 2 * Real.exp (lam * ε * m))})
      ns hns m₀ C₀ ?_
    intro j m hm hmn
    obtain ⟨T, hT, hTlow⟩ := hlow0 j m hm hmn
    refine ⟨⟨T, hmemΘ m T hT⟩, hT, fun lam hlam => ?_⟩
    have h := hTlow (s06_penaltyParam lam)
    have hval : (s06_penaltyParam lam).val = lam := max_eq_left hlam
    rw [hval] at h
    exact ENNReal.ofReal_le_of_le_toReal h
  -- the projected distance
  let D' : ℕ → Ω → Space d → Space d → ℝ := fun n ω x y =>
    s10b2D ρ Fd ξ n ω (s10b2Proj x) (s10b2Proj y)
  have hD'D : ∀ n ω x y, x ∈ HigherDimLFPP.cube d → y ∈ HigherDimLFPP.cube d →
      D' n ω x y = s10b2D ρ Fd ξ n ω x y := fun n ω x y hx hy => by
    simp only [D', s10b2Proj_of_mem hx, s10b2Proj_of_mem hy]
  have hD0 : ∀ n ω x y, 0 ≤ D' n ω x y := fun n ω x y =>
    HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _
  have hDm : ∀ n x y, Measurable fun ω => D' n ω x y := fun n x y =>
    HigherDimLFPP.measurable_lfppDistOn (H := fun z ω => srcX ρ Fd n ω z)
      (fun ω => (srcX ρ Fd n ω).continuous)
      (fun z => (ContinuousMap.measurable_eval z).comp (hXm n))
      (HigherDimLFPP.isOpen_cube d) ξ _ _
  have htri : ∀ n ω x y w, D' n ω x w ≤ D' n ω x y + D' n ω y w := fun n ω x y w =>
    HigherDimLFPP.lfppDistOn_triangle (srcX ρ Fd n ω).continuous
      (HigherDimLFPP.PcwJoined.of_convex hcvx (s10b2Proj_mem x) (s10b2Proj_mem y))
      (HigherDimLFPP.PcwJoined.of_convex hcvx (s10b2Proj_mem y) (s10b2Proj_mem w))
  have hsymm : ∀ n ω x y, D' n ω x y = D' n ω y x := fun n ω x y =>
    HigherDimLFPP.lfppDistOn_comm _ _ _ _ _
  -- the distance on the cube from the extended distance
  have hD_le : ∀ n ω x y (r : ℝ), x ∈ HigherDimLFPP.cube d → y ∈ HigherDimLFPP.cube d →
      0 ≤ r → weightedDistanceIn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d) x y ≤
        ENNReal.ofReal r → D' n ω x y ≤ r := by
    intro n ω x y r hx hy hr h
    rw [hD'D n ω x y hx hy]
    rw [weightedDistanceIn_eq_ofReal ξ (srcX ρ Fd n ω).continuous
      (HigherDimLFPP.PcwJoined.of_convex hcvx hx hy)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp h
  -- SV-06.15
  have hext : ∀ (t : Θ) (n m : ℕ) (lam : ℝ) (ω : Ω), 1 ≤ lam → 0 < τ * m →
      lam⁻¹ * Real.log ((F t n m lam ω + C n) / C n) ≤ τ * m →
      ∃ x : Fin 2 → Space d, (∀ i, x i ∈ t.1.target i ∧
        s06_barrier (fun k => srcH Hs hc' k ω) m n (t.1.center i) α (x i) ≤ 2 * τ * m) ∧
        D' n ω (x 0) (x 1) ≤ F t n m lam ω + C n := by
    intro t n m lam ω hlam hτm hpen
    have hval : (s06_penaltyParam lam).val = lam := max_eq_left hlam
    obtain ⟨x, hx, hDx⟩ := s06_extract_attachment_points t.1 ξ α (fun k => srcH Hs hc' k ω)
      (srcX ρ Fd n ω) m n ⟨C n, hCpos n⟩ (s06_penaltyParam lam) hτm (by rw [hval]; exact hpen)
    refine ⟨x, hx, ?_⟩
    rw [t.2.1] at hDx
    exact hD_le n ω _ _ _ (htarget_cube t 0 _ (hx 0).1) (htarget_cube t 1 _ (hx 1).1)
      (by have := hFpos t n m lam ω; have := hCpos n; linarith) hDx
  -- Lemma 5.5 in §7 units (SV-07.8)
  have hKw' : ∀ z ∈ Kwork, ∀ i, |z i| ≤ 1 + δ / 2 := by
    intro z hz i
    have hδ'2 : δ' / 2 ≤ δ / 2 := by linarith
    rcases hKw z hz with h | h
    · have := h i
      simp only [PiLp.zero_apply, sub_zero] at this
      linarith
    · have h1 := h i
      have h2 := s10b2_abs_e₁_le hd0 i
      calc |z i| = |(z i - HigherDimLFPP.e₁ d i) + HigherDimLFPP.e₁ d i| := by ring_nf
        _ ≤ |z i - HigherDimLFPP.e₁ d i| + |HigherDimLFPP.e₁ d i| := abs_add_le _ _
        _ ≤ 1 + δ / 2 := by linarith
  have hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ 1 / 4 →
      y ∈ HigherDimLFPP.cube d ∩ cbox (0 : Space d) 2 ∧ y ∈ cbox (0 : Space d) 2 := by
    intro z hz y hy
    rw [maxDistance_le_iff (by norm_num)] at hy
    have hyi : ∀ i, |y i| < 2 := fun i => by
      have h1 := hy i
      have h2 := hKw' z hz i
      calc |y i| = |(y i - z i) + z i| := by ring_nf
        _ ≤ |y i - z i| + |z i| := abs_add_le _ _
        _ < 2 := by linarith
    have hyc : y ∈ cbox (0 : Space d) 2 := fun i => by
      simp only [PiLp.zero_apply, sub_zero]; exact (hyi i).le
    refine ⟨⟨?_, hyc⟩, hyc⟩
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    intro i
    simp only [PiLp.zero_apply, sub_zero]
    exact hyi i
  obtain ⟨err, herr, hatt⟩ := s07_final_conv_tame_attachment hd hW K hF ρ hH hK hRK hRρ hρ hξ hRr
    hη hp (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ hpQ2 hα0 hαQ
    0 2 Kwork (HigherDimLFPP.cube d) (HigherDimLFPP.isOpen_cube d) (Rb := 2) (ρb := 1 / 4)
    (by norm_num) (by norm_num) hbuf hε₁
  have hattach : ∀ a' : ℝ, 0 < a' → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∀ t, adm m t → ∀ i,
      ∃ E' : Set Ω, MeasurableSet E' ∧ 1 - a' ≤ P.real E' ∧ ∀ ω ∈ E', ∀ x ∈ t.1.target i,
        ∀ u : ℝ, 0 ≤ u → s06_barrier (fun k => srcH Hs hc' k ω) m n (t.1.center i) α x ≤ u →
          D' n ω x (t.1.center i) ≤
            B n * Real.exp (-(ξ * Q * Real.log 2 - ε₁) * m + ξ * u) := by
    intro a' ha'
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (herr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ha')))
    refine ⟨M, fun m n hMm hmn t ht i => ?_⟩
    have hz : t.1.center i ∈ Kwork := ((hmenu' m).2 t.1 ht).2.1 i
    obtain ⟨E, hEm, hEc, hE⟩ := hatt m n hmn (t.1.center i) hz
    refine ⟨E, hEm, ?_, fun ω hω x hx u hu hZ => ?_⟩
    · have h1 : P.real Eᶜ ≤ a' := by
        have h2 : P Eᶜ ≤ ENNReal.ofReal a' := hEc.trans (hM m hMm).le
        exact ENNReal.toReal_le_of_le_ofReal ha'.le h2
      rw [measureReal_compl hEm, probReal_univ] at h1
      linarith
    · have hxz : maxDistance x (t.1.center i) ≤ 1 * rscale m := by
        rw [one_mul, maxDistance_le_iff (by unfold rscale; positivity)]
        intro k
        have h1 : |x k - t.1.center i k| ≤ ‖x - t.1.center i‖ := by
          have h := PiLp.norm_apply_le (x - t.1.center i) k
          rwa [Real.norm_eq_abs, PiLp.sub_apply] at h
        have h2 := ((hmenu' m).2 t.1 ht).2.2.1 i x hx
        have h3 : CW * (2 : ℝ) ^ (-(m : ℝ)) ≤ rscale m := by
          rw [s06_rscale_eq]
          have : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
          nlinarith
        linarith
      have hZ' : barrier α m n (fun k y => srcH Hs hc' k ω y) (t.1.center i) x ≤ u := by
        rw [s06_barrier_eq_S05]; exact hZ
      have h := hE ω hω x hxz u hu hZ'
      exact hD_le n ω x _ _ (htarget_cube t i x hx) (hcenter_cube t i)
        (by have := hBpos n; positivity) h
  -- (7.4) at order `2p` on the center pairs
  have hδ0' : 0 < (ξ * Q - 2 * p * ξ ^ 2) / 2 := by nlinarith
  obtain ⟨Mm, -, hMm⟩ := s07_final_conv_normalized_point_moment hd hW K hF ρ hH hK hRK hRρ hρ
    hξ hRr hη hp (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ hQ
    hp8 hδ0' (by linarith) (s10b2PairFamily d hd0 δ hδ hδ₀.le) (2 * p) (Or.inr (Or.inl rfl))
  have hmom : ∀ (n : ℕ) (t : Θ),
      Integrable (fun ω => (D' n ω (t.1.center 0) (t.1.center 1) / B n) ^ (2 * p)) P ∧
      (∫ ω, (D' n ω (t.1.center 0) (t.1.center 1) / B n) ^ (2 * p) ∂P) ≤ Mm := by
    intro n t
    have e : (fun ω => (D' n ω (t.1.center 0) (t.1.center 1) / B n) ^ (2 * p)) =
        fun ω => (HigherDimLFPP.lfppDistOn ξ (srcX ρ Fd n ω) (HigherDimLFPP.cube d)
          (t.1.center 0) (t.1.center 1) / B n) ^ (2 * p) := by
      funext ω
      rw [hD'D n ω _ _ (hcenter_cube t 0) (hcenter_cube t 1)]
      rfl
    rw [e]
    exact hMm n t
  -- the record sequence data
  have hsB : ∀ j, B (ns j) = Real.exp (s j - 1) * C (ns j) := by
    intro j
    simp only [hsdef, add_sub_cancel_left]
    rw [Real.exp_log (lt_of_lt_of_le one_pos (one_le_recordRatio A C (ns j)))]
    rfl
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp hRtend)
  have hnsR : Tendsto (fun j => ((ns j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop
  have hsn : Tendsto (fun j => s j / ns j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 1 / ((ns j : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnsR
    have h2 : Tendsto (fun j => Real.log (recordRatio A C (ns j)) / ((ns j : ℕ) : ℝ)) atTop
        (𝓝 0) := hlogR.comp hns.tendsto_atTop
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun j => ?_
    simp only [hsdef, add_div]
  -- SV-10.6
  obtain ⟨t, hint, htend⟩ := s10_vanishing_bridge_moments P (Θ := Θ) (E := Space d) hξ hQ hτ hτ1
    hτQ hε₁s hε hετ C B hCpos ns hns s hsB hs hsn adm F hFm hF2 hFi
    (Cc := max Cb 1) (le_max_right _ _) hcb hκ₀ hconc (L := L') hL'.le hc₀ hlow
    (fun t => t.1.center) (fun t => t.1.target) D' hD0 hDm htri hsymm
    (fun m n z x ω => s06_barrier (fun k => srcH Hs hc' k ω) m n z α x) hext hattach hp hmom
  -- back to the reference distance
  have hDc : ∀ j ω, D' (ns j) ω ((t j).1.center 0) ((t j).1.center 1) =
      s10b2D ρ Fd ξ (ns j) ω ((t j).1.center 0) ((t j).1.center 1) := fun j ω =>
    hD'D _ ω _ _ (hcenter_cube (t j) 0) (hcenter_cube (t j) 1)
  refine ⟨fun j => (t j).1.center 0, fun j => (t j).1.center 1, fun j => ⟨?_, ?_⟩,
    fun j => ?_, ?_⟩
  · rw [sub_zero]; exact (t j).2.2.1.trans (by linarith)
  · exact (t j).2.2.2.trans (by linarith)
  · have := hint j
    simp only [hDc] at this
    exact this
  · simp only [hDc] at htend
    exact htend

/-! ### SV-10.3 at large shell radii (realization level) -/

/-- **SV-10.3 for the actual field at every large shell radius**: §10's `s10_contact_crossing`
gives `S10B2ContactCrossingInput` at every natural `R ≥ 2^{k₁}`, for a crossing level `p₀`
with Lemma 10.1's (shell-radius-free) smallness. Note that `k₁` is chosen **after** `p₀`
(`s10_fixed_deletion` needs `e^{-k₁} ≤ p₀/4`), see the report. -/
theorem s10b2_contactCrossing_source [NeZero d] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p₀ : ℝ} {θ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hθ1 : θ ≤ 1)
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpc : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (5 + RK + (Rρ + 1))⌉₊ + 1) ^ d)) :
    ∃ k₁ : ℕ, ∀ R : ℕ, 2 ^ k₁ ≤ R → S10B2ContactCrossingInput P ρ Fd ξ R p₀ := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc' : ∀ k ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  have hρ1 : tsupport ρ.1 ⊆ Metric.closedBall 0 (Rρ + 1) :=
    hρ.trans (Metric.closedBall_subset_closedBall (by linarith))
  have h210 := Bridges.ConvolutionDecompositionInput_holds hW K hF ρ hH
  have hsym := Bridges.ConvolutionSymmetryInput_holds hW K hF ρ
  have hRestrict := Bridges.FineRestrictionInput_holds hW K hF ρ hH hK (by linarith) hρ1
  have hXm : ∀ n : ℕ, ∀ x, Measurable (fun ω => sourceStationary ρ Fd (n : ℝ≥0) ω x) :=
    fun n x => (ContinuousMap.measurable_eval x).comp
      (measurable_sourceStationary ρ hF.measurable _)
  have hHm : ∀ n : ℕ, ∀ x, Measurable (fun ω => sourceSharp Hs hc' (n : ℝ≥0) ω x) :=
    fun n x => (hH (n : ℝ≥0)).measurable x
  have hFm : ∀ r : CutoffPair, ∀ x, Measurable
      (fun ω => sourceFine ρ Fd Hs hc' r ω x) :=
    fun r x => (ContinuousMap.measurable_eval x).comp (measurable_sourceFine ρ hF.measurable
      hc' (fun k => (hH k).measurable) r)
  obtain ⟨k₁, hk₁⟩ := s10_contact_crossing hW hd0 h210 hsym hRestrict hRK (by linarith)
    (mollifier_support_radius ρ hρ) S04.B2.s04WeightedErasureInput_holds hξ
    (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpc hθ hXm hHm hFm
  refine ⟨k₁, fun R hR δ hδ hδ1 => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by
    have : 1 ≤ 2 ^ k₁ := Nat.one_le_two_pow
    exact_mod_cast le_trans this hR
  have hR2 : (2 : ℝ) ^ k₁ ≤ R := by exact_mod_cast hR
  exact hk₁ k₁ le_rfl R hR2 hR1 δ hδ hδ1

/-! ### The inputs left for I05 and I06 -/

/-- **The inputs left after the instantiation of SV-10.6** (Parameters level): under `Q > 0`
and I02, for every kernel a natural shell radius `R` such that, for the actual fields of every
white noise, fine version and sharp versions, there are a moment order `p_m` and admissible
crossing parameters `(R_K, R_ρ, p₀, θ)` at `R` with
* SV-10.3 at `(R, p₀)` (`S10B2ContactCrossingInput`), and
* for every small slack `η`, slope `α`, tolerance `ε` and radius `δ`: the localized Lemmas
  5.3–5.4 and Proposition 9.3 (`S10B2LocalizedInput`). -/
def S10B2LocalInputs (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  0 < Q p → ExponentStatement p → ∀ K : NoiseKernel p.d, ∃ R : ℕ, 0 < R ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ},
    IsWhiteNoise P W → ∀ (Fd : Ω → Distribution p.d) (Hs : ℝ≥0 → Space p.d → Ω → ℝ),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd → ∀ hH : (∀ k, IsSharpVersion P W K k (Hs k)),
      ∃ pm : ℝ, 0 < pm ∧ pm < 1 / 8 ∧ 8 * pm * p.ξ.1 < Q p ∧
      ∃ (RK Rρ p₀ : ℝ) (θ : ℝ≥0∞), (∀ v, RK ≤ ‖v‖ → K.1 v = 0) ∧ 0 ≤ RK ∧ 0 ≤ Rρ ∧
        tsupport p.ρ.1 ⊆ Metric.closedBall 0 Rρ ∧ 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧ θ ≤ 1 ∧
        (3 : ℝ≥0∞) ^ p.d * θ ≤ 2⁻¹ ∧
        (7 : ℝ≥0∞) ^ p.d * ENNReal.ofReal p₀ ≤ θ ^ s10b2N7 p.d R RK Rρ ∧
        ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 p.d R RK Rρ ∧
        S10B2ContactCrossingInput P p.ρ Fd p.ξ.1 R p₀ ∧
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
          ∀ α ε δ : ℝ, max 0 (Q p - 1 / p.ξ.1) < α → α < Q p → 0 < ε → 0 < δ → δ < 1 / 2 →
            S10B2LocalizedInput P p.ξ.1 α ε δ (srcH Hs (fun k => (hH k).continuous))
              (srcX p.ρ Fd) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀)
              (recordRatio (s10b2A P p.ρ Fd p.ξ.1 pm) (s10b2C P p.ρ Fd p.ξ.1 (Q p) η R p₀))

/-- **The SV-10.6 output from the local inputs** (sharp versions built on the white noise). -/
theorem s10b2_vanishingInputs_of_local (p : Parameters) (h : S10B2LocalInputs p) :
    S10B2VanishingInputs p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ hexp K
  obtain ⟨R, hR, hR'⟩ := h hQ hexp K
  refine ⟨R, hR, ?_⟩
  intro Ω _ P W hW Fd hF
  have hP := hW.isProbabilityMeasure
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  obtain ⟨pm, hpm, hpm8, hpmQ, RK, Rρ, p₀, θ, hK, hRK, hRρ, hρ, hp₀, hp₀h, hθ1, hθ, hpSmall,
    hsmall5, hcross, η₀, hη₀, hloc⟩ := hR' hW Fd Hs hF hHs
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  refine ⟨pm, hpm, hpm8, hpmQ, RK, Rρ, p₀, θ, hK, hRK, hRρ, hρ, hp₀, hp₀h, hθ1, hθ, hpSmall,
    hsmall5, η₀, hη₀, fun η hη hle => ?_⟩
  have hv := s10b2_vanishingInput_of_localized p.dimension hW K hF p.ρ hHs hK hRK hRρ hρ p.ξ.2
    (by rw [hQa]; exact hQ) hη hpm hpm8 (by rw [hQa]; exact hpmQ) hR hp₀ (by linarith) hθ1
    hpSmall hθ hcross (fun α ε δ h1 h2 h3 h4 h5 => by
      rw [hQa] at h1 h2 ⊢
      exact hloc η hη hle α ε δ h1 h2 h3 h4 h5)
  rwa [hQa] at hv

/-- **I05 (bounded comparison, pinned) from the local inputs.** -/
theorem s10b2_i05_holds_local (p : Parameters) (hQ : 0 < Q p) (exponent : ExponentStatement p)
    (h : S10B2LocalInputs p) : BoundedComparisonStatement p :=
  s10b2_i05_holds_final p hQ exponent (s10b2_vanishingInputs_of_local p h)

/-- **IF-05's `I05Section10Input` from the local inputs.** -/
theorem s10b2_i05Section10Input_local (p : Parameters) (h : S10B2LocalInputs p) :
    I05Section10Input p :=
  s10b2_i05Section10Input_final p (s10b2_vanishingInputs_of_local p h)

/-- **IF-06's `I06Section10Input` from the local inputs and SV-10.12.** -/
theorem s10b2_i06Section10Input_local (p : Parameters) (h : S10B2LocalInputs p)
    (hend : S10B2EndpointInput p) : I06Section10Input p :=
  s10b2_i06Section10Input_final p (s10b2_vanishingInputs_of_local p h) hend

/-- **I06 (Theorem 11.1 items 1–3, pinned) from the local inputs and SV-10.12.** -/
theorem s10b2_i06_holds_local (p : Parameters) (hQ : 0 < Q p) (h : S10B2LocalInputs p)
    (hend : S10B2EndpointInput p) : QuantitativeOutputStatement p :=
  s10b2_i06_holds_final p hQ (s10b2_vanishingInputs_of_local p h) hend

end PositiveQMetric

#print axioms PositiveQMetric.s10b2A_pos
#print axioms PositiveQMetric.s10b2_integrable_sup_X
#print axioms PositiveQMetric.s10b2_vanishingInput_of_localized
#print axioms PositiveQMetric.s10b2_contactCrossing_source
#print axioms PositiveQMetric.s10b2_vanishingInputs_of_local
#print axioms PositiveQMetric.s10b2_i05_holds_local
#print axioms PositiveQMetric.s10b2_i05Section10Input_local
#print axioms PositiveQMetric.s10b2_i06Section10Input_local
#print axioms PositiveQMetric.s10b2_i06_holds_local
