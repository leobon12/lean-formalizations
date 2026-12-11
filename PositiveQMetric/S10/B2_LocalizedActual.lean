import PositiveQMetric.S10.B2_LocalCheapProb
import PositiveQMetric.S05.B_CellOscillation

/-!
# SV-10.4 / Lemma 10.2 for the actual fields: the localized menus with their cheap arms

Packet PR-SV-10-B2 (round 2, redirected). For the actual F-0 fields (stationary convolution
field `X_n`, sharp field `H_n`), every admissible crossing level `(R, p₀, θ)` (smallness of §5
at the shell radius `R`), slope `α`, tolerance `ε` and radius `δ ∈ (0, 1/2)`:

* `s10b2_lemma54Src_actual`: §5's Lemma 5.4 (`s10b2_lemma54_conv_unconditional`, input-free) in
  source form for each slab of the localized geometry, slack threshold
  `η₀ = s10b2Eta0 ξ α Q (ε/2)`;
* `s10b2_cellOsc_actual`: §5's cell-oscillation tail for the sharp field (input-free);
* `s10b2_localized_actual`: **B2's `S10B2LocalizedInput` at every `η ∈ (0, η₀]`**, with
  Proposition 9.3 / (9.8) for the menu family as the only hypothesis (`hbern`, quantified over
  every deterministic family with target radius `≤ C_W 2^{-m}` and interval length
  `≥ c_I 2^{-m}`, the form of §9's `s09_conv_networkBernsteinInput_split`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The support radius `R_ρ + 1` from a closed ball containing `tsupport ρ`. -/
theorem s10b2_support_of_tsupport (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) : ∀ z, Rρ + 1 ≤ ‖z‖ → ρ.1 z = 0 := by
  intro z hz
  by_contra hne
  have hz' := hρ (subset_tsupport _ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hz'
  linarith

/-- **Lemma 5.4 in source form for one localized slab, actual fields, no input.** -/
theorem s10b2_lemma54Src_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hsmall5 : ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ)
    {α ε δ : ℝ} (hα : max 0 (annularQ K ξ - 1 / ξ) < α) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (l : S10b2Slab d) :
    S10b2Lemma54Src P (srcX ρ Fd) (fun k x ω => srcH Hs (fun k => (hH k).continuous) k ω x) ξ
      (annularQ K ξ) p₀ R l.2.1 (s10b2SlabA δ l) (s10b2SlabB δ l) α (ε / 2)
      (s10b2Eta0 ξ α (annularQ K ξ) (ε / 2)) := by
  have hd0 : 0 < d := by omega
  have hα0 : 0 ≤ α := (le_max_left _ _).trans hα.le
  have hβ₀ : 0 < 1 + ξ * α - ξ * annularQ K ξ := by
    have h1 : annularQ K ξ - 1 / ξ < α := (le_max_right _ _).trans_lt hα
    have h2 : ξ * (annularQ K ξ - 1 / ξ) < ξ * α := mul_lt_mul_of_pos_left h1 hξ
    have h3 : ξ * (annularQ K ξ - 1 / ξ) = ξ * annularQ K ξ - 1 := by field_simp
    linarith
  -- the mesh-to-grid depth `C0`
  have hdpos : (0 : ℝ) < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    positivity
  obtain ⟨C0, hC0⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (100 * d) / 3)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hC0' : (3 : ℝ) * rscale C0 < 1 / (100 * (d : ℝ)) := by
    unfold rscale; linarith
  -- smallness at the two radii
  have hsmall : ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d) := hsmall5
  have hsmallsh : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + RK)⌉₊ + 1) ^ d) := by
    refine hsmall5.trans (pow_le_pow_right_of_le_one' hθ1 ?_)
    unfold s10b2N5
    apply Nat.pow_le_pow_left
    have : 2 * (2 * (R : ℝ) + RK) ≤ 2 * (2 * (R : ℝ) + (RK + (Rρ + 1))) := by linarith
    have := Nat.ceil_mono this
    omega
  have hab : s10b2SlabA δ l < s10b2SlabB δ l := by unfold s10b2SlabB; linarith
  have hcb : ∀ r : ℝ, r < 3 → cbox (0 : Space d) r ⊆ obox (0 : Space d) ((3 : ℕ) : ℝ) :=
    fun r hr x hx k => by
      have := hx k
      push_cast
      linarith
  have hbox : cbox (0 : Space d) (2 + (s10b2SlabB δ l - s10b2SlabA δ l) / 2) ⊆
      obox (0 : Space d) ((3 : ℕ) : ℝ) := hcb _ (by unfold s10b2SlabB; linarith)
  obtain ⟨Cmesh, hC, σ, N, hmesh, delta, -, zeta, hzeta, h⟩ :=
    s10b2_lemma54_conv_unconditional hd P hW K hH hF ρ hRK hK (Rρ := Rρ + 1) (by linarith)
      (s10b2_support_of_tsupport ρ hρ) hξ hR hp₀ hp₁ hθ1 hθ hsmall hsmallsh (M := 3)
      (by norm_num) (a₁ := 0) (a₂ := 3) (κ := 1) le_rfl one_pos (by norm_num)
      (hcb _ (by norm_num)) (RW := 2) (by norm_num) l.2.1 hab hbox hC0' hα0 hβ₀
      (by positivity : 0 < ε / 2)
  refine ⟨Cmesh, hC, σ, N, hmesh, zeta, hzeta, fun L hL eta heta hle pe hpe => ?_⟩
  obtain ⟨Mm, hMm⟩ := h L hL eta heta hle pe hpe
  refine ⟨Mm, fun m hm n hmn => ?_⟩
  obtain ⟨E, hE, hEp, hgood⟩ := hMm m hm n hmn
  exact ⟨E, hE, hEp, fun ω hω => hgood ω hω⟩

/-- **§5's cell-oscillation tail for the actual sharp field** (`k₀ + 1` increments, radius
`2·2^{-m}`, every center). -/
theorem s10b2_cellOsc_actual [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    CellOscillationTailAllInput P
      (fun k x ω => srcH Hs (fun k => (hH k).continuous) k ω x) univ 2 (s10b2K0 d + 1) :=
  cellOscillationTailAll_sharp hW K (fun k x ω => sharpX hH k ω x) (sharpX_isSharpVersion hH)
    univ (by norm_num) (s10b2K0 d + 1)

/-- **Proposition 9.3 / (9.8) for the convolution objective on every deterministic menu
family** with target radius `≤ C_W 2^{-m}` and interval length `≥ c_I 2^{-m}` (named input,
producer §9 / PR-SV-09: the conclusion of `s09_conv_networkBernsteinInput_split` for the scales
`s10b2Scale C` and record ratios `recordRatio A C`). -/
def S10b2ConvBernsteinFamilies {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ α : ℝ)
    (H X : ℕ → Ω → C(Space d, ℝ)) (A C : ℕ → ℝ) : Prop :=
  ∀ (CW cI : ℝ) (InFamily : ℕ → NetworkGeometry d → Prop), 0 ≤ CW → 0 < cI →
    (∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i)) →
    S10B2NetworkBernsteinInput P ξ α H X (s10b2Scale C) (recordRatio A C) InFamily

/-- **SV-10.4 / Lemma 10.2 for the actual fields: B2's `S10B2LocalizedInput`**, for every
admissible level `(R, p₀, θ)`, slope `α`, tolerance `ε`, radius `δ ∈ (0, 1/2)` and slack
`η ∈ (0, s10b2Eta0 ξ α Q (ε/2)]`, from (9.8) on menu families (`S10b2ConvBernsteinFamilies`).
Menu: `s10b2Menu δ σ N` (meshes of Lemma 5.4 at depth `m + k₀`), `C_W = 1`,
`c_I = 2^{-k₀}/(100d)`, `C₀ = k₀`. -/
theorem s10b2_localized_actual [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {ξ : ℝ} (hξ : 0 < ξ) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hsmall5 : ENNReal.ofReal p₀ ≤ θ ^ s10b2N5 d R RK Rρ)
    {α ε : ℝ} (hα : max 0 (annularQ K ξ - 1 / ξ) < α) (hε : 0 < ε)
    (A : ℕ → ℝ) {η δ : ℝ} (hη : 0 < η) (hηle : η ≤ s10b2Eta0 ξ α (annularQ K ξ) (ε / 2))
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hbern : S10b2ConvBernsteinFamilies P ξ α (srcH Hs (fun k => (hH k).continuous))
      (srcX ρ Fd) A (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀)) :
    S10B2LocalizedInput P ξ α ε δ (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd)
      (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀)
      (recordRatio A (s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀)) := by
  have hd0 : 0 < d := by omega
  have hα0 : 0 ≤ α := (le_max_left _ _).trans hα.le
  have hXm : ∀ n, Measurable (srcX ρ Fd n) := fun n => measurable_convField hF ρ n
  have hcq : ∀ n, 0 < lowCrossingQuantile P (srcX ρ Fd) ξ p₀ R n := fun n =>
    lowCrossingQuantile_pos hd0 P (srcX ρ Fd) hXm ξ hp₀ hp₁ hR n
  have hCpos : ∀ eta n, 0 ≤ crossingEnvelope (lowCrossingQuantile P (srcX ρ Fd) ξ p₀ R)
      (1 - ξ * annularQ K ξ - eta) n := fun eta n => (crossingEnvelope_pos hcq _ n).le
  obtain ⟨σ, N, Cmesh, hC, hCmpos, hcheap⟩ := s10b2_cheapArms_of_src hd0 P (srcX ρ Fd)
    (srcH Hs (fun k => (hH k).continuous)) (xi := ξ) (Qa := annularQ K ξ) (p₀ := p₀) (R := R)
    hα0 hε hδ hδ1
    (fun l => s10b2_lemma54Src_actual hd P hW K hH hF ρ hK hRK hRρ hρ hξ hR hp₀ hp₁ hθ1 hθ
      hsmall5 hα hε hδ hδ1 l)
    (s10b2_cellOsc_actual hW K hH) hCpos
  have hmenu := s10b2Menu_targetMenuInput hd0 (δ := δ) (σ := σ) hC hCmpos
  have hCeq : s10b2C P ρ Fd ξ (annularQ K ξ) η R p₀ = fun n =>
      crossingEnvelope (lowCrossingQuantile P (srcX ρ Fd) ξ p₀ R)
        (1 - ξ * annularQ K ξ - η) n := by
    funext n
    simp only [s10b2C, s10b2c, s10b2_crossingQuantile_eq]
    rfl
  have hdR : (0 : ℝ) < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    positivity
  refine ⟨s10b2Menu δ σ N, cbox (0 : Space d) (δ / 2) ∪ cbox (HigherDimLFPP.e₁ d) (δ / 2), _, 1,
    _, s10b2K0 d, hmenu, le_rfl, fun z hz => hz, fun m T hT =>
      ⟨(s10b2Menu_spec hT).2.2.1, (s10b2Menu_spec hT).2.2.2.1⟩, fun L hL => ?_,
    hbern 1 _ _ zero_le_one (by positivity) (fun m T hT =>
      ⟨((hmenu.2 m).2 T hT).2.2.1, ((hmenu.2 m).2 T hT).2.2.2⟩)⟩
  rw [hCeq]
  exact hcheap η hη hηle L hL

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_lemma54Src_actual
#print axioms PositiveQMetric.s10b2_cellOsc_actual
#print axioms PositiveQMetric.s10b2_localized_actual
