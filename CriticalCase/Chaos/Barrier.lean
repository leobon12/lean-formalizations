import MinkowskiContent.Chaos.Barrier
import CriticalCase.MK.Crit.Defs
import MinkowskiContent.Field.Filtration
import HigherDimLQGContinuity.ConvTransfer.Moments
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# BAR: the sharp global barrier tail (6.4) and (10.4) at criticality (packet P-MK-BAR)

Source: MK l. 693–718 ((6.4) and its proof), l. 1413–1419 ((10.4)). Plan `planning/PACKETS-MK.md`, packet BAR (= CHAOS
CH-BAR); route `blueprint/MK-B.md` §3.3 (pathwise inclusion, independence instead of conditioning, GS for the sum).

**Early start (plan rule D-6, ruling CR16).** GS (`CriticalCase.MK.Crit.tsum_lintegral_killed_le`) is not proved yet, so
the headline is proved here as the CONDITIONAL theorem `prob_barrier_compl_le_of`, whose only extra hypothesis `hGS` is
GS's plan headline (PACKETS-MK.md, packet GS), copied verbatim (`oscExp` from PAR's `CriticalCase/MK/Crit/Defs.lean`).
Plug-in, once GS lands: `prob_barrier_compl_le hγ hγd hK := prob_barrier_compl_le_of tsum_lintegral_killed_le hγ hγd hK`
(rehearsed against a stub of GS's verbatim headline in `planning/drafts/P-MK-BAR/PlugIn.lean`), and likewise
`ae_iUnion_barrier := ae_iUnion_barrier_of tsum_lintegral_killed_le …`.

Corollaries: the paper's literal (6.4) (`V`-units, non-strict `E_a`, `prob_paperBarrier_compl_le_of_tail`), the barrier
shift of (10.4) (`paperBarrier_subset_barrier`), (10.4) itself (`measure_compl_iUnion_barrier_of_tail`,
`ae_iUnion_barrier_of`) and CHAOS's all-compacts form (`ae_forall_compact_barrier_of`).

Units: `Y`-units (`height P W γ b t x = b + γ t − X_t(x)`, the paper's `V = γ Y`, `a = γ b`), strict barrier
(`MinkowskiContent.Chaos.barrier`), `Q = γ` (`γ² = 2d`).

## Route (cells of `ConformalDimension.Chaos.cell`, time step `h = 1`)
* `compl_barrier_box_subset` (`eq6.4#hitting-cube`): for `b > 0`, if the barrier fails on `box 0 R`, take the least
  `n` with a violation `Y_s(y) ≤ 0`, `y ∈ box`, `s ∈ [n, n+1]`; a grid point `g ∈ gridN d R n` with `‖y − g‖ ≤ e^{−n}`
  is alive up to time `n` and `Y_n(g) ≤ |X_n(y) − X_n(g)| + (X_s(y) − X_n(y))` (`cellEvent`).
* `measure_cellEvent_le` (`eq6.4#increment-sup`, `eq6.4#union-bound`, one cell): `1{y ≤ O + G} ≤ e^{l(O + G − y)}`;
  the increment supremum `incrSup` is `fineSigma n`-measurable, the rest `filt n`-measurable, so they are independent
  (`MinkowskiContent.Field.indepFun_of_fineSigma_filt`) and `E e^{lG} ≤ E e^{2l·cellSup} ≤ cellExpConst d (2l)`
  uniformly (`ConformalDimension.Chaos.cell_tail` + `HigherDimLQGContinuity.convEnv_lintegral_exp_of_gaussian_tail`).
* the union bound over the grid (`#G_n ≤ N e^{dn}`) and the levels: the worst grid point per level is a valid base point
  sequence for GS (no stationarity needed), with `f(z) = e^{−2z}`, `l = γ + 2`, `V₀ = closedBall 0 1`, `h = 1`; the
  remaining endpoint integral is `≤ e^{2A}`. Level `0` is `≤ e^{−(γ+2)b}` directly (`X_0 = 0`).
* compact `K ⊆ box 0 R` (`eq6.4#compact-sets`); (10.4) by monotonicity in `b` (`eq10.4#barrier-shift`, `eq10.4`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField cell cellM bandL gridN)
open MinkowskiContent.Filtration (height alive)
open CriticalCase.MK.Crit (oscExp)

namespace CriticalCase.Chaos

variable {d : ℕ}

/-! ## Suprema of continuous families over separable index spaces -/

/-- A supremum of a pointwise-continuous family of measurable functions over a separable index space is measurable
(it is the supremum over a countable dense subset, `Dense.ciSup'`). -/
theorem measurable_iSup_of_continuous {Ω ι β : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace ι]
    [TopologicalSpace.SeparableSpace ι] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {F : ι → Ω → β} (hc : ∀ ω, Continuous fun i => F i ω) (hm : ∀ i, Measurable (F i)) :
    Measurable fun ω => ⨆ i, F i ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ι
  have : Countable S := hSc.to_subtype
  have e : (fun ω => ⨆ i, F i ω) = fun ω => ⨆ s : S, F s ω :=
    funext fun ω => (hSd.ciSup' (hc ω)).symm
  rw [e]
  exact Measurable.iSup fun s => hm s

section Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The cell oscillation and its exponential moments -/

/-- `sup_{(t, x) ∈ cell n z} |X_t(x) − X_n(z)|` (`cell n z = [n, n+1] × B̄(z, e^{−n})`). -/
def cellSup (P : Measure Ω) (W : WN d → Ω → ℝ) (n : ℕ) (z : Rd d) (ω : Ω) : ℝ :=
  ⨆ p : cell n z, |bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W n z ω|

theorem continuous_cellTerm (n : ℕ) (z : Rd d) (ω : Ω) :
    Continuous fun p : cell n z => |bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W n z ω| :=
  continuous_abs.comp
    (((MinkowskiContent.Field.continuous_bandField ω).comp continuous_subtype_val).sub continuous_const)

theorem bddAbove_cellTerm (n : ℕ) (z : Rd d) (ω : Ω) :
    BddAbove (range fun p : cell n z =>
      |bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W n z ω|) := by
  have : CompactSpace (cell n z) := isCompact_iff_compactSpace.1 (ConformalDimension.Chaos.isCompact_cell n z)
  exact (isCompact_range (continuous_cellTerm n z ω)).bddAbove

theorem le_cellSup {n : ℕ} {z : Rd d} {p : ℝ × Rd d} (hp : p ∈ cell n z) (ω : Ω) :
    |bandField P W p.1 p.2 ω - bandField P W n z ω| ≤ cellSup P W n z ω :=
  le_ciSup (f := fun p : cell n z => |bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W n z ω|)
    (bddAbove_cellTerm n z ω) ⟨p, hp⟩

theorem cellSup_nonneg (n : ℕ) (z : Rd d) (ω : Ω) : 0 ≤ cellSup P W n z ω :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem measurable_cellSup (n : ℕ) (z : Rd d) : Measurable (cellSup P W n z) :=
  measurable_iSup_of_continuous (fun ω => continuous_cellTerm n z ω) fun _ =>
    continuous_abs.measurable.comp
      ((MinkowskiContent.Field.measurable_bandField _ _).sub (MinkowskiContent.Field.measurable_bandField _ _))

/-- The exponential-moment constant of the cell oscillation (from the Gaussian tail of `cell_tail`). -/
def cellExpConst (d : ℕ) (l : ℝ) : ℝ :=
  Real.exp (l * (cellM d + 4 * l * (4 * (2 + 2 * bandL d)))) +
    2 * Real.exp (2 * l * cellM d) * Real.exp (-l * (cellM d + 4 * l * (4 * (2 + 2 * bandL d))))

theorem cellExpConst_nonneg (d : ℕ) (l : ℝ) : 0 ≤ cellExpConst d l := by
  unfold cellExpConst; positivity

theorem cellM_nonneg : 0 ≤ cellM d := by
  unfold ConformalDimension.Chaos.cellM ConformalDimension.Chaos.cellLc; positivity

/-- **Uniform exponential moments of the cell oscillation**: `E e^{l · cellSup n z} ≤ cellExpConst d l` for every
white noise, every level `n` and every centre `z`. -/
theorem lintegral_exp_cellSup_le (hW : IsWhiteNoise P W) {l : ℝ} (hl : 0 < l) (n : ℕ) (z : Rd d) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * cellSup P W n z ω)) ∂P ≤ ENNReal.ofReal (cellExpConst d l) := by
  have := hW.isProbabilityMeasure
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  have hL := ConformalDimension.Chaos.bandL_nonneg (d := d)
  have hV0 : 0 < 4 * (2 + 2 * bandL d) := by positivity
  have htail : ∀ u : ℝ, 0 ≤ u → P {ω | cellM d + u ≤ cellSup P W n z ω} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (4 * (2 + 2 * bandL d))))) := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · refine prob_le_one.trans ?_
      rw [show (0 : ℝ) ^ 2 = 0 by ring, neg_zero, zero_div, Real.exp_zero, mul_one]
      norm_num
    · have hsub : {ω | cellM d + u ≤ cellSup P W n z ω} ⊆
          {ω | ∃ p ∈ cell n z, cellM d + u / 2 < |bandField P W p.1 p.2 ω - bandField P W n z ω|} := by
        intro ω hω
        have : Nonempty (cell n z) := ⟨⟨_, ConformalDimension.Chaos.mem_cell_self n z⟩⟩
        have hlt : cellM d + u / 2 < cellSup P W n z ω := lt_of_lt_of_le (by linarith) hω
        obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hlt
        exact ⟨p, p.2, hp⟩
      refine (measure_mono hsub).trans ((ConformalDimension.Chaos.cell_tail hH hW n z
        (by positivity : 0 ≤ u / 2)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      congr 2
      field_simp
      ring
  exact HigherDimLQGContinuity.convEnv_lintegral_exp_of_gaussian_tail (fun ω => cellSup_nonneg n z ω)
    (measurable_cellSup n z).aemeasurable cellM_nonneg hV0 hl htail

/-! ## The in-cell increment supremum `G` -/

/-- `sup_{(s, y) ∈ cell n g} e^{l (X_s(y) − X_n(y))}` (the paper's `e^{l G_n}`; time step `1`, radius `e^{−n}`). -/
def incrSup (P : Measure Ω) (W : WN d → Ω → ℝ) (l : ℝ) (n : ℕ) (g : Rd d) (ω : Ω) : ℝ≥0∞ :=
  ⨆ p : cell n g, ENNReal.ofReal (Real.exp (l * (bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω -
    bandField P W n (p : ℝ × Rd d).2 ω)))

/-- `G` is measurable for the fine noise after time `n`, hence independent of `𝓕_n`. -/
theorem measurable_incrSup_fineSigma (hW : IsWhiteNoise P W) (l : ℝ) (n : ℕ) (g : Rd d) :
    Measurable[MinkowskiContent.Field.fineSigma P W n] (incrSup P W l n g) := by
  refine measurable_iSup_of_continuous (mΩ := MinkowskiContent.Field.fineSigma P W n) (fun ω => ?_) fun p => ?_
  · have h1 : Continuous fun p : cell n g => bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω :=
      (MinkowskiContent.Field.continuous_bandField ω).comp continuous_subtype_val
    have h2 : Continuous fun p : cell n g => bandField P W n (p : ℝ × Rd d).2 ω :=
      (MinkowskiContent.Field.continuous_bandField ω).comp
        (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (h1.sub h2)))
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (MinkowskiContent.Field.measurable_bandField_sub_fineSigma hW (Nat.cast_nonneg n) p.2.1.1 _)))

/-- `G ≤ 2 · cellSup`, pathwise. -/
theorem incrSup_le {l : ℝ} (hl : 0 ≤ l) (n : ℕ) (g : Rd d) (ω : Ω) :
    incrSup P W l n g ω ≤ ENNReal.ofReal (Real.exp (2 * l * cellSup P W n g ω)) := by
  refine iSup_le fun p => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := le_cellSup (P := P) (W := W) p.2 ω
  have hq : ((n : ℝ), (p : ℝ × Rd d).2) ∈ cell n g := ⟨⟨le_rfl, by linarith⟩, p.2.2⟩
  have h2 := le_cellSup (P := P) (W := W) hq ω
  have h3 := le_abs_self (bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W n g ω)
  have h4 := neg_abs_le (bandField P W n (p : ℝ × Rd d).2 ω - bandField P W n g ω)
  have h5 : bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W n (p : ℝ × Rd d).2 ω ≤
      2 * cellSup P W n g ω := by
    simp only at h2
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hl]

theorem lintegral_incrSup_le (hW : IsWhiteNoise P W) {l : ℝ} (hl : 0 < l) (n : ℕ) (g : Rd d) :
    ∫⁻ ω, incrSup P W l n g ω ∂P ≤ ENNReal.ofReal (cellExpConst d (2 * l)) := by
  refine (lintegral_mono fun ω => incrSup_le hl.le n g ω).trans ?_
  have h := lintegral_exp_cellSup_le hW (show 0 < 2 * l by positivity) n g
  simpa only [mul_comm 2 l] using h

/-! ## One cell: the conditional exponential Markov bound, by independence -/

/-- The level-`n` cell event at `g`: `g` alive up to time `n`, and the barrier inequality at a point of `B̄(g, e^{−n})`
and a time of `[n, n+1]` (`Y_n(g) ≤ O + G`, MK l. 698–702). -/
def cellEvent (P : Measure Ω) (W : WN d → Ω → ℝ) (Q b : ℝ) (n : ℕ) (g : Rd d) : Set Ω :=
  alive P W Q b n g ∩ {ω | ∃ v ∈ closedBall (0 : Rd d) 1, ∃ s ∈ Icc (n : ℝ) (n + 1),
    height P W Q b n g ω ≤ |bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n g ω| +
      (bandField P W s (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω)}

/-- `E[1{t < τ} e^{−l Y_t(x)} sup_{v ∈ B̄(0,1)} e^{l |X_t(x + e^{−t} v) − X_t(x)|}]` (GS's summand without `e^{dt}`). -/
def tiltInt (P : Measure Ω) (W : WN d → Ω → ℝ) (Q b l t : ℝ) (x : Rd d) : ℝ≥0∞ :=
  ∫⁻ ω in alive P W Q b t x, ENNReal.ofReal (Real.exp (-(l * height P W Q b t x ω))) *
    ⨆ v ∈ closedBall (0 : Rd d) 1,
      ENNReal.ofReal (Real.exp (l * |bandField P W t (x + Real.exp (-t) • v) ω - bandField P W t x ω|)) ∂P

/-- The oscillation factor (the body of PAR's `oscExp`) is `𝓕_t`-measurable. -/
theorem measurable_osc_filt (hW : IsWhiteNoise P W) (l : ℝ) (V₀ : Set (Rd d)) (t : ℝ) (x : Rd d) :
    Measurable[MinkowskiContent.Field.filt P W t] fun ω => ⨆ v ∈ V₀,
      ENNReal.ofReal (Real.exp (l * |bandField P W t (x + Real.exp (-t) • v) ω - bandField P W t x ω|)) := by
  have e : (fun ω => ⨆ v ∈ V₀,
      ENNReal.ofReal (Real.exp (l * |bandField P W t (x + Real.exp (-t) • v) ω - bandField P W t x ω|))) =
      fun ω => ⨆ v : V₀, ENNReal.ofReal
        (Real.exp (l * |bandField P W t (x + Real.exp (-t) • (v : Rd d)) ω - bandField P W t x ω|)) :=
    funext fun ω => (iSup_subtype'' V₀ _).symm
  rw [e]
  refine measurable_iSup_of_continuous (mΩ := MinkowskiContent.Field.filt P W t) (fun ω => ?_) fun v => ?_
  · have hT : Continuous fun v : V₀ => (t, x + Real.exp (-t) • (v : Rd d)) := by fun_prop
    have h1 : Continuous fun v : V₀ => bandField P W t (x + Real.exp (-t) • (v : Rd d)) ω :=
      (MinkowskiContent.Field.continuous_bandField (P := P) (W := W) ω).comp hT
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp (h1.sub continuous_const))))
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (continuous_abs.measurable.comp ((MinkowskiContent.Field.measurable_bandField_filt hW le_rfl _).sub
        (MinkowskiContent.Field.measurable_bandField_filt hW le_rfl x)))))

/-- **One cell** (`eq6.4#increment-sup` + the conditional exponential Markov step of `eq6.4#union-bound`):
`P(cellEvent) ≤ E[1{alive} e^{−lY} e^{lO}] · E[e^{lG}]`. -/
theorem measure_cellEvent_le (hW : IsWhiteNoise P W) {l : ℝ} (hl : 0 ≤ l) (Q b : ℝ) (n : ℕ) (g : Rd d) :
    P (cellEvent P W Q b n g) ≤ tiltInt P W Q b l n g * ∫⁻ ω, incrSup P W l n g ω ∂P := by
  set A := alive P W Q b n g with hAdef
  set O : Ω → ℝ≥0∞ := fun ω => ⨆ v ∈ closedBall (0 : Rd d) 1,
    ENNReal.ofReal (Real.exp (l * |bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n g ω|))
    with hOdef
  set F₁ : Ω → ℝ≥0∞ := A.indicator fun ω => ENNReal.ofReal (Real.exp (-(l * height P W Q b n g ω))) * O ω
    with hF₁def
  set F₂ : Ω → ℝ≥0∞ := incrSup P W l n g with hF₂def
  have hA : MeasurableSet[MinkowskiContent.Field.filt P W n] A :=
    MinkowskiContent.Filtration.measurableSet_alive_filt hW Q b (Nat.cast_nonneg n) le_rfl g
  have hO : Measurable[MinkowskiContent.Field.filt P W n] O := measurable_osc_filt hW l _ _ g
  have hY : Measurable[MinkowskiContent.Field.filt P W n] fun ω =>
      ENNReal.ofReal (Real.exp (-(l * height P W Q b n g ω))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (MinkowskiContent.Filtration.measurable_height_filt hW Q b le_rfl g)).neg)
  have hYO : Measurable[MinkowskiContent.Field.filt P W n] fun ω =>
      ENNReal.ofReal (Real.exp (-(l * height P W Q b n g ω))) * O ω := hY.mul hO
  have hF₁ : Measurable[MinkowskiContent.Field.filt P W n] F₁ :=
    hYO.indicator hA
  have hF₂ : Measurable[MinkowskiContent.Field.fineSigma P W n] F₂ := measurable_incrSup_fineSigma hW l n g
  have hF₁' : Measurable F₁ := hF₁.mono (MinkowskiContent.Field.filt_le _) le_rfl
  have hF₂' : Measurable F₂ := hF₂.mono (MinkowskiContent.Field.fineSigma_le _) le_rfl
  have hind : IndepFun F₁ F₂ P := (MinkowskiContent.Field.indepFun_of_fineSigma_filt hW hF₂ hF₁).symm
  have hsub : cellEvent P W Q b n g ⊆ {ω | 1 ≤ (F₁ * F₂) ω} := by
    rintro ω ⟨hωA, v, hv, s, hs, hle⟩
    have hvn : ‖v‖ ≤ 1 := by simpa using hv
    have hp : (s, g + Real.exp (-(n : ℝ)) • v) ∈ cell n g := by
      refine ⟨hs, ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hvn
    have hO1 : ENNReal.ofReal (Real.exp (l *
        |bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n g ω|)) ≤ O ω :=
      le_iSup₂ (f := fun v (_ : v ∈ closedBall (0 : Rd d) 1) => ENNReal.ofReal (Real.exp (l *
        |bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n g ω|))) v hv
    have hG1 : ENNReal.ofReal (Real.exp (l * (bandField P W s (g + Real.exp (-(n : ℝ)) • v) ω -
        bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω))) ≤ F₂ ω :=
      le_iSup (f := fun p : cell n g => ENNReal.ofReal (Real.exp (l *
        (bandField P W (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 ω - bandField P W n (p : ℝ × Rd d).2 ω))))
        ⟨_, hp⟩
    have hexp : 0 ≤ -(l * height P W Q b n g ω) +
        l * |bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n g ω| +
        l * (bandField P W s (g + Real.exp (-(n : ℝ)) • v) ω -
          bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω) := by
      nlinarith [mul_le_mul_of_nonneg_left hle hl]
    show 1 ≤ F₁ ω * F₂ ω
    rw [hF₁def, indicator_of_mem hωA]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp 0) := by rw [Real.exp_zero, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (Real.exp (-(l * height P W Q b n g ω) +
          l * |bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n g ω| +
          l * (bandField P W s (g + Real.exp (-(n : ℝ)) • v) ω -
            bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp)
      _ = ENNReal.ofReal (Real.exp (-(l * height P W Q b n g ω))) *
          ENNReal.ofReal (Real.exp (l *
            |bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω - bandField P W n g ω|)) *
          ENNReal.ofReal (Real.exp (l * (bandField P W s (g + Real.exp (-(n : ℝ)) • v) ω -
            bandField P W n (g + Real.exp (-(n : ℝ)) • v) ω))) := by
          rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (-(l * height P W Q b n g ω))) * O ω * F₂ ω := by
          gcongr
  calc P (cellEvent P W Q b n g) ≤ P {ω | 1 ≤ (F₁ * F₂) ω} := measure_mono hsub
    _ = 1 * P {ω | 1 ≤ (F₁ * F₂) ω} := (one_mul _).symm
    _ ≤ ∫⁻ ω, (F₁ * F₂) ω ∂P := mul_meas_ge_le_lintegral (hF₁'.mul hF₂') 1
    _ = (∫⁻ ω, F₁ ω ∂P) * ∫⁻ ω, F₂ ω ∂P :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF₁' hF₂' hind
    _ = tiltInt P W Q b l n g * ∫⁻ ω, incrSup P W l n g ω ∂P := by
        rw [hF₁def, lintegral_indicator (MinkowskiContent.Field.filt_le (P := P) (W := W) (n : ℝ) A hA)]
        rfl

/-- Level `0`: `X_0 = 0`, so `Y_0 = b` and the oscillation factor is `1`. -/
theorem tiltInt_zero_le [IsProbabilityMeasure P] (Q b l : ℝ) (g : Rd d) :
    tiltInt P W Q b l 0 g ≤ ENNReal.ofReal (Real.exp (-(l * b))) := by
  have h0 : ∀ x ω, bandField P W 0 x ω = 0 := fun x ω =>
    ConformalDimension.Chaos.bandField_of_nonpos le_rfl x ω
  calc tiltInt P W Q b l 0 g ≤ ∫⁻ _ in alive P W Q b 0 g, ENNReal.ofReal (Real.exp (-(l * b))) ∂P := by
        refine lintegral_mono fun ω => ?_
        have hY : height P W Q b 0 g ω = b := by simp [height, h0]
        rw [hY]
        refine mul_le_of_le_one_right' (iSup₂_le fun v _ => ?_)
        simp [h0]
    _ = ENNReal.ofReal (Real.exp (-(l * b))) * P (alive P W Q b 0 g) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(l * b))) := mul_le_of_le_one_right' prob_le_one

/-! ## The pathwise inclusion (`eq6.4#hitting-cube`) -/

/-- **Hitting cell.** For `b > 0` and `Q ≥ 0`: if the barrier fails on `box 0 R`, then for the least `n` with a
violation in `[n, n+1] × box`, some grid point `g ∈ gridN d R n` carries the cell event. -/
theorem compl_barrier_box_subset [NeZero d] {R : ℝ} (hR : 0 ≤ R) {Q b : ℝ} (hQ : 0 ≤ Q) (hb : 0 < b) :
    (MinkowskiContent.Chaos.barrier P W Q b (HigherDimLFPP.Osc.box 0 R))ᶜ ⊆
      ⋃ n : ℕ, ⋃ g ∈ gridN d R n, cellEvent P W Q b n g := by
  classical
  intro ω hω
  simp only [MinkowskiContent.Chaos.barrier, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
  obtain ⟨x, hx, t, ht, hle⟩ := hω
  have hex : ∃ m : ℕ, ∃ y ∈ HigherDimLFPP.Osc.box 0 R, ∃ s ∈ Icc (m : ℝ) (m + 1), height P W Q b s y ω ≤ 0 :=
    ⟨⌊t⌋₊, x, hx, t, ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩, hle⟩
  obtain ⟨y, hy, s, hs, hys⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hmin : ∀ m < n, ¬ ∃ y ∈ HigherDimLFPP.Osc.box 0 R, ∃ s ∈ Icc (m : ℝ) (m + 1),
      height P W Q b s y ω ≤ 0 := fun m hm => Nat.find_min hex hm
  obtain ⟨g, hg, hyg⟩ := ConformalDimension.Chaos.exists_gridN n hy
  have hgbox : g ∈ HigherDimLFPP.Osc.box 0 R :=
    HigherDimLFPP.Osc.grid_subset_box 0 hR (ConformalDimension.Chaos.mesh_pos n) hg
  refine mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨g, hg, ?_, ?_⟩⟩
  · -- alive up to time `n`
    intro u hu
    by_contra hneg
    push Not at hneg
    rcases hu.2.lt_or_eq with hlt | heq
    · refine hmin ⌊u⌋₊ ((Nat.floor_lt hu.1).2 hlt) ⟨g, hgbox, u, ⟨Nat.floor_le hu.1,
        (Nat.lt_floor_add_one u).le⟩, hneg⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · have hu0 : u = 0 := by rw [heq, h0, Nat.cast_zero]
        have : height P W Q b u g ω = b := by
          rw [hu0]
          simp [height, ConformalDimension.Chaos.bandField_of_nonpos le_rfl]
        linarith
      · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        refine hmin k (by omega) ⟨g, hgbox, u, ⟨?_, ?_⟩, hneg⟩
        · rw [heq, hk]; push_cast; linarith
        · rw [heq, hk]; push_cast; linarith
  · -- the barrier inequality at the hitting point `y = g + e^{−n} v`
    refine ⟨Real.exp n • (y - g), ?_, s, hs, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp n * ‖y - g‖ ≤ Real.exp n * Real.exp (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_left hyg (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · have hgy : g + Real.exp (-(n : ℝ)) • Real.exp n • (y - g) = y := by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, add_sub_cancel]
      rw [hgy]
      have h1 := le_abs_self (bandField P W n y ω - bandField P W n g ω)
      have h2 : Q * n ≤ Q * s := mul_le_mul_of_nonneg_left hs.1 hQ
      simp only [height] at hys ⊢
      linarith

end Cell

/-! ## The endpoint integral of GS for `f(z) = e^{−2z}` -/

theorem lintegral_min_mul_exp_le {A b : ℝ} :
    ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * Real.exp (-(2 * z))) ≤
      ENNReal.ofReal (Real.exp (2 * A)) := by
  calc ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * Real.exp (-(2 * z)))
      ≤ ∫⁻ z in Ioi (-A), ENNReal.ofReal (Real.exp A * Real.exp (-z)) := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        have h1 : min (b + A) (z + A) ≤ z + A := min_le_right _ _
        have h2 : z + A ≤ Real.exp (z + A) := by linarith [Real.add_one_le_exp (z + A)]
        have h3 : 0 < Real.exp (-(2 * z)) := Real.exp_pos _
        calc min (b + A) (z + A) * Real.exp (-(2 * z)) ≤ Real.exp (z + A) * Real.exp (-(2 * z)) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) h3.le
          _ = Real.exp A * Real.exp (-z) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = ENNReal.ofReal (∫ z in Ioi (-A), Real.exp A * Real.exp (-z)) :=
        (ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi (-A)).const_mul _)
          (ae_of_all _ fun z => by positivity)).symm
    _ = ENNReal.ofReal (Real.exp (2 * A)) := by
        rw [integral_const_mul, integral_exp_neg_Ioi, neg_neg, ← Real.exp_add]
        ring_nf

/-! ## The barrier tail on boxes and compacts, conditional on GS (plan rule D-6)

The hypothesis `hGS` of every `…_of` theorem below is GS's plan headline `CriticalCase.MK.Crit.tsum_lintegral_killed_le`
(PACKETS-MK.md, packet GS), copied verbatim as a `Prop`-valued binder. -/

set_option linter.unusedVariables false in
/-- **The unit-scale union bound** (`eq6.4#union-bound`, conditional on GS): on the box `[−R, R]^d`,
`P(E_b(box)ᶜ) ≤ C e^{−γb}` for all `b ≥ 0`, with `C` depending only on `d`, `γ`, `R` and GS's constants. -/
theorem prob_barrier_box_compl_le_of
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
      (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
              ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
                f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) *
              ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b (HigherDimLFPP.Osc.box 0 R))ᶜ ≤
        ENNReal.ofReal (C * Real.exp (-(γ * b))) := by
  -- the dimension is positive
  have hd0 : NeZero d := ⟨fun h => by
    subst h
    have h0 : γ ^ 2 = 0 := by simpa using hγd
    exact hγ.ne' ((pow_eq_zero_iff two_ne_zero).1 h0)⟩
  -- parameters: `l = γ + 2`, `f(z) = e^{−2z}` (`c = 2`), `V₀ = B̄(0, 1)`, `h = 1`
  set α : ℝ := γ + 2 with hαdef
  have hα : 0 < α := by positivity
  obtain ⟨A, CG, hA, hCG, hsum⟩ := hGS hγ hγd (V₀ := closedBall (0 : Rd d) 1) isBounded_closedBall
    (l := α) (c := 2) (h := 1) hα.le (by norm_num) one_pos
  set CΔ : ℝ := cellExpConst d (2 * α) with hCΔdef
  have hCΔ : 0 ≤ CΔ := cellExpConst_nonneg _ _
  set N : ℝ := (2 * R * √(d : ℝ) + 1) ^ d with hNdef
  have hN : 0 ≤ N := by positivity
  refine ⟨1 + CΔ * N * (1 + CG * Real.exp (2 * A)), by positivity, ?_⟩
  intro Ω _ P W hW b hb
  have := hW.isProbabilityMeasure
  rcases hb.eq_or_lt with rfl | hb0
  · -- `b = 0` is absorbed by the constant
    refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ CΔ * N * (1 + CG * Real.exp (2 * A)) := by positivity
    linarith
  classical
  -- one cell (`#increment-sup`, conditional Markov)
  have hcellb : ∀ (n : ℕ) (g : Rd d), P (cellEvent P W γ b n g) ≤
      tiltInt P W γ b α n g * ENNReal.ofReal CΔ := fun n g =>
    (measure_cellEvent_le hW hα.le γ b n g).trans (mul_le_mul' le_rfl (lintegral_incrSup_le hW hα n g))
  -- the worst grid point of each level `m + 1` (replaces stationarity)
  have hx : ∀ m : ℕ, ∃ x : Rd d, ∀ g ∈ gridN d R (m + 1),
      tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) g ≤ tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) x := fun m => by
    rcases (gridN d R (m + 1)).eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨x, -, hx⟩ := Finset.exists_max_image _ (fun g => tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) g) h
      exact ⟨x, hx⟩
  choose x hxmax using hx
  -- GS at `f(z) = e^{−2z}`
  have hfm : Measurable fun z : ℝ => Real.exp (-(2 * z)) := by fun_prop
  have hflip : ∀ y z : ℝ, |Real.log ((fun z : ℝ => Real.exp (-(2 * z))) y) -
      Real.log ((fun z : ℝ => Real.exp (-(2 * z))) z)| ≤ 2 * |y - z| := by
    intro y z
    simp only [Real.log_exp]
    rw [show -(2 * y) - -(2 * z) = -(2 * (y - z)) by ring, abs_neg, abs_mul, abs_two]
  have hGSb := hsum P W hW b x (fun z => Real.exp (-(2 * z))) hb hfm (fun y => Real.exp_pos _) hflip
  -- the GS summand is `e^{d(m+1)} · tiltInt`
  have hterm : ∀ m : ℕ, ENNReal.ofReal (Real.exp (d * ((m + 1 : ℕ) : ℝ))) *
      tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m) =
      ∫⁻ ω in alive P W γ b ((m + 1) * 1) (x m),
        ENNReal.ofReal (Real.exp (d * ((m + 1) * 1)) *
          Real.exp (-(γ * height P W γ b ((m + 1) * 1) (x m) ω)) *
          (fun z => Real.exp (-(2 * z))) (height P W γ b ((m + 1) * 1) (x m) ω)) *
        (⨆ v ∈ closedBall (0 : Rd d) 1, ENNReal.ofReal (Real.exp (α * |bandField P W ((m + 1) * 1)
          (x m + Real.exp (-((m + 1) * 1)) • v) ω - bandField P W ((m + 1) * 1) (x m) ω|))) ∂P := by
    intro m
    have ht : ((m + 1 : ℕ) : ℝ) = ((m : ℝ) + 1) * 1 := by push_cast; ring
    rw [ht, tiltInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    show Real.exp _ * Real.exp _ = Real.exp _ * Real.exp _ * Real.exp _
    simp only [← Real.exp_add]
    congr 1
    rw [hαdef]
    ring
  -- level `0`
  have h0 : ∑ g ∈ gridN d R 0, P (cellEvent P W γ b 0 g) ≤ ENNReal.ofReal (CΔ * N * Real.exp (-(γ * b))) := by
    have hcard : ((gridN d R 0).card : ℝ≥0∞) ≤ ENNReal.ofReal N := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa using ConformalDimension.Chaos.card_gridN_le (d := d) hR 0
    have hexp : ENNReal.ofReal (Real.exp (-(α * b))) ≤ ENNReal.ofReal (Real.exp (-(γ * b))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
    calc ∑ g ∈ gridN d R 0, P (cellEvent P W γ b 0 g)
        ≤ ∑ g ∈ gridN d R 0, ENNReal.ofReal (Real.exp (-(α * b))) * ENNReal.ofReal CΔ := by
          refine Finset.sum_le_sum fun g _ => (hcellb 0 g).trans (mul_le_mul' ?_ le_rfl)
          simpa using tiltInt_zero_le (P := P) (W := W) γ b α g
      _ = (gridN d R 0).card * (ENNReal.ofReal (Real.exp (-(α * b))) * ENNReal.ofReal CΔ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal N * (ENNReal.ofReal (Real.exp (-(γ * b))) * ENNReal.ofReal CΔ) :=
          mul_le_mul' hcard (mul_le_mul' hexp le_rfl)
      _ = ENNReal.ofReal (CΔ * N * Real.exp (-(γ * b))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCΔ]; ring
  -- levels `m + 1`, closed by GS
  have h1 : ∑' m : ℕ, ∑ g ∈ gridN d R (m + 1), P (cellEvent P W γ b (m + 1) g) ≤
      ENNReal.ofReal (CΔ * N * (CG * Real.exp (2 * A)) * Real.exp (-(γ * b))) := by
    have hlev : ∀ m : ℕ, ∑ g ∈ gridN d R (m + 1), P (cellEvent P W γ b (m + 1) g) ≤
        ENNReal.ofReal (CΔ * N) * (ENNReal.ofReal (Real.exp (d * ((m + 1 : ℕ) : ℝ))) *
          tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m)) := by
      intro m
      calc ∑ g ∈ gridN d R (m + 1), P (cellEvent P W γ b (m + 1) g)
          ≤ ∑ g ∈ gridN d R (m + 1), tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m) * ENNReal.ofReal CΔ :=
            Finset.sum_le_sum fun g hg => (hcellb (m + 1) g).trans (mul_le_mul' (hxmax m g hg) le_rfl)
        _ = (gridN d R (m + 1)).card *
              (tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m) * ENNReal.ofReal CΔ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (N * Real.exp (d * ((m + 1 : ℕ) : ℝ))) *
              (tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m) * ENNReal.ofReal CΔ) := by
            refine mul_le_mul' ?_ le_rfl
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (ConformalDimension.Chaos.card_gridN_le hR (m + 1))
        _ = ENNReal.ofReal (CΔ * N) * (ENNReal.ofReal (Real.exp (d * ((m + 1 : ℕ) : ℝ))) *
              tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m)) := by
            rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_mul hCΔ]; ring
    calc ∑' m : ℕ, ∑ g ∈ gridN d R (m + 1), P (cellEvent P W γ b (m + 1) g)
        ≤ ∑' m : ℕ, ENNReal.ofReal (CΔ * N) * (ENNReal.ofReal (Real.exp (d * ((m + 1 : ℕ) : ℝ))) *
            tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m)) := ENNReal.tsum_le_tsum hlev
      _ = ENNReal.ofReal (CΔ * N) * ∑' m : ℕ, ENNReal.ofReal (Real.exp (d * ((m + 1 : ℕ) : ℝ))) *
            tiltInt P W γ b α ((m + 1 : ℕ) : ℝ) (x m) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (CΔ * N) *
            (ENNReal.ofReal (CG * Real.exp (-(γ * b))) * ENNReal.ofReal (Real.exp (2 * A))) := by
          refine mul_le_mul' le_rfl ?_
          rw [tsum_congr hterm]
          exact hGSb.trans (mul_le_mul' le_rfl lintegral_min_mul_exp_le)
      _ = ENNReal.ofReal (CΔ * N * (CG * Real.exp (2 * A)) * Real.exp (-(γ * b))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  -- the union bound over levels and grid points (`#union-bound`), from the pathwise inclusion (`#hitting-cube`)
  calc P (MinkowskiContent.Chaos.barrier P W γ b (HigherDimLFPP.Osc.box 0 R))ᶜ
      ≤ P (⋃ n : ℕ, ⋃ g ∈ gridN d R n, cellEvent P W γ b n g) :=
        measure_mono (compl_barrier_box_subset hR hγ.le hb0)
    _ ≤ ∑' n : ℕ, ∑ g ∈ gridN d R n, P (cellEvent P W γ b n g) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => measure_biUnion_finset_le _ _)
    _ = ∑ g ∈ gridN d R 0, P (cellEvent P W γ b 0 g) +
          ∑' m : ℕ, ∑ g ∈ gridN d R (m + 1), P (cellEvent P W γ b (m + 1) g) :=
        tsum_eq_zero_add' ENNReal.summable
    _ ≤ ENNReal.ofReal (CΔ * N * Real.exp (-(γ * b))) +
          ENNReal.ofReal (CΔ * N * (CG * Real.exp (2 * A)) * Real.exp (-(γ * b))) := add_le_add h0 h1
    _ = ENNReal.ofReal (CΔ * N * (1 + CG * Real.exp (2 * A)) * Real.exp (-(γ * b))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal ((1 + CΔ * N * (1 + CG * Real.exp (2 * A))) * Real.exp (-(γ * b))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)


set_option linter.unusedVariables false in
/-- **BAR headline, conditional on GS** (sharp (6.4), Y-units, strict barrier, constants before the space;
nodes `eq6.4`, `eq6.4#compact-sets`): the statement of `CriticalCase.Chaos.prob_barrier_compl_le` (PACKETS-MK.md,
packet BAR) under GS's headline `hGS`. A compact `K` lies in a box `[−R, R]^d`, and `E_b(box) ⊆ E_b(K)`. -/
theorem prob_barrier_compl_le_of
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
      (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
              ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
                f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) *
              ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))) := by
  obtain ⟨R, hR, hKR⟩ : ∃ R : ℝ, 0 ≤ R ∧ K ⊆ HigherDimLFPP.Osc.box 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun x hx i => ?_⟩
    have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
    have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have h3 : |x i| ≤ max R 0 := h2.trans (h1.trans (le_max_left _ _))
    simp only [PiLp.zero_apply, sub_zero]
    exact h3
  obtain ⟨C, hC, h⟩ := prob_barrier_box_compl_le_of hGS hγ hγd hR
  exact ⟨C, hC, fun P W hW b hb => (measure_mono (compl_subset_compl.2
    (MinkowskiContent.Chaos.barrier_mono le_rfl hKR))).trans (h P W hW b hb)⟩

/-! ## Corollaries: the paper's form of (6.4), and (10.4) -/

/-- The paper's (6.4) form (`V`-units, non-strict barrier `E_a = {γX_t(x) − γQt ≤ a}`, `Q = γ`) from the strict
`Y`-unit tail: `E_b(K) ⊆ E_{γb}`, so `P(E_aᶜ) ≤ C e^{−a}`. -/
theorem prob_paperBarrier_compl_le_of_tail {γ : ℝ} (hγ : 0 < γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} {K : Set (Rd d)} {C : ℝ}
    (hC : ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    {a : ℝ} (ha : 0 ≤ a) :
    P {ω | ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → γ * bandField P W t x ω - γ * γ * t ≤ a}ᶜ ≤
      ENNReal.ofReal (C * Real.exp (-a)) := by
  have hsub : MinkowskiContent.Chaos.barrier P W γ (a / γ) K ⊆
      {ω | ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → γ * bandField P W t x ω - γ * γ * t ≤ a} := by
    intro ω hω x hx t ht
    have h := hω x hx t ht
    simp only [height] at h
    have h' : γ * (bandField P W t x ω - γ * t) ≤ γ * (a / γ) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    rw [mul_div_cancel₀ a hγ.ne'] at h'
    linarith
  have h := hC (a / γ) (div_nonneg ha hγ.le)
  rw [mul_div_cancel₀ a hγ.ne'] at h
  exact (measure_mono (compl_subset_compl.2 hsub)).trans h

/-- **(10.4) barrier shift** (`eq10.4#barrier-shift`): the section-6 barrier at level `γ(a − 1)` (`V`-units,
non-strict) lies inside the height barrier `E_a(K)` (`Y^a_t(x) ≥ 1 > 0` on it). -/
theorem paperBarrier_subset_barrier {γ : ℝ} (hγ : 0 < γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (K : Set (Rd d)) (a : ℝ) :
    {ω | ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → γ * bandField P W t x ω - γ * γ * t ≤ γ * (a - 1)} ⊆
      MinkowskiContent.Chaos.barrier P W γ a K := by
  intro ω hω x hx t ht
  have h := hω x hx t ht
  have h' : bandField P W t x ω - γ * t ≤ a - 1 := by
    by_contra hlt
    push Not at hlt
    nlinarith
  simp only [height]
  linarith

/-- **(10.4)** (`eq10.4`) from any exponential tail of the barrier on `K`: `P(⋃_{a ∈ ℕ} E_a(K)) = 1`. -/
theorem measure_compl_iUnion_barrier_of_tail {γ : ℝ} (hγ : 0 < γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} {K : Set (Rd d)} {C : ℝ}
    (hC : ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤
      ENNReal.ofReal (C * Real.exp (-(γ * b)))) :
    P (⋃ a : ℕ, MinkowskiContent.Chaos.barrier P W γ a K)ᶜ = 0 := by
  refine le_antisymm ?_ zero_le
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.exp (-(γ * n)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(γ * n))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hγ))
    simpa using h1.const_mul C
  refine ge_of_tendsto' hlim fun n => ?_
  exact (measure_mono (compl_subset_compl.2
    (subset_iUnion (fun a : ℕ => MinkowskiContent.Chaos.barrier P W γ a K) n))).trans (hC n (Nat.cast_nonneg n))

set_option linter.unusedVariables false in
/-- **(10.4), conditional on GS** (`eq10.4`; the statement of BAR's corollary `ae_iUnion_barrier` in
`planning/drafts/PLAN-MK/SigsA.lean`, = MK-A's `CubeChaosFacts.barrier_ae`). -/
theorem ae_iUnion_barrier_of
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
      (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
              ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
                f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) *
              ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K) :
    P (⋃ a : ℕ, MinkowskiContent.Chaos.barrier P W γ a K)ᶜ = 0 := by
  obtain ⟨C, -, h⟩ := prob_barrier_compl_le_of hGS hγ hγd hK
  exact measure_compl_iUnion_barrier_of_tail hγ (h P W hW)

set_option linter.unusedVariables false in
/-- **All compacts at once, conditional on GS** (CHAOS's `ae_forall_compact_barrier`, for CD): a.s., every compact
`K` lies under some integer barrier. -/
theorem ae_forall_compact_barrier_of
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)}
      (hV₀ : Bornology.IsBounded V₀) {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
              ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
                f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) *
              ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∃ a : ℕ, ω ∈ MinkowskiContent.Chaos.barrier P W γ a K := by
  have h : ∀ j : ℕ, ∀ᵐ ω ∂P, ω ∈ ⋃ a : ℕ, MinkowskiContent.Chaos.barrier P W γ a (closedBall (0 : Rd d) j) :=
    fun j => ae_iUnion_barrier_of hGS hγ hγd hW (isCompact_closedBall 0 j)
  filter_upwards [ae_all_iff.2 h] with ω hω K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨j, hj⟩ := exists_nat_ge R
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hω j)
  exact ⟨a, MinkowskiContent.Chaos.barrier_mono le_rfl (hR.trans (closedBall_subset_closedBall hj)) ha⟩

end CriticalCase.Chaos
