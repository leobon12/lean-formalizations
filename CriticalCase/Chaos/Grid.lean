import CriticalCase.Chaos.Barrier
import MinkowskiContent.Coarse.Lemma31
import MinkowskiContent.Filtration.Brownian
import MinkowskiContent.Killed.Reflection
import ConformalDimension.Chaos.Deficit
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries

/-!
# CH-GRID: uniform logarithmic deficit growth (replaces DRZ (6.3)) and barrier openness (packet P-CD-CH-GRID)

Source: CD l. 880–915 ((6.3) and the first half of the proof of Lemma 6.1: "eventually `V_n(z) ≥ a₀ log n` and
`|H_n(z)| ≤ M n` at every relevant grid point", `a₀ < 1/(2γ_c)`), CD l. 1202–1207 (barrier openness). Blueprint
`blueprint/CHAOS.md` §4.4; plan `planning/PACKETS-CD.md`, packet CH-GRID (absorbs CD-C's DEF). Graph node
`cd.lem.6.1#grid-barrier` (contract `cd.lem.6.1#grid-barrier@crit-1`).

**Early start (plan rule D-6, ruling CR16).** The theorems are CONDITIONAL on BAR's plan headline
`CriticalCase.Chaos.prob_barrier_compl_le` (PACKETS-MK.md, packet BAR), copied verbatim as the `Prop`-valued binder
`hBAR`. Distinct names `…_of`; no node is closed here. Plug-in (BAR is unconditional in
`CriticalCase/Chaos/BarrierPlug.lean`): `ae_eventually_deficit_ge hW hγ hγd := ae_eventually_deficit_ge_of
prob_barrier_compl_le hW hγ hγd` (rehearsed in `planning/drafts/P-CD-CH-GRID/PlugIn.lean`).

Units: `Y`-units, `height P W γ b t x = b + γt − X_t(x)`, strict barrier `MinkowskiContent.Chaos.barrier`, `γ² = 2d`.

## Route (no DRZ; tilt, ballot bound and Hölder at each cell)
* `measure_gridEvent_le`: for a cell `cell n g = [n, n+1] × B̄(g, e^{−n})` and the event "`g` alive up to time `n` and
  `Y^b_n(g) ≤ L + cellSup n g`", `1 ≤ e^{l(L + cellSup − Y)}` with `l = γ + c`; the Cameron–Martin tilt
  `e^{γX_n(g) − dn}` (`lintegral_alive_tilt_le`, MinkowskiContent `Coarse.lintegral_mul_tilt_bandField` on a functional of
  countably many coordinates) turns the height into `b − X_s(g)` and moves the cell oscillation by at most `γ·kkC`;
  Hölder (`q` near `1`) separates the killed Brownian factor, which the reflection principle and
  `killedDens ≤ 2yz/(√(2π t) t)` bound by `C (b+1) n^{−3/2}` (`lintegral_killed_exp_le`), from `E e^{pl·cellSup}`
  (BAR's `lintegral_exp_cellSup_le`). Result: `P ≤ C e^{−dn} n^{l a₁ − 3/(2q)}`.
* `ae_eventually_not_gridBad`: union over the `≤ A e^{dn}` points of `gridN d R n`, summable for
  `(γ + c) a₁ < 3/(2q) − 1` (possible iff `a₁ < 1/(2γ)`), Borel–Cantelli.
* `ae_eventually_deficit_ge_of`: on the barrier event of `B̄(0, j+1)` (BAR), every grid point within `e^{−n}` of
  `x ∈ B̄(0, j)` is alive, so `Y^b_t(x) ≥ Y^b_n(g) − cellSup n g > a₁ log n` for `t ∈ [n, n+1]`; union over `j, b ∈ ℕ` and
  rational `a₁`.
* `ae_barrier_open_of`: growth with `a₀ = 0` on `cthickening 1 K` and compactness of `[0, T] × K`.
* `grid_barrier_of` (node `cd.lem.6.1#grid-barrier`): the headline on the box, plus the Gaussian height bound
  `|H_n(z)| < M n` of ConformalDimension's `ae_eventually_not_badSet` (`M² > 2d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField bandG cell gridN)
open MinkowskiContent.Filtration (height alive)

namespace CriticalCase.Chaos

variable {d : ℕ}

namespace Grid

/-! ## The killed density and the ballot integral -/

open MinkowskiContent.Killed in
/-- `p⁺_t(y, z) ≤ (2π t)^{−1/2} · 2yz/t` (`1 − e^{−u} ≤ u`, `heatDens ≤ (2π t)^{−1/2}`). -/
theorem killedDens_le {t : ℝ} (ht : 0 < t) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    killedDens t y z ≤ (√(2 * Real.pi * t))⁻¹ * (2 * y * z / t) := by
  rw [killedDens_eq_mul ht]
  have h1 : heatDens t (z - y) ≤ (√(2 * Real.pi * t))⁻¹ := by
    unfold heatDens
    have : Real.exp (-(z - y) ^ 2 / (2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (z - y) ^ 2 / (2 * t) := by positivity
      rw [neg_div]; linarith)
    have h0 : 0 ≤ (√(2 * Real.pi * t))⁻¹ := by positivity
    nlinarith
  have h2 : 1 - Real.exp (-(2 * y * z / t)) ≤ 2 * y * z / t := by
    have := Real.add_one_le_exp (-(2 * y * z / t)); linarith
  have h3 : 0 ≤ 1 - Real.exp (-(2 * y * z / t)) := by
    have : Real.exp (-(2 * y * z / t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 2 * y * z / t := by positivity
      linarith)
    linarith
  exact mul_le_mul h1 h2 h3 (by positivity)

/-- `∫_0^∞ z e^{−a z} dz = 1/a²` (Gamma integral at `2`), as a lower integral bound. -/
theorem lintegral_mul_exp_neg_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * Real.exp (-(a * z))) ≤ ENNReal.ofReal (1 / a ^ 2) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, mul_one] at h
  have e : ∀ z : ℝ, z ^ (1 : ℝ) * Real.exp (-(a * z)) = z * Real.exp (-(a * z)) := fun z => by
    rw [Real.rpow_one]
  simp only [e] at h
  have hval : (1 / a) ^ (2 : ℝ) = 1 / a ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow]
  rw [hval] at h
  have hint : IntegrableOn (fun z : ℝ => z * Real.exp (-(a * z))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h]; positivity
  rw [← h, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact mul_nonneg (le_of_lt hz) (Real.exp_pos _).le

section Ballot

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The ballot integral** at a fixed point (reflection principle, MinkowskiContent `Killed.setLIntegral_survSet_eq`,
F1 `Filtration.map_neg_incrPath`): for `n ≥ 1`, `b ≥ 0`, `a > 0`,
`E[1{X_s(x) ≤ b, s ≤ n} e^{−a(b − X_n(x))}] ≤ e^a (2πn)^{−1/2} (2(b+1)/n) / a²`. -/
theorem lintegral_killed_exp_le (hW : IsWhiteNoise P W) (x : Rd d) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ) n, bandField P W s x ω ≤ b}.indicator
        (fun ω => ENNReal.ofReal (Real.exp (-(a * (b - bandField P W n x ω))))) ω ∂P ≤
      ENNReal.ofReal (Real.exp a * ((√(2 * Real.pi * n))⁻¹ * (2 * (b + 1) / n)) * (1 / a ^ 2)) := by
  set w : Ω → C(ℝ≥0, ℝ) := fun ω => -MinkowskiContent.Filtration.incrPath P W 0 x ω with hwdef
  have hw : Measurable w := MinkowskiContent.Filtration.measurable_neg_incrPath 0 x
  have hlaw : P.map w = BouRabeeGwynne.realWienerLaw := MinkowskiContent.Filtration.map_neg_incrPath hW le_rfl x
  have hpath : ∀ ω (u : ℝ≥0), w ω u = -bandField P W u x ω := fun ω u => by
    simp [hwdef, ConformalDimension.Chaos.bandField_of_nonpos (le_refl (0 : ℝ))]
  set T : ℝ≥0 := (n : ℝ≥0) with hT
  have hTpos : 0 < T := by rw [hT]; exact_mod_cast hn
  have hTn : ((T : ℝ≥0) : ℝ) = n := by rw [hT]; simp
  set S := MinkowskiContent.Killed.survSet (b + 1) 0 T with hS
  have hSm : MeasurableSet S := MinkowskiContent.Killed.measurableSet_survSet _ _ _
  set g : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp a) *
    ENNReal.ofReal (Real.exp (-(a * ((b + 1) + v T)))) with hgdef
  have hg : Measurable g := measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_const.add (continuous_eval_const T).measurable)).neg))
  -- step 1: pointwise domination by the survival functional of `w`
  have h1 : ∀ ω, {ω | ∀ s ∈ Icc (0 : ℝ) n, bandField P W s x ω ≤ b}.indicator
      (fun ω => ENNReal.ofReal (Real.exp (-(a * (b - bandField P W n x ω))))) ω ≤
      (w ⁻¹' S).indicator (fun ω => g (w ω)) ω := by
    intro ω
    by_cases hω : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ) n, bandField P W s x ω ≤ b}
    · have hmem : ω ∈ w ⁻¹' S := by
        intro u hu
        have hu' : (u : ℝ) ∈ Icc (0 : ℝ) n := ⟨u.2, by rw [← hTn]; exact_mod_cast hu⟩
        have := hω u hu'
        rw [hpath]
        linarith
      rw [indicator_of_mem hω, indicator_of_mem hmem, hgdef]
      simp only
      rw [hpath, hTn, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact le_of_eq (congrArg ENNReal.ofReal (congrArg Real.exp (by ring)))
    · rw [indicator_of_notMem hω]; exact zero_le
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator (hw hSm), ← setLIntegral_map hSm hg hw, hlaw]
  simp only [hgdef]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hK := MinkowskiContent.Killed.setLIntegral_survSet_eq (y := b + 1) (by linarith) hTpos
    (f := fun z => ENNReal.ofReal (Real.exp (-(a * z))))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))
  rw [show (∫⁻ v in S, ENNReal.ofReal (Real.exp (-(a * (b + 1 + v T)))) ∂BouRabeeGwynne.realWienerLaw) =
    ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (-(a * z))) *
      ENNReal.ofReal (MinkowskiContent.Killed.killedDens T (b + 1) z) from hK]
  -- step 3: the killed density bound and the Gamma integral
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * z))) *
      ENNReal.ofReal (MinkowskiContent.Killed.killedDens T (b + 1) z) ≤
      ENNReal.ofReal ((√(2 * Real.pi * n))⁻¹ * (2 * (b + 1) / n)) *
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * Real.exp (-(a * z))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 ≤ z := le_of_lt hz
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk := killedDens_le (t := T) (by rw [hTn]; exact hnpos) (y := b + 1) (by linarith) hz0
    rw [hTn] at hk
    have he := (Real.exp_pos (-(a * z))).le
    calc Real.exp (-(a * z)) * MinkowskiContent.Killed.killedDens T (b + 1) z
        ≤ Real.exp (-(a * z)) * ((√(2 * Real.pi * n))⁻¹ * (2 * (b + 1) * z / n)) :=
          mul_le_mul_of_nonneg_left hk he
      _ = (√(2 * Real.pi * n))⁻¹ * (2 * (b + 1) / n) * (z * Real.exp (-(a * z))) := by ring
  calc ENNReal.ofReal (Real.exp a) * ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * z))) *
        ENNReal.ofReal (MinkowskiContent.Killed.killedDens T (b + 1) z)
      ≤ ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal ((√(2 * Real.pi * n))⁻¹ * (2 * (b + 1) / n)) *
          ENNReal.ofReal (1 / a ^ 2)) := by
        gcongr
        exact h3.trans (mul_le_mul_right (lintegral_mul_exp_neg_le ha) _)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end Ballot

/-! ## The tilt of the killed cell functional -/

/-- A countable dense subset of any subset of a separable pseudometrizable space. -/
theorem exists_countable_dense_in {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] (s : Set X) : ∃ t, t ⊆ s ∧ t.Countable ∧ s ⊆ closure t :=
  (TopologicalSpace.IsSeparable.of_separableSpace s).exists_countable_dense_subset

/-- The kernel constant of `0 ≤ 1 − k(x) ≤ C min(‖x‖², 1)` (MinkowskiContent `Field.exists_one_sub_kk_le`). -/
def kkConst (d : ℕ) : ℝ := Classical.choose (MinkowskiContent.Field.exists_one_sub_kk_le (d := d))

theorem kkConst_nonneg : 0 ≤ kkConst d :=
  (Classical.choose_spec (MinkowskiContent.Field.exists_one_sub_kk_le (d := d))).1

/-- `|G_n(y − g) − n| ≤ kkConst d` for `‖y − g‖ ≤ e^{−n}` (MinkowskiContent `Coarse.bandG_sub_self_mem`). -/
theorem abs_bandG_sub_le {t : ℝ} (ht : 0 ≤ t) {v : Rd d} (hv : ‖v‖ ≤ Real.exp (-t)) :
    |bandG t v - t| ≤ kkConst d := by
  have hC := (Classical.choose_spec (MinkowskiContent.Field.exists_one_sub_kk_le (d := d))).2
  set u : Rd d := Real.exp t • v with hu
  have hvu : v = Real.exp (-t) • u := by
    rw [hu, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hu1 : ‖u‖ ≤ 1 := by
    rw [hu, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp t * ‖v‖ ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  obtain ⟨h1, h2⟩ := MinkowskiContent.Coarse.bandG_sub_self_mem kkConst_nonneg hC ht u
  rw [← hvu] at h1 h2
  have : kkConst d * ‖u‖ ≤ kkConst d := mul_le_of_le_one_right kkConst_nonneg hu1
  rw [abs_le]; constructor <;> linarith

section Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The cell supremum is attained and is at most the supremum over any dense subset of the cell. -/
theorem ofReal_exp_cellSup_le {l : ℝ} (hl : 0 ≤ l) (n : ℕ) (g : Rd d) {S : Set (ℝ × Rd d)}
    (hS : cell n g ⊆ closure S) (ω : Ω) :
    ENNReal.ofReal (Real.exp (l * cellSup P W n g ω)) ≤
      ⨆ p ∈ S, ENNReal.ofReal (Real.exp (l * |bandField P W p.1 p.2 ω - bandField P W n g ω|)) := by
  set h : ℝ × Rd d → ℝ := fun p => |bandField P W p.1 p.2 ω - bandField P W n g ω| with hhdef
  have hc : Continuous h := continuous_abs.comp
    ((MinkowskiContent.Field.continuous_bandField ω).sub continuous_const)
  obtain ⟨p₀, hp₀, hmax⟩ := (ConformalDimension.Chaos.isCompact_cell n g).exists_isMaxOn
    ⟨_, ConformalDimension.Chaos.mem_cell_self n g⟩ hc.continuousOn
  have heq : cellSup P W n g ω ≤ h p₀ := by
    have : Nonempty (cell n g) := ⟨⟨_, ConformalDimension.Chaos.mem_cell_self n g⟩⟩
    exact ciSup_le fun p => hmax p.2
  set M := ⨆ p ∈ S, ENNReal.ofReal (Real.exp (l * h p)) with hM
  have hφ : Continuous fun p => ENNReal.ofReal (Real.exp (l * h p)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hc))
  have hcl : closure S ⊆ {p | ENNReal.ofReal (Real.exp (l * h p)) ≤ M} :=
    closure_minimal (fun p hp => le_iSup₂ (f := fun p (_ : p ∈ S) => ENNReal.ofReal (Real.exp (l * h p))) p hp)
      (isClosed_le hφ continuous_const)
  calc ENNReal.ofReal (Real.exp (l * cellSup P W n g ω)) ≤ ENNReal.ofReal (Real.exp (l * h p₀)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left heq hl))
    _ ≤ M := hcl (hS hp₀)

/-- **The Gaussian tilt of the killed cell functional** (Cameron–Martin `e^{γX_n(g) − dn}`, MinkowskiContent
`Coarse.lintegral_mul_tilt_bandField`, applied to a functional of countably many coordinates): at `γ² = 2d`, the height
`b + γs − X_s(g)` becomes `b − X_s(g)` and the cell oscillation moves by at most `γ · kkConst d`:
`E[1{alive} e^{−lY_n(g)} e^{l·cellSup}] ≤ e^{−γb − dn} E[1{X_s(g) ≤ b, s ≤ n} e^{(γ−l)(b − X_n(g))} e^{l(cellSup + γ kkConst)}]`. -/
theorem lintegral_alive_tilt_le (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : γ ^ 2 = 2 * d) (b : ℝ)
    (n : ℕ) (g : Rd d) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ ω in alive P W γ b n g, ENNReal.ofReal (Real.exp (-(l * height P W γ b n g ω))) *
        ENNReal.ofReal (Real.exp (l * cellSup P W n g ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (-(γ * b) - d * n)) *
        ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ) n, bandField P W s g ω ≤ b}.indicator (fun ω =>
          ENNReal.ofReal (Real.exp ((γ - l) * (b - bandField P W n g ω))) *
            ENNReal.ofReal (Real.exp (l * (cellSup P W n g ω + γ * kkConst d)))) ω ∂P := by
  obtain ⟨S₁, hS₁s, hS₁c, hS₁d⟩ := exists_countable_dense_in (Icc (0 : ℝ) n)
  obtain ⟨S₂, hS₂s, hS₂c, hS₂d⟩ := exists_countable_dense_in (cell n g)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set f : ℝ → ℝ := fun y => Real.exp ((γ - l) * y - γ * b - d * n) with hfdef
  set A : Set (ℝ × Rd d → ℝ) := {F | ∀ s ∈ S₁, F (s, g) ≤ b + γ * s} with hAdef
  set Φ : (ℝ × Rd d → ℝ) → ℝ≥0∞ := fun F => A.indicator
    (fun F => ENNReal.ofReal (f (b + γ * n - F (n, g))) *
      ⨆ p ∈ S₂, ENNReal.ofReal (Real.exp (l * |F p - F (n, g)|))) F with hΦdef
  have hA : MeasurableSet A := by
    have e : A = ⋂ s ∈ S₁, {F : ℝ × Rd d → ℝ | F (s, g) ≤ b + γ * s} := by ext F; simp [hAdef]
    rw [e]
    exact MeasurableSet.biInter hS₁c fun s _ => measurableSet_le (measurable_pi_apply _) measurable_const
  have hΦ : Measurable Φ := by
    refine Measurable.indicator ?_ hA
    refine (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((measurable_const.mul
      (measurable_const.sub (measurable_pi_apply _))).sub measurable_const |>.sub measurable_const)))).mul ?_
    refine Measurable.biSup S₂ hS₂c fun p _ => ?_
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_pi_apply p).sub (measurable_pi_apply ((n : ℝ), g))).abs))
  -- step 1: domination on the survival event
  have h1 : ∫⁻ ω in alive P W γ b n g, ENNReal.ofReal (Real.exp (-(l * height P W γ b n g ω))) *
        ENNReal.ofReal (Real.exp (l * cellSup P W n g ω)) ∂P ≤
      ∫⁻ ω, Φ (fun p => bandField P W p.1 p.2 ω) *
        ENNReal.ofReal (Real.exp (γ * bandField P W n g ω - γ ^ 2 * n / 2)) ∂P := by
    rw [← lintegral_indicator (MinkowskiContent.Filtration.measurableSet_alive γ b hn0 g)]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ alive P W γ b n g
    · rw [indicator_of_mem hω]
      have hmem : (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω) ∈ A := by
        intro s hs
        have := hω s (hS₁s hs)
        simp only [height] at this
        show bandField P W s g ω ≤ b + γ * s
        linarith
      simp only [hΦdef, indicator_of_mem hmem]
      have halg : Real.exp (-(l * height P W γ b n g ω)) =
          f (b + γ * n - bandField P W n g ω) *
            Real.exp (γ * bandField P W n g ω - γ ^ 2 * n / 2) := by
        rw [hfdef]
        simp only [height]
        rw [← Real.exp_add]
        congr 1
        linear_combination (-(n : ℝ) / 2) * hγd
      rw [halg, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_right_comm]
      exact mul_le_mul' (mul_le_mul' le_rfl (ofReal_exp_cellSup_le hl n g hS₂d ω)) le_rfl
    · rw [indicator_of_notMem hω]; exact zero_le
  refine h1.trans ?_
  -- step 2: the Cameron–Martin tilt
  rw [MinkowskiContent.Coarse.lintegral_mul_tilt_bandField hW hn0 g γ hΦ, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  -- step 3: evaluate the shifted functional
  refine lintegral_mono fun ω => ?_
  by_cases hω : (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω + γ * bandG (min p.1 n) (p.2 - g)) ∈ A
  · have hall : ∀ s ∈ Icc (0 : ℝ) n, bandField P W s g ω ≤ b := by
      have hS : ∀ s ∈ S₁, bandField P W s g ω ≤ b := by
        intro s hs
        have h := hω s hs
        have hs' := hS₁s hs
        simp only [sub_self, min_eq_left hs'.2, ConformalDimension.Chaos.bandG_self hs'.1] at h
        linarith
      exact fun s hs => closure_minimal (s := S₁) (t := {u | bandField P W u g ω ≤ b}) hS
        (isClosed_le (MinkowskiContent.Filtration.continuous_bandField_time P W g ω) continuous_const) (hS₁d hs)
    rw [hΦdef]
    simp only [indicator_of_mem hω, indicator_of_mem (show ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ) n,
      bandField P W s g ω ≤ b} from hall)]
    simp only [sub_self, min_self, ConformalDimension.Chaos.bandG_self hn0]
    have e : f (b + γ * n - (bandField P W n g ω + γ * n)) =
        Real.exp (-(γ * b) - d * n) * Real.exp ((γ - l) * (b - bandField P W n g ω)) := by
      rw [hfdef, ← Real.exp_add]; ring_nf
    rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (iSup₂_le fun p hp => ?_))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl))
    have hpc := hS₂s hp
    have hp1 : min p.1 (n : ℝ) = n := min_eq_right hpc.1.1
    have hpn : ‖p.2 - g‖ ≤ Real.exp (-(n : ℝ)) := by
      have := hpc.2; rwa [mem_closedBall, dist_eq_norm] at this
    rw [hp1]
    have hG := abs_bandG_sub_le hn0 hpn
    have hcs := le_cellSup (P := P) (W := W) hpc ω
    have e2 : bandField P W p.1 p.2 ω + γ * bandG n (p.2 - g) - (bandField P W n g ω + γ * n) =
        (bandField P W p.1 p.2 ω - bandField P W n g ω) + γ * (bandG n (p.2 - g) - n) := by ring
    rw [e2]
    calc |(bandField P W p.1 p.2 ω - bandField P W n g ω) + γ * (bandG n (p.2 - g) - n)|
        ≤ |bandField P W p.1 p.2 ω - bandField P W n g ω| + |γ * (bandG n (p.2 - g) - n)| := abs_add_le _ _
      _ ≤ cellSup P W n g ω + γ * kkConst d := by
        rw [abs_mul, abs_of_nonneg hγ]
        exact add_le_add hcs (mul_le_mul_of_nonneg_left hG hγ)
  · simp only [hΦdef, indicator_of_notMem hω]
    exact zero_le

end Tilt

/-! ## One cell: exponential Markov, tilt, Hölder, ballot -/

section Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The closed path event `{X_s(g) ≤ b for all s ∈ [0, n]}` is measurable (countable dense times, continuity). -/
theorem measurableSet_pathLe (b t : ℝ) (g : Rd d) :
    MeasurableSet {ω : Ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s g ω ≤ b} := by
  obtain ⟨S, hSs, hSc, hSd⟩ := exists_countable_dense_in (Icc (0 : ℝ) t)
  have e : {ω : Ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s g ω ≤ b} =
      ⋂ s ∈ S, {ω | bandField P W s g ω ≤ b} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h s hs => h s (hSs hs), fun h s hs => ?_⟩
    exact closure_minimal (s := S) (t := {u | bandField P W u g ω ≤ b}) h
      (isClosed_le (MinkowskiContent.Filtration.continuous_bandField_time P W g ω) continuous_const) (hSd hs)
  rw [e]
  exact MeasurableSet.biInter hSc fun s _ =>
    measurableSet_le (MinkowskiContent.Field.measurable_bandField s g) measurable_const

/-- The level-`n` grid event at `g` with margin `L`: `g` alive up to time `n` and `Y^b_n(g) ≤ L + cellSup n g`. -/
def gridEvent (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b L : ℝ) (n : ℕ) (g : Rd d) : Set Ω :=
  alive P W γ b n g ∩ {ω | height P W γ b n g ω ≤ L + cellSup P W n g ω}

/-- The ballot constant `e^{a} (2πn)^{−1/2} (2(b+1)/n) / a²` of `lintegral_killed_exp_le`. -/
def ballotC (a b : ℝ) (n : ℕ) : ℝ := Real.exp a * ((√(2 * Real.pi * n))⁻¹ * (2 * (b + 1) / n)) * (1 / a ^ 2)

/-- **One cell** (CHAOS §4.4 route, CH-BAR step 3 with margin `L`): with `l = γ + c` and conjugate exponents
`q, p`, `P(gridEvent) ≤ e^{lL} e^{−γb − dn} (ballotC (qc) b n)^{1/q} (e^{plγ kkConst} cellExpConst d (pl))^{1/p}`. -/
theorem measure_gridEvent_le (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {b : ℝ}
    (hb : 0 ≤ b) {n : ℕ} (hn : 0 < n) (g : Rd d) {c : ℝ} (hc : 0 < c) {q p : ℝ} (hqp : q.HolderConjugate p)
    (L : ℝ) :
    P (gridEvent P W γ b L n g) ≤
      ENNReal.ofReal (Real.exp ((γ + c) * L)) * ENNReal.ofReal (Real.exp (-(γ * b) - d * n)) *
        (ENNReal.ofReal (ballotC (q * c) b n) ^ (1 / q) *
          ENNReal.ofReal (Real.exp (p * (γ + c) * (γ * kkConst d)) * cellExpConst d (p * (γ + c))) ^ (1 / p)) := by
  have hq0 : 0 < q := hqp.pos
  have hp0 : 0 < p := hqp.symm.pos
  set l := γ + c with hldef
  have hl : 0 ≤ l := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set A := alive P W γ b n g with hAdef
  have hAm : MeasurableSet A := MinkowskiContent.Filtration.measurableSet_alive γ b hn0 g
  set F : Ω → ℝ≥0∞ := A.indicator fun ω => ENNReal.ofReal (Real.exp (l * L)) *
    (ENNReal.ofReal (Real.exp (-(l * height P W γ b n g ω))) *
      ENNReal.ofReal (Real.exp (l * cellSup P W n g ω))) with hFdef
  have hFm : Measurable F := by
    have h1 : Measurable fun ω => ENNReal.ofReal (Real.exp (-(l * height P W γ b n g ω))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (MinkowskiContent.Filtration.measurable_height γ b n g)).neg)
    have h2 : Measurable fun ω => ENNReal.ofReal (Real.exp (l * cellSup P W n g ω)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_cellSup n g)))
    exact Measurable.indicator (measurable_const.mul (h1.mul h2)) hAm
  -- (a) exponential Markov
  have hsub : gridEvent P W γ b L n g ⊆ {ω | 1 ≤ F ω} := by
    rintro ω ⟨hωA, hle⟩
    simp only [mem_ofPred_eq] at hle
    show 1 ≤ F ω
    rw [hFdef, indicator_of_mem hωA, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    rw [← ENNReal.ofReal_one, ← Real.exp_zero]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left hle hl]
  have ha : P (gridEvent P W γ b L n g) ≤ ENNReal.ofReal (Real.exp (l * L)) *
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(l * height P W γ b n g ω))) *
        ENNReal.ofReal (Real.exp (l * cellSup P W n g ω)) ∂P := by
    calc P (gridEvent P W γ b L n g) ≤ P {ω | 1 ≤ F ω} := measure_mono hsub
      _ = 1 * P {ω | 1 ≤ F ω} := (one_mul _).symm
      _ ≤ ∫⁻ ω, F ω ∂P := mul_meas_ge_le_lintegral hFm 1
      _ = _ := by rw [hFdef, lintegral_indicator hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- (b) the tilt
  have hb' := lintegral_alive_tilt_le hW hγ.le hγd b n g hl
  -- (c) Hölder
  set B := {ω : Ω | ∀ s ∈ Icc (0 : ℝ) n, bandField P W s g ω ≤ b} with hBdef
  have hBm : MeasurableSet B := measurableSet_pathLe b n g
  set u : Ω → ℝ≥0∞ := B.indicator fun ω => ENNReal.ofReal (Real.exp ((γ - l) * (b - bandField P W n g ω)))
    with hudef
  set v : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (l * (cellSup P W n g ω + γ * kkConst d))) with hvdef
  have hum : Measurable u := Measurable.indicator (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_const.sub (MinkowskiContent.Field.measurable_bandField _ _))))) hBm
  have hvm : Measurable v := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul ((measurable_cellSup n g).add measurable_const)))
  have huv : (fun ω => B.indicator (fun ω =>
      ENNReal.ofReal (Real.exp ((γ - l) * (b - bandField P W n g ω))) *
        ENNReal.ofReal (Real.exp (l * (cellSup P W n g ω + γ * kkConst d)))) ω) = fun ω => (u * v) ω := by
    funext ω
    by_cases hω : ω ∈ B
    · simp [hudef, hvdef, indicator_of_mem hω]
    · simp [hudef, hvdef, indicator_of_notMem hω]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hqp hum.aemeasurable hvm.aemeasurable
  -- the `u`-factor: the ballot integral at `a = qc`
  have hu : ∫⁻ ω, u ω ^ q ∂P ≤ ENNReal.ofReal (ballotC (q * c) b n) := by
    have e : (fun ω => u ω ^ q) = B.indicator fun ω =>
        ENNReal.ofReal (Real.exp (-((q * c) * (b - bandField P W n g ω)))) := by
      funext ω
      by_cases hω : ω ∈ B
      · rw [hudef, indicator_of_mem hω, indicator_of_mem hω,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le, ← Real.exp_mul]
        congr 2; rw [hldef]; ring
      · rw [hudef, indicator_of_notMem hω, indicator_of_notMem hω, ENNReal.zero_rpow_of_pos hq0]
    rw [e]
    exact lintegral_killed_exp_le hW g hn hb (by positivity)
  -- the `v`-factor: BAR's exponential moments of the cell oscillation
  have hv : ∫⁻ ω, v ω ^ p ∂P ≤
      ENNReal.ofReal (Real.exp (p * l * (γ * kkConst d)) * cellExpConst d (p * l)) := by
    have e : (fun ω => v ω ^ p) = fun ω => ENNReal.ofReal (Real.exp (p * l * (γ * kkConst d))) *
        ENNReal.ofReal (Real.exp ((p * l) * cellSup P W n g ω)) := by
      funext ω
      rw [hvdef, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0.le, ← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' le_rfl (lintegral_exp_cellSup_le hW (by positivity) n g)
  calc P (gridEvent P W γ b L n g)
      ≤ ENNReal.ofReal (Real.exp (l * L)) * (ENNReal.ofReal (Real.exp (-(γ * b) - d * n)) *
          ∫⁻ ω, (u * v) ω ∂P) := by
        refine ha.trans (mul_le_mul' le_rfl (hb'.trans (le_of_eq ?_)))
        rw [huv]
    _ ≤ ENNReal.ofReal (Real.exp (l * L)) * (ENNReal.ofReal (Real.exp (-(γ * b) - d * n)) *
          ((∫⁻ ω, u ω ^ q ∂P) ^ (1 / q) * (∫⁻ ω, v ω ^ p ∂P) ^ (1 / p))) := by
        gcongr
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr

end Cell

/-! ## The grid union bound and Borel–Cantelli -/

/-- `ballotC a b n = K · n^{−3/2}` with `K = e^a · 2(b+1) / (√(2π) a²)`. -/
theorem ballotC_eq (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    ballotC a b n = Real.exp a * (2 * (b + 1)) / (√(2 * Real.pi) * a ^ 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = n * √(n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one, Real.sqrt_eq_rpow]
  rw [Real.rpow_neg hn'.le, h32, ballotC, Real.sqrt_mul (by positivity)]
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hs2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp

section Sum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The level-`n` bad event on `gridN d R n`: some grid point carries the grid event with margin `a₁ log n`. -/
def gridBad (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b a₁ R : ℝ) (n : ℕ) : Set Ω :=
  ⋃ g ∈ gridN d R n, gridEvent P W γ b (a₁ * Real.log n) n g

/-- **The union bound at level `n ≥ 1`**: `P(gridBad) ≤ K₃ n^{(γ+c)a₁ − 3/(2q)} · K₂` with constants independent of `n`. -/
theorem measure_gridBad_le [NeZero d] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {b : ℝ}
    (hb : 0 ≤ b) {R : ℝ} (hR : 0 ≤ R) (a₁ : ℝ) {c : ℝ} (hc : 0 < c) {q p : ℝ} (hqp : q.HolderConjugate p)
    {n : ℕ} (hn : 0 < n) :
    P (gridBad P W γ b a₁ R n) ≤
      ENNReal.ofReal ((2 * R * √(d : ℝ) + 1) ^ d * Real.exp (-(γ * b)) *
          (Real.exp (q * c) * (2 * (b + 1)) / (√(2 * Real.pi) * (q * c) ^ 2)) ^ (1 / q) *
          (n : ℝ) ^ ((γ + c) * a₁ - 3 / 2 * (1 / q))) *
        ENNReal.ofReal (Real.exp (p * (γ + c) * (γ * kkConst d)) * cellExpConst d (p * (γ + c))) ^ (1 / p) := by
  have hq0 : 0 < q := hqp.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K₂ := ENNReal.ofReal (Real.exp (p * (γ + c) * (γ * kkConst d)) * cellExpConst d (p * (γ + c))) ^ (1 / p)
  set K₁ := Real.exp (q * c) * (2 * (b + 1)) / (√(2 * Real.pi) * (q * c) ^ 2) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set Bnd := ENNReal.ofReal (Real.exp ((γ + c) * (a₁ * Real.log n))) *
      ENNReal.ofReal (Real.exp (-(γ * b) - d * n)) * (ENNReal.ofReal (ballotC (q * c) b n) ^ (1 / q) * K₂)
    with hBnd
  have h1 : P (gridBad P W γ b a₁ R n) ≤ ((gridN d R n).card : ℝ≥0∞) * Bnd := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ g ∈ gridN d R n, P (gridEvent P W γ b (a₁ * Real.log n) n g) ≤ ∑ _g ∈ gridN d R n, Bnd :=
          Finset.sum_le_sum fun g _ => measure_gridEvent_le hW hγ hγd hb hn g hc hqp _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ((gridN d R n).card : ℝ≥0∞) * Bnd = (((gridN d R n).card : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp ((γ + c) * (a₁ * Real.log n))) *
      ENNReal.ofReal (Real.exp (-(γ * b) - d * n)) * ENNReal.ofReal (ballotC (q * c) b n) ^ (1 / q)) * K₂ := by
    rw [hBnd]; ring
  refine h1.trans ?_
  rw [h2]
  refine mul_le_mul_left ?_ K₂
  -- real comparison
  have hbal : ballotC (q * c) b n = K₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := ballotC_eq _ _ hn
  have hbal0 : 0 ≤ ballotC (q * c) b n := by rw [hbal]; positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hbal0 (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard := ConformalDimension.Chaos.card_gridN_le (d := d) hR n
  have hpow : Real.exp ((γ + c) * (a₁ * Real.log n)) = (n : ℝ) ^ ((γ + c) * a₁) := by
    rw [Real.rpow_def_of_pos hn']; congr 1; ring
  have hball : ballotC (q * c) b n ^ (1 / q) = K₁ ^ (1 / q) * (n : ℝ) ^ (-(3 / 2 : ℝ) * (1 / q)) := by
    rw [hbal, Real.mul_rpow hK₁0 (by positivity), ← Real.rpow_mul hn'.le]
  have hsplit : (n : ℝ) ^ ((γ + c) * a₁ - 3 / 2 * (1 / q)) =
      (n : ℝ) ^ ((γ + c) * a₁) * (n : ℝ) ^ (-(3 / 2 : ℝ) * (1 / q)) := by
    rw [← Real.rpow_add hn']; congr 1; ring
  rw [hpow, hball, hsplit]
  have hexp : Real.exp (-(γ * b) - d * n) = Real.exp (-(γ * b)) * (Real.exp (d * n))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [hexp]
  have he : 0 < Real.exp (d * n) := Real.exp_pos _
  have hX : 0 ≤ Real.exp (-(γ * b)) * (Real.exp (d * n))⁻¹ * (n : ℝ) ^ ((γ + c) * a₁) *
      (K₁ ^ (1 / q) * (n : ℝ) ^ (-(3 / 2 : ℝ) * (1 / q))) := by positivity
  calc ((gridN d R n).card : ℝ) * (n : ℝ) ^ ((γ + c) * a₁) *
        (Real.exp (-(γ * b)) * (Real.exp (d * n))⁻¹) * (K₁ ^ (1 / q) * (n : ℝ) ^ (-(3 / 2 : ℝ) * (1 / q)))
      = ((gridN d R n).card : ℝ) * (Real.exp (-(γ * b)) * (Real.exp (d * n))⁻¹ * (n : ℝ) ^ ((γ + c) * a₁) *
          (K₁ ^ (1 / q) * (n : ℝ) ^ (-(3 / 2 : ℝ) * (1 / q)))) := by ring
    _ ≤ (2 * R * √(d : ℝ) + 1) ^ d * Real.exp (d * n) * (Real.exp (-(γ * b)) * (Real.exp (d * n))⁻¹ *
          (n : ℝ) ^ ((γ + c) * a₁) * (K₁ ^ (1 / q) * (n : ℝ) ^ (-(3 / 2 : ℝ) * (1 / q)))) :=
        mul_le_mul_of_nonneg_right hcard hX
    _ = _ := by field_simp

/-- **Borel–Cantelli** (CHAOS §4.4): for `0 ≤ a₁ < 1/(2γ)`, a.s. the bad grid events occur only finitely often. The
exponents: `ε = 1/2 − γa₁`, `c = ε/(2(a₁+1))`, `q = 3/(3 − ε)`, `p = 3/ε`, so `(γ+c)a₁ − 3/(2q) < −1`. -/
theorem ae_eventually_not_gridBad [NeZero d] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {b : ℝ} (hb : 0 ≤ b) {R : ℝ} (hR : 0 ≤ R) {a₁ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁' : a₁ < 1 / (2 * γ)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ gridBad P W γ b a₁ R (k + 1) := by
  set ε := 1 / 2 - γ * a₁ with hε
  have hε0 : 0 < ε := by
    have : γ * a₁ < γ * (1 / (2 * γ)) := mul_lt_mul_of_pos_left ha₁' hγ
    rw [show γ * (1 / (2 * γ)) = 1 / 2 by field_simp] at this
    linarith
  have hε1 : ε ≤ 1 / 2 := by have := mul_nonneg hγ.le ha₁; linarith
  set c := ε / (2 * (a₁ + 1)) with hcdef
  have hc : 0 < c := by positivity
  set q := 3 / (3 - ε) with hqdef
  set p := 3 / ε with hpdef
  have hqp : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [hqdef, lt_div_iff₀ (by linarith)]; linarith
    · rw [hqdef, hpdef, inv_div, inv_div]; field_simp; ring
  set κ := (γ + c) * a₁ - 3 / 2 * (1 / q) with hκ
  have hκ1 : κ < -1 := by
    have hca : c * a₁ < ε / 2 := by
      rw [hcdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h3q : 3 / 2 * (1 / q) = (3 - ε) / 2 := by rw [hqdef]; field_simp
    rw [hκ, h3q]
    nlinarith
  set K₃ : ℝ := (2 * R * √(d : ℝ) + 1) ^ d * Real.exp (-(γ * b)) *
    (Real.exp (q * c) * (2 * (b + 1)) / (√(2 * Real.pi) * (q * c) ^ 2)) ^ (1 / q) with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  set K₂ := ENNReal.ofReal (Real.exp (p * (γ + c) * (γ * kkConst d)) * cellExpConst d (p * (γ + c))) ^ (1 / p)
  have hK₂ : K₂ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hsum : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ κ :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hκ1)
  refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k =>
    measure_gridBad_le hW hγ hγd hb hR a₁ hc hqp (Nat.succ_pos k)))
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_ne_top ?_ hK₂
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left K₃)]
  exact ENNReal.ofReal_ne_top

end Sum

end Grid


/-! ## The headline and its corollaries (conditional on BAR's headline `hBAR`, plan rule D-6)

The hypothesis `hBAR` of every `…_of` theorem below is BAR's plan headline `CriticalCase.Chaos.prob_barrier_compl_le`
(PACKETS-MK.md, packet BAR), copied verbatim as a `Prop`-valued binder. -/

namespace Grid

set_option linter.unusedVariables false in
/-- All compacts under an integer barrier, from BAR's headline (the proof of BAR's `ae_forall_compact_barrier_of`,
with the tail supplied by `hBAR`). -/
theorem ae_forall_compact_barrier_of_bar
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∃ a : ℕ, ω ∈ MinkowskiContent.Chaos.barrier P W γ a K := by
  have h : ∀ j : ℕ, ∀ᵐ ω ∂P, ω ∈ ⋃ a : ℕ, MinkowskiContent.Chaos.barrier P W γ a (closedBall (0 : Rd d) j) := by
    intro j
    obtain ⟨C, -, hC⟩ := hBAR hγ hγd (isCompact_closedBall (0 : Rd d) j)
    exact measure_compl_iUnion_barrier_of_tail hγ (hC P W hW)
  filter_upwards [ae_all_iff.2 h] with ω hω K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨j, hj⟩ := exists_nat_ge R
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hω j)
  exact ⟨a, MinkowskiContent.Chaos.barrier_mono le_rfl (hR.trans (closedBall_subset_closedBall hj)) ha⟩

theorem mem_box_of_mem_closedBall {R : ℝ} {x : Rd d} (hx : x ∈ closedBall (0 : Rd d) R) :
    x ∈ HigherDimLFPP.Osc.box 0 R := fun i => by
  have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  simp only [PiLp.zero_apply, sub_zero]
  exact h2.trans h1

end Grid

open Grid in
set_option linter.unusedVariables false in
/-- **CH-GRID headline, conditional on BAR** (CD l. 880–915, CHAOS §4.4: uniform logarithmic deficit growth, the
replacement of DRZ (6.3)): a.s., for every compact `K` and every `a₀ < 1/(2γ)`, eventually in `t`,
`a₀ log t ≤ γt − X_t(x)` for all `x ∈ K`. The statement of `CriticalCase.Chaos.ae_eventually_deficit_ge`
(PACKETS-CD.md, packet CH-GRID; `planning/drafts/PLAN-CD/ProbeC.lean`) under BAR's headline `hBAR`, for white-noise spaces
`Ω : Type` (the universe of BAR's headline and of both frozen anchors; see the report, GCR-GRID-1). -/
theorem ae_eventually_deficit_ge_of [NeZero d]
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ a₀ : ℝ, a₀ < 1 / (2 * γ) →
      ∀ᶠ t in atTop, ∀ x ∈ K, a₀ * Real.log t ≤ γ * t - ConformalDimension.Chaos.bandField P W t x ω := by
  have hgrid : ∀ᵐ ω ∂P, ∀ (j b : ℕ) (a₁ : ℚ), 0 < (a₁ : ℝ) → (a₁ : ℝ) < 1 / (2 * γ) →
      ∀ᶠ k in atTop, ω ∉ gridBad P W γ b a₁ j (k + 1) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun b => ae_all_iff.2 fun a₁ => ?_
    by_cases h : 0 < (a₁ : ℝ) ∧ (a₁ : ℝ) < 1 / (2 * γ)
    · filter_upwards [ae_eventually_not_gridBad hW hγ hγd (Nat.cast_nonneg b) (Nat.cast_nonneg j) h.1.le h.2]
        with ω hω using fun _ _ => hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hgrid, ae_forall_compact_barrier_of_bar hBAR hγ hγd hW] with ω hω hbar K hK a₀ ha₀
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨j, hj⟩ := exists_nat_ge R
  have hKj : K ⊆ closedBall (0 : Rd d) j := hR.trans (closedBall_subset_closedBall hj)
  obtain ⟨b, hb⟩ := hbar (closedBall (0 : Rd d) (j + 1)) (isCompact_closedBall _ _)
  have hpos : 0 < 1 / (2 * γ) := by positivity
  obtain ⟨a₁, ha₁l, ha₁r⟩ := exists_rat_btwn (max_lt ha₀ hpos)
  have ha₁0 : 0 < (a₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha₁l
  set a₀' := max a₀ 0 with ha₀'
  have hgap : 0 < (a₁ : ℝ) - a₀' := by linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hω j b a₁ ha₁0 ha₁r)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (((a₁ : ℝ) * Real.log 2 + b) / ((a₁ : ℝ) - a₀'))
  filter_upwards [eventually_ge_atTop ((k₀ : ℝ) + 1), hlog] with t ht htl x hx
  have ht1 : (1 : ℝ) ≤ t := le_trans (by linarith [(Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]) ht
  have ht0 : (0 : ℝ) ≤ t := by linarith
  set n : ℕ := ⌊t⌋₊ with hn
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht0
  have htn : t < n + 1 := Nat.lt_floor_add_one t
  have hkn : k₀ + 1 ≤ n := Nat.le_floor (by push_cast; exact ht)
  have hnot := hk₀ (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hnot
  obtain ⟨g, hg, hxg⟩ := ConformalDimension.Chaos.exists_gridN (R := (j : ℝ)) n (mem_box_of_mem_closedBall (hKj hx))
  have hexp1 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hgball : g ∈ closedBall (0 : Rd d) (j + 1) := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖x‖ ≤ j := mem_closedBall_zero_iff.1 (hKj hx)
    calc ‖g‖ = ‖x - (x - g)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - g‖ := norm_sub_le _ _
      _ ≤ j + 1 := by linarith
  have halive : ω ∈ alive P W γ b n g := MinkowskiContent.Chaos.mem_alive_of_mem_barrier hb hgball n
  have hgood : ¬ (height P W γ b n g ω ≤ a₁ * Real.log n + cellSup P W n g ω) := fun hle =>
    hnot (mem_iUnion₂.2 ⟨g, hg, halive, hle⟩)
  push Not at hgood
  have hcell : (t, x) ∈ cell n g := ⟨⟨hnt, htn.le⟩, by rw [mem_closedBall, dist_eq_norm]; exact hxg⟩
  have hcs := le_cellSup (P := P) (W := W) hcell ω
  dsimp only at hcs
  simp only [height] at hgood
  have habs := le_abs_self (bandField P W t x ω - bandField P W n g ω)
  have hγn : γ * n ≤ γ * t := mul_le_mul_of_nonneg_left hnt hγ.le
  -- `log n ≥ log t − log 2`
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : t / 2 ≤ n := by linarith
  have hlogn : Real.log t - Real.log 2 ≤ Real.log n := by
    rw [← Real.log_div (by linarith) two_ne_zero]
    exact Real.log_le_log (by linarith) hn2
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hdiv : (a₁ : ℝ) * Real.log 2 + b ≤ ((a₁ : ℝ) - a₀') * Real.log t := by
    have := (div_le_iff₀ hgap).1 htl
    linarith [mul_comm (Real.log t) ((a₁ : ℝ) - a₀')]
  have ha₀le : a₀ * Real.log t ≤ a₀' * Real.log t := mul_le_mul_of_nonneg_right (le_max_left _ _) hlt0
  have hmain : (a₁ : ℝ) * (Real.log t - Real.log 2) ≤ a₁ * Real.log n :=
    mul_le_mul_of_nonneg_left hlogn ha₁0.le
  rw [sub_mul] at hdiv
  rw [mul_sub] at hmain
  linarith

open Grid in
set_option linter.unusedVariables false in
/-- **Barrier openness, conditional on BAR** (CD l. 1202–1207, CHAOS §4.4 second deliverable): a.s., if `ω` lies under
the barrier at level `a` on a compact `K`, then also on a closed thickening of `K`. The statement of
`CriticalCase.Chaos.ae_barrier_open` (`planning/drafts/PLAN-CD/ProbeC.lean`) under `hBAR`, for `Ω : Type`. Proof: growth
with `a₀ = 0` on `cthickening 1 K` handles `t ≥ T`; compactness of `[0, T] × K` inside the open set `{Y^a > 0}`
handles `t ≤ T`. -/
theorem ae_barrier_open_of [NeZero d]
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ a : ℝ, ω ∈ MinkowskiContent.Chaos.barrier P W γ a K →
      ∃ ε > 0, ω ∈ MinkowskiContent.Chaos.barrier P W γ a (Metric.cthickening ε K) := by
  filter_upwards [ae_eventually_deficit_ge_of hBAR hW hγ hγd] with ω hω K hK a ha
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨1, one_pos, ?_⟩
    rw [cthickening_empty]
    intro x hx; exact absurd hx (notMem_empty x)
  have ha0 : 0 < a := by
    have h := ha x₀ hx₀ 0 le_rfl
    simpa [height, ConformalDimension.Chaos.bandField_of_nonpos le_rfl] using h
  have hK1 : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hω _ hK1 0 (by positivity))
  set T := max T₀ 0 with hT
  set U : Set (ℝ × Rd d) := {p | 0 < a + γ * p.1 - bandField P W p.1 p.2 ω} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const
    ((continuous_const.add (continuous_const.mul continuous_fst)).sub
      (MinkowskiContent.Field.continuous_bandField ω))
  have hsU : Icc (0 : ℝ) T ×ˢ K ⊆ U := fun p hp => by
    have h := ha p.2 hp.2 p.1 hp.1.1
    show 0 < a + γ * p.1 - bandField P W p.1 p.2 ω
    simp only [height] at h
    linarith
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_Icc.prod hK).exists_thickening_subset_open hUo hsU
  refine ⟨min 1 (δ / 2), by positivity, fun x hx t ht => ?_⟩
  have hε1 : min 1 (δ / 2) ≤ 1 := min_le_left _ _
  rcases le_or_gt t T with htT | htT
  · rw [hK.cthickening_eq_biUnion_closedBall (by positivity)] at hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    have hmem : (t, x) ∈ thickening δ (Icc (0 : ℝ) T ×ˢ K) := by
      rw [mem_thickening_iff]
      refine ⟨(t, y), ⟨⟨ht, htT⟩, hy⟩, ?_⟩
      rw [Prod.dist_eq, dist_self]
      have : dist x y ≤ min 1 (δ / 2) := hxy
      have : min 1 (δ / 2) < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      exact max_lt hδ (by linarith)
    have h := hδU hmem
    simpa [hU, height] using h
  · have hxK : x ∈ cthickening 1 K := cthickening_mono hε1 K hx
    have h := hT₀ t (le_trans (le_max_left _ _) htT.le) x hxK
    simp only [zero_mul] at h
    simp only [height]
    linarith

open Grid in
set_option linter.unusedVariables false in
/-- **Node `cd.lem.6.1#grid-barrier`, conditional on BAR** (contract `cd.lem.6.1#grid-barrier@crit-1`; CD l. 913–914,
"eventually `V_n(z) ≥ a₀ log n` and `|H_n(z)| ≤ M n` at every relevant grid point"): for `a₀ < 1/(2γ)` and `M` with
`M² > 2d`, a.s., for all large `n`, every point `z` of the scale-`n` grid `gridN d R n` of the box `[−R, R]^d` has
`a₀ log n ≤ γn − X_n(z)` and `|X_n(z)| ≤ M n`. The first part is the headline on the box; the Gaussian height bound is
ConformalDimension's `Chaos.ae_eventually_not_badSet` with `ε = 2(M − √(2d))`. -/
theorem grid_barrier_of [NeZero d]
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a₀ : ℝ} (ha₀ : a₀ < 1 / (2 * γ)) {M : ℝ} (hM0 : 0 ≤ M) (hM : 2 * d < M ^ 2) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n,
      a₀ * Real.log n ≤ γ * n - bandField P W n z ω ∧ |bandField P W n z ω| ≤ M * n := by
  have hMs : √(2 * (d : ℝ)) < M := by
    have hMpos : 0 < M := by
      rcases hM0.eq_or_lt with h | h
      · rw [← h] at hM; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      · exact h
    exact (Real.sqrt_lt' hMpos).2 hM
  have hε : 0 < 2 * (M - √(2 * (d : ℝ))) := by linarith
  filter_upwards [ae_eventually_deficit_ge_of hBAR hW hγ hγd,
    ConformalDimension.Chaos.ae_eventually_not_badSet (ConformalDimension.Chaos.isBandField_bandField hW) hW hR hε]
    with ω hω hbad
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hω (HigherDimLFPP.Osc.box 0 R) (HigherDimLFPP.Osc.isCompact_box 0 R) a₀ ha₀)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hbad
  filter_upwards [h1, eventually_ge_atTop (k₀ + 1)] with n hn hnk z hz
  refine ⟨hn z (HigherDimLFPP.Osc.grid_subset_box 0 hR (ConformalDimension.Chaos.mesh_pos n) hz), ?_⟩
  have hnot := hk₀ (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hnot
  have hlt : ¬ ((√(2 * (d : ℝ)) + 2 * (M - √(2 * (d : ℝ))) / 2) * n ≤ |bandField P W n z ω|) := fun h =>
    hnot (Or.inl ⟨z, hz, h⟩)
  push Not at hlt
  have e : (√(2 * (d : ℝ)) + 2 * (M - √(2 * (d : ℝ))) / 2) = M := by ring
  rw [e] at hlt
  exact hlt.le

end CriticalCase.Chaos
