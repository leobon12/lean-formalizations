import PositiveQMetric.S21.TransferEndToEnd
import PositiveQMetric.Interfaces.I15S21Xfer
import PositiveQMetric.S18.AssemblyWorkingFiber
import PositiveQMetric.S01.Asm6I15

/-!
# T21-R5: `S21TransferCountData` (I15 input R5) in IF-15's consumer form

Target: `S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
(fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)`, the last conjunct of IF-15's
`I15S21Sublevel` / `I15S21SublevelD3`, consumed by `i15_holds_s21_sublevel_xferA` and
`i15_holds_s21_sublevel_d3_xferA` (field 10 of `Theorem12OpenInputs5`).

PR-SV-21's end-to-end route `s21_transferCountData_of_inputs` (TransferEndToEnd.lean) carries
four defects, repaired here in a restated chain (no existing file is edited):

1. **All-`J` working-label input.** `S18WorkingLabelConcentrationInput` is contradictory
   (PR-SV-18's `s18_workingAllJ_false`, as ruling Q26's label input). The chain only applies it to
   level sets of density `> 1/4`; this file uses PR-SV-18's dense form
   `S18DenseWorkingLabelConcentrationInput` (S18/WorkingCoverDense.lean), which
   `s18_denseWorking_of_fiber_i11` provides from null-measurability and fibre-constancy of the
   working events.
2. **Modulus input.** `S21InternalModulusInput` fails as soon as the competitor has a singular
   point in `K_{0,1}` (`t21r5_not_modulus_of_singular`), i.e. in the supercritical range of
   Theorem 1.2, and the D-time central portion `[L/4, 3L/4]` it serves need not be far from the
   endpoints there (a geodesic may linger near a near-singular start). Here the central portion is
   **spatial**, as in the paper's text: the minimizer crosses the middle shell
   `{γ₁R + m ≤ ρ ≤ γ₂R - m}` (`m = (γ₂-γ₁)R/4`) during a time interval `(a, b)`
   (`t21r5_crossing_interval`), on which it is `m`-far from both endpoints by the triangle
   inequality, and `b - a` is bounded below by Lemma 13.2's crossing quantile at the centre `0`.
   No modulus or far input remains; the far scale is the deterministic `ρm = (γ₂-γ₁)/16`.
3. **Order of constants.** `ℓ₀`, `ρm`, the menus and thresholds are produced first, uniformly in
   the working predicate (`t21r5_visited_event_shell`, `t21r5_transfer_fields_shell`), and the
   working predicate is chosen afterwards (the paper's order, text lines 4410–4417).
4. **Shell crossing quantile.** `S18ShellCrossingQuantileInput` (all centres, fixed unit
   `s₁(0)`) is only used at the centre `0`: `T21R5ShellCrossingAtZero`.

The remaining content is the single named hypothesis `T21R5Input` (SV-21.6's §13 inputs and, for
the constants fixed above, SV-21.9's dense working labels and SV-21.10–.17's step conclusions).
`t21r5_transferCountData` gives the target from it; the I15 consumer forms are
`t21r5_i15_holds_sublevel_xferA` and `…_d3_xferA`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-! ### Finding: the modulus input fails with singular points -/

/-- **The modulus input fails in the presence of singular points**: if, for every `δ > 0`, with
probability above `ζ₀` some two points of `K_{0,R}` at cubical distance `≤ δ` are at infinite
distance (e.g. a singular point of the competitor in `K_{0,R}`, supercritical range), then
`S21InternalModulusInput` is false. -/
theorem t21r5_not_modulus_of_singular {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ExtMetric (Space d)) (S : Ω → ℝ) {R ζ₀ : ℝ} (hR : 0 < R) (hζ₀ : 0 < ζ₀)
    (hsing : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal ζ₀ < P {ω | ∃ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - (y : Space d)) ≤ δ ∧ D ω ((x : Space d), (y : Space d)) = ⊤}) :
    ¬ S21InternalModulusInput P D S R := by
  intro h
  obtain ⟨ρm, hρm, hP⟩ := h 1 one_pos ζ₀ hζ₀
  have hsub : {ω | ∃ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρm * R ∧
        D ω ((x : Space d), (y : Space d)) = ⊤} ⊆
      {ω | ¬ ∀ x y : cappedConstraint (0 : Space d) R,
        cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρm * R →
        (D ω).internal (cappedConstraint (0 : Space d) R) (x, y) <
          ENNReal.ofReal (1 * S ω / 4)} := by
    rintro ω ⟨x, y, hxy, htop⟩ hall
    have h1 := hall x y hxy
    have h2 := ExtMetric.le_internal (D ω) (cappedConstraint (0 : Space d) R) (x, y)
    rw [htop] at h2
    exact absurd (lt_of_le_of_lt h2 h1) (not_lt.mpr le_top)
  have := (hsing (2 * ρm * R) (by positivity)).trans_le ((measure_mono hsub).trans hP)
  exact lt_irrefl _ this

/-! ### Repair 4: the shell crossing quantile at the centre `0` -/

/-- **Lemma 13.2's crossing quantile at the centre `0`** (the only centre at which SV-21.6 uses
`S18ShellCrossingQuantileInput`): for every failure `q > 0` and cubical shell `r₁ < r₂` about `0`
there is `β > 0` with `P(D({ρ ≤ r₁}, {ρ ≥ r₂}) < β s) ≤ q`. With the fixed unit `s = s₁(0)`, the
all-centre form `S18ShellCrossingQuantileInput` is over-strong: the unit does not move with the
centre, and `h_{r}(z) - h_1(0)` has variance tending to infinity as `|z| → ∞`. -/
def T21R5ShellCrossingAtZero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ExtMetric (Space d)) (s : Ω → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∃ β : ℝ, 0 < β ∧
    P {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ r₁ ∧ r₂ ≤ cubicalRadius (y - 0) ∧
      D ω (x, y) < ENNReal.ofReal (β * s ω)} ≤ ENNReal.ofReal q

/-- The all-centre form implies the form at `0`. -/
theorem t21r5_shellZero_of_all {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → ExtMetric (Space d)} {s : Ω → ℝ}
    (h : S18ShellCrossingQuantileInput P D s) : T21R5ShellCrossingAtZero P D s := by
  intro q hq r₁ r₂ hr₁ hr
  obtain ⟨β, hβ, hP⟩ := h q hq r₁ r₂ hr₁ hr
  exact ⟨β, hβ, hP 0⟩

/-- **SV-21.6, the crossing part of the common event**, from Lemma 13.2's
canonical shell-crossing quantiles at the centre `0` (`T21R5ShellCrossingAtZero`,
applied to the canonical metric; `S18ShellCrossingQuantileInput` is only used at `z = 0`) and the comparison `E ≤ C D`: outside probability `3q`
the competitor crosses both bands in time `≥ a₀S` and the collars are
`ℓ₀S`-separated. -/
theorem t21r5_menu_crossing_prob {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric (Space d)) (s : Ω → ℝ) (hs : ∀ ω, 0 ≤ s ω)
    {R C β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hβ₁ : 0 < β₁) (hβ₁' : β₁ < β₁') (hβ₂ : 0 < β₂)
    (hβ₂' : β₂ < β₂') (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ : Set (Space d)} (hV₁ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hshell : T21R5ShellCrossingAtZero P E s)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    {q : ℝ} (hq : 0 < q) :
    ∃ a₀ ℓ₀ : ℝ, 0 < a₀ ∧ 0 < ℓ₀ ∧
      P {ω | ¬ S21MenuCrossingEvent (D ω) (E ω) R C (s ω) a₀ ℓ₀ β₁ β₁' β₂ β₂' V₁ V₂} ≤
        ENNReal.ofReal (3 * q) := by
  obtain ⟨b₁, hb₁, h₁⟩ := hshell q hq (β₁ * R) (β₁' * R) (by positivity)
    (mul_lt_mul_of_pos_right hβ₁' hR)
  obtain ⟨b₂, hb₂, h₂⟩ := hshell q hq (β₂ * R) (β₂' * R) (by positivity)
    (mul_lt_mul_of_pos_right hβ₂' hR)
  obtain ⟨b₃, hb₃, h₃⟩ := hshell q hq (γ₁ * R) (γ₂ * R) (by positivity)
    (mul_lt_mul_of_pos_right hγ hR)
  refine ⟨min b₁ b₂ / C, b₃ / C, by positivity, by positivity, ?_⟩
  set N := {ω | ¬ ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)} with hNdef
  have hN : P N = 0 := by rw [ae_iff] at hcomp; exact hcomp
  set F₁ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ β₁ * R ∧
    β₁' * R ≤ cubicalRadius (y - 0) ∧ E ω (x, y) < ENNReal.ofReal (b₁ * s ω)} with hF₁
  set F₂ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ β₂ * R ∧
    β₂' * R ≤ cubicalRadius (y - 0) ∧ E ω (x, y) < ENNReal.ofReal (b₂ * s ω)} with hF₂
  set F₃ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ γ₁ * R ∧
    γ₂ * R ≤ cubicalRadius (y - 0) ∧ E ω (x, y) < ENNReal.ofReal (b₃ * s ω)} with hF₃
  have hlow (ω : Ω) (b : ℝ) (x y : Space d) (hnot : ¬ E ω (x, y) < ENNReal.ofReal (b * s ω))
      (hc : E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) :
      ENNReal.ofReal (b * s ω / C) ≤ D ω (x, y) :=
    s21_lower_of_comparison hC (not_lt.mp hnot) hc
  have hsub : {ω | ¬ S21MenuCrossingEvent (D ω) (E ω) R C (s ω) (min b₁ b₂ / C) (b₃ / C)
      β₁ β₁' β₂ β₂' V₁ V₂} ⊆ N ∪ F₁ ∪ F₂ ∪ F₃ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨hNω, hF₁ω⟩, hF₂ω⟩, hF₃ω⟩ := hnot
    have hc : ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y) := by
      by_contra h; exact hNω h
    apply hω
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro x y hx hy
      have hE : ¬ E ω ((x : Space d), (y : Space d)) < ENNReal.ofReal (b₁ * s ω) :=
        fun hlt => hF₁ω ⟨x, y, hx.le, hy.ge, hlt⟩
      calc ENNReal.ofReal (min b₁ b₂ / C * s ω) ≤ ENNReal.ofReal (b₁ * s ω / C) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (hs ω)) hC.le
        _ ≤ D ω ((x : Space d), (y : Space d)) := hlow ω b₁ x y hE (hc x y)
        _ ≤ (D ω).internal (cappedConstraint 0 R) (x, y) := (D ω).le_internal _ (x, y)
    · intro x y hx hy
      have hE : ¬ E ω ((x : Space d), (y : Space d)) < ENNReal.ofReal (b₂ * s ω) :=
        fun hlt => hF₂ω ⟨x, y, hx.le, hy.ge, hlt⟩
      calc ENNReal.ofReal (min b₁ b₂ / C * s ω) ≤ ENNReal.ofReal (b₂ * s ω / C) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (hs ω)) hC.le
        _ ≤ D ω ((x : Space d), (y : Space d)) := hlow ω b₂ x y hE (hc x y)
        _ ≤ (D ω).internal (cappedConstraint 0 R) (x, y) := (D ω).le_internal _ (x, y)
    · intro x hx y hy
      have hE : ¬ E ω (x, y) < ENNReal.ofReal (b₃ * s ω) :=
        fun hlt => hF₃ω ⟨x, y, hV₁ x hx, hV₂ y hy, hlt⟩
      calc ENNReal.ofReal (b₃ / C * s ω) = ENNReal.ofReal (b₃ * s ω / C) := by
            rw [div_mul_eq_mul_div]
        _ ≤ D ω (x, y) := hlow ω b₃ x y hE (hc x y)
        _ ≤ LQGMetric.MetricGeometry.internalEDist ((D ω).pt '' cappedConstraint 0 R) ((D ω).pt x) ((D ω).pt y) :=
            LQGMetric.MetricGeometry.edist_le_internalEDist ((D ω).pt '' cappedConstraint 0 R) ((D ω).pt x) ((D ω).pt y)
  calc P {ω | ¬ S21MenuCrossingEvent (D ω) (E ω) R C (s ω) (min b₁ b₂ / C) (b₃ / C)
        β₁ β₁' β₂ β₂' V₁ V₂} ≤ P (N ∪ F₁ ∪ F₂ ∪ F₃) := measure_mono hsub
    _ ≤ P N + P F₁ + P F₂ + P F₃ := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q := by
        rw [hN]
        exact add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃
    _ = ENNReal.ofReal (3 * q) := by
        rw [zero_add, ← ENNReal.ofReal_add hq.le hq.le, ← ENNReal.ofReal_add (by positivity) hq.le]
        congr 1; ring

/-! ### Repair 2, downstream: the spatial visited menu data and the bin/assembly chain on it -/

/-- `s21_label_upper_of_far` for a visit time anywhere in `[0, L]` (the central portion was only
used to place the time in `[0, L]`). -/
theorem t21r5_label_upper {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C ε lam r a sz ρ' ρ₁ : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hlam : 1 < lam) (hr : 0 < r)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    {t : ℝ} (ht : t ∈ Icc 0 L)
    (hgoodT : S21GoodTime E K P L C (C / 2) t)
    (z : Space d) (hzt : cubicalRadius ((P t : Space d) - z) < r / 2)
    (hρ' : 3 * r * lam ≤ ρ') (hρ'le : ρ' + r / 2 ≤ 2 * ρ₁)
    (hfar0 : 2 * ρ₁ ≤ cubicalRadius ((P t : Space d) - (P 0 : Space d)))
    (hfarL : 2 * ρ₁ ≤ cubicalRadius ((P t : Space d) - (P L : Space d)))
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus E
      (HigherDimLFPP.DGZ.cbox z (3 * r * lam ^ (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℤ) - k)))
      (HigherDimLFPP.DGZ.obox z (lam * (3 * r *
        lam ^ (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℤ) - k)))) (buffer k) K (ε / C))
    (hcross : ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * sz) ≤ D (x, y))
    (hdens : (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℝ)) / 2 ≤
      (((Finset.range (⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1)).filter (fun k => good k)).card : ℝ)) :
    a * sz ≤ L * ((ε / (C - C / 2 + ε))⁻¹ *
      (ρ' / (3 * r)) ^ (-(Real.log (ε / (C - C / 2 + ε))⁻¹ / (2 * Real.log lam))))  := by
  have hL : 0 ≤ L := hP.1
  have hτ : t ∈ Icc 0 L := ht
  have hgood : t ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C (C / 2) := by
    rintro ⟨a', b', ha', hat, htb, hb', hlt⟩
    have := hgoodT a' b' ha' hat htb hb'
    linarith
  have htri : ∀ e : Space d, 2 * ρ₁ ≤ cubicalRadius ((P t : Space d) - e) →
      ρ' ≤ cubicalRadius (e - z) := by
    intro e he
    have h1 := s21_cubicalRadius_sub_le' ((P t : Space d) - z) (e - z)
    rw [show (P t : Space d) - z - (e - z) = (P t : Space d) - e by abel] at h1
    linarith
  exact s21_unit_upper_power D E K P hC (by linarith : C / 2 < C) hε hlam hr hCE hP hunit hambient
    hτ hgood z hzt.le hρ' (htri _ hfar0) (htri _ hfarL) good buffer hsuccess hcross hdens

/-- `s21_class_bin_of_labels` with the far property recorded only at the witnessing times of the
visited labels, and the mass bound `7ℓ₀S/(48 A_H)` (the data of `T21R5VisitedMenuDataShell`). -/
theorem t21r5_class_bin_of_labels (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm ℓ₀ AH θ₀ : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    {L : ℝ} (Qp : ℝ → cappedConstraint (0 : Space p.d) 1)
    (hL1 : ℓ₀ * s21Unit p 1 0 g ≤ L) (hL2 : L ≤ AH * s21Unit p 1 0 g)
    (hgeo : ConstrainedGeodesic D (cappedConstraint 0 1) Qp 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (Qp t : Space p.d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (Qp t : Space p.d)) (Icc 0 L))
    (F : Finset (ℤ × Space p.d)) (hF1 : ∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1)
    (hF3 : 7 * (ℓ₀ * s21Unit p 1 0 g) / (48 * AH) < ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
    (hF4 : ∀ i ∈ F, ∃ t ∈ Icc 0 L,
      S21GoodTime E (cappedConstraint (0 : Space p.d) 1) Qp L C (C / 2) t ∧
      2 * ρm * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp 0 : Space p.d)) ∧
      2 * ρm * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp L : Space p.d)) ∧
      cubicalRadius ((Qp t : Space p.d) - i.2) < (64 : ℝ) ^ i.1 / 2) :
    ∀ hWfin : (HigherDimLQGMetric.scaleWin ε 1).Finite,
      ∃ b ∈ s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ hWfin.toFinset,
        7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g *
          ((s21DyadicBins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε ×ˢ
            hWfin.toFinset).card : ℝ)) ≤
          ((F.filter (fun i => ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
            s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b)).card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        ∀ i ∈ F, ((⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
            s21Unit p 1 0 g)⁻¹⌉₊, i.1) : ℕ × ℤ) = b →
          (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g ≤ s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
          s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ 2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 g := by
  intro hWfin
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hL0 : 0 ≤ L := le_trans (by positivity) hL1
  have hε1 : ε ≤ 1 := hεe.trans (by
    have := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
  have hερ : ε ≤ ρm := by nlinarith
  set q := κ / (C - C / 2 + κ) with hqdef
  have hq0 : 0 < q := div_pos hκ (by linarith)
  have hq1 : q ≤ 1 := by rw [hqdef, div_le_one (by linarith)]; linarith
  set θ := Real.log q⁻¹ / (2 * Real.log lam) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (Real.log_nonneg (one_le_inv₀ hq0 |>.mpr hq1))
    (by have := Real.log_pos hlam; positivity)
  -- each visited label: window level, site in `‖·‖_∞ ≤ 5`, upper end
  have hlab : ∀ i ∈ F, i.1 ∈ HigherDimLQGMetric.scaleWin ε 1 ∧ cubicalRadius i.2 ≤ 5 ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hjW := hJ (hF1 i hi).1
    have hr0 : (0 : ℝ) < (64 : ℝ) ^ i.1 := zpow_pos (by norm_num) _
    have hrε : (64 : ℝ) ^ i.1 ≤ ε := by have := hjW.2; linarith
    obtain ⟨t, ht, hgoodT, hf0, hfL, hzt⟩ := hF4 i hi
    have hQt : cubicalRadius ((Qp t : Space p.d)) ≤ 4 := by
      have h := (Qp t).2.2; rw [sub_zero] at h; linarith
    have hz5 : cubicalRadius i.2 ≤ 5 := by
      have h1 := s21_cubicalRadius_sub_le' (Qp t : Space p.d) ((Qp t : Space p.d) - i.2)
      rw [show (Qp t : Space p.d) - ((Qp t : Space p.d) - i.2) = i.2 by abel] at h1
      have : (64 : ℝ) ^ i.1 / 2 ≤ 1 := by linarith
      linarith
    refine ⟨hjW, hz5, ?_⟩
    obtain ⟨good, buffer, hsucc, hdens, hcrossE⟩ := henv i.1 (hF1 i hi).1 i.2 hz5 (hF1 i hi).2
    have hcrossD := s21_cross_of_canonical D E i.2 hC hCE hcrossE
    have hup := t21r5_label_upper D E (cappedConstraint (0 : Space p.d) 1) Qp
      (ε := κ) (a := a / C) (sz := s21Unit p ((64 : ℝ) ^ i.1) i.2 g) (ρ' := ρm) (ρ₁ := ρm)
      hC hκ hlam hr0 hCE hgeo.1 hunit hcont ht hgoodT i.2 hzt
      (by nlinarith) (by linarith)
      (by linarith) (by linarith)
      good buffer hsucc hcrossD hdens
    have hb := s21_upper_ratio_bound (a := a / C) (s := s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
      (S := s21Unit p 1 0 g) (AH := AH) (q := q) (ρ' := ρm) (ρ₁ := ρm) (θ := θ)
      (by positivity) hq0 hθ0 (by linarith) le_rfl hr0 hrε hL2 hL0 hup
    calc s21Unit p ((64 : ℝ) ^ i.1) i.2 g
        ≤ AH / (a / C * q) * (3 / ρm) ^ θ * ε ^ θ * s21Unit p 1 0 g := hb
      _ ≤ ε ^ θ₀ * s21Unit p 1 0 g := mul_le_mul_of_nonneg_right habsorb hS.le
  have hmass : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g ≤
      ∑ i ∈ F, s21Unit p ((64 : ℝ) ^ i.1) i.2 g := by
    refine le_trans (le_of_eq ?_) hF3.le
    ring
  have hε1' : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd0 : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
  have hrange : ∀ i ∈ F, ε ^ B₀ * s21Unit p 1 0 g ≤
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ∧
      s21Unit p ((64 : ℝ) ^ i.1) i.2 g ≤ ε ^ θ₀ * s21Unit p 1 0 g := by
    intro i hi
    have hw := (hlab i hi).1
    have hlow2 : ε ^ 2 ≤ (64 : ℝ) ^ i.1 := by simpa using hw.1
    have hupp : (64 : ℝ) ^ i.1 ≤ ε * 1 := hw.2
    exact ⟨s21_lower_ratio_of_event_B p hQ hε hlow hlow2 (by linarith) (hlab i hi).2.1,
      (hlab i hi).2.2⟩
  obtain ⟨b, hb, hv, hbin⟩ := s21_visited_class_bin F (fun i => s21Unit p ((64 : ℝ) ^ i.1) i.2 g)
    hS (by positivity : 0 < 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g) hε hε1'
    hB₀0 hθ₀ hWfin.toFinset
    (fun i hi => (Set.Finite.mem_toFinset hWfin).mpr (hlab i hi).1) hrange hmass
  exact ⟨b, hb, hv, hbin⟩

/-- **The visited menu data, spatial form** (repair 2): as `S21VisitedMenuDataFar`, but the far
property is recorded only at the witnessing (good) time of each visited label, the witnessing
times range over `[0, L]`, and the mass bound is `7ℓ₀S/(48 A_H)` with `ℓ₀S ≤ L`. -/
def T21R5VisitedMenuDataShell {d : ℕ} (A B : ExtMetric (Space d)) (sLoc : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C S η ℓ₀ AH ρ : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)) : Prop :=
  ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂, ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
    ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
    (Q 0 : Space d) ∈ s21EndpointSet B V₁ U₁ q₁ (η * S) ∧
    (Q L : Space d) ∈ s21EndpointSet B V₂ U₂ q₂ (η * S) ∧
    ConstrainedGeodesic A (cappedConstraint 0 R) Q 0 L ∧
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
    ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) ∧
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * (ℓ₀ * S) / (48 * AH) < ∑ i ∈ F, sLoc ((64 : ℝ) ^ i.1) i.2 ∧
      (∀ i ∈ F, ∃ t ∈ Icc 0 L,
        S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d)) ∧
        cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2)

/-- `s21_visited_bin_data` on the spatial menu-data event. -/
theorem t21r5_visited_bin_data (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η ℓ₀ AH θ₀ CB : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : Finset (Fin p.d → ℚ))
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀) (hCB : 0 < CB)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    (hgrid : ∀ z j, Work z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    (hcount : ((s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card : ℝ) ≤
      CB * (Real.log ε⁻¹) ^ (2 : ℕ))
    (hvmd : T21R5VisitedMenuDataShell D E (fun r z => s21Unit p r z g) Work 1 C (s21Unit p 1 0 g) η ℓ₀
      AH ρm J V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ : Set (Fin p.d → ℚ)))
      (HigherDimLFPP.ratPt '' (W₂ : Set (Fin p.d → ℚ)))) :
    ∃ e ∈ W₁ ×ˢ W₂, ∃ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
      ∃ V ⊆ s21BinUniverse p.d b,
        7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) /
            (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        S21VisitedBinData p D E g Work η ℓ₀ AH J V₁ V₂ U₁ U₂ e b V := by
  classical
  obtain ⟨q₁, hq₁, q₂, hq₂, L, Qp, hL1, hL2, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, hF3,
    hF4⟩ := hvmd
  obtain ⟨v₁, hv₁, rfl⟩ := hq₁
  obtain ⟨v₂, hv₂, rfl⟩ := hq₂
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε one_pos
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hε1 : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  obtain ⟨b, hb, hvb, -⟩ := t21r5_class_bin_of_labels p hQ D E g Work J hC hε hεe hκ hlam ha hℓ₀ hAH
    hθ₀ hCE hJ hρm habsorb hlow henv Qp hL1 hL2 hgeo hunit hcont F hF1 hF3 hF4 hWfin
  rw [← s21Bins_eq hε] at hb hvb
  set cls : ℤ × Space p.d → ℕ × ℤ := fun i => (⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
    s21Unit p 1 0 g)⁻¹⌉₊, i.1) with hcls
  set V := (F.filter (fun i => cls i = b)).image Prod.snd with hV
  have hVcard : V.card = (F.filter (fun i => cls i = b)).card :=
    s21_class_sites_card F cls (fun _ => rfl) b
  refine ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, b, hb, V, ?_, ?_,
    ⟨L, Qp, hL1, hL2, hQ0, hQL, hgeo, hunit, F, hF1, hF2, rfl⟩⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiF, hib⟩ := Finset.mem_filter.mp hi
    have h2 : i.1 = b.2 := by rw [← hib]
    have := hgrid i.2 i.1 (hF1 i hiF).2
    simp only [s21BinUniverse]
    rw [← h2]; exact this
  · have hnb : 0 < (s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card :=
      Finset.card_pos.mpr ⟨b, hb⟩
    rw [hVcard]
    exact s21_class_v_bound (by positivity) hS hCB hε hε1 hnb hcount hvb

open Classical in
/-- `s21_transferCountData_assembled` on the spatial menu-data event. -/
theorem t21r5_transferCountData_assembled (p : Parameters) (hQ : 0 ≤ Q p) (Dc Ec : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C AH pStar κ lam a ρm ℓ₀ θ₀ p₀ η εMax CM Ecost M α H K κ₂ : ℝ} {r k : ℕ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (uf δf : ℝ → ℝ) (Jf : ℝ → Set ℤ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
    (hk : 1 ≤ k) (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a) (hℓ₀ : 0 < ℓ₀)
    (hAH : 0 < AH) (hθ₀ : 0 < θ₀) (hη : 0 ≤ η) (hp₀η : p₀ + η ≤ pStar / 4)
    (hεMax : 0 < εMax) (hCM : 0 ≤ CM)
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hκ₂ : 0 ≤ κ₂)
    (hγ : 0 ≤ α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : Ecost < (α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ))
    (hH : (37 : ℝ) ^ p.d ≤ H)
    (hCE : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y))
    -- this packet's per-scale outputs
    (hmenu : ∀ ε ∈ Ioo 0 εMax, (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost))
    (hT : ∀ ε ∈ Ioo 0 εMax, C / 2 ≤ uf ε ∧ uf ε < C ∧ ∃ B : Set (Distribution p.d),
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5VisitedMenuDataShell (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) ℓ₀ AH ρm (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))})
    (hJ : ∀ ε ∈ Ioo 0 εMax, Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1)
    (hlow : ∀ ε ∈ Ioo 0 εMax, normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
        ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
      ENNReal.ofReal η)
    (hside : ∀ ε ∈ Ioo 0 εMax, ε ≤ Real.exp (-1) ∧ 3 * ε * lam ≤ ρm ∧
      AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (henv : ∀ ε ∈ Ioo 0 εMax, ∀ g, S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε))
    (hgrid : ∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    -- PR-SV-21-B's SV-21.10–.17 conclusions for these objects
    (hmap : ∀ ε ∈ Ioo 0 εMax, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε → b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
      S21VisitedBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) (δf ε) ℓ₀ AH (Jf ε)
        V₁ V₂ U₁ U₂ e b V →
      ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I))
    (hEv : ∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id))
    (hinv : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (id g) (F ε e b Z) ∈ Ev ε e b Z))
    (hF : ∀ ε e b Z, IsCMBounded (F ε e b Z) M)
    (hshift : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dc g).toExtMetric)
      (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  obtain ⟨ε₁, CB₀, hε₁, hε₁h, hCB₀, hbinsF⟩ := s21_bins_fields (θ₀ := θ₀) hB₀0 p.d
  set CB := CB₀ + 1 with hCBdef
  have hCB : 0 < CB := by linarith
  set v₀ := 7 * ℓ₀ / (48 * AH) / (2 * CB) with hv₀def
  have hv₀ : 0 < v₀ := by positivity
  obtain ⟨ε₂, hε₂, hε₂1, hv1⟩ := s21_v_le_one hv₀
  obtain ⟨ε₃, hε₃, htwo⟩ := s21_class_bin_two_k hv₀ hθ₀ k (B₀ := B₀)
  set εM := min εMax (min ε₁ (min ε₂ ε₃)) with hεM
  have hεM0 : 0 < εM := lt_min hεMax (lt_min hε₁ (lt_min hε₂ hε₃))
  have hεM1 : εM ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (hε₁h.trans (by norm_num)))
  have hsub : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εMax := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hsub1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hsub2 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₂ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hsub3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the transfer failure sets
  have hT' : ∀ ε : ℝ, ∃ B : Set (Distribution p.d), ε ∈ Ioo 0 εMax →
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5VisitedMenuDataShell (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) ℓ₀ AH ρm (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))} := by
    intro ε
    by_cases hε : ε ∈ Ioo 0 εMax
    · obtain ⟨-, -, B, hB, hW⟩ := hT ε hε
      exact ⟨B, fun _ => ⟨hB, hW⟩⟩
    · exact ⟨∅, fun h => absurd h hε⟩
  choose Bf hBf using hT'
  set Lo : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
      ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
      s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g}
    with hLo
  set Cm := {g : Distribution p.d | ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y)} with hCm
  have hCm0 : normLGFLaw p.d Cmᶜ = 0 := ae_iff.mp hCE
  set event : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ e ∈ W₁ ε ×ˢ W₂ ε,
      ∃ b ∈ s21Bins B₀ θ₀ ε, ∃ V ⊆ s21BinUniverse p.d b,
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        S21VisitedBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) (δf ε) ℓ₀ AH (Jf ε)
          V₁ V₂ U₁ U₂ e b V} with hevent
  set bad : ℝ → Set (Distribution p.d) := fun ε => Bf ε ∪ Lo ε ∪ Cmᶜ with hbad
  refine s21B_transferCountData_of_steps_ae hd2 (normLGFLaw p.d) id hnorm
    (fun g => (Dc g).toExtMetric) (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)
    (fun ε => W₁ ε ×ˢ W₂ ε) (fun ε => s21Bins B₀ θ₀ ε) (fun _ _ b => s21BinUniverse p.d b) Ev F
    (fun _ b => (2 : ℝ)⁻¹ ^ b.1) event bad r k 2 hk (εMax := εM) (v₀ := v₀) (CM := CM) (CB := CB)
    (M := M) (α := α) (H := H) (K := K) (κ₂ := κ₂) (θ₀ := θ₀) (Ecost := Ecost)
    hεM0 hεM1 hv₀ hCM hCB.le hα0 hα1 (le_trans (one_le_pow₀ (by norm_num)) hH) hK hκ₂ hθ₀.le hγ hdecay
    (fun ε hε => hmenu ε (hsub ε hε))
    (fun ε hε => ((hbinsF ε (hsub1 ε hε)).1).trans (by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (fun ε hε => hv1 ε (hsub2 ε hε))
    (fun ε hε b hb => ((hbinsF ε (hsub1 ε hε)).2 b hb).1)
    ?_ ?_ ?_ hEv
    (fun ε hε e he b hb m hm => hinv ε (hsub ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb => le_trans ((hbinsF ε (hsub1 ε hε)).2 b hb).2
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε e he b hb m hm => hshift ε (hsub ε hε) e he b hb m hm)
  · -- htransfer
    intro ε hε
    obtain ⟨hu1, hu2, -⟩ := hT ε (hsub ε hε)
    refine ⟨uf ε, hu1, hu2, fun g hg => ?_⟩
    obtain ⟨-, hW⟩ := hBf ε (hsub ε hε)
    rcases hW hg with hb | hv
    · exact Or.inl (Or.inl (Or.inl hb))
    by_cases hlo : g ∈ Lo ε
    · exact Or.inl (Or.inl (Or.inr hlo))
    by_cases hcm : g ∈ Cm
    swap
    · exact Or.inl (Or.inr hcm)
    right
    obtain ⟨hεe, hρ, habs⟩ := hside ε (hsub ε hε)
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := t21r5_visited_bin_data p hQ (Dc g).toExtMetric
      (Ec g).toExtMetric g (Work g) (Jf ε) (W₁ ε) (W₂ ε) hC hε.1 hεe hκ hlam ha hℓ₀ hAH hθ₀.le hCB
      hcm (hJ ε (hsub ε hε)) hρ habs hlo (henv ε (hsub ε hε) g) (hgrid g)
      ((hbinsF ε (hsub1 ε hε)).1.trans (by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hv
    refine ⟨e, he, b, hb, V, hVU, ?_, hdata⟩
    have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
    have heq : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) = v₀ := by
      rw [hv₀def]; field_simp
    rw [heq] at hvb
    exact hvb
  · -- hbad
    intro ε hε
    have h1 : (normLGFLaw p.d).real (bad ε) ≤
        (normLGFLaw p.d).real (Bf ε) + (normLGFLaw p.d).real (Lo ε) +
          (normLGFLaw p.d).real Cmᶜ :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    have h2 := (hBf ε (hsub ε hε)).1
    have h3 : (normLGFLaw p.d).real (Lo ε) ≤ η :=
      ENNReal.toReal_le_of_le_ofReal hη (hlow ε (hsub ε hε))
    have h4 : (normLGFLaw p.d).real Cmᶜ = 0 := by
      simp only [Measure.real, hCm0, ENNReal.toReal_zero]
    linarith
  · -- hout
    intro ε hε g hg
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := hg
    have h2k : 2 * k ≤ V.card := htwo ε hε.1 (hsub3 ε hε) (s21WinFinset ε) b hb V.card hvb
    obtain ⟨out, hout⟩ := hmap ε (hsub ε hε) g e b V he hb hVU h2k hdata
    exact ⟨e, he, b, hb, V, hVU, hvb, h2k, out, hout⟩

/-! ### Repair 2, upstream: visited mass on the middle-shell crossing interval -/

/-- `s21_visited_mass_of_goodTime_cover` on an arbitrary interval `(a, b)` in place of the
central portion `[L/4, 3L/4]`. -/
theorem t21r5_mass_of_cover {ι : Type*} [DecidableEq ι] {a b : ℝ} (hab : a < b)
    (Bad : Set ℝ) (hBad : volume Bad ≤ ENNReal.ofReal ((b - a) / 16))
    (α β : ι → ℝ) (hαβ : ∀ i, α i < β i)
    (hcover : ∀ t ∈ Ioo a b, t ∉ Bad → ∃ i, α i < t ∧ t < β i) :
    ∃ F : Finset ι, (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Icc (α i) (β i)) (Icc (α j) (β j))) ∧
      7 * (b - a) / 24 < ∑ i ∈ F, (β i - α i) := by
  classical
  have hL : 0 < b - a := sub_pos.mpr hab
  let G : Set ℝ := Ioo a b \ Bad
  let U : Set ℝ := ⋃ i : ι, Ioo (α i) (β i)
  have hUopen : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hGU : G ⊆ U := fun t ht => by
    obtain ⟨i, h1, h2⟩ := hcover t ht.1 ht.2
    exact mem_iUnion.mpr ⟨i, h1, h2⟩
  have hUvol : ENNReal.ofReal (15 * (b - a) / 16) ≤ volume U := by
    have h1 : volume (Ioo a b) ≤ volume G + volume Bad := by
      calc volume (Ioo a b) ≤ volume (G ∪ Bad) := by
            apply measure_mono
            intro x hx
            by_cases hb : x ∈ Bad
            · exact Or.inr hb
            · exact Or.inl ⟨hx, hb⟩
        _ ≤ volume G + volume Bad := measure_union_le _ _
    rw [Real.volume_Ioo] at h1
    have h2 : ENNReal.ofReal (b - a) ≤ volume U + ENNReal.ofReal ((b - a) / 16) :=
      h1.trans (add_le_add (measure_mono hGU) hBad)
    by_contra hlt
    push Not at hlt
    have h3 : volume U + ENNReal.ofReal ((b - a) / 16) <
        ENNReal.ofReal (15 * (b - a) / 16) + ENNReal.ofReal ((b - a) / 16) :=
      ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)] at h3
    have h4 : ENNReal.ofReal (b - a) = ENNReal.ofReal (15 * (b - a) / 16 + (b - a) / 16) := by
      congr 1; ring
    rw [h4] at h2
    exact absurd (h2.trans_lt h3) (lt_irrefl _)
  have hlt : ENNReal.ofReal (14 * (b - a) / 16) < volume U :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith) |>.trans_le hUvol
  obtain ⟨Kc, hKcU, hKc, hKcvol⟩ := hUopen.exists_lt_isCompact hlt
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover (fun i : ι => Ioo (α i) (β i))
    (fun _ => isOpen_Ioo) hKcU
  have hcovvol : ENNReal.ofReal (14 * (b - a) / 16) < volume (⋃ i ∈ T, Icc (α i) (β i)) := by
    refine hKcvol.trans_le (measure_mono ?_)
    intro x hx
    have := hT hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, hxi⟩ := this
    exact ⟨i, hi, Ioo_subset_Icc_self hxi⟩
  obtain ⟨F, hFT, hdisj, hvol⟩ := exists_disjoint_interval_subfamily α β T
    (fun i _ => (hαβ i).le)
  refine ⟨F, hdisj, ?_⟩
  have h1 := hcovvol.trans_le hvol
  have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp h1
  linarith

/-- `s21_visited_mass_of_working_labels_gt` with the good times taken in an interval
`(a, b) ⊆ (0, L)` (the crossing interval of the middle shell) instead of `[L/4, 3L/4]`. -/
theorem t21r5_visited_mass_of_working_labels_shell {d : ℕ} (K : Set (Space d))
    (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop) {AH L a b : ℝ} (hAH : 0 < AH) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (P : ℝ → Space d) (hP : ContinuousOn P (Icc 0 L)) (hPK : ∀ t, P t ∈ K)
    (Bad : Set ℝ) (hBad : volume Bad ≤ ENNReal.ofReal ((b - a) / 16))
    (W J : Set ℤ) (hWfin : W.Finite) (hJW : J ⊆ W) (hJcard : (1 / 4 : ℝ) * W.ncard < J.ncard)
    (hwork : ∀ x ∈ K, J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}.ncard)
    (hspan : ∀ t ∈ Ioo a b, t ∉ Bad →
      16 * {j ∈ W | ¬ SpanGood s AH P L (P t) ((64 : ℝ) ^ j)}.ncard ≤ W.ncard) :
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet P L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * (b - a) / (24 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 ∧
      (∀ i ∈ F, ∃ t ∈ Ioo a b, t ∉ Bad ∧
        cubicalRadius (P t - i.2) < (64 : ℝ) ^ i.1 / 2) := by
  classical
  let V : ℤ × Space d → Set ℝ := fun i => s21VisitSet P L ((64 : ℝ) ^ i.1) i.2
  let ι := {i : ℤ × Space d // i.1 ∈ J ∧ Work i.2 i.1 ∧
    sSup (V i) - sInf (V i) ≤ AH * s ((64 : ℝ) ^ i.1) i.2 ∧ sInf (V i) < sSup (V i) ∧
    ∃ t ∈ Ioo a b, t ∉ Bad ∧ cubicalRadius (P t - i.2) < (64 : ℝ) ^ i.1 / 2}
  let α : ι → ℝ := fun i => sInf (V i.1)
  let β : ι → ℝ := fun i => sSup (V i.1)
  have hαβ : ∀ i : ι, α i < β i := fun i => i.2.2.2.2.1
  have hcover : ∀ t ∈ Ioo a b, t ∉ Bad → ∃ i : ι, α i < t ∧ t < β i := by
    intro t ht hb
    obtain ⟨j, hjJ, z, hz, hw, hgood⟩ := s21_working_label_at_goodTime s Work P (P t) W J
      hWfin hJW hJcard (hwork (P t) (hPK t)) (hspan t ht hb)
    have hr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    have hzt : cubicalRadius (P t - z) < 3 * (64 : ℝ) ^ j := by linarith
    have ht0 : 0 < t := by linarith [ht.1]
    have htL : t < L := by linarith [ht.2]
    have hint := s21_visit_interior (r := (64 : ℝ) ^ j) (z := z) hP ht0 htL hzt
    have htV : t ∈ V (j, z) := ⟨⟨ht0.le, htL.le⟩, hzt.le⟩
    have hspanz := s21_visit_span_le (m := AH * s ((64 : ℝ) ^ j) z) ⟨t, htV⟩
      fun t₁ h₁ t₂ h₂ => hgood z hz t₁ h₁.1 t₂ h₂.1 h₁.2 h₂.2
    exact ⟨⟨(j, z), hjJ, hw, hspanz, hint.1.trans hint.2, t, ht, hb, hz⟩, hint.1, hint.2⟩
  obtain ⟨F, hdisj, hsum⟩ := t21r5_mass_of_cover hab Bad hBad α β hαβ hcover
  refine ⟨F.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨i'.2.1, i'.2.2.1⟩
  · intro i hi i' hi' hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hi'
    exact hdisj k hk k' hk' fun h => hne (by rw [h])
  · rw [Finset.sum_map]
    have hle : ∑ i ∈ F, (β i - α i) ≤ ∑ i ∈ F, AH * s ((64 : ℝ) ^ i.1.1) i.1.2 :=
      Finset.sum_le_sum fun i _ => i.2.2.2.1
    rw [← Finset.mul_sum] at hle
    rw [div_lt_iff₀ (by positivity)]
    change 7 * (b - a) < (∑ i ∈ F, s ((64 : ℝ) ^ i.1.1) i.1.2) * (24 * AH)
    nlinarith
  · intro i hi
    obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hi
    exact i'.2.2.2.2.2

/-- **SV-21.9's visited-mass property on the middle-shell crossing interval** (repair 2): as
`S21VisitedMassPropertyFar`, for good times in an interval `(a, b) ⊆ (0, L)` on which the geodesic
is `2ρR`-far from both endpoints, with bad-time volume `≤ (b-a)/16`; mass `7(b-a)/(24 A_H)`. -/
def T21R5VisitedMassPropertyShell {d : ℕ} (A B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C AH : ℝ) (J : Set ℤ) (Lmax ρ : ℝ) : Prop :=
  (∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y)) →
  ∀ (L a b : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), 0 < L → L ≤ Lmax →
    0 ≤ a → a < b → b ≤ L →
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
    ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
    volume {t | ¬ S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t} ≤
      ENNReal.ofReal ((b - a) / 16) →
    (∀ t ∈ Ioo a b, 2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
      2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q L : Space d))) →
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * (b - a) / (24 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 ∧
      (∀ i ∈ F, ∃ t ∈ Ioo a b,
        S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
        cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2)

/-- **SV-21.9's environment from the canonical density**: the dense working-label input and
`S21CanonicalSlackDensity` give the visited-mass property on crossing intervals
(`T21R5VisitedMassPropertyShell`) outside probability `Cw e^{-aw|J|} + Cs e^{-as|Win|}`. -/
theorem t21r5_env_shell_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (S : ℝ → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ)
    {C κc outerRatio AH : ℝ} (hAH : 0 < AH) (hC : 0 < C) (hκc : 0 ≤ κc)
    (hratio : 1 < outerRatio)
    (hworkI : S18DenseWorkingLabelConcentrationInput P Work G)
    (hcan : S21CanonicalSlackDensity P E s S C (C / 2) κc outerRatio AH)
    {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) :
    ∃ Cw aw Cs as : ℝ, 0 < aw ∧ 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 →
      (∀ j ∈ HigherDimLQGMetric.scaleWin η R, (64 : ℝ) ^ j / 2 ≤ ρ * R) →
      ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin η R → J ⊆ G →
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin η R).ncard < J.ncard →
        P {ω | ¬ T21R5VisitedMassPropertyShell (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
            (A * S R ω) ρ} ≤
          ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard)) +
            ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard)) := by
  obtain ⟨Cw, aw, haw, hW⟩ := hworkI
  obtain ⟨Cs, as, has, hS⟩ := s21_competitor_envelope_of_canonical P D E s S hC
    (by linarith : C / 2 < C) hκc hratio hcan hA hρ
  refine ⟨Cw, aw, Cs, as, haw, has, ?_⟩
  intro R hR η hη0 hη1 hsmall J hJW hJG hJcard
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  set F₁ := {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
    J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
      Work ω z j}.ncard}
  set F₂ := {ω | ¬ ((∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) →
      ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      L ≤ A * S R ω →
      ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
      ∀ t ∈ Icc 0 L, S21GoodTime (E ω) (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
        2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) →
        2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q L : Space d)) →
        16 * {j ∈ HigherDimLQGMetric.scaleWin η R |
          ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
            ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin η R).ncard)}
  have hsub : {ω | ¬ T21R5VisitedMassPropertyShell (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
      (A * S R ω) ρ} ⊆ F₁ ∪ F₂ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨h₁, h₂⟩ := hnot
    have hwork : ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          Work ω z j}.ncard := by
      by_contra h; exact h₁ h
    have henv := not_not.mp h₂
    apply hω
    intro hcomp L a b Q hL hLmax ha hab hb hgeo hunit hcont hBad hfar
    obtain ⟨F, h1, h2, h3, h4⟩ := t21r5_visited_mass_of_working_labels_shell
      (cappedConstraint (0 : Space d) R)
      (fun r z => s r z ω) (Work ω) hAH ha hab hb (fun t => (Q t : Space d)) hcont (fun t => (Q t).2)
      _ hBad (HigherDimLQGMetric.scaleWin η R) J hWfin hJW hJcard hwork
      (fun t ht hgood => henv hcomp L Q hLmax hgeo hunit hcont t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (not_not.mp hgood)
        (hfar t ht).1 (hfar t ht).2)
    exact ⟨F, h1, h2, h3, fun i hi => by
      obtain ⟨t, ht, hb, hz⟩ := h4 i hi
      exact ⟨t, ht, not_not.mp hb, hz⟩⟩
  calc P {ω | ¬ T21R5VisitedMassPropertyShell (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
        (A * S R ω) ρ}
      ≤ P (F₁ ∪ F₂) := measure_mono hsub
    _ ≤ P F₁ + P F₂ := measure_union_le _ _
    _ ≤ _ := add_le_add (hW R hR η hη0 hη1 J hJW hJG hJcard) (hS R hR η hη0 hη1 hsmall)

/-- **The crossing interval of the middle shell.** A path on `[0, L]`, continuous for the
Euclidean topology, which starts in `{ρ ≤ r₁}` and ends in `{ρ ≥ r₂}` (`r₁ < r₂`) has a time
interval `(a, b) ⊆ (0, L)` with `ρ(P a) ≤ r₁`, `ρ(P b) ≥ r₂` and `r₁ < ρ(P t) < r₂` on `(a, b)`:
`b` is the first time in `{ρ ≥ r₂}`, `a` the last time before `b` in `{ρ ≤ r₁}`. -/
theorem t21r5_crossing_interval {d : ℕ} (P : ℝ → Space d) {L r₁ r₂ : ℝ} (hL : 0 ≤ L)
    (hP : ContinuousOn P (Icc 0 L)) (hr : r₁ < r₂)
    (h0 : cubicalRadius (P 0 - 0) ≤ r₁) (hLr : r₂ ≤ cubicalRadius (P L - 0)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ L ∧ cubicalRadius (P a - 0) ≤ r₁ ∧
      r₂ ≤ cubicalRadius (P b - 0) ∧
      ∀ t ∈ Ioo a b, r₁ < cubicalRadius (P t - 0) ∧ cubicalRadius (P t - 0) < r₂ := by
  set f : ℝ → ℝ := fun t => cubicalRadius (P t - 0) with hf
  have hcr : Continuous (cubicalRadius : Space d → ℝ) := by unfold cubicalRadius; fun_prop
  have hfc : ContinuousOn f (Icc 0 L) := hcr.comp_continuousOn (hP.sub continuousOn_const)
  set Sb := Icc 0 L ∩ f ⁻¹' Ici r₂ with hSb
  have hSbc : IsClosed Sb := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbne : Sb.Nonempty := ⟨L, ⟨hL, le_rfl⟩, hLr⟩
  have hSbbdd : BddBelow Sb := ⟨0, fun t ht => ht.1.1⟩
  have hbS : sInf Sb ∈ Sb := hSbc.csInf_mem hSbne hSbbdd
  set b := sInf Sb with hb
  set Sa := Icc 0 b ∩ f ⁻¹' Iic r₁ with hSa
  have hSac : IsClosed Sa := (hfc.mono (Icc_subset_Icc le_rfl hbS.1.2)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic
  have hSane : Sa.Nonempty := ⟨0, ⟨le_rfl, hbS.1.1⟩, h0⟩
  have hSabdd : BddAbove Sa := ⟨b, fun t ht => ht.1.2⟩
  have haS : sSup Sa ∈ Sa := hSac.csSup_mem hSane hSabdd
  set a := sSup Sa with ha
  have hfa : f a ≤ r₁ := haS.2
  have hfb : r₂ ≤ f b := hbS.2
  have hab : a < b := by
    rcases lt_or_eq_of_le haS.1.2 with h | h
    · exact h
    · exfalso
      rw [h] at hfa
      linarith
  refine ⟨a, b, haS.1.1, hab, hbS.1.2, hfa, hfb, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra hle
    push Not at hle
    have hmem : t ∈ Sa := ⟨⟨by linarith [haS.1.1, ht.1], ht.2.le⟩, hle⟩
    have := le_csSup hSabdd hmem
    linarith [ht.1]
  · by_contra hle
    push Not at hle
    have hmem : t ∈ Sb := ⟨⟨by linarith [haS.1.1, ht.1], by linarith [ht.2, hbS.1.2]⟩, hle⟩
    have := csInf_le hSbbdd hmem
    linarith [ht.2]

/-- **Visited mass on the endpoint problem, spatial form** (repair 2). As
`s21_visited_mass_of_menu_data_far`, without any modulus or far input: the minimizing competitor
geodesic between `K₁ ⊆ {ρ + 2ρ_m R < r₁}` and `K₂ ⊆ {ρ > r₂ + 2ρ_m R}` crosses the middle shell
`{r₁ ≤ ρ ≤ r₂}` during a time interval `(a, b)` on which it is `2ρ_m R`-far from both endpoints
(triangle inequality), and `b - a ≥ ℓ₁ S` by the shell crossing bound `hcross`; the visited-mass
property is applied on `(a, b)`. -/
theorem t21r5_visited_mass_of_menu_data_shell {d : ℕ} (A : LSCMetric (Space d))
    (B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    {R C S δ ℓ₀ ℓ₁ ℓ' AH ρ r₁ r₂ : ℝ} (J : Set ℤ) (hC : 0 < C) (hS : 0 < S) (hAH : 0 < AH)
    (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ) (hδ : 320 * δ ≤ C * ℓ₁) (hℓ'₀ : ℓ' ≤ ℓ₀) (hℓ'₁ : ℓ' ≤ 2 * ℓ₁)
    (hr : r₁ < r₂) (hρR : 0 ≤ ρ * R)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ cappedConstraint 0 R) (hK₂K : K₂ ⊆ cappedConstraint 0 R)
    (hK₁r : ∀ x ∈ K₁, cubicalRadius (x - 0) + 2 * ρ * R < r₁)
    (hK₂r : ∀ x ∈ K₂, r₂ + 2 * ρ * R < cubicalRadius (x - 0))
    (hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
      ENNReal.ofReal (ℓ₁ * S) ≤ A.toExtMetric (x, y))
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hlow : ENNReal.ofReal (ℓ₀ * S) ≤ s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂)
    (hup : s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂ ≤ ENNReal.ofReal (AH * S))
    (hdisp : ENNReal.ofReal (C * (s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂).toReal -
      δ * S) ≤ s21SetDist B (cappedConstraint 0 R) K₁ K₂)
    (hvis : T21R5VisitedMassPropertyShell A.toExtMetric B s Work R C AH J (AH * S) ρ) :
    ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), ℓ' * S ≤ L ∧ L ≤ AH * S ∧
      (Q 0 : Space d) ∈ K₁ ∧ (Q L : Space d) ∈ K₂ ∧
      ConstrainedGeodesic A.toExtMetric (cappedConstraint 0 R) Q 0 L ∧
      HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) ∧
      ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
        (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
          Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
            (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
        7 * (ℓ' * S) / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 ∧
        (∀ i ∈ F, ∃ t ∈ Icc 0 L,
          S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
          2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
          2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d)) ∧
          cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2) := by
  set K := cappedConstraint (0 : Space d) R with hKdef
  set Ld := s21SetDist A.toExtMetric K K₁ K₂ with hLd
  have hfin : Ld < ⊤ := hup.trans_lt ENNReal.ofReal_lt_top
  have hLlow : ℓ₀ * S ≤ Ld.toReal := by
    have := ENNReal.toReal_mono hfin.ne hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hLup : Ld.toReal ≤ AH * S := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hLpos : 0 < Ld.toReal := lt_of_lt_of_le (mul_pos hℓ₀ hS) hLlow
  obtain ⟨Q, hQ0, hQL, hgeo, hunit, hcont⟩ := s21_exists_unitSpeed_setGeodesic A
    (s21_cappedConstraint_isCompact R) hK₁ hK₂ hK₁K hK₂K hfin hLpos
  set L := Ld.toReal with hL
  -- near-maximality of the minimizer
  have hfinB : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, B.internal K (Q x, Q y) ≠ ⊤ :=
    fun x hx y hy => s21_subarc_internal_ne_top A.toExtMetric B K Q hC hcomp hgeo.1 hunit hx hy
  have hnear : C * L - δ * S ≤ (B.internal K (Q 0, Q L)).toReal := by
    have h1 : s21SetDist B K K₁ K₂ ≤ B.internal K (Q 0, Q L) :=
      (iInf₂_le _ hQ0).trans (iInf₂_le _ hQL)
    have h2 := ENNReal.toReal_mono (hfinB 0 ⟨le_rfl, hLpos.le⟩ L ⟨hLpos.le, le_rfl⟩)
      (hdisp.trans h1)
    have h3 : C * L - δ * S ≤ (ENNReal.ofReal (C * L - δ * S)).toReal := by
      rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    exact h3.trans h2
  have hBad := badTimes_volume_le_of_unitSpeed A.toExtMetric B K Q hC (by positivity : 0 ≤ δ * S)
    (by positivity : (0 : ℝ) < C / 2) hcomp hgeo.1 hunit hnear
  -- the crossing interval of the middle shell
  have e0 := hK₁r _ hQ0
  have eL := hK₂r _ hQL
  obtain ⟨a, b, ha, hab, hb, hfa, hfb, hmid⟩ := t21r5_crossing_interval
    (fun t => (Q t : Space d)) hLpos.le hcont hr (by linarith) (by linarith)
  have hba : ℓ₁ * S ≤ b - a := by
    have hint := s21_subarc_internal_le A.toExtMetric A.toExtMetric K Q (C := 1) one_pos
      (fun x y => by rw [ENNReal.ofReal_one, one_mul]) hgeo.1 hunit ha hab.le hb
    have hle : ENNReal.ofReal (ℓ₁ * S) ≤ ENNReal.ofReal (1 * (b - a)) :=
      (hcross _ _ hfa hfb).trans ((A.toExtMetric.le_internal K _).trans hint)
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
    linarith
  have hBad' : volume {t | ¬ S21GoodTime B K Q L C (C / 2) t} ≤
      ENNReal.ofReal ((b - a) / 16) := by
    refine (measure_mono fun t ht => ?_).trans (hBad.trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hb
      exact ht (s21_goodTime_of_not_bad B K Q hfinB hb)
    · rw [div_le_iff₀ (by positivity)]
      have h1 : 320 * δ * S ≤ C * ℓ₁ * S := mul_le_mul_of_nonneg_right hδ hS.le
      have h2 : C * (ℓ₁ * S) ≤ C * (b - a) := mul_le_mul_of_nonneg_left hba hC.le
      nlinarith
  have hfar : ∀ t ∈ Ioo a b, 2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
      2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmid t ht
    constructor
    · have h := s21_cubicalRadius_sub_le' ((Q t : Space d) - (Q 0 : Space d))
        (-((Q 0 : Space d) - 0))
      rw [s21_cubicalRadius_neg, show (Q t : Space d) - (Q 0 : Space d) - -((Q 0 : Space d) - 0) =
        (Q t : Space d) - 0 by abel] at h
      linarith
    · have h := s21_cubicalRadius_sub_le' ((Q t : Space d) - 0)
        ((Q t : Space d) - (Q L : Space d))
      rw [show (Q t : Space d) - 0 - ((Q t : Space d) - (Q L : Space d)) = (Q L : Space d) - 0 by
        abel] at h
      linarith
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := hvis hcomp L a b Q hLpos hLup ha hab hb hgeo hunit hcont
    hBad' (fun t ht => ⟨(hfar t ht).1.le, (hfar t ht).2.le⟩)
  refine ⟨L, Q, ?_, hLup, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, ?_, fun i hi => ?_⟩
  · have := mul_le_mul_of_nonneg_right hℓ'₀ hS.le
    linarith
  · refine lt_of_le_of_lt ?_ hF3
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ℓ' * S ≤ 2 * (b - a) := by
      have := mul_le_mul_of_nonneg_right hℓ'₁ hS.le
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 7 * (24 * AH))
    nlinarith
  · obtain ⟨t, ht, hg, hz⟩ := hF4 i hi
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hg, (hfar t ht).1, (hfar t ht).2, hz⟩

/-- Spatial variant of `s21_visited_mass_of_menu_endpoint_far`: the spatial visited menu data
(`T21R5VisitedMenuDataShell`) on the endpoint data of the menus. -/
theorem t21r5_visited_mass_of_menu_endpoint_shell {d : ℕ} (A B : LSCMetric (Space d))
    (sLoc : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    {R C S η δ ℓ₀ ℓ₁ ℓ' AH ρ r₁ r₂ : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hS : 0 < S) (hAH : 0 < AH) (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ)
    (hδ : 320 * δ ≤ C * ℓ₁) (hℓ'₀ : ℓ' ≤ ℓ₀) (hℓ'₁ : ℓ' ≤ 2 * ℓ₁) (hr : r₁ < r₂)
    (hρR : 0 ≤ ρ * R)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)} (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂)
    (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) + 2 * ρ * R < r₁)
    (hV₂r : ∀ x ∈ V₂, r₂ + 2 * ρ * R < cubicalRadius (x - 0))
    (hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
      ENNReal.ofReal (ℓ₁ * S) ≤ A.toExtMetric (x, y))
    (hcomp : ∀ x y, B.toExtMetric (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hdata : S21MenuEndpointData A.toExtMetric B.toExtMetric (cappedConstraint 0 R) V₁ V₂ U₁ U₂
      M₁ M₂ C S η δ ℓ₀ AH)
    (hvis : T21R5VisitedMassPropertyShell A.toExtMetric B.toExtMetric sLoc Work R C AH J
      (AH * S) ρ) :
    T21R5VisitedMenuDataShell A.toExtMetric B.toExtMetric sLoc Work R C S η ℓ' AH ρ J
      V₁ V₂ U₁ U₂ M₁ M₂ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hlow, hup, hdisp⟩ := hdata
  have hK₁ := (s21EndpointSet_isCompact_of_compact B hV₁c hU₁c q₁ (η * S)).isClosed
  have hK₂ := (s21EndpointSet_isCompact_of_compact B hV₂c hU₂c q₂ (η * S)).isClosed
  have hs₁ : s21EndpointSet B.toExtMetric V₁ U₁ q₁ (η * S) ⊆ V₁ := s21EndpointSet_subset _ _ _ _ _
  have hs₂ : s21EndpointSet B.toExtMetric V₂ U₂ q₂ (η * S) ⊆ V₂ := s21EndpointSet_subset _ _ _ _ _
  obtain ⟨L, Q, h1, h2, h3, h4, h5, h6, h7, F, hF1, hF2, hF3, hF4⟩ :=
    t21r5_visited_mass_of_menu_data_shell A B.toExtMetric sLoc Work J hC hS hAH hℓ₀ hδ0 hδ hℓ'₀
      hℓ'₁ hr hρR hK₁ hK₂ (hs₁.trans hV₁K) (hs₂.trans hV₂K) (fun x hx => hV₁r x (hs₁ hx))
      (fun x hx => hV₂r x (hs₂ hx)) hcross hcomp hlow hup hdisp hvis
  exact ⟨q₁, hq₁, q₂, hq₂, L, Q, h1, h2, h3, h4, h5, h6, h7, F, hF1, hF2, hF3, hF4⟩

/-! ### Repairs 1–3: constants first, dense working labels, spatial central portion -/

/-- **SV-21.6 + SV-21.9, event level, uniform in the working predicate, spatial form** (repairs
2–3). As `s21_visited_event_of_inputs_far`, with the working predicate quantified after the
constants, the menus, the threshold and the failure set (none of which depends on it), and with no
modulus or far input: the far scale is the deterministic `ρm = (γ₂ - γ₁)/16`, and the failure set
also contains the event that the canonical metric crosses the middle shell
`{γ₁R + m ≤ ρ ≤ γ₂R - m}` (`m = (γ₂-γ₁)R/4`) in time `< b₄ S` (Lemma 13.2 at the centre `0`). The
mass scale is `min ℓ₀ (2ℓ₁)`, `ℓ₁ = b₄/C`. -/
theorem t21r5_visited_event_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (S : Ω → ℝ) (hS : ∀ ω, 0 < S ω)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) S)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ℓ₀ ρm K₁ Cm₁ K₂ Cm₂ δ₀ : ℝ, 0 < ℓ₀ ∧ 0 < ρm ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀,
      ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ P bad ≤ ENNReal.ofReal ρ ∧
        ∀ (Work : Ω → Space d → ℤ → Prop) (J : Set ℤ),
          {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (S ω) AH} ⊆
          bad ∪ {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm} ∪
            {ω | T21R5VisitedMenuDataShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C (S ω) (δ / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))} := by
  have hβ₁0 : 0 < β₁ := by linarith
  have hβ₂0 : 0 < β₂ := by linarith
  -- the crossing part first (fixes `a₀`, `ℓ₀` before `δ`)
  obtain ⟨a₀, ℓ₀, ha₀, hℓ₀, hprob⟩ := t21r5_menu_crossing_prob P (fun ω => (D ω).toExtMetric)
    (fun ω => (E ω).toExtMetric) S (fun ω => (hS ω).le) hR hC hβ₁0 hβ₁' hβ₂0 hβ₂ hγ₁ hγ hV₁γ
    hV₂γ hshell hcomp (q := ρ / 12) (by positivity)
  -- the middle shell `{r₁ ≤ ρ ≤ r₂}` and its crossing quantile (repair 2)
  set r₁ := γ₁ * R + (γ₂ * R - γ₁ * R) / 4 with hr₁
  set r₂ := γ₂ * R - (γ₂ * R - γ₁ * R) / 4 with hr₂
  have hγR : γ₁ * R < γ₂ * R := mul_lt_mul_of_pos_right hγ hR
  have hγ₁R : 0 < γ₁ * R := mul_pos hγ₁ hR
  have hr : r₁ < r₂ := by linarith
  obtain ⟨b₄, hb₄, h₄⟩ := hshell (ρ / 4) (by positivity) r₁ r₂ (by linarith) hr
  set ℓ₁ := b₄ / C with hℓ₁
  have hℓ₁0 : 0 < ℓ₁ := by positivity
  set ρm := (γ₂ - γ₁) / 16 with hρm
  have hρm0 : 0 < ρm := by rw [hρm]; linarith
  have hρmR : 2 * ρm * R = (γ₂ * R - γ₁ * R) / 8 := by rw [hρm]; ring
  have hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) + 2 * ρm * R < r₁ := by
    intro x hx; have := hV₁γ x hx; rw [hρmR]; linarith
  have hV₂r : ∀ x ∈ V₂, r₂ + 2 * ρm * R < cubicalRadius (x - 0) := by
    intro x hx; have := hV₂γ x hx; rw [hρmR]; linarith
  have hρR : 0 ≤ ρm * R := by positivity
  have hB (V : Set (Space d)) : ∀ ω x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V C x → cubicalRadius x ≤ 4 * R := by
    rintro ω x ⟨-, L, Q, -, -, t, -, -, rfl⟩
    have h := (Q t).2.2
    rwa [sub_zero] at h
  obtain ⟨K₁, Cm₁, δ₁, hδ₁, -, hmenu₁⟩ := exists_polynomial_contact_menus P
    (fun ω => (E ω).toExtMetric) U₁ S _ (by positivity) (hB V₁) hatt₁ (ζ := ρ / 4) (by positivity)
  obtain ⟨K₂, Cm₂, δ₂, hδ₂, -, hmenu₂⟩ := exists_polynomial_contact_menus P
    (fun ω => (E ω).toExtMetric) U₂ S _ (by positivity) (hB V₂) hatt₂ (ζ := ρ / 4) (by positivity)
  refine ⟨min ℓ₀ (2 * ℓ₁), ρm, K₁, Cm₁, K₂, Cm₂, min (16 * min δ₁ δ₂) (C * ℓ₁ / 320),
    lt_min hℓ₀ (by positivity), hρm0, lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < 16 * min δ₁ δ₂ := hδ.2.trans_le (min_le_left _ _)
  have hδb : δ < C * ℓ₁ / 320 := hδ.2.trans_le (min_le_right _ _)
  have hδm : δ / 16 < min δ₁ δ₂ := by linarith
  obtain ⟨W₁, hW₁, hP₁⟩ := hmenu₁ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_left _ _)⟩
  obtain ⟨W₂, hW₂, hP₂⟩ := hmenu₂ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_right _ _)⟩
  obtain ⟨u, hu1, hu2, hbad, hδu⟩ := s21_menu_threshold (η := δ / 16) (δ := δ) hC hAH ha₀
    (by linarith)
  set Bc := {ω | ¬ S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
    β₁ β₁' β₂ β₂' V₁ V₂}
  set A₁ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₁ C x → ∃ v ∈ W₁, RationalAccess (E ω).toExtMetric U₁ x v (δ / 16 * S ω)}
  set A₂ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₂ C x → ∃ v ∈ W₂, RationalAccess (E ω).toExtMetric U₂ x v (δ / 16 * S ω)}
  set F₄ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ r₁ ∧ r₂ ≤ cubicalRadius (y - 0) ∧
    (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω)} with hF₄
  refine ⟨W₁, W₂, hW₁, hW₂, u, Bc ∪ (A₁ ∪ A₂) ∪ F₄, hu1, hu2, ?_, ?_⟩
  · calc P (Bc ∪ (A₁ ∪ A₂) ∪ F₄) ≤ P Bc + (P A₁ + P A₂) + P F₄ :=
          (measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))) le_rfl)
      _ ≤ ENNReal.ofReal (3 * (ρ / 12)) + (ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4)) +
            ENNReal.ofReal (ρ / 4) :=
          add_le_add (add_le_add hprob (add_le_add hP₁ hP₂)) h₄
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · intro Work J ω hω
    by_cases hb : ω ∈ Bc ∪ (A₁ ∪ A₂) ∪ F₄
    · exact Or.inl (Or.inl hb)
    by_cases hv : T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
        (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm
    swap
    · exact Or.inl (Or.inr hv)
    right
    simp only [mem_union, not_or] at hb
    obtain ⟨⟨hcω, h₁, h₂⟩, h₄ω⟩ := hb
    have hcr : S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
        β₁ β₁' β₂ β₂' V₁ V₂ := by
      by_contra h; exact hcω h
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcr
    have hat₁ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₁ U₁ C (δ / 16 * S ω) W₁ (by by_contra h; exact h₁ h)
    have hat₂ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₂ U₂ C (δ / 16 * S ω) W₂ (by by_contra h; exact h₂ h)
    have hdata := s21_menu_data_of_cappedWitness (D ω).toExtMetric (E ω).toExtMetric hR hC
      (hS ω) hu2.le hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' (by positivity) hbad hδu hV₁ hV₂ hU₁ hU₂ hc1 hc2 hc3
      hc4 hat₁ hat₂ hω
    have hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
        ENNReal.ofReal (ℓ₁ * S ω) ≤ (D ω).toExtMetric (x, y) := by
      intro x y hx hy
      have hE : ¬ (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω) :=
        fun hlt => h₄ω ⟨x, y, hx, hy, hlt⟩
      calc ENNReal.ofReal (ℓ₁ * S ω) = ENNReal.ofReal (b₄ * S ω / C) := by
            rw [hℓ₁, div_mul_eq_mul_div]
        _ ≤ (D ω).toExtMetric (x, y) := s21_lower_of_comparison hC (not_lt.mp hE) (hc1 x y)
    exact t21r5_visited_mass_of_menu_endpoint_shell (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω)
      J hC (hS ω) hAH hℓ₀ hδ0.le (by linarith) (min_le_left _ _) (min_le_right _ _) hr hρR
      hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hV₁r hV₂r hcross hc1 hdata hv

/-- **SV-21.6/.9's transfer fields with the constants first, spatial form** (repairs 1–3). As
`s21_transfer_fields` (menu accuracy `ε^b/16`, window `Win(ε,R)`), but the mass scale `ℓ₀`, the
far scale `ρm`, the menus `W₁ ε × W₂ ε` with `≤ CM ε^{-Ecost}` elements and the thresholds
`u ε ∈ [C/2, C)` are produced before, and independently of, the working predicate; for every
working predicate with PR-SV-18's dense working-label input there is then a scale below which
near-maximal capped witnesses lie in the spatial visited menu-data event outside real probability
`p₀`. No modulus or far input. -/
theorem t21r5_transfer_fields_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH) (hS : ∀ ω, 0 < Sfun R ω)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    {p₀ b : ℝ} (hp₀ : 0 < p₀) (hb : 1 ≤ b) :
    ∃ (εMax CM Ecost ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin d → ℚ)) (u : ℝ → ℝ),
      0 < εMax ∧ 0 < ℓ₀ ∧ 0 < ρm ∧
      (∀ ε ∈ Ioo 0 εMax,
        (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost) ∧ C / 2 ≤ u ε ∧ u ε < C) ∧
      ∀ (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ), S18DenseWorkingLabelConcentrationInput P Work G →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁,
          ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard < J.ncard →
          ∃ B : Set Ω, P.real B ≤ p₀ ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R (u ε) (Sfun R ω) AH} ⊆
              B ∪
            {ω | T21R5VisitedMenuDataShell (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (ε ^ b / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin d → ℚ)))} := by
  obtain ⟨ℓ₀, ρm, K₁, Cm₁, K₂, Cm₂, δ₀, hℓ₀, hρm, hδ₀, hmain⟩ := t21r5_visited_event_shell P D E
    (Sfun R) hS
    sLoc hR hC hAH hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K
    hU₁ hU₂ hshell hcomp hatt₁ hatt₂ (ρ := p₀ / 4) (by positivity)
  choose! W₁ W₂ hW₁ hW₂ u bad hu1 hu2 hbad hincl using hmain
  set εMax := min (1 / 2) δ₀ with hεMax
  have hεMax0 : 0 < εMax := lt_min (by norm_num) hδ₀
  have hδε : ∀ ε ∈ Ioo 0 εMax, ε ^ b ∈ Ioo 0 δ₀ := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (by norm_num))
    have hεb : ε ^ b ≤ ε := by
      calc ε ^ b ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hb
        _ = ε := Real.rpow_one ε
    exact ⟨Real.rpow_pos_of_pos hε0 _, hεb.trans_lt (hε.2.trans_le (min_le_right _ _))⟩
  refine ⟨εMax, |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂), b * (K₁ + K₂), ℓ₀, ρm, fun ε => W₁ (ε ^ b),
    fun ε => W₂ (ε ^ b), fun ε => u (ε ^ b), hεMax0, hℓ₀, hρm, fun ε hε => ?_, ?_⟩
  · have hε0 : 0 < ε := hε.1
    have hδ := hδε ε hε
    refine ⟨?_, hu1 _ hδ, hu2 _ hδ⟩
    have hc1 := hW₁ _ hδ
    have hc2 := hW₂ _ hδ
    have hpow : ∀ K : ℝ, (ε ^ b / 16) ^ (-K) = 16 ^ K * ε ^ (-(b * K)) := by
      intro K
      rw [Real.div_rpow (Real.rpow_pos_of_pos hε0 _).le (by norm_num), ← Real.rpow_mul hε0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_eq_mul_inv, inv_inv, mul_comm]
      ring_nf
    rw [Finset.card_product]
    push_cast
    rw [hpow] at hc1 hc2
    have hb1 : ((W₁ (ε ^ b)).card : ℝ) ≤ |Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁))) :=
      hc1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hb2 : ((W₂ (ε ^ b)).card : ℝ) ≤ |Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂))) :=
      hc2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc ((W₁ (ε ^ b)).card : ℝ) * ((W₂ (ε ^ b)).card : ℝ)
        ≤ (|Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁)))) * (|Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂)))) :=
          mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)
      _ = |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂) * ε ^ (-(b * (K₁ + K₂))) := by
          rw [Real.rpow_add (by norm_num), show -(b * (K₁ + K₂)) = -(b * K₁) + -(b * K₂) by ring,
            Real.rpow_add hε0]
          ring
  · intro Work G hdense
    obtain ⟨Cw, aw, Cs, as, haw, has, henv⟩ := t21r5_env_shell_dense P
      (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric) sLoc Sfun Work G hAH hC hκc
      hratio hdense hcan hAH hρm
    set Cw' := max Cw 1 with hCw'
    set Cs' := max Cs 1 with hCs'
    have hCw'0 : 0 < Cw' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hCs'0 : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set N := max 0 (max (4 * Real.log (4 * Cw' / p₀) / aw) (Real.log (4 * Cs' / p₀) / as))
      with hN
    have hN0 : 0 ≤ N := le_max_left _ _
    set η₀ := min (1 / 64) (min (2 * ρm) ((64 : ℝ) ^ (-(N + 1)))) with hη₀
    have hη₀pos : 0 < η₀ :=
      lt_min (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
    refine ⟨min εMax η₀, lt_min hεMax0 hη₀pos, fun ε hε J hJW hJG hJcard => ?_⟩
    have hεM : ε ∈ Ioo 0 εMax := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hδ := hδε ε hεM
    have hη0 : 0 < ε := hε.1
    have hηη₀ : ε < η₀ := hε.2.trans_le (min_le_right _ _)
    have hη64 : ε < 1 / 64 := hηη₀.trans_le (min_le_left _ _)
    have hηρ : ε < 2 * ρm := hηη₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hηN : ε < (64 : ℝ) ^ (-(N + 1)) :=
      hηη₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsmall : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R, (64 : ℝ) ^ j / 2 ≤ ρm * R := by
      intro j hj
      have hup : (64 : ℝ) ^ j ≤ ε * R := hj.2
      have : ε * R ≤ 2 * ρm * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
      linarith
    have hbad' := henv R hR ε hη0 hη64 hsmall J hJW hJG hJcard
    set Bad' := {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
      (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * Sfun R ω) ρm} with hBad'
    have hWlong : N < ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) :=
      scaleWin_long hη0 hη64 hR hηN
    have hJlong : N / 4 < (J.ncard : ℝ) := by linarith
    have hw : Cw * Real.exp (-aw * J.ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cw' / p₀) ≤ aw * J.ncard := by
        have : 4 * Real.log (4 * Cw' / p₀) / aw ≤ N := (le_max_left _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ haw] at this
        nlinarith
      have e2 : Real.exp (-aw * J.ncard) ≤ p₀ / (4 * Cw') := by
        rw [show p₀ / (4 * Cw') = Real.exp (-Real.log (4 * Cw' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cw * Real.exp (-aw * J.ncard) ≤ Cw' * Real.exp (-aw * J.ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cw' * (p₀ / (4 * Cw')) := mul_le_mul_of_nonneg_left e2 hCw'0.le
        _ = p₀ / 4 := by field_simp
    have hs : Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cs' / p₀) ≤ as * (HigherDimLQGMetric.scaleWin ε R).ncard := by
        have : Real.log (4 * Cs' / p₀) / as ≤ N := (le_max_right _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ has] at this
        nlinarith
      have e2 : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / (4 * Cs') := by
        rw [show p₀ / (4 * Cs') = Real.exp (-Real.log (4 * Cs' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)
          ≤ Cs' * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cs' * (p₀ / (4 * Cs')) := mul_le_mul_of_nonneg_left e2 hCs'0.le
        _ = p₀ / 4 := by field_simp
    refine ⟨bad (ε ^ b) ∪ Bad', ?_, fun ω hω => ?_⟩
    · have h1 : P (bad (ε ^ b) ∪ Bad') ≤ ENNReal.ofReal p₀ := by
        calc P (bad (ε ^ b) ∪ Bad') ≤ P (bad (ε ^ b)) + P Bad' := measure_union_le _ _
          _ ≤ ENNReal.ofReal (p₀ / 4) + (ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4)) :=
              add_le_add (hbad _ hδ) (hbad'.trans (add_le_add
                (ENNReal.ofReal_le_ofReal hw) (ENNReal.ofReal_le_ofReal hs)))
          _ ≤ ENNReal.ofReal p₀ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      exact ENNReal.toReal_le_of_le_ofReal hp₀.le h1
    · rcases hincl _ hδ Work J hω with (hb | hv) | hd
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hd

/-! ### The named hypothesis and the target -/

open Classical in
/-- **The body of T21-R5's named hypothesis**, with the working-label field `WL Work G` as a
parameter (canonical rule `Ecan`, competitor `Dcomp`, optimal constant `C`, cap `AH`; no
dependence on `p_*`):

* SV-21.6's geometry (bands `β`, collars `V_i`, buffers `U_i`) and constants (`κ`, `λ`, `a`,
  menu-accuracy exponent `b ≥ 1`);
* §13's inputs used by SV-21.6 for the canonical rule: the shell crossing quantile at the centre
  `0` (`T21R5ShellCrossingAtZero`, Lemma 13.2 / §13 consequence 4) and the local core attachment
  in each buffer (`S18LocalCoreAttachmentInput`, Prop. 11.2 / Lemma 12.9 / Lemma 13.13 /
  Prop. 3.3);
* for every `ℓ₀, ρm > 0`, menu exponent `Ecost` and menus `W₁, W₂` (produced by the proved part
  `t21r5_transfer_fields_shell`): a grid-supported working predicate `Work` with the
  working-label field `WL Work G` (in `T21R5Input` PR-SV-18's dense Lemma 2.9 input; SV-21.9,
  Lemma 13.26's working events refined by the upper-range environment at scale `ρm`,
  `s21_upperEnv_of_refined`), admissible level sets `Jf ε ⊆ G` of density `> 1/4`, and
  SV-21.10–.17's step conclusions for these objects, exactly the hypotheses `hmap` (output map on
  the visited bin data), `hEv`, `hinv`, `hF`, `hshift` of `s21_transferCountData_assembled`, with
  `k`, `r` chosen after `Ecost` (`Ecost < γ r`). -/
def T21R5InputW (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    (WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    (∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- SV-21.6: §13's inputs for the canonical rule
    T21R5ShellCrossingAtZero (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p 1 0) ∧
    S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁
      (s21Unit p 1 0) (fun _ x => x ∈ V₁) ∧
    S18LocalCoreAttachmentInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂
      (s21Unit p 1 0) (fun _ x => x ∈ V₂) ∧
    -- SV-21.9's working labels and SV-21.10–.17, once `ℓ₀`, `ρm`, `Ecost` and the menus are fixed
    ∀ (ℓ₀ ρm Ecost : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ WL Work G ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ε ∈ Ioo 0 εS, ∀ g,
          S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)) ∧
        ∃ (r k : ℕ)
          (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
          (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
          (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
          0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
            2 * (p.d : ℝ) * (1 - α) ∧
          Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
            2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
          -- SV-21.10–.13: the output map on the visited bin data
          (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
            e ∈ W₁ ε ×ˢ W₂ ε →
            b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
            V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
            S21VisitedBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g)
              (ε ^ bexp / 16) ℓ₀ AH (Jf ε) V₁ V₂ U₁ U₂ e b V →
            ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
              out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
          -- SV-21.17: null-measurability of the output events
          (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
          -- SV-21.17: invariance of the output events under the pinning constant
          (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
            ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
            ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
            ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
              (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
                addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
          -- SV-21.17: Cameron–Martin bound of the counting shifts
          (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
          -- SV-21.14–.16: the shifted count
          (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
            ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
            ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
            ((((s21BinUniverse p.d b).powersetCard m).filter
                (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
              K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

/-- **T21-R5's one named hypothesis**: `T21R5InputW` with PR-SV-18's dense Lemma 2.9 input
`S18DenseWorkingLabelConcentrationInput` as the working-label field. -/
def T21R5Input (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  T21R5InputW p Ecan Dcomp C AH (S18DenseWorkingLabelConcentrationInput (normLGFLaw p.d))

/-- `T21R5InputW` is monotone in the working-label field. -/
theorem t21r5_inputW_mono {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    {WL WL' : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop}
    (hmono : ∀ Work G, WL Work G → WL' Work G) (h : T21R5InputW p Ecan Dcomp C AH WL) :
    T21R5InputW p Ecan Dcomp C AH WL' := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell, hatt₁, hatt₂, hsteps⟩ := h
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell, hatt₁, hatt₂, fun ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm => ?_⟩
  obtain ⟨Work, G, Jf, εS, hεS, hW, hrest⟩ := hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  exact ⟨Work, G, Jf, εS, hεS, hmono Work G hW, hrest⟩

/-- **PR-SV-18's fibre route to the working-label field** (`s18_denseWorking_of_fiber_i11`): the
level set is that of the levels whose working events fail with probability `≤ q₀` at every site;
the working events are null-measurable and, on a conull set `Good`, determined by the recentred
field on an open region `V z j` of the annulus `ann z (a 64^j) (b 64^j)`. -/
def T21R5WorkingFiber (p : Parameters) (a b q₀ : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) : Prop :=
  G = {j | ∀ z, normLGFLaw p.d {h | ¬ Work h z j} ≤ ENNReal.ofReal q₀} ∧
  ∃ (V : Space p.d → ℤ → TopologicalSpace.Opens (Space p.d)) (ρ : Space p.d → ℤ → ℝ)
    (Good : Distribution p.d → Prop),
    (∀ᵐ h ∂normLGFLaw p.d, Good h) ∧
    (∀ z j, (V z j : Set (Space p.d)) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) ∧
    (∀ z j, 0 < ρ z j) ∧
    (∀ z j, Metric.sphere z (ρ z j) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) ∧
    (∀ z j, NullMeasurableSet {h | Work h z j} (normLGFLaw p.d)) ∧
    (∀ z j h h', Good h → Good h' →
      e24Recentered (V z j) z (ρ z j) h = e24Recentered (V z j) z (ρ z j) h' →
      (Work h z j ↔ Work h' z j))

/-- **The named hypothesis with the fibre route** for the working labels: for one annulus ratio
`0 < a < b` and every failure level `q₀ > 0` (all other data, in particular `κ, λ, a` of the
upper-range environment, chosen after `q₀`), `T21R5InputW` with `T21R5WorkingFiber`. -/
def T21R5InputFiber (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ q₀ : ℝ, 0 < q₀ →
    T21R5InputW p Ecan Dcomp C AH (T21R5WorkingFiber p a b q₀)

/-- The fibre form gives `T21R5Input` (`s18_denseWorking_of_fiber_i11` at its own `q₀`). -/
theorem t21r5_input_of_fiber {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputFiber p Ecan Dcomp C AH) : T21R5Input p Ecan Dcomp C AH := by
  obtain ⟨a, b, ha, hab, hall⟩ := h
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_fiber_i11 p ha hab
  refine t21r5_inputW_mono (fun Work G hfib => ?_) (hall q₀ hq₀)
  obtain ⟨rfl, V, ρ, Good, hGood, hV, hρ, hS, hnull, hfib'⟩ := hfib
  exact hW Work V ρ Good hGood hV hρ hS hnull hfib'

/-- **T21-R5: `S21TransferCountData` in IF-15's consumer form**, for every `p_* > 0`, from the
comparison `E ≤ C D`, SV-21.3's canonical density (`hcan`, produced from IF-15's sublevel data
by `s21_canonicalDensity_actual_annularMetric`) and the named hypothesis `T21R5Input`. -/
theorem t21r5_transferCountData (p : Parameters) (hQ : 0 ≤ Q p) (Ecan Dcomp : Rule p)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5Input p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hshell, hatt₁, hatt₂, hsteps⟩ := hin
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t21r5_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    (s21_attachment_of_region _ (fun g => (Dcomp g).toExtMetric) _ _ V₁ U₁ C _ hatt₁)
    (s21_attachment_of_region _ (fun g => (Dcomp g).toExtMetric) _ _ V₂ U₂ C _ hatt₂)
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  obtain ⟨ε₄, hε₄, hTJ⟩ := hTW Work G hdense
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 8)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρm hAH
  set εM := min ε₁ (min ε₄ (min εS (min ε₂ (min ε₃ (1 / 64))))) with hεM
  have hεM0 : 0 < εM :=
    lt_min hε₁ (lt_min hε₄ (lt_min hεS (lt_min hε₂ (lt_min hε₃ (by norm_num)))))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h4 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₄ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hS' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h64 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  exact t21r5_transferCountData_assembled p hQ Dcomp Ecan Work W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    Jf Ev F (CM := max CM 0)
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 8)
    (by linarith : pStar / 8 + pStar / 8 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0 hα1 hK hκ₂
    hγ' hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h64 ε hε)
      exact ⟨hu1, hu2, hTJ ε (h4 ε hε) (Jf ε) hJW hJG hJd⟩)
    (fun ε hε => (hJf ε hε.1 (h64 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε g => henv ε (hS' ε hε) g) hgrid
    (fun ε hε g e b V he hb hV h2k hd => hmap ε (hS' ε hε) g e b V he hb hV h2k hd) hEv
    (fun ε hε e he b hb m hm => hinv ε (hS' ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε (hS' ε hε) e he b hb m hm)

/-! ### IF-15's consumer forms -/

namespace Interfaces

/-- IF-15's `I15S21Sublevel` (all `d`) with its last conjunct `S21TransferCountData` replaced by
T21-R5's named hypothesis `T21R5Input` (every other conjunct verbatim). -/
def T21R5Sublevel (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          T21R5Input p Ecan Dcomp C AH

/-- IF-15's `I15S21SublevelD3` (`d ≤ 3`) with `S21TransferCountData` replaced by `T21R5Input`. -/
def T21R5SublevelD3 (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          T21R5Input p Ecan Dcomp C AH

/-- **R5 in IF-15's exact form (all `d`)**: `T21R5Sublevel` gives `I15S21Sublevel`; its last
conjunct `S21TransferCountData` is `t21r5_transferCountData`, with the canonical density from the
bundle's own SV-21.3 data (`s21_canonicalDensity_actual_annularMetric`). -/
theorem t21r5_sublevel {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ} (hE : Strong p Ecan)
    (hopt : I15OptimalConstant p Ecan Dcomp C) (hsub : S21LocalSublevelInput p Ecan)
    (h : T21R5Sublevel p Ecan Dcomp C) : I15S21Sublevel p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric p hE.1.le Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hΛ hdec
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec,
    t21r5_transferCountData p hE.1.le Ecan Dcomp hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- **R5 in IF-15's exact form (`d ≤ 3`)**: `T21R5SublevelD3` gives `I15S21SublevelD3`. -/
theorem t21r5_sublevelD3 {p : Parameters} (hd3 : p.d ≤ 3) {Ecan Dcomp : Rule p} {C : ℝ}
    (hE : Strong p Ecan) (hopt : I15OptimalConstant p Ecan Dcomp C)
    (hsub : S21LocalSublevelInput p Ecan) (h : T21R5SublevelD3 p Ecan Dcomp C) :
    I15S21SublevelD3 p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric_d3 p hE.1.le hd3 Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hLu hΛ
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ,
    t21r5_transferCountData p hE.1.le Ecan Dcomp hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- IF-15's `I15S21SublevelInputs` with `T21R5Sublevel` in place of `I15S21Sublevel`. -/
def T21R5SublevelInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5Sublevel p Ecan Dcomp C

/-- IF-15's `I15S21SublevelD3Inputs` with `T21R5SublevelD3` in place of `I15S21SublevelD3`. -/
def T21R5SublevelD3Inputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5SublevelD3 p Ecan Dcomp C

theorem t21r5_sublevelInputs {p : Parameters} (h : T21R5SublevelInputs p) :
    I15S21SublevelInputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevel hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

theorem t21r5_sublevelD3Inputs {p : Parameters} (hd3 : p.d ≤ 3) (h : T21R5SublevelD3Inputs p) :
    I15S21SublevelD3Inputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevelD3 hd3 hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

/-- **Theorem 1.2's field `strongRigidity` with R5 replaced by `T21R5Input`** (all `d`):
`i15_holds_s21_sublevel_xferA` with `I15S21SublevelInputs` from `T21R5SublevelInputs`. -/
theorem t21r5_i15_holds_sublevel_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : T21R5SublevelInputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_xferA p xfer (t21r5_sublevelInputs hin)

/-- The same for `d ≤ 3` (`i15_holds_s21_sublevel_d3_xferA`). -/
theorem t21r5_i15_holds_sublevel_d3_xferA (p : Parameters) (hd3 : p.d ≤ 3)
    (xfer : XferS11InputsA p) (hin : T21R5SublevelD3Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_d3_xferA p hd3 xfer (t21r5_sublevelD3Inputs hd3 hin)

/-- **T21-R5's named hypothesis in the per-template form of `Theorem12OpenInputs6`'s field
`transferCount`**: for every canonical, strong, normalized `Ecan`, strong competitor `Dcomp`,
optimal constant `C` and positive-probability template, there are caps `AH` above any threshold
at which `T21R5Input` holds (it does not involve `κc` or `p_*`). -/
def T21R5InputField (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5Input p Ecan Dcomp C AH

/-- **R5 as `Theorem12OpenInputs6.transferCount`**: `T21R5InputField` gives
`Asm6TransferCountField` (with `pStar := pS₀`), by `t21r5_transferCountData`. -/
theorem t21r5_asm6TransferCountField (p : Parameters) (h : T21R5InputField p) :
    Asm6TransferCountField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ κc AH₀ pS₀ hκc hpS₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, pS₀, hAH₀, hpS₀, le_rfl, fun hcan =>
    t21r5_transferCountData p hE.1.le Ecan Dcomp hopt.1 hAH hpS₀ hκc.le hopt.2.1 hcan hin⟩

end Interfaces

end PositiveQMetric

#print axioms PositiveQMetric.t21r5_not_modulus_of_singular
#print axioms PositiveQMetric.t21r5_shellZero_of_all
#print axioms PositiveQMetric.t21r5_menu_crossing_prob
#print axioms PositiveQMetric.t21r5_label_upper
#print axioms PositiveQMetric.t21r5_class_bin_of_labels
#print axioms PositiveQMetric.t21r5_visited_bin_data
#print axioms PositiveQMetric.t21r5_transferCountData_assembled
#print axioms PositiveQMetric.t21r5_mass_of_cover
#print axioms PositiveQMetric.t21r5_visited_mass_of_working_labels_shell
#print axioms PositiveQMetric.t21r5_env_shell_dense
#print axioms PositiveQMetric.t21r5_crossing_interval
#print axioms PositiveQMetric.t21r5_visited_mass_of_menu_data_shell
#print axioms PositiveQMetric.t21r5_visited_mass_of_menu_endpoint_shell
#print axioms PositiveQMetric.t21r5_visited_event_shell
#print axioms PositiveQMetric.t21r5_transfer_fields_shell
#print axioms PositiveQMetric.t21r5_inputW_mono
#print axioms PositiveQMetric.t21r5_input_of_fiber
#print axioms PositiveQMetric.t21r5_transferCountData
#print axioms PositiveQMetric.Interfaces.t21r5_sublevel
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelD3
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelInputs
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelD3Inputs
#print axioms PositiveQMetric.Interfaces.t21r5_i15_holds_sublevel_xferA
#print axioms PositiveQMetric.Interfaces.t21r5_i15_holds_sublevel_d3_xferA
#print axioms PositiveQMetric.Interfaces.t21r5_asm6TransferCountField
