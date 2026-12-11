import PositiveQMetric.S15.BridgedCappedSpanConsumer
import PositiveQMetric.S18.WorkingCoverDense
import PositiveQMetric.S18.CappedToBuffered

/-!
# T18-PDb: SV-18.15's working-cover failure event `badL` (generic form)

Part (b) of `S18PairPredecessorDataR` (`S18/AssemblyPairPredecessorFieldM.lean`) asks for a
failure event `badL ε R` with `P(badL ε R) ≤ pUp/24` for all small `ε`, uniformly in `R > 0`;
its complement is what the per-realization label clause `hlabCR` may use. Taken alone, the
field is met by `badL = ∅`; its content is the choice of `badL` as the **working-cover failure**
of SV-18.15 (Proposition 13.31, text lines 4411–4422, PDF p. 83), so that outside `badL`
the working labels cover the selected geodesics.

The event is built from the two inputs of SV-18.15 in the forms that are not refuted:
* Lemma 2.9 for the working events in **dense** form (`S18DenseWorkingLabelConcentrationInput`;
  the all-`J` form is contradictory, ruling Q30): all-point half-density of working labels at
  the levels `J = Win(ε,R) ∩ G`, asked only when `J` has more than a quarter of the window's
  levels (`T18PDbMarginalDenseAt`, the marginal bound of Proposition 13.19 / Lemma 13.28);
* Lemma 13.14 in PR-SV-15's **capped** form (`S18CappedSpanEnvelopeInput`, `CappedSpanEvent`;
  the uncapped `S18SpanEnvelopeInput` forces the canonical metric to have no singular point,
  PR-SV-15's `i11_spanEnvelope_forces_nonsingular`): span bounds on geodesics of length
  `≤ Lcap s_R(0)` with clearance `ρR` from `∂K_{0,R}`, at central-half points `ρR`-separated from
  both endpoints.

Contents:
* `T18PDbMarginalDenseAt`, `T18PDbWorkingHalfDensity`, `t18pdbBadL` (the event), `t18pdb_not_badL_gen` (what its
  complement gives);
* `t18pdb_badL_measure_le`, `t18pdb_badL_real_le`: `P(badL ε R) ≤ ζ` for `ε < ε₀(ζ)`, all `R > 0`;
* deterministic consequences outside `badL`: `t18pdb_label_of_counts` (the counting step),
  `t18pdb_working_label_central` (a working label at every separated central time),
  `t18pdb_working_label_sub` (the same on any sub-geodesic: the capped span event applies to every
  time-shifted sub-geodesic), `t18pdb_working_cover_central` (SV-18.15's sum `Σ s ≥ L/(6A)`);
* `t18pdb_marginalDense_of_scaleDensity`: the record's `S18ScaleDensityAt θ Gprof ε R` with
  `θ > 1/4`, `Gprof ⊆ G` gives the marginal density.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- **Marginal density at `(ε, R)`**: the good levels `G` (levels whose working events have
marginal failure `≤ q₀`, Proposition 13.19 / Lemma 13.28) form more than a quarter of the
window `Win(ε,R)`. -/
def T18PDbMarginalDenseAt (G : Set ℤ) (ε R : ℝ) : Prop :=
  (1 / 4 : ℝ) * ((scaleWin ε R).ncard : ℝ) < ((scaleWin ε R ∩ G).ncard : ℝ)

/-- **All-point half-density of working labels** (the conclusion of Lemma 2.9 for the working
events): at every point `x` of `K_{0,R}`, at least half of the levels `j ∈ Win(ε,R) ∩ G` carry a
working label `(z, j)` with `|x - z|_∞ < 64^j/2`. -/
def T18PDbWorkingHalfDensity {d : ℕ} (Work : Space d → ℤ → Prop) (G : Set ℤ) (ε R : ℝ) : Prop :=
  ∀ x ∈ cappedConstraint (0 : Space d) R,
    (scaleWin ε R ∩ G).ncard ≤ 2 * {j ∈ scaleWin ε R ∩ G | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}.ncard

/-- **SV-18.15's working-cover failure event** at `(ε, R)`: the working labels fail their
all-point half-density while the good levels are dense, or Lemma 13.14's capped span event
(cap `Lcap`, margin `ρ`) fails for the metric `A ω` in the unit `s`. -/
def t18pdbBadL {d : ℕ} {Ω : Type*} (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) (AH Lcap ρ ε R : ℝ) : Set Ω :=
  {ω | T18PDbMarginalDenseAt G ε R ∧ ¬ T18PDbWorkingHalfDensity (Work ω) G ε R} ∪
    {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)}

/-- **What the complement of `badL` gives**: the half-density of working labels whenever the
good levels are dense, and the capped span event. -/
theorem t18pdb_not_badL_gen {d : ℕ} {Ω : Type*} {A : Ω → ExtMetric (Space d)}
    {s : ℝ → Space d → Ω → ℝ} {Work : Ω → Space d → ℤ → Prop} {G : Set ℤ} {AH Lcap ρ ε R : ℝ}
    {ω : Ω} (h : ω ∉ t18pdbBadL A s Work G AH Lcap ρ ε R) :
    (T18PDbMarginalDenseAt G ε R → T18PDbWorkingHalfDensity (Work ω) G ε R) ∧
      CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω) := by
  refine ⟨fun hD => ?_, ?_⟩
  · by_contra hc
    exact h (Or.inl ⟨hD, hc⟩)
  · by_contra hc
    exact h (Or.inr hc)

/-- **The probability of `badL`** (SV-18.15): from Lemma 2.9 for the working events in dense
form and Lemma 13.14 in capped form, for every cap `Lcap`, margin `ρ > 0` and `ζ > 0` there is
`ε₀ > 0` with `P(badL ε R) ≤ ζ` for all `ε < ε₀` and **all** `R > 0`. -/
theorem t18pdb_badL_measure_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop)
    (G : Set ℤ) {AH : ℝ} (hwork : S18DenseWorkingLabelConcentrationInput P Work G)
    (hspan : S18CappedSpanEnvelopeInput P A s AH) (Lcap : ℝ) {ρ ζ : ℝ} (hρ : 0 < ρ)
    (hζ : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      P (t18pdbBadL A s Work G AH Lcap ρ ε R) ≤ ENNReal.ofReal ζ := by
  obtain ⟨Cw, aw, haw, hW⟩ := hwork
  obtain ⟨Cs, as, has, hS⟩ := hspan Lcap ρ hρ
  have ha0 : 0 < min aw as := lt_min haw has
  have hM0 : 0 ≤ max Cw 0 + max Cs 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  set N₀ := max 0 (4 * Real.log ((max Cw 0 + max Cs 0 + 1) / ζ) / min aw as) with hN₀
  have hε₁pos : 0 < (64 : ℝ) ^ (-(N₀ + 1)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (1 / 64) ((64 : ℝ) ^ (-(N₀ + 1))), lt_min (by norm_num) hε₁pos, ?_⟩
  intro ε hε R hR
  have hε0 : 0 < ε := hε.1
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεε₁ : ε < (64 : ℝ) ^ (-(N₀ + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hWlong := scaleWin_long (R := R) hε0 hε64 hR hεε₁
  have hW0 : (0 : ℝ) ≤ ((scaleWin ε R).ncard : ℝ) := Nat.cast_nonneg _
  have h1 : P {ω | T18PDbMarginalDenseAt G ε R ∧ ¬ T18PDbWorkingHalfDensity (Work ω) G ε R} ≤
      ENNReal.ofReal (max Cw 0 * Real.exp (-(min aw as) * (((scaleWin ε R).ncard : ℝ) / 4))) := by
    by_cases hD : T18PDbMarginalDenseAt G ε R
    · have hb := hW R hR ε hε0 hε64 (scaleWin ε R ∩ G) inter_subset_left inter_subset_right hD
      refine (measure_mono ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro ω hω
        exact hω.2
      · have hJlarge : ((scaleWin ε R).ncard : ℝ) / 4 ≤ ((scaleWin ε R ∩ G).ncard : ℝ) := by
          unfold T18PDbMarginalDenseAt at hD
          linarith
        have hexp : Real.exp (-aw * ((scaleWin ε R ∩ G).ncard : ℝ)) ≤
            Real.exp (-(min aw as) * (((scaleWin ε R).ncard : ℝ) / 4)) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul (min_le_left aw as) hJlarge (by positivity) haw.le
          linarith
        exact (mul_le_mul_of_nonneg_right (le_max_left Cw 0) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hexp (le_max_right _ _))
    · have hempty : {ω | T18PDbMarginalDenseAt G ε R ∧ ¬ T18PDbWorkingHalfDensity (Work ω) G ε R} =
          ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω => hD hω.1
      rw [hempty, measure_empty]
      exact bot_le
  have h2 : P {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)} ≤
      ENNReal.ofReal (max Cs 0 * Real.exp (-(min aw as) * (((scaleWin ε R).ncard : ℝ) / 4))) := by
    refine (hS R hR ε hε0 hε64).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexpW : Real.exp (-as * ((scaleWin ε R).ncard : ℝ)) ≤
        Real.exp (-(min aw as) * (((scaleWin ε R).ncard : ℝ) / 4)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul (min_le_right aw as)
        (by linarith : ((scaleWin ε R).ncard : ℝ) / 4 ≤ ((scaleWin ε R).ncard : ℝ))
        (by positivity) has.le
      linarith
    exact (mul_le_mul_of_nonneg_right (le_max_left Cs 0) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexpW (le_max_right _ _))
  have htail := exp_tail_lt hM0 ha0 hζ hWlong
  calc P (t18pdbBadL A s Work G AH Lcap ρ ε R)
      ≤ P {ω | T18PDbMarginalDenseAt G ε R ∧ ¬ T18PDbWorkingHalfDensity (Work ω) G ε R} +
          P {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (max Cw 0 * Real.exp (-(min aw as) * (((scaleWin ε R).ncard : ℝ) / 4))) +
          ENNReal.ofReal (max Cs 0 *
            Real.exp (-(min aw as) * (((scaleWin ε R).ncard : ℝ) / 4))) := add_le_add h1 h2
    _ = ENNReal.ofReal ((max Cw 0 + max Cs 0) *
          Real.exp (-(min aw as) * (((scaleWin ε R).ncard : ℝ) / 4))) := by
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ζ := ENNReal.ofReal_le_ofReal htail.le

/-- `t18pdb_badL_measure_le` for `P.real`, the form of the field `hbadL`. -/
theorem t18pdb_badL_real_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop)
    (G : Set ℤ) {AH : ℝ} (hwork : S18DenseWorkingLabelConcentrationInput P Work G)
    (hspan : S18CappedSpanEnvelopeInput P A s AH) (Lcap : ℝ) {ρ ζ : ℝ} (hρ : 0 < ρ)
    (hζ : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      P.real (t18pdbBadL A s Work G AH Lcap ρ ε R) ≤ ζ := by
  obtain ⟨ε₀, hε₀, h⟩ := t18pdb_badL_measure_le P A s Work G hwork hspan Lcap hρ hζ
  exact ⟨ε₀, hε₀, fun ε hε R hR => ENNReal.toReal_le_of_le_ofReal hζ.le (h ε hε R hR)⟩

/-! ### Deterministic consequences outside `badL` -/

/-- **The counting step of SV-18.15** at one point `x`: if more than a quarter of the window's
levels are good, at least half of them carry a working label near `x`, and at most `1/16` of the
window's levels are span-bad for the path `P` at `x`, then some good level `j` carries a working
label `(z, j)` near `x` whose visits by `P` have span `≤ AH s_{64^j}(z)`; `z` is `3·64^j`-far
from every point `ρR`-far from `x` (once `ε < ρ/(5(√d+1))`). -/
theorem t18pdb_label_of_counts {d : ℕ} (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    (G : Set ℤ) {AH ε R ρ L : ℝ} (P : ℝ → Space d) (x : Space d) (hR : 0 < R) (hρ : 0 < ρ)
    (hε : 0 < ε) (hερ : ε < ρ / (5 * (Real.sqrt d + 1)))
    (hdens : T18PDbMarginalDenseAt G ε R)
    (hloc : (scaleWin ε R ∩ G).ncard ≤ 2 * {j ∈ scaleWin ε R ∩ G | ∃ z : Space d,
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}.ncard)
    (hspan : 16 * {j ∈ scaleWin ε R | ¬ SpanGood s AH P L x ((64 : ℝ) ^ j)}.ncard ≤
      (scaleWin ε R).ncard) :
    ∃ z : Space d, ∃ j : ℤ, j ∈ scaleWin ε R ∩ G ∧ Work z j ∧
      cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ SpanBound s AH P L z ((64 : ℝ) ^ j) ∧
      ∀ y : Space d, ρ * R ≤ dist x y → 3 * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) := by
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hWfin := s4c_scaleWin_finite hε hR
  set G₁ := {j ∈ scaleWin ε R ∩ G | ∃ z : Space d,
    cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧ Work z j} with hG₁
  set G₂ := {j ∈ scaleWin ε R | ¬ SpanGood s AH P L x ((64 : ℝ) ^ j)} with hG₂
  have hlt : G₂.ncard < G₁.ncard := by
    have h1 : ((scaleWin ε R ∩ G).ncard : ℝ) ≤ 2 * (G₁.ncard : ℝ) := by exact_mod_cast hloc
    have h2 : 16 * (G₂.ncard : ℝ) ≤ ((scaleWin ε R).ncard : ℝ) := by exact_mod_cast hspan
    have h3 : (0 : ℝ) ≤ ((scaleWin ε R).ncard : ℝ) := Nat.cast_nonneg _
    have h4 := hdens
    unfold T18PDbMarginalDenseAt at h4
    have : (G₂.ncard : ℝ) < (G₁.ncard : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨j, hj1, hj2⟩ := exists_label_of_counts hWfin (fun j hj => hj.1) hlt
  obtain ⟨hjJ, z, hz, hwork⟩ := hj1
  have hjW : j ∈ scaleWin ε R := hjJ.1
  have hspanj : SpanGood s AH P L x ((64 : ℝ) ^ j) := by
    by_contra hbad
    exact hj2 ⟨hjW, hbad⟩
  refine ⟨z, j, hjJ, hwork, hz, hspanj z hz, fun y hy => ?_⟩
  by_contra hlt3
  push Not at hlt3
  have h2 : cubicalRadius (x - y) ≤ 7 / 2 * (64 : ℝ) ^ j := by
    have := cubicalRadius_sub_le x z y
    have hc := cubicalRadius_sub_comm z y
    linarith
  have h4 : dist x y ≤ Real.sqrt d * (7 / 2 * (64 : ℝ) ^ j) := by
    rw [dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans (mul_le_mul_of_nonneg_left h2 hsd)
  have h5 := level_small (d := d) hR hρ (by norm_num : (0 : ℝ) ≤ 7 / 2) (by norm_num) hε.le hερ hjW
  linarith

/-- **A working label at every separated central time** of a capped geodesic, outside `badL`
(SV-18.15 at one time): the label's level is good, its site is within `64^j/2` of `Q t`, its
visits by `Q` on `[0, L]` have span `≤ AH s_{64^j}(z)`, and it is `3·64^j`-far from both
endpoints. -/
theorem t18pdb_working_label_central {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (G : Set ℤ) {AH Lcap ρ ε R sR L t : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hερ : ε < ρ / (5 * (Real.sqrt d + 1)))
    (hdens : T18PDbMarginalDenseAt G ε R) (hhalf : T18PDbWorkingHalfDensity Work G ε R)
    (hspan : CappedSpanEvent A s AH Lcap ρ R ε sR)
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L))
    (hcap : L ≤ Lcap * sR)
    (hclear : ∀ τ ∈ Icc 0 L, ∀ y ∉ cappedConstraint (0 : Space d) R,
      ρ * R ≤ dist (Q τ : Space d) y)
    (ht : t ∈ Icc (L / 4) (3 * L / 4))
    (hsep0 : ρ * R ≤ dist (Q t : Space d) (Q 0 : Space d))
    (hsepL : ρ * R ≤ dist (Q t : Space d) (Q L : Space d)) :
    ∃ z : Space d, ∃ j : ℤ, j ∈ scaleWin ε R ∩ G ∧ Work z j ∧
      cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧
      SpanBound s AH (fun τ => (Q τ : Space d)) L z ((64 : ℝ) ^ j) ∧
      3 * (64 : ℝ) ^ j ≤ cubicalRadius ((Q 0 : Space d) - z) ∧
      3 * (64 : ℝ) ^ j ≤ cubicalRadius ((Q L : Space d) - z) := by
  obtain ⟨z, j, hjJ, hw, hz, hsb, hfar⟩ := t18pdb_label_of_counts s Work G
    (fun τ => (Q τ : Space d)) (Q t : Space d) hR hρ hε hερ hdens (hhalf _ (Q t).2)
    (hspan L Q hgeo hunit hcap hclear t ht hsep0 hsepL)
  exact ⟨z, j, hjJ, hw, hz, hsb, hfar _ hsep0, hfar _ hsepL⟩

/-- **A working label at a central time of any capped sub-geodesic**, outside `badL`: if `Q` is
a unit-speed constrained geodesic on `[a, b]` and `[u, v] ⊆ [a, b]` has length `≤ Lcap s_R(0)`,
clearance `ρR` from `∂K_{0,R}`, and `t` is a central time of `[u, v]` with `Q t` `ρR`-far from
`Q u` and `Q v`, then some good level `j` carries a working label `(z, j)` within `64^j/2` of
`Q t`, whose visits by `Q` during `[u, v]` have span `≤ AH s_{64^j}(z)`, `3·64^j`-far from
`Q u` and `Q v`. (The capped span event applies to the time-shifted sub-geodesic.) -/
theorem t18pdb_working_label_sub {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (G : Set ℤ) {AH Lcap ρ ε R sR a b u v t : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hερ : ε < ρ / (5 * (Real.sqrt d + 1)))
    (hdens : T18PDbMarginalDenseAt G ε R) (hhalf : T18PDbWorkingHalfDensity Work G ε R)
    (hspan : CappedSpanEvent A s AH Lcap ρ R ε sR)
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q a b)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc a b))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hcap : v - u ≤ Lcap * sR)
    (hclear : ∀ τ ∈ Icc u v, ∀ y ∉ cappedConstraint (0 : Space d) R,
      ρ * R ≤ dist (Q τ : Space d) y)
    (ht : t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4))
    (hsepu : ρ * R ≤ dist (Q t : Space d) (Q u : Space d))
    (hsepv : ρ * R ≤ dist (Q t : Space d) (Q v : Space d)) :
    ∃ z : Space d, ∃ j : ℤ, j ∈ scaleWin ε R ∩ G ∧ Work z j ∧
      cubicalRadius ((Q t : Space d) - z) < (64 : ℝ) ^ j / 2 ∧
      (∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v, cubicalRadius ((Q t₁ : Space d) - z) ≤ 3 * (64 : ℝ) ^ j →
        cubicalRadius ((Q t₂ : Space d) - z) ≤ 3 * (64 : ℝ) ^ j →
        t₂ - t₁ ≤ AH * s ((64 : ℝ) ^ j) z) ∧
      3 * (64 : ℝ) ^ j ≤ cubicalRadius ((Q u : Space d) - z) ∧
      3 * (64 : ℝ) ^ j ≤ cubicalRadius ((Q v : Space d) - z) := by
  have hab : a ≤ b := hgeo.1.1
  have hfin : A.internal (cappedConstraint (0 : Space d) R) (Q a, Q b) ≠ ∞ := by
    rw [← hgeo.2, ExtMetric.len,
      curveLength_of_hasUnitSpeedOn_Icc hunit (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]
    exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q u v :=
    constrained_geodesic_subconstraint A (subset_refl _) Q hgeo hfin hau huv hvb
  have hshift := constrainedGeodesic_shift A _ hsub
  have huvI : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hunit' : HasUnitSpeedOn (A.pt ∘ fun τ => (Q (τ + u) : Space d)) (Icc 0 (v - u)) := by
    have hu : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc (0 + u) (v - u + u)) := by
      rw [zero_add, sub_add_cancel]
      exact hasUnitSpeedOn_restrict hunit huvI (fun _ _ => rfl)
    exact hasUnitSpeedOn_comp_add hu
  have hmaps : ∀ τ ∈ Icc 0 (v - u), τ + u ∈ Icc u v :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hclear' : ∀ τ ∈ Icc 0 (v - u), ∀ y ∉ cappedConstraint (0 : Space d) R,
      ρ * R ≤ dist (Q (τ + u) : Space d) y := fun τ hτ y hy => hclear _ (hmaps τ hτ) y hy
  have ht' : t - u ∈ Icc ((v - u) / 4) (3 * (v - u) / 4) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e1 : t - u + u = t := by ring
  have e2 : (0 : ℝ) + u = u := by ring
  have e3 : v - u + u = v := by ring
  have hsep0' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (0 + u) : Space d) := by
    rw [e1, e2]; exact hsepu
  have hsepL' : ρ * R ≤ dist (Q (t - u + u) : Space d) (Q (v - u + u) : Space d) := by
    rw [e1, e3]; exact hsepv
  have hS := hspan (v - u) (fun τ => Q (τ + u)) hshift hunit' hcap hclear' (t - u) ht' hsep0'
    hsepL'
  have hloc := hhalf _ (Q (t - u + u)).2
  obtain ⟨z, j, hjJ, hw, hz, hsb, hfar⟩ := t18pdb_label_of_counts s Work G
    (fun τ => (Q (τ + u) : Space d)) (Q (t - u + u) : Space d) hR hρ hε hερ hdens hloc hS
  rw [e1] at hz hfar
  refine ⟨z, j, hjJ, hw, hz, ?_, hfar _ hsepu, hfar _ hsepv⟩
  intro t₁ h₁ t₂ h₂ hv₁ hv₂
  have h₁' : t₁ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  have h₂' : t₂ - u ∈ Icc 0 (v - u) := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  have f₁ : t₁ - u + u = t₁ := by ring
  have f₂ : t₂ - u + u = t₂ := by ring
  have hv₁' : cubicalRadius ((Q (t₁ - u + u) : Space d) - z) ≤ 3 * (64 : ℝ) ^ j := by
    rw [f₁]; exact hv₁
  have hv₂' : cubicalRadius ((Q (t₂ - u + u) : Space d) - z) ≤ 3 * (64 : ℝ) ^ j := by
    rw [f₂]; exact hv₂
  have := hsb (t₁ - u) h₁' (t₂ - u) h₂' hv₁' hv₂'
  linarith

/-- The working labels of SV-18.15's cover along a path `P` on `[0, L]`: good level, working,
span-bounded along `P`, and visited by `P` within `64^j/2` at some central time. -/
def t18pdbCoverLabels {d : ℕ} (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop) (G : Set ℤ)
    (AH ε R L : ℝ) (P : ℝ → Space d) : Set (Space d × ℤ) :=
  {zj | zj.2 ∈ scaleWin ε R ∩ G ∧ Work zj.1 zj.2 ∧ SpanBound s AH P L zj.1 ((64 : ℝ) ^ zj.2) ∧
    ∃ t ∈ Icc (L / 4) (3 * L / 4), cubicalRadius (P t - zj.1) < (64 : ℝ) ^ zj.2 / 2}

/-- **SV-18.15's working cover on a capped geodesic**, outside `badL`: if the whole central half
of a unit-speed constrained geodesic of length `L ≤ Lcap s_R(0)` with clearance `ρR` is
`ρR`-far from both endpoints, finitely many distinct working labels at good levels, each visited
in the central half and with span `≤ AH s` (`t18pdbCoverLabels`), have `Σ s ≥ L/(6 AH)`. -/
theorem t18pdb_working_cover_central {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (G : Set ℤ) {AH Lcap ρ ε R sR L : ℝ} (hAH : 0 < AH)
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hερ : ε < ρ / (5 * (Real.sqrt d + 1)))
    (hdens : T18PDbMarginalDenseAt G ε R) (hhalf : T18PDbWorkingHalfDensity Work G ε R)
    (hspan : CappedSpanEvent A s AH Lcap ρ R ε sR)
    (Q : ℝ → cappedConstraint (0 : Space d) R)
    (hgeo : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun τ => (Q τ : Space d)) (Icc 0 L)) (hL : 0 < L)
    (hcont : ContinuousOn (fun τ => (Q τ : Space d)) (Icc 0 L))
    (hcap : L ≤ Lcap * sR)
    (hclear : ∀ τ ∈ Icc 0 L, ∀ y ∉ cappedConstraint (0 : Space d) R,
      ρ * R ≤ dist (Q τ : Space d) y)
    (hsep : ∀ t ∈ Icc (L / 4) (3 * L / 4), ρ * R ≤ dist (Q t : Space d) (Q 0 : Space d) ∧
      ρ * R ≤ dist (Q t : Space d) (Q L : Space d)) :
    ∃ Λ : Finset (t18pdbCoverLabels s Work G AH ε R L fun τ => (Q τ : Space d)),
      L / (6 * AH) ≤ ∑ i ∈ Λ, s ((64 : ℝ) ^ i.1.2) i.1.1 := by
  set P : ℝ → Space d := fun τ => (Q τ : Space d) with hP
  have hsp : ∀ i : t18pdbCoverLabels s Work G AH ε R L P, ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L,
      cubicalRadius (P t₁ - i.1.1) ≤ 3 * (64 : ℝ) ^ i.1.2 →
      cubicalRadius (P t₂ - i.1.1) ≤ 3 * (64 : ℝ) ^ i.1.2 →
      t₂ - t₁ ≤ AH * s ((64 : ℝ) ^ i.1.2) i.1.1 := fun i => i.2.2.2.1
  have hrad : ∀ i : t18pdbCoverLabels s Work G AH ε R L P, (0 : ℝ) < (64 : ℝ) ^ i.1.2 :=
    fun i => zpow_pos (by norm_num) _
  have hl : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i : t18pdbCoverLabels s Work G AH ε R L P,
      cubicalRadius (P t - i.1.1) < (64 : ℝ) ^ i.1.2 / 2 ∧
      3 * (64 : ℝ) ^ i.1.2 ≤ cubicalRadius (P L - i.1.1) := by
    intro t ht
    obtain ⟨z, j, hjJ, hw, hz, hsb, -, hfarL⟩ := t18pdb_working_label_central A s Work G hR hρ hε
      hερ hdens hhalf hspan Q hgeo hunit hcap hclear ht (hsep t ht).1 (hsep t ht).2
    exact ⟨⟨(z, j), hjJ, hw, hsb, t, ht, hz⟩, hz, hfarL⟩
  exact labels_cover_sum (d := d) (κ := t18pdbCoverLabels s Work G AH ε R L P) (L := L) (A := AH)
    P hL hAH hcont (fun i => i.1.1) (fun i => (64 : ℝ) ^ i.1.2)
    (fun i => s ((64 : ℝ) ^ i.1.2) i.1.1) hrad hsp hl

/-- **The record's profile-level density gives the marginal density**: if `θ > 1/4`, the profile
levels `Gprof` are good (`Gprof ⊆ G`) and the window is nonempty, `S18ScaleDensityAt θ Gprof ε R`
implies `T18PDbMarginalDenseAt G ε R`. -/
theorem t18pdb_marginalDense_of_scaleDensity {θ : ℝ} {Gprof G : Set ℤ} {ε R : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (hθ : 1 / 4 < θ) (hsub : Gprof ⊆ G) (hW : 0 < (scaleWin ε R).ncard)
    (h : S18ScaleDensityAt θ Gprof ε R) : T18PDbMarginalDenseAt G ε R := by
  have hfin : (scaleWin ε R ∩ G).Finite := (s4c_scaleWin_finite hε hR).subset inter_subset_left
  have hle : ({j ∈ scaleWin ε R | j ∈ Gprof} : Set ℤ).ncard ≤ (scaleWin ε R ∩ G).ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, hsub hj.2⟩) hfin
  have hW' : (0 : ℝ) < ((scaleWin ε R).ncard : ℝ) := by exact_mod_cast hW
  have hle' : (({j ∈ scaleWin ε R | j ∈ Gprof} : Set ℤ).ncard : ℝ) ≤
      ((scaleWin ε R ∩ G).ncard : ℝ) := by exact_mod_cast hle
  unfold S18ScaleDensityAt at h
  unfold T18PDbMarginalDenseAt
  have : (1 / 4 : ℝ) * ((scaleWin ε R).ncard : ℝ) < θ * ((scaleWin ε R).ncard : ℝ) :=
    mul_lt_mul_of_pos_right hθ hW'
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.t18pdb_not_badL_gen
#print axioms PositiveQMetric.t18pdb_badL_measure_le
#print axioms PositiveQMetric.t18pdb_badL_real_le
#print axioms PositiveQMetric.t18pdb_label_of_counts
#print axioms PositiveQMetric.t18pdb_working_label_central
#print axioms PositiveQMetric.t18pdb_working_label_sub
#print axioms PositiveQMetric.t18pdb_working_cover_central
#print axioms PositiveQMetric.t18pdb_marginalDense_of_scaleDensity
