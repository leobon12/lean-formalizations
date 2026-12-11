import PositiveQMetric.S18.WorkingCover

/-!
# SV-18.15: the working-label input in dense form

`S18WorkingLabelConcentrationInput` (S18/Inputs.lean) has the same all-`J` shape as
`S18LocalLabelConcentrationInput`, which E-24 found contradictory (finding F1, ruling Q26): a
failure bound `C e^{-a|J|}` for **every** level set `J ⊆ Win(ε,R) ∩ G`. For level sets of a fixed
size `N₀` the bound is a fixed number, while the capped constraint contains more and more cells as
the window deepens. `s18_workingAllJ_false` shows that the input is false as soon as, for every
`N₀ ≥ 1`, there are level sets of size `N₀` and arbitrarily many points whose "no working label at
any level of `J`" events have probability `≥ δ` and are decorrelated (`P(none occurs) ≤ (1-δ)^n`,
true for independent cells).

Its only consumer, `working_cover_probability`, applies it to `J = Win(ε,R) ∩ G` of density
`≥ 3/4`. The dense form `S18DenseWorkingLabelConcentrationInput` asks the bound only for
`|J| > |Win|/4`; `working_cover_probability_dense` is the consumer with it (same conclusion), and
`s18_denseWorking_of_all` is the implication from the original.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- **The dense form of SV-18.15's working-label input**: the original restricted to level sets
`J ⊆ Win(ε,R) ∩ G` with more than a quarter of the window's levels. -/
def S18DenseWorkingLabelConcentrationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) : Prop :=
  ∃ Cw aw : ℝ, 0 < aw ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
    J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
    (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ) →
    P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        Work ω z j}.ncard} ≤ ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard))

/-- The original input implies the dense one. -/
theorem s18_denseWorking_of_all {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Work : Ω → Space d → ℤ → Prop} {G : Set ℤ}
    (h : S18WorkingLabelConcentrationInput P Work G) :
    S18DenseWorkingLabelConcentrationInput P Work G := by
  obtain ⟨Cw, aw, haw, hW⟩ := h
  exact ⟨Cw, aw, haw, fun R hR ε hε hε64 J hJW hJG _ => hW R hR ε hε hε64 J hJW hJG⟩

open Classical in
/-- **The all-`J` working input forces `1 ≤ C e^{-a N₀}`** for every level-set size `N₀` at
which there are, for every `n`, `n` decorrelated cells in the capped constraint each missing a
working label at all levels of some `J ⊆ Win ∩ G` of size `N₀` with probability `≥ δ`. -/
theorem s18_workingAllJ_constant_ge_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ)
    (hW : S18WorkingLabelConcentrationInput P Work G) :
    ∃ Cw aw : ℝ, 0 < aw ∧ ∀ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ → 0 < δ → δ ≤ 1 →
      (∀ n : ℕ, ∃ (R ε : ℝ) (J : Set ℤ) (x : Fin n → Space d),
        0 < R ∧ 0 < ε ∧ ε < 1 / 64 ∧ J ⊆ HigherDimLQGMetric.scaleWin ε R ∧ J ⊆ G ∧
        J.ncard = N₀ ∧ (∀ i, x i ∈ cappedConstraint (0 : Space d) R) ∧
        P (⋂ i, {ω | ∀ j ∈ J, ¬ ∃ z : Space d, cubicalRadius (x i - z) < (64 : ℝ) ^ j / 2 ∧
          Work ω z j}ᶜ) ≤ ENNReal.ofReal ((1 - δ) ^ n)) →
      1 ≤ Cw * Real.exp (-aw * N₀) := by
  obtain ⟨Cw, aw, haw, hL⟩ := hW
  refine ⟨Cw, aw, haw, fun N₀ δ hN₀ hδ hδ1 hcells => ?_⟩
  by_contra hlt
  push Not at hlt
  set β := max (Cw * Real.exp (-aw * N₀)) 0 with hβ
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hβ1 : β < 1 := max_lt hlt one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 1 - β) (by linarith : 1 - δ < 1)
  obtain ⟨R, ε, J, x, hR, hε, hε64, hJW, hJG, hJcard, hx, hnone⟩ := hcells n
  have hbound := hL R hR ε hε hε64 J hJW hJG
  set S := ⋂ i, {ω | ∀ j ∈ J, ¬ ∃ z : Space d, cubicalRadius (x i - z) < (64 : ℝ) ^ j / 2 ∧
    Work ω z j}ᶜ with hS
  have hsub : Sᶜ ⊆ {ω | ¬ ∀ y ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (y - z) < (64 : ℝ) ^ j / 2 ∧
        Work ω z j}.ncard} := by
    intro ω hω hall
    rw [hS, compl_iInter] at hω
    obtain ⟨i, hi⟩ := mem_iUnion.1 hω
    rw [compl_compl] at hi
    have h1 := hall (x i) (hx i)
    have hempty : {j ∈ J | ∃ z : Space d, cubicalRadius (x i - z) < (64 : ℝ) ^ j / 2 ∧
        Work ω z j} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun j hj => hi j hj.1 hj.2
    rw [hempty, Set.ncard_empty, hJcard] at h1
    omega
  have h1 : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le _ _
  have h2 : P Sᶜ ≤ ENNReal.ofReal β :=
    (measure_mono hsub).trans (hbound.trans (ENNReal.ofReal_le_ofReal (by
      rw [hJcard]; exact le_max_left _ _)))
  have h3 := h1.trans (add_le_add hnone h2)
  rw [← ENNReal.ofReal_add (pow_nonneg (by linarith) n) hβ0, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  linarith

open Classical in
/-- **The all-`J` working input is contradictory under decorrelated cells**: if the cell
hypothesis of `s18_workingAllJ_constant_ge_one` holds for every size `N₀ ≥ 1` (with one
`δ > 0`), `S18WorkingLabelConcentrationInput` is false. -/
theorem s18_workingAllJ_false {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcells : ∀ N₀ n : ℕ, 1 ≤ N₀ → ∃ (R ε : ℝ) (J : Set ℤ) (x : Fin n → Space d),
        0 < R ∧ 0 < ε ∧ ε < 1 / 64 ∧ J ⊆ HigherDimLQGMetric.scaleWin ε R ∧ J ⊆ G ∧
        J.ncard = N₀ ∧ (∀ i, x i ∈ cappedConstraint (0 : Space d) R) ∧
        P (⋂ i, {ω | ∀ j ∈ J, ¬ ∃ z : Space d, cubicalRadius (x i - z) < (64 : ℝ) ^ j / 2 ∧
          Work ω z j}ᶜ) ≤ ENNReal.ofReal ((1 - δ) ^ n)) :
    ¬ S18WorkingLabelConcentrationInput P Work G := by
  intro hW
  obtain ⟨Cw, aw, haw, hge⟩ := s18_workingAllJ_constant_ge_one P Work G hW
  have htend : Filter.Tendsto (fun N : ℕ => Cw * Real.exp (-aw * N)) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop haw)).const_mul Cw
    simpa [Function.comp_def, neg_mul] using h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds one_pos))
  have h1 := hge (max N 1) δ (le_max_right _ _) hδ hδ1 (hcells (max N 1) · (le_max_right _ _))
  have h2 := hN (max N 1) (le_max_left _ _)
  linarith

/-- **SV-18.15 with the dense working-label input**: `working_cover_probability` with
`S18DenseWorkingLabelConcentrationInput`; the input is applied only to `J = Win(ε,R) ∩ G`,
which has more than a quarter of the window's levels. Same conclusion. -/
theorem working_cover_probability_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) {AH ρE ζ : ℝ}
    (hAH : 0 < AH) (hρE : 0 < ρE) (hζ : 0 < ζ)
    (hwork : S18DenseWorkingLabelConcentrationInput P Work G)
    (hspanI : S18SpanEnvelopeInput P D s AH) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, 0 < R → ∀ ε ∈ Ioo 0 ε₀,
      (3 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard ≤
        (HigherDimLQGMetric.scaleWin ε R ∩ G).ncard →
      P {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        0 < L → ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
        (∀ t ∈ Icc (L / 4) (3 * L / 4), ρE * R ≤ dist (Q t : Space d) (Q L : Space d)) →
        ∃ Λ : Finset {zj : Space d × ℤ // Work ω zj.1 zj.2 ∧
          SpanBound (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L zj.1
            ((64 : ℝ) ^ zj.2)},
          L / (6 * AH) ≤ ∑ i ∈ Λ, s ((64 : ℝ) ^ i.1.2) i.1.1 ω} ≤ ENNReal.ofReal ζ := by
  obtain ⟨Cw, aw, haw, hW⟩ := hwork
  obtain ⟨Cs, as, has, hS⟩ := hspanI
  have ha0 : 0 < min aw as := lt_min haw has
  have hM0 : 0 ≤ max Cw 0 + max Cs 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  set N₀ := max 0 (4 * Real.log ((max Cw 0 + max Cs 0 + 1) / ζ) / min aw as) with hN₀
  have hε₂pos : 0 < ρE / (5 * (Real.sqrt d + 1)) := div_pos hρE (by positivity)
  have hε₁pos : 0 < (64 : ℝ) ^ (-(N₀ + 1)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (1 / 64) (min ((64 : ℝ) ^ (-(N₀ + 1))) (ρE / (5 * (Real.sqrt d + 1)))),
    lt_min (by norm_num) (lt_min hε₁pos hε₂pos), ?_⟩
  intro R hR ε hε hdens
  have hε0 : 0 < ε := hε.1
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεε₁ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₂ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε0 hR
  have hWlong := scaleWin_long (R := R) hε0 hε64 hR hεε₁
  have hWpos : 0 < (HigherDimLQGMetric.scaleWin ε R).ncard := by
    have : (0 : ℝ) < (HigherDimLQGMetric.scaleWin ε R).ncard :=
      lt_of_le_of_lt (le_max_left _ _) hWlong
    exact_mod_cast this
  set J := HigherDimLQGMetric.scaleWin ε R ∩ G with hJ
  have hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R := inter_subset_left
  have hJdense : (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ) := by
    have h0 : (0 : ℝ) < (HigherDimLQGMetric.scaleWin ε R).ncard := by exact_mod_cast hWpos
    have h1 : (3 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard ≤ J.ncard := by
      rw [hJ]; exact hdens
    linarith
  have hLJ := hW R hR ε hε0 hε64 J hJW inter_subset_right hJdense
  have hSW := hS R hR ε hε0 hε64
  have hincl : {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        0 < L → ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
        (∀ t ∈ Icc (L / 4) (3 * L / 4), ρE * R ≤ dist (Q t : Space d) (Q L : Space d)) →
        ∃ Λ : Finset {zj : Space d × ℤ // Work ω zj.1 zj.2 ∧
          SpanBound (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L zj.1
            ((64 : ℝ) ^ zj.2)},
          L / (6 * AH) ≤ ∑ i ∈ Λ, s ((64 : ℝ) ^ i.1.2) i.1.1 ω} ⊆
      {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          Work ω z j}.ncard} ∪
      {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
            ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    apply hω
    intro L Q hgeo hunit hL hcont hend
    exact working_labels_cover (fun r z => s r z ω) (Work ω) hAH hL (fun τ => (Q τ : Space d))
      (fun t => (Q t).2) hcont hWfin hWpos J hJW (by rw [hJ]; exact hdens)
      (fun j hj => level_small hR hρE (by norm_num) (by norm_num) hε0.le hεε₂ hj)
      hnot.1 hend (hnot.2 L Q hgeo hunit)
  have hupper := (measure_mono (μ := P) hincl).trans (measure_union_le (μ := P) _ _)
  have hupper' := hupper.trans (add_le_add hLJ hSW)
  have hW0 : (0 : ℝ) ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := Nat.cast_nonneg _
  have hJlarge : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤ J.ncard := by
    rw [hJ]; linarith
  have hexpJ : Real.exp (-aw * J.ncard) ≤
      Real.exp (-(min aw as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_left aw as) hJlarge (by positivity) haw.le
    linarith
  have hexpW : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤
      Real.exp (-(min aw as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_right aw as)
      (by linarith : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤
        (HigherDimLQGMetric.scaleWin ε R).ncard) (by positivity) has.le
    linarith
  have hsum : ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard)) +
      ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)) ≤
      ENNReal.ofReal ((max Cw 0 + max Cs 0) *
        Real.exp (-(min aw as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4))) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cw 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpJ (le_max_right _ _))))
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cs 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpW (le_max_right _ _))))
  have htail := exp_tail_lt hM0 ha0 hζ hWlong
  exact (hupper'.trans hsum).trans (ENNReal.ofReal_le_ofReal htail.le)

end PositiveQMetric

#print axioms PositiveQMetric.s18_denseWorking_of_all
#print axioms PositiveQMetric.s18_workingAllJ_constant_ge_one
#print axioms PositiveQMetric.s18_workingAllJ_false
#print axioms PositiveQMetric.working_cover_probability_dense
