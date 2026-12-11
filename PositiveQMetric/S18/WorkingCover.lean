import PositiveQMetric.S18.MicroscopicCover
import PositiveQMetric.S18.Inputs
import PositiveQMetric.S18.B_Inputs

/-!
# SV-18.15: the common environment — working labels cover every central portion

Proposition 13.31, before (13.26), paper text lines 4411–4422 (PDF p. 83),
blueprint SV-18.15: "On one common event of probability `≥ 1-ζ`, intersect
admissible profile levels, span-envelope levels and crossing levels. Their
densities leave a fixed positive fraction of levels. The all-point form of the
events ensures their inner balls cover a fixed central portion of the selected
`D[K]`-geodesic. Each chosen outer visit interval has `D`-length `≤ A s_i` …
Summing these intervals gives `Σ s_i ≥ c S`."

`working_cover_probability`: for a deterministic set `G` of admissible profile
levels of density `≥ 3/4` in `Win(ε,R)` (SV-18.5/SV-18.12), Lemma 2.9 applied
to the working events (`S18WorkingLabelConcentrationInput`) and Lemma 13.14
(`S18SpanEnvelopeInput`) give, for every `ζ > 0` and all small `ε` uniformly
in `R`: outside probability `ζ`, every unit-speed `D[K_R]`-geodesic whose
central half is `ρE·R`-separated from its far endpoint has a finite set of
**working** labels `(z, j)` with `Σ s_{64^j}(z) ≥ L/(6A)`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The visit-span bound of a label `(z, r)` along `Q` on `[0,L]`. -/
def SpanBound {d : ℕ} (s : ℝ → Space d → ℝ) (AH : ℝ) (Q : ℝ → Space d) (L : ℝ)
    (z : Space d) (r : ℝ) : Prop :=
  ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L, cubicalRadius (Q t₁ - z) ≤ 3 * r →
    cubicalRadius (Q t₂ - z) ≤ 3 * r → t₂ - t₁ ≤ AH * s r z

/-- SV-18.15 at one central time: the density intersection gives a working
label with its span bound and an exit after the visit. -/
theorem exists_working_label_at {d : ℕ} (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) {ε R AH ρE L t : ℝ} (Q : ℝ → Space d)
    (hWfin : (HigherDimLQGMetric.scaleWin ε R).Finite)
    (hWpos : 0 < (HigherDimLQGMetric.scaleWin ε R).ncard)
    (J : Set ℤ) (hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R)
    (hJdens : (3 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard ≤ J.ncard)
    (hsmallE : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R,
      Real.sqrt d * (7 / 2 * (64 : ℝ) ^ j) < ρE * R)
    (hloct : J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (Q t - z) < (64 : ℝ) ^ j / 2 ∧
        Work z j}.ncard)
    (hendt : ρE * R ≤ dist (Q t) (Q L))
    (hspant : 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH Q L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
          (HigherDimLQGMetric.scaleWin ε R).ncard) :
    ∃ z : Space d, ∃ j : ℤ, Work z j ∧ SpanBound s AH Q L z ((64 : ℝ) ^ j) ∧
      cubicalRadius (Q t - z) < (64 : ℝ) ^ j / 2 ∧
      3 * (64 : ℝ) ^ j ≤ cubicalRadius (Q L - z) := by
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set G₁ := {j ∈ J | ∃ z : Space d, cubicalRadius (Q t - z) < (64 : ℝ) ^ j / 2 ∧ Work z j}
  set G₂ := {j ∈ HigherDimLQGMetric.scaleWin ε R | ¬ SpanGood s AH Q L (Q t) ((64 : ℝ) ^ j)}
  have hlt : G₂.ncard < G₁.ncard := by
    have h1 : (J.ncard : ℝ) ≤ 2 * (G₁.ncard : ℝ) := by exact_mod_cast hloct
    have h2 : 16 * (G₂.ncard : ℝ) ≤ ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) := by
      exact_mod_cast hspant
    have h3 : (0 : ℝ) < (HigherDimLQGMetric.scaleWin ε R).ncard := by exact_mod_cast hWpos
    have : (G₂.ncard : ℝ) < (G₁.ncard : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨j, hj1, hj2⟩ := exists_label_of_counts hWfin (fun j hj => hj.1) hlt
  obtain ⟨hjJ, z, hz, hwork⟩ := hj1
  have hjW : j ∈ HigherDimLQGMetric.scaleWin ε R := hJW hjJ
  have hspanj : SpanGood s AH Q L (Q t) ((64 : ℝ) ^ j) := by
    by_contra hbad; exact hj2 ⟨hjW, hbad⟩
  refine ⟨z, j, hwork, hspanj z hz, hz, ?_⟩
  by_contra hlt3
  push Not at hlt3
  have h2 : cubicalRadius (Q t - Q L) ≤ 7 / 2 * (64 : ℝ) ^ j := by
    have := cubicalRadius_sub_le (Q t) z (Q L)
    have h3 : cubicalRadius (z - Q L) < 3 * (64 : ℝ) ^ j := by
      rw [cubicalRadius_sub_comm]; exact hlt3
    linarith
  have h4 : dist (Q t) (Q L) ≤ Real.sqrt d * (7 / 2 * (64 : ℝ) ^ j) := by
    rw [dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans (mul_le_mul_of_nonneg_left h2 hsd)
  linarith [hsmallE j hjW]

/-- SV-18.15, deterministic part on the common environment: every central
time has a working label, and the labels' outer visit intervals give
`Σ s ≥ L/(6A)` over a finite set of distinct working, span-bounded labels. -/
theorem working_labels_cover {d : ℕ} (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) {ε R AH ρE L : ℝ} (hAH : 0 < AH) (hL : 0 < L)
    (Q : ℝ → Space d) (hQK : ∀ t, Q t ∈ cappedConstraint (0 : Space d) R)
    (hcont : ContinuousOn Q (Icc 0 L))
    (hWfin : (HigherDimLQGMetric.scaleWin ε R).Finite)
    (hWpos : 0 < (HigherDimLQGMetric.scaleWin ε R).ncard)
    (J : Set ℤ) (hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R)
    (hJdens : (3 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard ≤ J.ncard)
    (hsmallE : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R,
      Real.sqrt d * (7 / 2 * (64 : ℝ) ^ j) < ρE * R)
    (hloc : ∀ x ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        Work z j}.ncard)
    (hend : ∀ t ∈ Icc (L / 4) (3 * L / 4), ρE * R ≤ dist (Q t) (Q L))
    (hspan : ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH Q L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
          (HigherDimLQGMetric.scaleWin ε R).ncard) :
    ∃ Λ : Finset {zj : Space d × ℤ //
        Work zj.1 zj.2 ∧ SpanBound s AH Q L zj.1 ((64 : ℝ) ^ zj.2)},
      L / (6 * AH) ≤ ∑ i ∈ Λ, s ((64 : ℝ) ^ i.1.2) i.1.1 := by
  have hlab : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i : {zj : Space d × ℤ //
        Work zj.1 zj.2 ∧ SpanBound s AH Q L zj.1 ((64 : ℝ) ^ zj.2)},
      cubicalRadius (Q t - i.1.1) < (64 : ℝ) ^ i.1.2 / 2 ∧
      3 * (64 : ℝ) ^ i.1.2 ≤ cubicalRadius (Q L - i.1.1) := by
    intro t ht
    have htI : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨z, j, hw, hsb, hz, hfar⟩ := exists_working_label_at s Work Q hWfin hWpos J hJW
      hJdens hsmallE (hloc (Q t) (hQK t)) (hend t ht) (hspan t htI)
    exact ⟨⟨(z, j), hw, hsb⟩, hz, hfar⟩
  choose lab hlab1 hlab2 using hlab
  have hsp : ∀ i : {zj : Space d × ℤ //
      Work zj.1 zj.2 ∧ SpanBound s AH Q L zj.1 ((64 : ℝ) ^ zj.2)},
      ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L, cubicalRadius (Q t₁ - i.1.1) ≤ 3 * (64 : ℝ) ^ i.1.2 →
        cubicalRadius (Q t₂ - i.1.1) ≤ 3 * (64 : ℝ) ^ i.1.2 →
        t₂ - t₁ ≤ AH * s ((64 : ℝ) ^ i.1.2) i.1.1 := fun i => i.2.2
  have hrad : ∀ i : {zj : Space d × ℤ //
      Work zj.1 zj.2 ∧ SpanBound s AH Q L zj.1 ((64 : ℝ) ^ zj.2)},
      (0 : ℝ) < (64 : ℝ) ^ i.1.2 := fun i => zpow_pos (by norm_num) _
  have hl : ∀ t ∈ Icc (L / 4) (3 * L / 4), ∃ i : {zj : Space d × ℤ //
      Work zj.1 zj.2 ∧ SpanBound s AH Q L zj.1 ((64 : ℝ) ^ zj.2)},
      cubicalRadius (Q t - i.1.1) < (64 : ℝ) ^ i.1.2 / 2 ∧
      3 * (64 : ℝ) ^ i.1.2 ≤ cubicalRadius (Q L - i.1.1) :=
    fun t ht => ⟨lab t ht, hlab1 t ht, hlab2 t ht⟩
  obtain ⟨Λ, hΛ⟩ := labels_cover_sum (d := d) (κ := {zj : Space d × ℤ //
      Work zj.1 zj.2 ∧ SpanBound s AH Q L zj.1 ((64 : ℝ) ^ zj.2)}) (L := L) (A := AH) Q hL hAH
    hcont (fun i => i.1.1) (fun i => (64 : ℝ) ^ i.1.2)
    (fun i => s ((64 : ℝ) ^ i.1.2) i.1.1) hrad hsp hl
  exact ⟨Λ, hΛ⟩

/-- SV-18.15, the common environment: for every `ζ > 0` and all small `ε`
(uniformly in `R`), if the admissible levels `G` have density `≥ 3/4` in
`Win(ε,R)`, then outside probability `ζ` every unit-speed `D[K_R]`-geodesic
whose central half is `ρE R`-separated from its far endpoint carries finitely
many distinct working, span-bounded labels with `Σ s ≥ L/(6A)`. -/
theorem working_cover_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) {AH ρE ζ : ℝ}
    (hAH : 0 < AH) (hρE : 0 < ρE) (hζ : 0 < ζ)
    (hwork : S18WorkingLabelConcentrationInput P Work G)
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
  have hLJ := hW R hR ε hε0 hε64 J hJW inter_subset_right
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

#print axioms PositiveQMetric.exists_working_label_at
#print axioms PositiveQMetric.working_labels_cover
#print axioms PositiveQMetric.working_cover_probability
