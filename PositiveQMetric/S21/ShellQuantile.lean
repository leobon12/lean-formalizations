import PositiveQMetric.S21.T21R5a

/-!
# X-ShellQ: the shell-crossing lower quantile of the canonical metric (fields 3 and 4)

Lemma 13.2 / §13 consequence 4 (SV-13.3, SV-13.12–.16): fixed annular crossings have all negative
moments **in their own unit** `s_r(z) = r^{ξQ} e^{ξ h_r(z)}`, uniformly in the scale `r` and the
centre `z`. In Lean this is `S13.lemma13_2_base_moments` (for every strong rule; proved
unconditionally in `S13/Unconditional.lean`).

* `s21_shellCrossingQuantile_canonical` (**main theorem**): for every strong rule `E` (in
  particular the canonical strong rule of field 3, under `0 < Q p`, which is part of `Strong`), the
  **moving-unit** quantile `S21ShellQuantileMoving p E`: for every failure `q > 0` and ratios
  `0 < a < b` there is `β > 0` with
  `P(∃ x y, ρ(x − z) ≤ a r, ρ(y − z) ≥ b r, E(x, y) < β s_r(z)) ≤ q` for EVERY scale `r > 0` and
  EVERY centre `z`. Proof: Markov on the first inverse moment and the a.s. radial crossing bound,
  as in `t21r5a_shellZero_strong` (which is the case `r = 1`, `z = 0`).
* Consumer forms (all corollaries of the main theorem):
  * `s21_shellZero_canonical`: `T21R5ShellCrossingAtZero (normLGFLaw p.d) E (s21Unit p R 0)` at
    every radius `R > 0` (T2's `hshell` with `Sfun R = s21Unit p R 0`; `R = 1` was
    `t21r5a_shellZero_strong`);
  * `s21_labelCert_lowerCrossing`: QAUDIT-9 §G2.3 clause (a), the lower crossing of the profile
    annulus `{ρ₁ 64^j ≤ ρ(· − z) ≤ ρ₂ 64^j}` in the unit `s21Unit p (64^j) z g`, uniformly in
    `(z, j)`;
  * `s21_macroShell_strong` / `s21_macroShell_strong_of_comp`: D3a's `hmac` event (crossing
    `11R/8 → 13R/8` at least `ℓ s_R(0)`), for `E` and, through `E ≤ C D`, for `D`.
* Field 4 (canonical `PreStrong` rules, unit `i11RawUnit p c R 0` of a rescaling profile):
  `S21/ShellQuantileCanonical.lean` (`s21_macroShell_canonicalA`, from `XferS11InputsA p`) and
  `S21/ShellQuantileCanonicalQ.lean` (`s21_macroShell_canonical`, from `0 < Q p` alone).
* The literal all-centre form with a FIXED unit, `S18ShellCrossingQuantileInput`, is FALSE for
  every strong rule and every measurable positive unit, in particular `s21Unit p R 0`
  (`S21/ShellQuantileFalse.lean`: `s21_shellQuantileInput_fixedUnit_false`,
  `s21_shellQuantileInput_s21Unit_false`); only its at-zero and moving-unit forms hold.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **The moving-unit shell-crossing quantile** (Lemma 13.2 / §13 consequence 4 as the paper uses
it): for every failure `q > 0` and ratios `0 < a < b` there is `β > 0` such that, at every scale
`r > 0` and every centre `z`, the probability that some pair `x, y` with `ρ(x − z) ≤ a r` and
`ρ(y − z) ≥ b r` has `E(x, y) < β s_r(z)` is at most `q`. The unit `s_r(z) = s21Unit p r z` moves
with the scale and the centre. -/
def S21ShellQuantileMoving (p : Parameters) (E : Rule p) : Prop :=
  ∀ q : ℝ, 0 < q → ∀ a b : ℝ, 0 < a → a < b → ∃ β : ℝ, 0 < β ∧
    ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
      normLGFLaw p.d {g | ∃ x y : Space p.d, cubicalRadius (x - z) ≤ a * r ∧
        b * r ≤ cubicalRadius (y - z) ∧
        (E g).toExtMetric (x, y) < ENNReal.ofReal (β * s21Unit p r z g)} ≤ ENNReal.ofReal q

/-- Lemma 13.2's crossing unit is `s21Unit` at positive scales. -/
theorem s21sq_crossingUnit_eq (p : Parameters) {r : ℝ} (hr : 0 < r) (z : Space p.d)
    (g : Distribution p.d) :
    S13.crossingUnit p.ξ.1 (Q p) g ⟨r, hr⟩ z = s21Unit p r z g := by
  simp [S13.crossingUnit, s21Unit, abs_of_pos hr]

/-- **X-ShellQ, main theorem: the shell-crossing lower quantile of the canonical metric**, in the
moving unit, for every strong rule (so for the canonical strong rule of field 3 under `0 < Q p`,
which `Strong` contains). Markov's inequality on Lemma 13.2's first inverse moment
(`S13.lemma13_2_base_moments`, uniform in the scale and the centre) and the a.s. radial crossing
bound (`S13.radialCross_le_dist` with `S13.ae_strong_geometry`). -/
theorem s21_shellCrossingQuantile_canonical (p : Parameters) {E : Rule p} (hE : Strong p E) :
    S21ShellQuantileMoving p E := by
  intro q hq a b ha hab
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have := (normLGFLaw_spec_holds p.d hd).1
  have hbase : IsNormalizedLGF id (normLGFLaw p.d) := (normLGFLaw_spec_holds p.d hd).2.1
  set μ := normLGFLaw p.d with hμ
  obtain ⟨Cm, hCm, hmom⟩ := S13.lemma13_2_base_moments p E hE.2.1 hE.1 hE.2.2
    (S11.srcKernel p.d) ha hab μ id hbase 1 one_pos
  -- a.s. geometry of the strong rule
  have hcov : ∀ r : Scale, ∀ᵐ h ∂μ, ∀ x y : Space p.d,
      E h (r.1 • x, r.1 • y) = E (addConst (affineComp r.1 0 h) (Q p * Real.log r.1)) (x, y) :=
    fun r => (hE.2.2 μ id hbase.1.isLGFPlusCont r 0).mono fun h hh x y => by
      simpa using hh x y
  have hgeo := S13.ae_strong_geometry p E hE.2.1 hE.1 hcov
  have hlen := hE.2.1.length μ id hbase.1.isLGFPlusCont
  set N : Set (Distribution p.d) := {h | ¬ ((E (id h)).toExtMetric.IsLength ∧
    ∀ (P : ℝ → Space p.d) (a b : ℝ), (E h).toExtMetric.IsCurve P a b →
      (E h).toExtMetric.len P a b < ⊤ →
        Bornology.IsBounded (P '' Icc a b) ∧ ContinuousOn P (Icc a b))} with hN
  have hN0 : μ N = 0 := by
    rw [← ae_iff]
    filter_upwards [hgeo, hlen] with h hg hl
    exact ⟨hl, hg.1⟩
  set β : ℝ := q / (Cm.toReal + 1) with hβ
  have hCm0 : 0 ≤ Cm.toReal := ENNReal.toReal_nonneg
  have hβ0 : 0 < β := div_pos hq (by linarith)
  refine ⟨β, hβ0, fun r hr z => ?_⟩
  have har : 0 < a * r := mul_pos ha hr
  have hbr : 0 < b * r := mul_pos (ha.trans hab) hr
  have habr : a * r ≤ b * r := mul_le_mul_of_nonneg_right hab.le hr.le
  have h1 := hmom ⟨r, hr⟩ z
  simp only [id, ENNReal.rpow_one] at h1
  set f : Distribution p.d → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (S13.crossingUnit p.ξ.1 (Q p) g ⟨r, hr⟩ z) /
      S13.cross (E g).toExtMetric z (a * r) (b * r) with hf
  have hfm : Measurable f := by
    refine Measurable.div (ENNReal.measurable_ofReal.comp ?_)
      (S13.measurable_cross_rule p E hE.2.1.borel z _ _)
    exact measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left r z)))
  have hsub : {g | ∃ x y : Space p.d, cubicalRadius (x - z) ≤ a * r ∧
      b * r ≤ cubicalRadius (y - z) ∧
      (E g).toExtMetric (x, y) < ENNReal.ofReal (β * s21Unit p r z g)} ⊆
      {g | ENNReal.ofReal β⁻¹ ≤ f g} ∪ N := by
    rintro g ⟨x, y, hx, hy, hxy⟩
    by_cases hg : g ∈ N
    · exact Or.inr hg
    · left
      simp only [hN, mem_ofPred_eq, not_not, id] at hg
      obtain ⟨hL, hcurve⟩ := hg
      have hcont : ∀ {P : ℝ → Space p.d}, (E g).toExtMetric.IsCurve P 0 1 →
          (E g).toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1) :=
        fun hP hl => (hcurve _ 0 1 hP hl).2
      have hrad := S13.radialCross_le_dist (E g) hL hcont
        (HigherDimLQGMetric.DGZ.continuous_linfDist z) habr (x := x) (y := y) hx hy
      have hcross : S13.cross (E g).toExtMetric z (a * r) (b * r) ≤ (E g).toExtMetric (x, y) := by
        rw [S13.cross_eq_level_iInf _ _ har hbr]
        exact hrad
      have hs := s21Unit_pos p hr z g
      have hlt : S13.cross (E g).toExtMetric z (a * r) (b * r) ≤
          ENNReal.ofReal (β * s21Unit p r z g) := (hcross.trans hxy.le)
      show ENNReal.ofReal β⁻¹ ≤ f g
      simp only [hf, s21sq_crossingUnit_eq p hr z g]
      calc ENNReal.ofReal β⁻¹ = ENNReal.ofReal (s21Unit p r z g) /
            ENNReal.ofReal (β * s21Unit p r z g) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            field_simp
        _ ≤ ENNReal.ofReal (s21Unit p r z g) / S13.cross (E g).toExtMetric z (a * r) (b * r) :=
            ENNReal.div_le_div_left hlt _
  have hβinv : ENNReal.ofReal β⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  calc μ _ ≤ μ ({g | ENNReal.ofReal β⁻¹ ≤ f g} ∪ N) := measure_mono hsub
    _ ≤ μ {g | ENNReal.ofReal β⁻¹ ≤ f g} + μ N := measure_union_le _ _
    _ = μ {g | ENNReal.ofReal β⁻¹ ≤ f g} := by rw [hN0, add_zero]
    _ ≤ (∫⁻ g, f g ∂μ) / ENNReal.ofReal β⁻¹ :=
        meas_ge_le_lintegral_div hfm.aemeasurable hβinv ENNReal.ofReal_ne_top
    _ ≤ Cm / ENNReal.ofReal β⁻¹ := by gcongr
    _ = Cm * ENNReal.ofReal β := by
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hβ0), inv_inv]
    _ ≤ ENNReal.ofReal Cm.toReal * ENNReal.ofReal β := by
        rw [ENNReal.ofReal_toReal hCm.ne]
    _ = ENNReal.ofReal (Cm.toReal * β) := (ENNReal.ofReal_mul hCm0).symm
    _ ≤ ENNReal.ofReal q := by
        apply ENNReal.ofReal_le_ofReal
        rw [hβ, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

/-! ### Consumer forms -/

/-- The moving-unit quantile at a fixed centre `z` and scale `R`, with absolute radii
`0 < r₁ < r₂`: the shell `{r₁ ≤ ρ(· − z) ≤ r₂}` in the unit `s_R(z)`. -/
theorem s21_shellQuantile_at (p : Parameters) {E : Rule p} (hE : Strong p E) {R : ℝ}
    (hR : 0 < R) (z : Space p.d) :
    ∀ q : ℝ, 0 < q → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∃ β : ℝ, 0 < β ∧
      normLGFLaw p.d {g | ∃ x y : Space p.d, cubicalRadius (x - z) ≤ r₁ ∧
        r₂ ≤ cubicalRadius (y - z) ∧
        (E g).toExtMetric (x, y) < ENNReal.ofReal (β * s21Unit p R z g)} ≤ ENNReal.ofReal q := by
  intro q hq r₁ r₂ hr₁ hr
  obtain ⟨β, hβ, h⟩ := s21_shellCrossingQuantile_canonical p hE q hq (r₁ / R) (r₂ / R)
    (div_pos hr₁ hR) (div_lt_div_of_pos_right hr hR)
  refine ⟨β, hβ, ?_⟩
  have e₁ : r₁ / R * R = r₁ := div_mul_cancel₀ r₁ hR.ne'
  have e₂ : r₂ / R * R = r₂ := div_mul_cancel₀ r₂ hR.ne'
  have := h R hR z
  rw [e₁, e₂] at this
  exact this

/-- **T2's `hshell` at every radius** (`t2att_transfer_fields_shell`, `t2att_midMenuInput_band`):
`T21R5ShellCrossingAtZero (normLGFLaw p.d) E (Sfun R)` with `Sfun R = s21Unit p R 0`, for every
strong rule. -/
theorem s21_shellZero_canonical (p : Parameters) {E : Rule p} (hE : Strong p E) {R : ℝ}
    (hR : 0 < R) :
    T21R5ShellCrossingAtZero (normLGFLaw p.d) (fun g => (E g).toExtMetric) (s21Unit p R 0) :=
  s21_shellQuantile_at p hE hR 0

/-- The same, in the exact binder form of `t2att_transfer_fields_shell`
(`Sfun := fun R g => s21Unit p R 0 g`). -/
theorem s21_shellZero_canonical_Sfun (p : Parameters) {E : Rule p} (hE : Strong p E) {R : ℝ}
    (hR : 0 < R) :
    T21R5ShellCrossingAtZero (normLGFLaw p.d) (fun g => (E g).toExtMetric)
      ((fun R g => s21Unit p R 0 g) R) :=
  s21_shellZero_canonical p hE hR

/-- **QAUDIT-9 §G2.3, clause (a) of the label certificate**: the lower crossing of the profile
annulus `{ρ₁ 64^j ≤ ρ(· − z) ≤ ρ₂ 64^j}` in the label's own unit `s21Unit p (64^j) z g`. For every
failure `pa > 0` and `0 < ρ₁ < ρ₂` one quantile `aG > 0` serves every site `z` and level `j`. -/
theorem s21_labelCert_lowerCrossing (p : Parameters) {E : Rule p} (hE : Strong p E) :
    ∀ pa : ℝ, 0 < pa → ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ < ρ₂ → ∃ aG : ℝ, 0 < aG ∧
      ∀ (z : Space p.d) (j : ℤ), normLGFLaw p.d {g | ¬ ∀ x y : Space p.d,
        cubicalRadius (x - z) ≤ ρ₁ * (64 : ℝ) ^ j → ρ₂ * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
        ENNReal.ofReal (aG * s21Unit p ((64 : ℝ) ^ j) z g) ≤ (E g).toExtMetric (x, y)} ≤
        ENNReal.ofReal pa := by
  intro pa hpa ρ₁ ρ₂ hρ₁ hρ
  obtain ⟨aG, haG, h⟩ := s21_shellCrossingQuantile_canonical p hE pa hpa ρ₁ ρ₂ hρ₁ hρ
  refine ⟨aG, haG, fun z j => ?_⟩
  refine (measure_mono ?_).trans (h ((64 : ℝ) ^ j) (zpow_pos (by norm_num) j) z)
  intro g hg
  simp only [mem_ofPred_eq, not_forall, not_le] at hg
  obtain ⟨x, y, hx, hy, hlt⟩ := hg
  exact ⟨x, y, hx, hy, hlt⟩

/-- **D3a's macroscopic shell crossing `hmac`** (`t18pdc3a_labelGeometry`, report D3a-Geometry
§4) for a strong rule `E` in the unit `s_R(0) = s21Unit p R 0`: for every failure `q > 0` there is
`ℓ > 0` such that, at every radius `R > 0`, outside probability `q` every pair `a, c` with
`ρ(a) = 11R/8` and `ρ(c) = 13R/8` has `E(a, c) ≥ ℓ s_R(0)`. -/
theorem s21_macroShell_strong (p : Parameters) {E : Rule p} (hE : Strong p E) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      normLGFLaw p.d {g | ¬ ∀ a c : Space p.d, cubicalRadius a = 11 * R / 8 →
        cubicalRadius c = 13 * R / 8 →
        ENNReal.ofReal (ℓ * s21Unit p R 0 g) ≤ (E g).toExtMetric (a, c)} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, h⟩ := s21_shellCrossingQuantile_canonical p hE q hq (11 / 8) (13 / 8)
    (by norm_num) (by norm_num)
  refine ⟨ℓ, hℓ, fun R hR => (measure_mono ?_).trans (h R hR 0)⟩
  intro g hg
  simp only [mem_ofPred_eq, not_forall, not_le] at hg
  obtain ⟨a, c, ha, hc, hlt⟩ := hg
  refine ⟨a, c, ?_, ?_, hlt⟩
  · rw [sub_zero, ha]; linarith
  · rw [sub_zero, hc]; linarith

/-- A quantile for `E` gives one for `D` through `E ≤ C D` (a.s., all pairs). -/
theorem s21_macroShell_of_comp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D E : Ω → ExtMetric (Space d)} {s : ℝ → Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    (hE : ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      P {ω | ¬ ∀ a c : Space d, cubicalRadius a = 11 * R / 8 → cubicalRadius c = 13 * R / 8 →
        ENNReal.ofReal (ℓ * s R ω) ≤ E ω (a, c)} ≤ ENNReal.ofReal q) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      P {ω | ¬ ∀ a c : Space d, cubicalRadius a = 11 * R / 8 → cubicalRadius c = 13 * R / 8 →
        ENNReal.ofReal (ℓ * s R ω) ≤ D ω (a, c)} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, h⟩ := hE q hq
  refine ⟨ℓ / C, div_pos hℓ hC, fun R hR => (measure_mono_ae ?_).trans (h R hR)⟩
  filter_upwards [hcomp] with ω hω hbad hgood
  apply hbad
  intro a c ha hc
  have h1 := hgood a c ha hc
  rw [show ℓ / C * s R ω = ℓ * s R ω / C by ring]
  exact s21_lower_of_comparison hC h1 (hω a c)

/-- D3a's `hmac` for the competitor `D` of a strong `E` with `E ≤ C D`. -/
theorem s21_macroShell_strong_of_comp (p : Parameters) {D E : Rule p} (hE : Strong p E)
    {C : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y)) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      normLGFLaw p.d {g | ¬ ∀ a c : Space p.d, cubicalRadius a = 11 * R / 8 →
        cubicalRadius c = 13 * R / 8 →
        ENNReal.ofReal (ℓ * s21Unit p R 0 g) ≤ (D g).toExtMetric (a, c)} ≤ ENNReal.ofReal q :=
  s21_macroShell_of_comp (s := fun R g => s21Unit p R 0 g) hC hcomp (s21_macroShell_strong p hE)

end PositiveQMetric

#print axioms PositiveQMetric.s21_shellCrossingQuantile_canonical
#print axioms PositiveQMetric.s21_shellZero_canonical
#print axioms PositiveQMetric.s21_labelCert_lowerCrossing
#print axioms PositiveQMetric.s21_macroShell_strong
#print axioms PositiveQMetric.s21_macroShell_strong_of_comp
