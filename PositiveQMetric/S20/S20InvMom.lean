import PositiveQMetric.S20.B2_09Event
import PositiveQMetric.S21.ShellQuantile

/-!
# S20-InvMom: §20's input "all inverse crossing moments" for every strong rule

Paper p. 90, text lines 4786–4788 (proof of Proposition 13.40, SV-20.9): "All inverse crossing
moments also give, for any fixed `η > 0`, `X_r(w) ≥ r^η s_r(w)` simultaneously at every such center
and candidate radius, eventually almost surely." The probabilistic input behind this sentence is
`S20InverseCrossingMomentInput` (`S20/B2_Inputs.lean:33`), consumed by `s20_ae_gridCrossings`
(`S20/B2_09Event.lean`), hence by `s20_09_ae_smallReplacements` and `s20_ae_protected_trees`
(`S20/B2_Composed.lean`).

Here it is **proved** for every strong rule `E` (so for field 3's canonical strong rule `Ecan`, and
for the strong competitor `Dcomp` as well), with the paper's unit
`s_r(z) = r^{ξQ} e^{ξ h_r(z)} = s21Unit p r z g` (paper 2740–2741, "for a strong assignment
`c_r = r^{ξQ}`"):

* `s20InverseCrossingMomentInput_holds`: on the law `normLGFLaw p.d` of the normalized field,
  `S20InverseCrossingMomentInput (normLGFLaw p.d) (fun g => (E g).toExtMetric)
    (fun g r z => s21Unit p r z g)`;
* `s20InverseCrossingMomentInput_holds_of_field`: the same on every probability space carrying a
  normalized field `h` (`E ω = E (h ω)`, unit `s21Unit p r z (h ω)`), by the law identity
  `l9b_map_eq_normLGFLaw` and `Measure.le_map_apply` (no measurability of the event is needed).

Proof: Lemma 13.2 (`S13.lemma13_2_base_moments`, proved unconditionally for every strong rule)
bounds `E[(s_r(z) / cross_E(z; a r, b r))^q]` by `C_q` uniformly in `r` and `z`. Off a null set
every pair `y ∈ B_r(w)`, `z ∉ B_{2r}(w)` has `E(y, z) ≥ cross_E(w; r, 2r)` (`S13.radialCross_le_dist`
with `S13.ae_strong_geometry`). Markov's inequality on the `q`-th power with level `t^{-q}`,
`t = r^η ∈ (0, 1]`, gives `P(X_r(w) < t s_r(w)) ≤ C_q t^q` (`s20im_crossing_tail`), uniformly in
`η`, which is the input's quantifier order (`C_p` before `w`, `m`, `η`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- Points of the open sup-norm box `B_r(w)` have cubical radius `≤ r` about `w`. -/
theorem s20im_cr_le_of_mem_obox {d : ℕ} {w y : Space d} {r : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ obox w r) : cubicalRadius (y - w) ≤ r := by
  unfold cubicalRadius
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  have := hy i
  have h2 : ‖(y - w) i‖ = |y i - w i| := by simp [Real.norm_eq_abs]
  rw [h2]
  exact this.le

/-- Points outside the open sup-norm box `B_R(w)` have cubical radius `≥ R` about `w`. -/
theorem s20im_le_cr_of_notMem_obox {d : ℕ} {w z : Space d} {R : ℝ}
    (hz : z ∉ obox w R) : R ≤ cubicalRadius (z - w) := by
  have hz' : ¬ ∀ i, |z i - w i| < R := hz
  push Not at hz'
  obtain ⟨i, hi⟩ := hz'
  unfold cubicalRadius
  have h2 : ‖(fun j : Fin d => (z - w) j) i‖ = |z i - w i| := by simp [Real.norm_eq_abs]
  calc R ≤ |z i - w i| := hi
    _ = ‖(fun j : Fin d => (z - w) j) i‖ := h2.symm
    _ ≤ ‖fun j : Fin d => (z - w) j‖ := norm_le_pi_norm _ i

/-- **All inverse moments of a fixed annular crossing, as tail bounds** (Lemma 13.2 through
Markov): for every strong rule `E`, every order `q > 0` and ratios `0 < a < b` there is `C ≥ 0`
such that at every scale `r > 0`, every centre `z` and every level `t > 0`,
`P(∃ x y, ρ(x − z) ≤ a r, ρ(y − z) ≥ b r, E(x, y) < t s_r(z)) ≤ C t^q`. -/
theorem s20im_crossing_tail (p : Parameters) {E : Rule p} (hE : Strong p E)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ z : Space p.d, ∀ t : ℝ, 0 < t →
      normLGFLaw p.d {g | ∃ x y : Space p.d, cubicalRadius (x - z) ≤ a * r ∧
        b * r ≤ cubicalRadius (y - z) ∧
        (E g).toExtMetric (x, y) < ENNReal.ofReal (t * s21Unit p r z g)} ≤
        ENNReal.ofReal (C * t ^ q) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have := (normLGFLaw_spec_holds p.d hd).1
  have hbase : IsNormalizedLGF id (normLGFLaw p.d) := (normLGFLaw_spec_holds p.d hd).2.1
  set μ := normLGFLaw p.d with hμ
  obtain ⟨Cm, hCm, hmom⟩ := S13.lemma13_2_base_moments p E hE.2.1 hE.1 hE.2.2
    (S11.srcKernel p.d) ha hab μ id hbase q hq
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
  have hCm0 : 0 ≤ Cm.toReal := ENNReal.toReal_nonneg
  refine ⟨Cm.toReal, hCm0, fun r hr z t ht => ?_⟩
  have har : 0 < a * r := mul_pos ha hr
  have hbr : 0 < b * r := mul_pos (ha.trans hab) hr
  have habr : a * r ≤ b * r := mul_le_mul_of_nonneg_right hab.le hr.le
  have h1 := hmom ⟨r, hr⟩ z
  simp only [id] at h1
  set f : Distribution p.d → ℝ≥0∞ := fun g =>
    (ENNReal.ofReal (S13.crossingUnit p.ξ.1 (Q p) g ⟨r, hr⟩ z) /
      S13.cross (E g).toExtMetric z (a * r) (b * r)) ^ q with hf
  have hfm : Measurable f := by
    refine (Measurable.div (ENNReal.measurable_ofReal.comp ?_)
      (S13.measurable_cross_rule p E hE.2.1.borel z _ _)).pow_const q
    exact measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left r z)))
  set L : ℝ≥0∞ := ENNReal.ofReal t⁻¹ ^ q with hL
  have hsub : {g | ∃ x y : Space p.d, cubicalRadius (x - z) ≤ a * r ∧
      b * r ≤ cubicalRadius (y - z) ∧
      (E g).toExtMetric (x, y) < ENNReal.ofReal (t * s21Unit p r z g)} ⊆
      {g | L ≤ f g} ∪ N := by
    rintro g ⟨x, y, hx, hy, hxy⟩
    by_cases hg : g ∈ N
    · exact Or.inr hg
    · left
      simp only [hN, mem_ofPred_eq, not_not, id] at hg
      obtain ⟨hLen, hcurve⟩ := hg
      have hcont : ∀ {P : ℝ → Space p.d}, (E g).toExtMetric.IsCurve P 0 1 →
          (E g).toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1) :=
        fun hP hl => (hcurve _ 0 1 hP hl).2
      have hrad := S13.radialCross_le_dist (E g) hLen hcont
        (HigherDimLQGMetric.DGZ.continuous_linfDist z) habr (x := x) (y := y) hx hy
      have hcross : S13.cross (E g).toExtMetric z (a * r) (b * r) ≤ (E g).toExtMetric (x, y) := by
        rw [S13.cross_eq_level_iInf _ _ har hbr]
        exact hrad
      have hs := s21Unit_pos p hr z g
      have hlt : S13.cross (E g).toExtMetric z (a * r) (b * r) ≤
          ENNReal.ofReal (t * s21Unit p r z g) := hcross.trans hxy.le
      have hbase' : ENNReal.ofReal t⁻¹ ≤
          ENNReal.ofReal (s21Unit p r z g) / S13.cross (E g).toExtMetric z (a * r) (b * r) :=
        calc ENNReal.ofReal t⁻¹ = ENNReal.ofReal (s21Unit p r z g) /
              ENNReal.ofReal (t * s21Unit p r z g) := by
              rw [← ENNReal.ofReal_div_of_pos (by positivity)]
              congr 1
              field_simp
          _ ≤ ENNReal.ofReal (s21Unit p r z g) /
              S13.cross (E g).toExtMetric z (a * r) (b * r) :=
              ENNReal.div_le_div_left hlt _
      show L ≤ f g
      simp only [hL, hf, s21sq_crossingUnit_eq p hr z g]
      exact ENNReal.rpow_le_rpow hbase' hq.le
  have hL0 : L ≠ 0 := by
    rw [hL]
    refine (ENNReal.rpow_pos ?_ ENNReal.ofReal_ne_top).ne'
    rw [ENNReal.ofReal_pos]
    positivity
  have hLtop : L ≠ ⊤ := by
    rw [hL]
    exact ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  have hLeq : L = ENNReal.ofReal (t ^ q)⁻¹ := by
    rw [hL, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, Real.inv_rpow ht.le]
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  calc μ _ ≤ μ ({g | L ≤ f g} ∪ N) := measure_mono hsub
    _ ≤ μ {g | L ≤ f g} + μ N := measure_union_le _ _
    _ = μ {g | L ≤ f g} := by rw [hN0, add_zero]
    _ ≤ (∫⁻ g, f g ∂μ) / L := meas_ge_le_lintegral_div hfm.aemeasurable hL0 hLtop
    _ ≤ Cm / L := by gcongr
    _ = Cm * ENNReal.ofReal (t ^ q) := by
        rw [div_eq_mul_inv, hLeq, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr htq), inv_inv]
    _ = ENNReal.ofReal Cm.toReal * ENNReal.ofReal (t ^ q) := by
        rw [ENNReal.ofReal_toReal hCm.ne]
    _ = ENNReal.ofReal (Cm.toReal * t ^ q) := (ENNReal.ofReal_mul hCm0).symm

/-- The failure event of the input at `(w, m, η)` lies in the crossing-tail event of
`s20im_crossing_tail` with ratios `(1, 2)`, scale `2^{-m}` and level `2^{-mη}`. -/
theorem s20im_failure_subset (p : Parameters) (E : Rule p) (w : Space p.d) {r : ℝ}
    (hr : 0 ≤ r) (X : Distribution p.d → ℝ) :
    {g | ¬ S20ShellCrossing (E g).toExtMetric (X g) w r} ⊆
      {g | ∃ x y : Space p.d, cubicalRadius (x - w) ≤ 1 * r ∧
        2 * r ≤ cubicalRadius (y - w) ∧ (E g).toExtMetric (x, y) < ENNReal.ofReal (X g)} := by
  intro g hg
  simp only [S20ShellCrossing, not_forall, not_le, exists_prop, mem_ofPred_eq] at hg ⊢
  obtain ⟨y, z, hy, hz, hlt⟩ := hg
  exact ⟨y, z, by rw [one_mul]; exact s20im_cr_le_of_mem_obox hr hy,
    s20im_le_cr_of_notMem_obox hz, hlt⟩

/-- **S20-InvMom (target).** `S20InverseCrossingMomentInput` holds for every strong rule `E` on the
law of the normalized field, with the paper's moving unit `s_r(z) = r^{ξQ} e^{ξ h_r(z)}`
(`s21Unit p r z g`): for every `p` there is `C_p ≥ 0` with
`P(X_{2^{-m}}(w) < 2^{-mη} s_{2^{-m}}(w)) ≤ C_p 2^{-mηp}` for every centre `w`, every `m` and
every `η > 0`. `Strong p E` contains `0 < Q p`; this covers field 3's canonical strong rule `Ecan`
and its strong competitor `Dcomp`. -/
theorem s20InverseCrossingMomentInput_holds (p : Parameters) {E : Rule p} (hE : Strong p E) :
    S20InverseCrossingMomentInput (normLGFLaw p.d) (fun g => (E g).toExtMetric)
      (fun g r z => s21Unit p r z g) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have := (normLGFLaw_spec_holds p.d hd).1
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun w m η _ => ?_⟩
    simp only [pow_zero, mul_one, ENNReal.ofReal_one]
    exact prob_le_one
  obtain ⟨C, hC, htail⟩ := s20im_crossing_tail p hE one_pos one_lt_two
    (q := (k : ℝ)) (by exact_mod_cast hk)
  refine ⟨C, hC, fun w m η hη => ?_⟩
  have hr : 0 < s20rad m := by unfold s20rad; positivity
  have ht : 0 < s20rad m ^ η := Real.rpow_pos_of_pos hr η
  calc normLGFLaw p.d {g | ¬ S20ShellCrossing (E g).toExtMetric
        (s20rad m ^ η * s21Unit p (s20rad m) w g) w (s20rad m)}
      ≤ normLGFLaw p.d {g | ∃ x y : Space p.d, cubicalRadius (x - w) ≤ 1 * s20rad m ∧
          2 * s20rad m ≤ cubicalRadius (y - w) ∧
          (E g).toExtMetric (x, y) <
            ENNReal.ofReal (s20rad m ^ η * s21Unit p (s20rad m) w g)} :=
        measure_mono (s20im_failure_subset p E w hr.le _)
    _ ≤ ENNReal.ofReal (C * (s20rad m ^ η) ^ (k : ℝ)) := htail _ hr w _ ht
    _ = ENNReal.ofReal (C * (s20rad m ^ η) ^ k) := by rw [Real.rpow_natCast]

/-- **S20-InvMom on every probability space carrying a normalized field** (the form used when
§20's metrics are read through a field map, as in `finite_pure_discount_family_of_construction`):
`E ω = E (h ω)`, unit `s21Unit p r z (h ω)`. Transfer by the law identity
`P.map h = normLGFLaw p.d` and `Measure.le_map_apply` (outer measure; no measurability needed). -/
theorem s20InverseCrossingMomentInput_holds_of_field (p : Parameters) {E : Rule p}
    (hE : Strong p E) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Distribution p.d} (hh : IsNormalizedLGF h P) :
    S20InverseCrossingMomentInput P (fun ω => (E (h ω)).toExtMetric)
      (fun ω r z => s21Unit p r z (h ω)) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hlaw : P.map h = normLGFLaw p.d := HigherDimLQGMetric.l9b_map_eq_normLGFLaw hd hh
  intro k
  obtain ⟨C, hC, hbd⟩ := s20InverseCrossingMomentInput_holds p hE k
  refine ⟨C, hC, fun w m η hη => ?_⟩
  calc P {ω | ¬ S20ShellCrossing (E (h ω)).toExtMetric
        (s20rad m ^ η * s21Unit p (s20rad m) w (h ω)) w (s20rad m)}
      = P (h ⁻¹' {g | ¬ S20ShellCrossing (E g).toExtMetric
          (s20rad m ^ η * s21Unit p (s20rad m) w g) w (s20rad m)}) := rfl
    _ ≤ P.map h {g | ¬ S20ShellCrossing (E g).toExtMetric
          (s20rad m ^ η * s21Unit p (s20rad m) w g) w (s20rad m)} :=
        Measure.le_map_apply hh.1.measurable.aemeasurable _
    _ = normLGFLaw p.d {g | ¬ S20ShellCrossing (E g).toExtMetric
          (s20rad m ^ η * s21Unit p (s20rad m) w g) w (s20rad m)} := by rw [hlaw]
    _ ≤ ENNReal.ofReal (C * (s20rad m ^ η) ^ k) := hbd w m η hη

/-- Consumer check: the input feeds `s20_ae_gridCrossings` (SV-20.9's (H2)) for every strong
rule, on the law of the normalized field. -/
theorem s20im_ae_gridCrossings (p : Parameters) {E : Rule p} (hE : Strong p E) :
    ∀ᵐ g ∂(normLGFLaw p.d), S20GridCrossings (E g).toExtMetric (fun r z => s21Unit p r z g) :=
  s20_ae_gridCrossings (s20InverseCrossingMomentInput_holds p hE)

/-- Consumer check: with the input discharged, SV-20.9 (`s20_09_ae_smallReplacements`) for a
strong rule `E` and any competitor family `D` rests only on the annular-block and occupation inputs,
with the same unit `sc g r z = s21Unit p r z g` (as `s20_ae_protected_trees` takes them). -/
theorem s20im_ae_smallReplacements (p : Parameters) {E : Rule p} (hE : Strong p E)
    {D : Distribution p.d → ExtMetric (Space p.d)} {c₀ K : ℝ} (hK : 0 ≤ K)
    (hblock : S20AnnularBlockInput (normLGFLaw p.d) (fun g => (E g).toExtMetric) D c₀ K
      (fun g r z => s21Unit p r z g))
    (hocc : S20GeodesicOccupationInput (normLGFLaw p.d) (fun g => (E g).toExtMetric)) :
    ∀ᵐ g ∂(normLGFLaw p.d), S20SmallReplacements (E g).toExtMetric (D g) c₀ :=
  s20_09_ae_smallReplacements hK hblock (s20InverseCrossingMomentInput_holds p hE) hocc

#print axioms s20im_crossing_tail
#print axioms s20InverseCrossingMomentInput_holds
#print axioms s20InverseCrossingMomentInput_holds_of_field
#print axioms s20im_ae_gridCrossings
#print axioms s20im_ae_smallReplacements

end PositiveQMetric
