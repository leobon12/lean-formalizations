import PositiveQMetric.S21.F3TailDefs

/-!
# F3-Tail (2/6): the step data's proved clauses

Every clause of `T21R5cFieldInputsR4F` about the provider's step data `f3tData` except the insertion
clause (`F3TailInsertionInput`, proved in `F3TailInsertion`/`F3TailGain`/`F3TailFresh`), and the
bundle-level glue:

* `f3tF_ne_zero`: a step profile is nonzero only on its label's annulus `[ρ₁, ρ₂]·64^j`, on the zone;
* `f3t_sphereMean_zero`: the counting shifts vanish on the unit sphere (zone inside `γ₁ ≥ 1`), so
  their unit-sphere means are `0`;
* `f3t_sphereMean_label_zero`: monochromatic shifts vanish on the sphere `∂B(j, 64^{b.2})` of each
  of their labels (own profile: `ρ₁ > 1`; other labels of the colour: disjoint working balls,
  `t21r5cGridCol_disjoint` at `m = 31`);
* `f3t_region_near`: the regions lie within `(m+1)u/2` of their labels, coordinatewise;
* `f3t_tied`, `f3t_hEv`: the data are tied to the rules, and R5′'s capped output events are
  null-measurable for a null `N` (T4b2 + R7's `t21r5r4f_eventCapN_nullMeasurable_of`);
* `t21r5LabelCertF_mono_Hr`, `t21r5S20Works_mono_gain`: monotonicity in the series bound and the gain;
* `f3t_localClause`: an event family local on `t21r5w2VB 5` with probability `> 1 − q` is a
  `T21R5W2LocalClause p 5 · q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric LQGMetric.MetricGeometry

/-! ### Geometry of the step profiles -/

theorem f3t_abs_le_cubicalRadius {d : ℕ} (v : Space d) (l : Fin d) : |v l| ≤ cubicalRadius v := by
  unfold cubicalRadius
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i => v i) l

/-- A step profile is nonzero only at labels of the zone, on the annulus `[ρ₁, ρ₂]·64^j`. -/
theorem f3tF_ne_zero {p : Parameters} {nF : ℕ} {Fam : Fin nF → T21R5ProfileShape p.d}
    {γ₁ γ₂ : ℝ} {b : (ℕ × ℤ) × Fin nF} {i y : Space p.d} (h : f3tF p Fam γ₁ γ₂ b i y ≠ 0) :
    i ∈ t21r5r4Zone p γ₁ γ₂ b.1 ∧ (Fam b.2).ρ₁ * (64 : ℝ) ^ b.1.2 ≤ cubicalRadius (y - i) ∧
      cubicalRadius (y - i) ≤ (Fam b.2).ρ₂ * (64 : ℝ) ^ b.1.2 := by
  unfold f3tF at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    have hr := t21r5r4f_pos64 b.1.2
    have hs := (Fam b.2).supp _ h
    rw [t21r5r4_cubicalRadius_inv_smul hr] at hs
    have e : ((64 : ℝ) ^ b.1.2)⁻¹ * cubicalRadius (y - i) * (64 : ℝ) ^ b.1.2 =
        cubicalRadius (y - i) := by field_simp
    constructor
    · calc (Fam b.2).ρ₁ * (64 : ℝ) ^ b.1.2
          ≤ ((64 : ℝ) ^ b.1.2)⁻¹ * cubicalRadius (y - i) * (64 : ℝ) ^ b.1.2 :=
            mul_le_mul_of_nonneg_right hs.1 hr.le
        _ = cubicalRadius (y - i) := e
    · calc cubicalRadius (y - i)
          = ((64 : ℝ) ^ b.1.2)⁻¹ * cubicalRadius (y - i) * (64 : ℝ) ^ b.1.2 := e.symm
        _ ≤ (Fam b.2).ρ₂ * (64 : ℝ) ^ b.1.2 := mul_le_mul_of_nonneg_right hs.2 hr.le
  · exact absurd rfl h

open Classical in
/-- On the zone every point within `4·64^j` of the label lies in `{γ₁ < ‖·‖_∞}`. -/
theorem f3t_zone_lower {p : Parameters} {γ₁ γ₂ : ℝ} {b : ℕ × ℤ} {i y : Space p.d}
    (hi : i ∈ t21r5r4Zone p γ₁ γ₂ b) (hy : cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2) :
    γ₁ < cubicalRadius y := by
  have h := ((Finset.mem_filter.mp hi).2 y hy).1
  rwa [sub_zero] at h

/-- The step profiles vanish on `{‖·‖_∞ ≤ 1}` when the zone's inner radius is `γ₁ ≥ 1`. -/
theorem f3tF_eq_zero_of_small {p : Parameters} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (b : (ℕ × ℤ) × Fin nF) (i : Space p.d) {u : Space p.d}
    (hu : cubicalRadius u ≤ 1) : f3tF p Fam γ₁ γ₂ b i u = 0 := by
  by_contra h
  obtain ⟨hi, -, h2⟩ := f3tF_ne_zero h
  have hr := t21r5r4f_pos64 b.1.2
  have h4 : cubicalRadius (u - i) < 4 * (64 : ℝ) ^ b.1.2 :=
    h2.trans_lt (mul_lt_mul_of_pos_right (Fam b.2).lt_four hr)
  have := f3t_zone_lower hi h4
  linarith

/-- Integrals against `unitSphereProb` only see the unit sphere. -/
theorem f3t_integral_sphere_zero {d : ℕ} (F : Space d → ℝ) (hF : ∀ u : Space d, ‖u‖ = 1 → F u = 0) :
    ∫ u, F u ∂(unitSphereProb d) = 0 := by
  have h : (fun u => F u) =ᵐ[unitSphereProb d] fun _ => (0 : ℝ) := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu using hF u hu
  rw [integral_congr_ae h]
  simp

/-- **Zero unit-sphere mean** of every counting shift (the zone lies in `{γ₁ < ‖·‖_∞}`, `γ₁ ≥ 1`). -/
theorem f3t_sphereMean_zero {p : Parameters} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (b : (ℕ × ℤ) × Fin nF) (Z : Finset (Space p.d)) :
    ∫ u, f3tFz p Fam γ₁ γ₂ b Z u ∂(unitSphereProb p.d) = 0 := by
  refine f3t_integral_sphere_zero _ fun u hu => ?_
  show ∑ i ∈ Z, f3tF p Fam γ₁ γ₂ b i u = 0
  refine Finset.sum_eq_zero fun i _ => f3tF_eq_zero_of_small Fam hγ₁ b i ?_
  exact (cubicalRadius_le_norm u).trans hu.le

/-- The working balls lie within `(31+1)·u/2` of their labels, coordinatewise (`u = 64^j/4`). -/
theorem f3t_ball_near {d : ℕ} (j : ℤ) (x y : Space d)
    (hy : cubicalRadius (y - x) < 4 * (64 : ℝ) ^ j) (l : Fin d) :
    |y l - x l| < ((31 : ℕ) + 1) * ((64 : ℝ) ^ j / 4) / 2 := by
  have h := f3t_abs_le_cubicalRadius (y - x) l
  have e : (y - x) l = y l - x l := rfl
  rw [e] at h
  have e2 : (((31 : ℕ) : ℝ) + 1) * ((64 : ℝ) ^ j / 4) / 2 = 4 * (64 : ℝ) ^ j := by
    push_cast; ring
  rw [e2]
  exact h.trans_lt hy

/-- **The regions are near their labels** (the field inputs' region clause, `m = 31`). -/
theorem f3t_region_near (p : Parameters) (Ecan Dcomp : Rule p) {nF : ℕ}
    (Fam : Fin nF → T21R5ProfileShape p.d) (γ₁ γ₂ gain bexp : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (ε : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF) (N : Set (DistRd p.d)) :
    ∀ i ∈ s21BinUniverse p.d b.1,
      ∀ y ∈ (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain bexp V₁ V₂ U₁ U₂ ε e b N).R i, ∀ l,
        |y l - i l| < ((31 : ℕ) + 1) * ((64 : ℝ) ^ b.1.2 / 4) / 2 := by
  intro i _ y hy l
  simp only [f3tData] at hy
  split_ifs at hy
  · exact f3t_ball_near b.1.2 i y hy l
  · exact hy.elim

/-- **Monochromatic shifts vanish on the spheres of their labels**: for labels `i, j` of the bin's
universe with the same colour and `‖u‖_∞ ≤ 1`, `f_i(j + 64^{b.2} u) = 0` (own label: `ρ₁ > 1`;
another label: the working balls of one colour are disjoint, `t21r5cGridCol_disjoint`). -/
theorem f3tF_label_sphere_zero {p : Parameters} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (γ₁ γ₂ : ℝ) (b : (ℕ × ℤ) × Fin nF) {i j : Space p.d}
    (hi : i ∈ s21BinUniverse p.d b.1) (hj : j ∈ s21BinUniverse p.d b.1)
    (hcol : t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) i =
      t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) j)
    {u : Space p.d} (hu : cubicalRadius u ≤ 1) :
    f3tF p Fam γ₁ γ₂ b i (j + (64 : ℝ) ^ b.1.2 • u) = 0 := by
  by_contra h
  obtain ⟨-, h1, h2⟩ := f3tF_ne_zero h
  have hr := t21r5r4f_pos64 b.1.2
  have hju : cubicalRadius (j + (64 : ℝ) ^ b.1.2 • u - j) ≤ (64 : ℝ) ^ b.1.2 := by
    rw [add_sub_cancel_left, cubicalRadius_smul, abs_of_pos hr]
    calc (64 : ℝ) ^ b.1.2 * cubicalRadius u ≤ (64 : ℝ) ^ b.1.2 * 1 :=
          mul_le_mul_of_nonneg_left hu hr.le
      _ = (64 : ℝ) ^ b.1.2 := mul_one _
  by_cases hij : i = j
  · subst hij
    have h1' := (Fam b.2).one_lt
    nlinarith
  · -- the working balls of one colour are disjoint
    set R : Space p.d → Set (Space p.d) := fun x => {y | cubicalRadius (y - x) < 4 * (64 : ℝ) ^ b.1.2}
    have hu4 : (0 : ℝ) < (64 : ℝ) ^ b.1.2 / 4 := by positivity
    have hpd := t21r5cGridCol_disjoint (d := p.d) 31 hu4 (⌈4 / ((64 : ℝ) ^ b.1.2 / 4)⌉₊ + 1) R
      (fun x _ y hy l => f3t_ball_near b.1.2 x y hy l)
      (t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) j)
    have hi' : i ∈ (↑(((gridIndex p.d (⌈4 / ((64 : ℝ) ^ b.1.2 / 4)⌉₊ + 1)).image
        (gridPoint ((64 : ℝ) ^ b.1.2 / 4))).filter fun x =>
          t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x =
            t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) j) : Set (Space p.d)) := by
      simp only [Finset.coe_filter]
      exact ⟨hi, hcol⟩
    have hj' : j ∈ (↑(((gridIndex p.d (⌈4 / ((64 : ℝ) ^ b.1.2 / 4)⌉₊ + 1)).image
        (gridPoint ((64 : ℝ) ^ b.1.2 / 4))).filter fun x =>
          t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x =
            t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) j) : Set (Space p.d)) := by
      simp only [Finset.coe_filter]
      exact ⟨hj, rfl⟩
    have hdisj : Disjoint (R i) (R j) := hpd hi' hj' hij
    have hyi : j + (64 : ℝ) ^ b.1.2 • u ∈ R i := by
      show cubicalRadius (j + (64 : ℝ) ^ b.1.2 • u - i) < 4 * (64 : ℝ) ^ b.1.2
      exact h2.trans_lt (mul_lt_mul_of_pos_right (Fam b.2).lt_four hr)
    have hyj : j + (64 : ℝ) ^ b.1.2 • u ∈ R j := by
      show cubicalRadius (j + (64 : ℝ) ^ b.1.2 • u - j) < 4 * (64 : ℝ) ^ b.1.2
      linarith
    exact Set.disjoint_left.mp hdisj hyi hyj

/-- **Monochromatic sphere means** of the counting shifts at their labels vanish. -/
theorem f3t_sphereMean_label_zero {p : Parameters} {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (γ₁ γ₂ : ℝ) (b : (ℕ × ℤ) × Fin nF) (Z : Finset (Space p.d)) (hZ : Z ⊆ s21BinUniverse p.d b.1)
    (hmono : ∃ c, ∀ x ∈ Z, t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x = c) :
    ∀ j ∈ Z, ∫ u, f3tFz p Fam γ₁ γ₂ b Z (j + (64 : ℝ) ^ b.1.2 • u) ∂(unitSphereProb p.d) = 0 := by
  intro j hj
  obtain ⟨c, hc⟩ := hmono
  refine f3t_integral_sphere_zero _ fun u hu => ?_
  show ∑ i ∈ Z, f3tF p Fam γ₁ γ₂ b i (j + (64 : ℝ) ^ b.1.2 • u) = 0
  refine Finset.sum_eq_zero fun i hi => f3tF_label_sphere_zero Fam γ₁ γ₂ b (hZ hi) (hZ hj)
    ((hc i hi).trans (hc j hj).symm) ?_
  exact (cubicalRadius_le_norm u).trans hu.le

/-! ### Measurability of the output events -/

/-- The step data are tied to the rules (`T21R5SbTied`, accuracy `η = ε^bexp/16`). -/
theorem f3t_tied (p : Parameters) (Ecan Dcomp : Rule p) {nF : ℕ}
    (Fam : Fin nF → T21R5ProfileShape p.d) (γ₁ γ₂ gain bexp : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (ε : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF) (N : Set (DistRd p.d)) :
    T21R5Sb.T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e (ε ^ bexp / 16)
      (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain bexp V₁ V₂ U₁ U₂ ε e b N) :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **R5′'s capped output events are null-measurable** for the step data with a null exceptional
set (T4b2's `N ∪ event'` and the Borel cap, `t21r5r4f_eventCapN_nullMeasurable_of`). -/
theorem f3t_hEv (p : Parameters) (Ecan Dcomp : Rule p) (hEs : Strong p Ecan) (hDs : Strong p Dcomp)
    {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d) (γ₁ γ₂ gain bexp : ℝ)
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁) (hV₂ : IsCompact V₂)
    (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (ε : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF) (N : Set (DistRd p.d))
    (hN : normLGFLaw p.d N = 0)
    (C c₁ b₀ q κ cR εA qR Hr : ℝ) (Rsh : Space p.d → ℕ → ℝ) (rad : Space p.d → ℝ)
    (ρ₁ ρ₂ aD AH : ℝ) (Z : Finset (Space p.d)) :
    NullMeasurableSet ((f3tData p Ecan Dcomp Fam γ₁ γ₂ gain bexp V₁ V₂ U₁ U₂ ε e b N).N ∪
      (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain bexp V₁ V₂ U₁ U₂ ε e b N).eventCap C c₁ b₀ q κ cR εA
        qR Hr Rsh rad ρ₁ ρ₂ aD AH Z) ((normLGFLaw p.d).map id) := by
  rw [Measure.map_id]
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have : IsProbabilityMeasure (normLGFLaw p.d) := (s21_normLGFLaw_isLGFPlusCont hd2).1
  set X := f3tData p Ecan Dcomp Fam γ₁ γ₂ gain bexp V₁ V₂ U₁ U₂ ε e b N with hXdef
  have hX := f3t_tied p Ecan Dcomp Fam γ₁ γ₂ gain bexp V₁ V₂ U₁ U₂ ε e b N
  have hRx : ∀ j ∈ Z, ∃ (K : ℕ → Set (Space p.d)) (B : Set (Space p.d)),
      T21R5R4Meas.IsExh (X.R j) K ∧ IsCompact B ∧ X.R j ⊆ B := by
    intro j _
    simp only [hXdef, f3tData]
    split_ifs
    · exact T21R5R4Meas.exh_cube j _
    · exact T21R5R4Meas.exh_empty'
  have hsfm : ∀ j ∈ Z, Measurable (X.sf j) := fun j _ =>
    (s21Unit_measurable p _ j).min (measurable_const.mul (s21Unit_measurable p 1 0))
  exact t21r5r4f_eventCapN_nullMeasurable_of Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e (ε ^ bexp / 16)
    X hX C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD AH Z (normLGFLaw p.d) hN hRx
    (fun _ => T21R5R4Meas.t21r5r4_shellEv_nullMeasurable Ecan Dcomp hEs hDs e _ X hX εA qR Hr
      Rsh Z hsfm _)
    (fun _ => T21R5R4Meas.t21r5r4_pathEv_nullMeasurable Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e _ X
      hX rfl c₁ b₀ q κ Z (fun i _ => f3tF_continuous p Fam γ₁ γ₂ b i) hRx)

/-! ### Monotonicity -/

/-- The label certificate is monotone in the shell series bound `Hr`. -/
theorem t21r5LabelCertF_mono_Hr {p : Parameters} {ρS ρX : ℝ}
    {Wc : Distribution p.d → Space p.d → ℤ → Prop} {D E : ExtMetric (Space p.d)}
    {g : Distribution p.d} {aX εA qR Hr Hr' : ℝ} {Rsh : ℕ → ℝ} {z : Space p.d} {j : ℤ}
    (h : T21R5LabelCertF p ρS ρX Wc D E g aX εA qR Hr Rsh z j) (hH : Hr ≤ Hr') :
    T21R5LabelCertF p ρS ρX Wc D E g aX εA qR Hr' Rsh z j :=
  ⟨h.1, h.2.1.trans (ENNReal.ofReal_le_ofReal hH), h.2.2⟩

/-- S20's per-profile output at a label is antitone in the gain. -/
theorem t21r5S20Works_mono_gain {p : Parameters} {Ecan Dcomp : Rule p}
    {f : S20.PureProfile (s20chO p.d)} {gain gain' c₁ b ε : ℝ} {g : Distribution p.d}
    {z : Space p.d} {r : ℝ} {hr : 0 < r}
    (h : T21R5S20Works p Ecan Dcomp f gain c₁ b ε g z r hr) (hg : gain' ≤ gain) :
    T21R5S20Works p Ecan Dcomp f gain' c₁ b ε g z r hr := by
  refine ⟨fun P hP hfin => ?_, h.2⟩
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) (h.1 P hP hfin)
  exact mul_le_mul_of_nonneg_left hg (s20ch_unit_pos p hr z g).le

/-! ### The construction event's local clause -/

/-- **An event family local on `t21r5w2VB 5` with probability `> 1 − q` at the labels is a local
clause with marginal `q`** (`T21R5W2LocalClause p 5`). -/
theorem f3t_localClause (p : Parameters) (Ev : Space p.d → ℤ → Set (Distribution p.d)) {q : ℝ}
    (hq : 0 ≤ q)
    (hloc : ∀ z j, ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (t21r5w2VB p.d 5 z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
        Ev z j =ᵐ[normLGFLaw p.d] E)
    (hpr : ∀ z j, ENNReal.ofReal (1 - q) < normLGFLaw p.d (Ev z j)) :
    T21R5W2LocalClause p 5 (fun g z j => g ∈ Ev z j) q := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have : IsProbabilityMeasure (normLGFLaw p.d) := (s21_normLGFLaw_isLGFPlusCont hd2).1
  refine ⟨hq, fun j z _ => ?_, fun j z _ => ?_⟩
  · obtain ⟨E, hE, hEq⟩ := hloc z j
    exact ⟨Eᶜ, hE.compl, hEq.compl⟩
  · obtain ⟨E, hE, hEq⟩ := hloc z j
    have hEa : MeasurableSet E :=
      restrictionSigma_le_ambient (h := (id : Distribution p.d → Distribution p.d)) measurable_id
        _ _ hE
    have hnm : NullMeasurableSet (Ev z j) (normLGFLaw p.d) :=
      hEa.nullMeasurableSet.congr hEq.symm
    show normLGFLaw p.d (Ev z j)ᶜ ≤ ENNReal.ofReal q
    rw [prob_compl_eq_one_sub₀ hnm]
    calc 1 - normLGFLaw p.d (Ev z j) ≤ 1 - ENNReal.ofReal (1 - q) :=
          tsub_le_tsub_left (hpr z j).le _
      _ ≤ ENNReal.ofReal q := by
          rw [tsub_le_iff_right]
          calc (1 : ℝ≥0∞) = ENNReal.ofReal (q + (1 - q)) := by
                rw [show q + (1 - q) = 1 by ring, ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal q + ENNReal.ofReal (1 - q) := ENNReal.ofReal_add_le

end PositiveQMetric
