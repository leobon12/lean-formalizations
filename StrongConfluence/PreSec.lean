import StrongConfluence.RfpTie

/-!
# The preliminary estimate, part 2: one test cube

* `Near κ E A B c n η`: `F_out ≤ F_hit ≤ F_out + η`, `F_out < ∞`, for the test cube `c`; `F_out` in the box `cbox 0 n`.
* **`near_prob`**: with a test crossing `≥ x`: probability at most `η / (ξ g_* x)`; no hypothesis on `η`, `x` but `η ≥ 0`, `x > 0`.
* `measurableSet_near`, `near_scale`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open StrongConfluence.Nrm StrongConfluence.Tkt StrongConfluence.Res StrongConfluence.Noi StrongConfluence.Rfp
open scoped ENNReal

namespace StrongConfluence.Pre
variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)} {A B : Set (Space d)}

/-- `F_hit` and `F_out` differ by at most `η` -/
def Near (κ : ℝ) (E : ExtMetric (Space d)) (A B : Set (Space d)) (c : Cube d) (n : ℕ) (η : ℝ) : Prop :=
  intSetDist E (far κ A B c n) A B ≤ hit E A (cub c) B ∧ hit E A (cub c) B ≤ intSetDist E (far κ A B c n) A B + ENNReal.ofReal η ∧ intSetDist E (far κ A B c n) A B < ∞

theorem Near.mono {κ : ℝ} {E : ExtMetric (Space d)} {c : Cube d} {n : ℕ} {η η' : ℝ} (h : Near κ E A B c n η) (hη : η ≤ η') : Near κ E A B c n η' :=
  ⟨h.1, h.2.1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hη)), h.2.2⟩

theorem measurableSet_near (κ : ℝ) (hA : IsCompact A) (hB : IsCompact B) (c : Cube d) (n : ℕ) (η : ℝ) : MeasurableSet {M : LSCMetric (Space d) | Near κ M.toExtMetric A B c n η} := by
  have h1 := measurable_hit hA (isCompact_cub c) hB
  have h2 := measurable_out (isCompact_far (κ := κ) hA hB c n) hA.isClosed hB.isClosed (fun _ h => Or.inr (Or.inl h)) fun _ h => Or.inr (Or.inr h)
  exact (measurableSet_le h2 h1).inter ((measurableSet_le h1 (h2.add_const _)).inter (measurableSet_lt h2 measurable_const))

theorem measurable_shCross (z : Space d) (r a b : ℝ) (hr : 0 ≤ r) (hab : a ≤ b) : Measurable fun M : LSCMetric (Space d) => shCross M.toExtMetric z r a b :=
  measurable_out (isCompact_cshl z r a b) (isClosed_cshl z r a a) (isClosed_cshl z r b b) (cshl_mono z hr le_rfl hab) (cshl_mono z hr hab le_rfl)

theorem near_scale {κ : ℝ} {M M' : LSCMetric (Space d)} {l : ℝ} (hl : 0 < l) (h : ∀ x, M' x = ENNReal.ofReal l * M x) {c : Cube d} {n : ℕ} {η : ℝ} (H : Near κ M'.toExtMetric A B c n (l * η)) : Near κ M.toExtMetric A B c n η := by
  have e : M'.toExtMetric = smulMet ⟨l, hl⟩ M.toExtMetric := ExtMetric.ext fun x => (h x).trans (smulMet_apply (⟨l, hl⟩ : PosReal) M.toExtMetric x.1 x.2).symm
  have c0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  have h1 : hit M'.toExtMetric A (cub c) B = ENNReal.ofReal l * hit M.toExtMetric A (cub c) B := by
    have h2 : ∀ x : Space d × Space d, M'.toExtMetric x = ENNReal.ofReal l * M.toExtMetric x := h
    simp only [hit, h2, ← mul_add, ENNReal.mul_iInf_of_ne c0 ENNReal.ofReal_ne_top]
  have h3 : intSetDist M'.toExtMetric (far κ A B c n) A B = ENNReal.ofReal l * intSetDist M.toExtMetric (far κ A B c n) A B := by rw [e, intSetDist_smulMet]
  obtain ⟨a1, a2, a3⟩ := H
  rw [h1, h3] at a1 a2
  rw [h3] at a3
  rw [ENNReal.ofReal_mul hl.le, ← mul_add] at a2
  exact ⟨(ENNReal.mul_le_mul_iff_right c0 ENNReal.ofReal_ne_top).1 a1, (ENNReal.mul_le_mul_iff_right c0 ENNReal.ofReal_ne_top).1 a2,
    (ENNReal.mul_lt_top_iff.1 a3).elim (fun h => h.2) fun h => h.elim (fun h => absurd h c0) fun h => h ▸ ENNReal.zero_lt_top⟩

/-! ### Gaussian measure of a short set -/

theorem gaussian_le_volume : gaussianReal 0 1 ≤ (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine (withDensity_mono (Eventually.of_forall fun x => ?_)).trans_eq (withDensity_one (μ := (volume : Measure ℝ)))
  change ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤ 1
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal]
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := Real.one_le_sqrt.2 (by simp; linarith [Real.pi_gt_three])
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h1)).trans (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ (x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
  rw [neg_div]; linarith

/-- a set of vectors whose only coordinate varies by at most `δ` -/
theorem gamma_short {W : Set (Unit → ℝ)} {δ : ℝ} (h : ∀ a ∈ W, ∀ b ∈ W, a () ≤ b () → b () - a () ≤ δ) : Γ Unit W ≤ ENNReal.ofReal (2 * δ) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [measure_empty]; exact zero_le
  · have h1 : W ⊆ Function.eval () ⁻¹' Icc (a () - δ) (a () + δ) := fun b hb => by
      rcases le_total (a ()) (b ()) with h2 | h2
      · have := h a ha b hb h2; exact ⟨by change _ ≤ b (); linarith, by change b () ≤ _; linarith⟩
      · have := h b hb a ha h2; exact ⟨by change _ ≤ b (); linarith, by change b () ≤ _; linarith⟩
    refine (measure_mono h1).trans ?_
    rw [(measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).measure_preimage measurableSet_Icc.nullMeasurableSet]
    refine (gaussian_le_volume _).trans ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### One test cube -/

/-- **The one-coefficient estimate.** -/
theorem near_prob (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Q : Par K) (hA : IsCompact A) (hB : IsCompact B)
    (c : Cube d) (hc : 3 / 2 * Q.A * side c ≤ 1) (hAB : Disjoint (A ∪ B) (obox (ctr c) ((Q.C + 1) * side c))) (n : ℕ) {η x : ℝ} (hη : 0 ≤ η) (hx : 0 < x) :
    P {ω | Near (Q.C + 1) (nrm ξ ρ D (field S ω)).toExtMetric A B c n η ∧ ENNReal.ofReal x ≤ shCross (nrm ξ ρ D (field S ω)).toExtMetric (ctr c) (side c) 2 3} ≤ ENNReal.ofReal (2 * (η / (ξ * Q.lo * x))) := by
  have := S.whiteNoise.isProbabilityMeasure
  let i : Res.Idx d := (c, 0)
  have H := coef_one S Q i hc
  have := H.isProb
  have hside := side_pos c
  have hCpos := Q.C_pos
  have hC4 := Q.four_le_C
  have hlo := Q.lo_pos
  let T : Set (LSCMetric (Space d)) := {M | Near (Q.C + 1) M.toExtMetric A B c n η ∧ ENNReal.ofReal x ≤ shCross M.toExtMetric (ctr c) (side c) 2 3}
  have hT : MeasurableSet T := (measurableSet_near _ hA hB c n η).inter (measurableSet_le measurable_const (measurable_shCross _ _ _ _ hside.le (by norm_num)))
  let s : Set (Dist (Space d) × (Unit → ℝ)) := {p | nrm ξ ρ D (addF p.1 (comb (fun _ : Unit => Q.g i) p.2)) ∈ T}
  set μ := P.map (rst S (fun _ : Unit => Q.e i) fun _ => Q.g i)
  have hac : μ.prod (Γ Unit) ≪ μ.prod (volume : Measure (Unit → ℝ)) := (Measure.AbsolutelyContinuous.refl μ).prod Γ_ac_volume
  have hs : NullMeasurableSet s (μ.prod (Γ Unit)) := ((aemeasurable_nrm_fibre hD H).nullMeasurable hT).mono_ac hac
  -- the section
  have h1 : ∀ᵐ r ∂μ, Γ Unit (Prod.mk r ⁻¹' s) ≤ ENNReal.ofReal (2 * (η / (ξ * Q.lo * x))) := by
    filter_upwards [H.ae_ae_cod hd hD] with r hr
    let W : Set (Unit → ℝ) := {a | a ∈ cod ξ ρ D (fun _ : Unit => Q.g i) r ∧ (r, a) ∈ s}
    have hW : Γ Unit (Prod.mk r ⁻¹' s) ≤ Γ Unit W := measure_mono_ae (by
      filter_upwards [(Γ_ac_volume (I := Unit)).ae_le hr] with a h2 h3 using ⟨h2, h3⟩)
    refine hW.trans (gamma_short fun a ha b hb hab => ?_)
    have ta : nrm ξ ρ D (addF r (comb (fun _ : Unit => Q.g i) a)) ∈ T := ha.2
    have tb : nrm ξ ρ D (addF r (comb (fun _ : Unit => Q.g i) b)) ∈ T := hb.2
    have h2 := sec_fibre (S := far (Q.C + 1) A B c n) (A := A) (B := B) (C := cub c) (z := ctr c) (s := side c) (gs := Q.lo) (as := x) hξ.le ha.1 hb.1 (i := ())
      (fun j hj => absurd (Subsingleton.elim j ()) hj) hab hlo.le (Q.g_nonneg i) hside (fun y hy => Q.le_g i (Nrm.cbox_subset_obox _ (by linarith) hy.1)) (Nrm.cbox_mono _ (by linarith))
      ((hAB.mono_left subset_union_left).mono_right (Nrm.obox_mono _ (by nlinarith)))
      (fun y hy => Q.g_eq_zero i fun h3 => by
        have h4 : y ∈ obox (ctr c) ((Q.C + 1) * side c) := Nrm.cbox_subset_obox _ (by linarith) h3
        rcases hy with hy | hy
        · exact hy.2 h4
        · exact disjoint_left.1 hAB hy h4) hη ta.1.2.2 ta.1.1 tb.1.2.1 ta.2
    have h3 := Real.add_one_le_exp (ξ * Q.lo * (b () - a ()))
    rw [le_div_iff₀ (by positivity)]
    have h4 : ξ * Q.lo * (b () - a ()) * x ≤ (Real.exp (ξ * Q.lo * (b () - a ())) - 1) * x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    calc (b () - a ()) * (ξ * Q.lo * x) = ξ * Q.lo * (b () - a ()) * x := by ring
      _ ≤ η := h4.trans h2
  -- Fubini
  have h2 : (μ.prod (Γ Unit)) s ≤ ENNReal.ofReal (2 * (η / (ξ * Q.lo * x))) := by
    obtain ⟨t, -, ht, hts⟩ := hs.exists_measurable_superset_ae_eq
    rw [← measure_congr hts, Measure.prod_apply ht]
    have h3 : ∀ᵐ r ∂μ, Γ Unit (Prod.mk r ⁻¹' t) = Γ Unit (Prod.mk r ⁻¹' s) := (Measure.ae_ae_of_ae_prod hts).mono fun r hr => measure_congr hr
    refine (lintegral_mono_ae ((h3.and h1).mono fun r hr => hr.1.trans_le hr.2)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have h3 : P {ω | (rst S (fun _ : Unit => Q.e i) (fun _ => Q.g i) ω, fun _ : Unit => S.W (Q.e i) ω) ∈ s} ≤ ENNReal.ofReal (2 * (η / (ξ * Q.lo * x))) := by
    refine le_trans ?_ h2
    rw [← H.law]
    exact Measure.le_map_apply (H.rest.prodMk H.coef).aemeasurable s
  refine (measure_mono_ae ?_).trans h3
  filter_upwards [H.eq] with ω hω h4
  change nrm ξ ρ D (addF _ _) ∈ T
  rw [← hω]; exact h4

end StrongConfluence.Pre
