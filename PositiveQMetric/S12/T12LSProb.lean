import PositiveQMetric.S11.E24SourceUnitStd
import PositiveQMetric.S11.EventMeasurable

/-!
# T12-LS (3/4): Proposition 11.2 on the standard template at every dyadic site, for the actual field

Packet T12-LS. From `S11StdProp112Fine p γ` (Proposition 11.2 at unit scale on the standard
template `1 < 2 < 3 < 6` for the source model's fine field, owner PR-SV-10), for every failure level
`qq > 0` there are **one** constant `C` and **one** threshold `s₁ > 0` such that at every dyadic site
`(q, m)` and every cutoff `ε` with `ε 2^m ≤ s₁`, S11's events of the **actual** field at the template
`(q, m)` fail with probability at most `qq` (`t12ls_std_actual_small`).

The proof is the one of `S11UnitProp112PaperFine.paper_small` (fine to actual: Markov's bound for
the coarse supremum, `src_coarse_tail`, and `src_actual_fail_subset`), with the unit template moved
to `(q, m)` by `s11Events_dyadic_of_unit` and the scaling identity in law of the fine field
(`S13.fine_affine_identDistrib`), as in `S11SrcTemplate.small_of_unit` — but for one fixed
constant instead of a family of labels, and with no allowed-cutoff bookkeeping.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.T12LS

open Assembly S11

/-- S11's events on the standard template at the dyadic site `(q, m)`. -/
def stdEv (p : Parameters) (ε : Scale) (q : Fin p.d → ℚ) (m : ℕ) (C : ℝ≥0) :
    Set (Distribution p.d) :=
  {h | S11EventsAt p ε h (s11AnnularInner stdA0 (s11DyadicAnnulus q m))
    (s11AnnularOuter stdB0 (s11DyadicAnnulus q m))
    (B_band (s11AnnularInner stdA1 (s11DyadicAnnulus q m))
      (s11AnnularOuter stdB1 (s11DyadicAnnulus q m))) (stdMenu p.d q m) C}

theorem t12ls_measurableSet_stdEv (p : Parameters) (ε : Scale) (q : Fin p.d → ℚ) (m : ℕ)
    (C : ℝ≥0) : MeasurableSet (stdEv p ε q m C) := by
  refine measurableSet_s11EventsAt p ε _ _ _ _ C
    (RationalCube.isCompact_closedSet (s11AnnularOuter stdB1 (s11DyadicAnnulus q m))) ?_
    sdiff_subset
  intro x hx i
  have h1 := hx.1 i
  have h2 : (stdB0.1 : ℝ) * (((2 : ℚ) ^ m)⁻¹ : ℚ) ≤ (stdB1.1 : ℝ) * (((2 : ℚ) ^ m)⁻¹ : ℚ) := by
    have : (0 : ℝ) ≤ (((2 : ℚ) ^ m)⁻¹ : ℚ) := by positivity
    norm_num [stdB0, stdB1]
  simp only [s11AnnularOuter, s11DyadicAnnulus, Rat.cast_mul] at h1 ⊢
  linarith

/-- **Proposition 11.2 on the standard template, for the actual field, uniformly over dyadic sites
and allowed cutoffs.** -/
theorem t12ls_std_actual_small (p : Parameters) {γ : Scale} (hstd : S11StdProp112Fine p γ) :
    ∀ qq : ℝ, 0 < qq → ∃ C : ℝ≥0, ∃ s₁ : ℝ, 0 < s₁ ∧
      ∀ (ε : Scale) (m : ℕ) (q : Fin p.d → ℚ), (divScale ε (dyScale m)).1 ≤ s₁ →
        srcP.real (srcField p.d ⁻¹' (stdEv p ε q m C)ᶜ) ≤ qq := by
  intro qq hqq
  have hR : (0 : ℝ) ≤ ((stdB1.1 : ℚ) : ℝ) := by norm_num [stdB1]
  obtain ⟨Cc, hCc, htail⟩ := src_coarse_tail p γ hR
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Cc / qq)
  obtain ⟨C₀, s₁, hs₁, hfine⟩ := hstd (qq / 2) (half_pos hqq)
  refine ⟨Real.toNNReal (Real.exp (p.ξ.1 * (2 * (2 * (M : ℝ))))) * C₀, s₁, hs₁,
    fun ε m q hs => ?_⟩
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (div_nonneg (by linarith) hqq.le) hM
  have hM' : 2 * Cc < (M : ℝ) * qq := by rwa [div_lt_iff₀ hqq] at hM
  -- the coarse supremum is small
  have hsmall : srcP.real {ω | (M : ℝ) ≤ ⨆ u : HigherDimLFPP.Osc.box (0 : Rd p.d)
      ((stdB1.1 : ℚ) : ℝ), |srcE24Coarse p.d (e24SplitScale γ (dyScale m)) p.ρ ε (ratPt q)
        (ratPt q + (dyScale m).1 • (u : Rd p.d)) ω|} ≤ qq / 2 := by
    have ht := htail (dyScale m) ε (ratPt q) M
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hMpos]
  -- the fine field at `(q, m)` is the unit fine field in law
  set r := dyScale m with hr
  set b : Scale := e24SplitScale γ ⟨1, one_pos⟩ with hb
  have hc : e24SplitScale γ r = ⟨r.1 * b.1, mul_pos r.2 b.2⟩ :=
    Subtype.ext (by simp only [e24SplitScale, hb]; ring)
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨r.1 * b.1, mul_pos r.2 b.2⟩
      (srcFineAt p.d (e24SplitScale γ r)) := by
    rw [hc]
    exact S13.srcFine_isFineVersion (srcW_spec p.d) (srcKernel p.d) (srcH_measurable p.d)
      (srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω) (srcY_measurable p.d)
      (srcY_ae p.d) _
  have hG : IsFineVersion srcP (srcW p.d) (srcKernel p.d) b (srcFineAt p.d b) :=
    S13.srcFine_isFineVersion (srcW_spec p.d) (srcKernel p.d) (srcH_measurable p.d)
      (srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω) (srcY_measurable p.d)
      (srcY_ae p.d) _
  have hid := S13.fine_affine_identDistrib (srcW_spec p.d) (srcW_spec p.d) (srcKernel p.d) r
    b (ratPt q) hF hG
  have heq := hid.measure_mem_eq (t12ls_measurableSet_stdEv p (divScale ε r) 0 0 C₀).compl
  have hfine' : srcP.real {ω | ¬ S11EventsAt p ε (srcFineAt p.d (e24SplitScale γ r) ω)
      (s11AnnularInner stdA0 (s11DyadicAnnulus q m)) (s11AnnularOuter stdB0 (s11DyadicAnnulus q m))
      (B_band (s11AnnularInner stdA1 (s11DyadicAnnulus q m))
        (s11AnnularOuter stdB1 (s11DyadicAnnulus q m))) (stdMenu p.d q m) C₀} ≤ qq / 2 := by
    calc _ ≤ srcP.real {ω | HigherDimLQGMetric.affineComp r.1 (ratPt q)
            (srcFineAt p.d (e24SplitScale γ r) ω) ∈ (stdEv p (divScale ε r) 0 0 C₀)ᶜ} :=
          measureReal_mono (by
            intro ω hω hu
            exact hω (s11Events_dyadic_of_unit p ε _ stdA1 stdA0 stdB0
              stdB1 (stdMenu p.d 0 0) (stdMenu p.d q m) q m (stdMenu_covariant p.d q m) hu))
      _ = srcP.real {ω | srcFineAt p.d b ω ∈ (stdEv p (divScale ε r) 0 0 C₀)ᶜ} := by
          simp only [measureReal_def]
          exact congrArg ENNReal.toReal heq
      _ ≤ qq / 2 := hfine (divScale ε r) hs
  have hsub := union_subset
    (s11_band_subset_box stdA0 stdB0 q m (R := ((stdB1.1 : ℚ) : ℝ)) (by norm_num [stdB0, stdB1]))
    (s11_band_subset_box stdA1 stdB1 q m (R := ((stdB1.1 : ℚ) : ℝ)) le_rfl)
  calc srcP.real (srcField p.d ⁻¹' (stdEv p ε q m _)ᶜ)
      ≤ srcP.real ({ω | ¬ S11EventsAt p ε (srcFineAt p.d (e24SplitScale γ r) ω)
          (s11AnnularInner stdA0 (s11DyadicAnnulus q m))
          (s11AnnularOuter stdB0 (s11DyadicAnnulus q m))
          (B_band (s11AnnularInner stdA1 (s11DyadicAnnulus q m))
            (s11AnnularOuter stdB1 (s11DyadicAnnulus q m))) (stdMenu p.d q m) C₀} ∪
        {ω | (M : ℝ) ≤ ⨆ u : HigherDimLFPP.Osc.box (0 : Rd p.d) ((stdB1.1 : ℚ) : ℝ),
          |srcE24Coarse p.d (e24SplitScale γ r) p.ρ ε (ratPt q)
            (ratPt q + r.1 • (u : Rd p.d)) ω|}) :=
        measureReal_mono (src_actual_fail_subset p (e24SplitScale γ r) ε r hR (ratPt q)
          (M : ℝ) hsub)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ qq / 2 + qq / 2 := add_le_add hfine' hsmall
    _ = qq := by ring

/-- The same bound for any random field with the field law. -/
theorem t12ls_law_small (p : Parameters) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → Distribution p.d} (hX : Measurable X) (hlaw : P.map X = fieldLaw p)
    (ε : Scale) (q : Fin p.d → ℚ) (m : ℕ) (C : ℝ≥0) {qq : ℝ} (hqq : 0 ≤ qq)
    (h : srcP.real (srcField p.d ⁻¹' (stdEv p ε q m C)ᶜ) ≤ qq) :
    P (X ⁻¹' (stdEv p ε q m C)ᶜ) ≤ ENNReal.ofReal qq := by
  have hm := (t12ls_measurableSet_stdEv p ε q m C).compl
  rw [← Measure.map_apply hX hm, hlaw, ← srcField_law p,
    Measure.map_apply (srcField_measurable p.d) hm]
  rw [measureReal_def] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hqq).2 h

end PositiveQMetric.T12LS

#print axioms PositiveQMetric.T12LS.t12ls_measurableSet_stdEv
#print axioms PositiveQMetric.T12LS.t12ls_std_actual_small
#print axioms PositiveQMetric.T12LS.t12ls_law_small
