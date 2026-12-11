import PositiveQMetric.S11.EventCovariance
import PositiveQMetric.S13.FineScaling

/-!
# Proposition 11.2 at unit scale suffices (S11 form)

S11's template events at the dyadic annulus `(q, m)` (radius `2^{-m}`, centre `q`) and cutoff `ε`
follow from the same events at the unit annulus `(0, 0)` and cutoff `ε 2^m` for the pulled-back
field `h(2^{-m} · + q)`, when the menus are covariant (`s11Events_dyadic_of_unit`; exact LFPP
scaling and `s11_attachment_dilate`). With the exact own-scale law of the fine field
(S13's `fine_affine_identDistrib`), Lemma 2.9's fine small-failure bound on the source model reduces
to **one** statement: Proposition 11.2 for the unit-scale fine field below `γ`, uniformly over the
allowed cutoff ratios `ε_n 2^m` (`S11SrcTemplate.small_of_unit`, `S11SrcProp112UnitInput.toA`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

variable {d : ℕ}

/-! ### Cubes under `w ↦ r w + z` -/

theorem mem_obox_affine (r : Scale) (z w : Space d) (s : ℝ) :
    affineHomeo r z w ∈ HigherDimLFPP.DGZ.obox z (r.1 * s) ↔
      w ∈ HigherDimLFPP.DGZ.obox (0 : Space d) s := by
  change (∀ i, |(affineHomeo r z w) i - z i| < r.1 * s) ↔ ∀ i, |w i - (0 : Space d) i| < s
  refine forall_congr' fun i => ?_
  simp only [affineHomeo_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_sub_cancel_right, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos r.2]
  exact ⟨fun h => lt_of_mul_lt_mul_left h r.2.le, fun h => mul_lt_mul_of_pos_left h r.2⟩

theorem mem_cbox_affine (r : Scale) (z w : Space d) (s : ℝ) :
    affineHomeo r z w ∈ HigherDimLFPP.DGZ.cbox z (r.1 * s) ↔
      w ∈ HigherDimLFPP.DGZ.cbox (0 : Space d) s := by
  change (∀ i, |(affineHomeo r z w) i - z i| ≤ r.1 * s) ↔ ∀ i, |w i - (0 : Space d) i| ≤ s
  refine forall_congr' fun i => ?_
  simp only [affineHomeo_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_sub_cancel_right, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos r.2]
  exact ⟨fun h => le_of_mul_le_mul_left h r.2, fun h => mul_le_mul_of_nonneg_left h r.2.le⟩

theorem ratPt_zero_vec : ratPt (0 : Fin d → ℚ) = 0 := by
  ext i
  simp [ratPt]

theorem dyCube_side_cast (a : {r : ℚ // 0 < r}) (m : ℕ) :
    (((a.1 * ((2 : ℚ) ^ m)⁻¹ : ℚ)) : ℝ) = (dyScale m).1 * (((a.1 * ((2 : ℚ) ^ 0)⁻¹ : ℚ)) : ℝ) := by
  show _ = (1 / 2 : ℝ) ^ m * _
  push_cast
  rw [one_div, inv_pow]
  ring

theorem preimage_inner_dy (a : {r : ℚ // 0 < r}) (q : Fin d → ℚ) (m : ℕ) :
    affineHomeo (dyScale m) (ratPt q) ⁻¹' (s11AnnularInner a (s11DyadicAnnulus q m)).openSet =
      (s11AnnularInner a (s11DyadicAnnulus 0 0)).openSet := by
  ext w
  change affineHomeo (dyScale m) (ratPt q) w ∈ HigherDimLFPP.DGZ.obox (ratPt q)
      (((a.1 * ((2 : ℚ) ^ m)⁻¹ : ℚ)) : ℝ) ↔
    w ∈ HigherDimLFPP.DGZ.obox (ratPt (0 : Fin d → ℚ)) (((a.1 * ((2 : ℚ) ^ 0)⁻¹ : ℚ)) : ℝ)
  rw [dyCube_side_cast, ratPt_zero_vec]
  exact mem_obox_affine _ _ w _

theorem preimage_outer_dy (b : {r : ℚ // 0 < r}) (q : Fin d → ℚ) (m : ℕ) :
    affineHomeo (dyScale m) (ratPt q) ⁻¹' (s11AnnularOuter b (s11DyadicAnnulus q m)).closedSet =
      (s11AnnularOuter b (s11DyadicAnnulus 0 0)).closedSet := by
  ext w
  change affineHomeo (dyScale m) (ratPt q) w ∈ HigherDimLFPP.DGZ.cbox (ratPt q)
      (((b.1 * ((2 : ℚ) ^ m)⁻¹ : ℚ)) : ℝ) ↔
    w ∈ HigherDimLFPP.DGZ.cbox (ratPt (0 : Fin d → ℚ)) (((b.1 * ((2 : ℚ) ^ 0)⁻¹ : ℚ)) : ℝ)
  rw [dyCube_side_cast, ratPt_zero_vec]
  exact mem_cbox_affine _ _ w _

theorem preimage_outer_open_dy (b : {r : ℚ // 0 < r}) (q : Fin d → ℚ) (m : ℕ) :
    affineHomeo (dyScale m) (ratPt q) ⁻¹' (s11AnnularOuter b (s11DyadicAnnulus q m)).openSet =
      (s11AnnularOuter b (s11DyadicAnnulus 0 0)).openSet := by
  ext w
  change affineHomeo (dyScale m) (ratPt q) w ∈ HigherDimLFPP.DGZ.obox (ratPt q)
      (((b.1 * ((2 : ℚ) ^ m)⁻¹ : ℚ)) : ℝ) ↔
    w ∈ HigherDimLFPP.DGZ.obox (ratPt (0 : Fin d → ℚ)) (((b.1 * ((2 : ℚ) ^ 0)⁻¹ : ℚ)) : ℝ)
  rw [dyCube_side_cast, ratPt_zero_vec]
  exact mem_obox_affine _ _ w _

theorem preimage_band_dy (a b : {r : ℚ // 0 < r}) (q : Fin d → ℚ) (m : ℕ) :
    affineHomeo (dyScale m) (ratPt q) ⁻¹'
        B_band (s11AnnularInner a (s11DyadicAnnulus q m)) (s11AnnularOuter b (s11DyadicAnnulus q m)) =
      B_band (s11AnnularInner a (s11DyadicAnnulus 0 0)) (s11AnnularOuter b (s11DyadicAnnulus 0 0)) := by
  unfold B_band
  rw [preimage_sdiff, preimage_outer_dy, preimage_inner_dy]

/-! ### Template events from unit-scale events -/

/-- **S11's template events at `(q, m)` from the unit template**, for the pulled-back field at the
rescaled cutoff, given covariant menus. -/
theorem s11Events_dyadic_of_unit (p : Parameters) (ε : Scale) (h : Distribution p.d)
    (a1 a0 b0 b1 : {r : ℚ // 0 < r}) (F0 F : Finset (Fin p.d → ℚ)) (q : Fin p.d → ℚ) (m : ℕ)
    {C : ℝ≥0}
    (hF : ∀ v ∈ F0, ∃ w ∈ F, (dyScale m).1 • ratPt v + ratPt q = ratPt w)
    (hu : S11EventsAt p (divScale ε (dyScale m))
      (HigherDimLQGMetric.affineComp (dyScale m).1 (ratPt q) h)
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) F0 C) :
    S11EventsAt p ε h (s11AnnularInner a0 (s11DyadicAnnulus q m))
      (s11AnnularOuter b0 (s11DyadicAnnulus q m))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus q m))
        (s11AnnularOuter b1 (s11DyadicAnnulus q m))) F C := by
  set r := dyScale m
  set A := affineHomeo r (ratPt q)
  let Φ : Space p.d ≃ Space p.d := A.toEquiv
  have hlam : 0 < r.1 * a p (divScale ε r) / a p ε := by
    have := r.2
    have := a_pos p ε
    have := a_pos p (divScale ε r)
    positivity
  have hΦ : ∀ x y, contExtMetric (prelimitMetric p ε h) (Φ x, Φ y) =
      ENNReal.ofReal (r.1 * a p (divScale ε r) / a p ε) *
        contExtMetric (prelimitMetric p (divScale ε r)
          (HigherDimLQGMetric.affineComp r.1 (ratPt q) h)) (x, y) :=
    fun x y => contExtMetric_prelimit_affine p ε r (ratPt q) h x y
  have hband : ∀ (a b : {r : ℚ // 0 < r}) (x : Space p.d),
      x ∈ B_band (s11AnnularInner a (s11DyadicAnnulus q m))
        (s11AnnularOuter b (s11DyadicAnnulus q m)) →
      Φ.symm x ∈ B_band (s11AnnularInner a (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b (s11DyadicAnnulus 0 0)) := by
    intro a b x hx
    rw [← preimage_band_dy a b q m]
    refine Set.mem_preimage.mpr ?_
    have e : A (Φ.symm x) = x := Φ.apply_symm_apply x
    rw [e]
    exact hx
  have hfi : ∀ x ∈ frontier (s11AnnularInner a0 (s11DyadicAnnulus q m)).openSet,
      Φ.symm x ∈ frontier (s11AnnularInner a0 (s11DyadicAnnulus 0 0)).openSet := by
    intro x hx
    rw [← preimage_inner_dy a0 q m, ← A.preimage_frontier]
    refine Set.mem_preimage.mpr ?_
    have e : A (Φ.symm x) = x := Φ.apply_symm_apply x
    rw [e]
    exact hx
  have hfo : ∀ x ∈ frontier (s11AnnularOuter b0 (s11DyadicAnnulus q m)).openSet,
      Φ.symm x ∈ frontier (s11AnnularOuter b0 (s11DyadicAnnulus 0 0)).openSet := by
    intro x hx
    rw [← preimage_outer_open_dy b0 q m, ← A.preimage_frontier]
    refine Set.mem_preimage.mpr ?_
    have e : A (Φ.symm x) = x := Φ.apply_symm_apply x
    rw [e]
    exact hx
  have hK : ∀ x ∈ B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
      (s11AnnularOuter b1 (s11DyadicAnnulus 0 0)),
      Φ x ∈ B_band (s11AnnularInner a1 (s11DyadicAnnulus q m))
        (s11AnnularOuter b1 (s11DyadicAnnulus q m)) := by
    intro x hx
    rw [← preimage_band_dy a1 b1 q m] at hx
    exact hx
  have hF' : ∀ v ∈ F0, ∃ w ∈ F, Φ (ratPt v) = ratPt w := fun v hv => hF v hv
  exact ⟨s11_attachment_dilate hlam hΦ (hband a0 b0) hfi hfo hK hF' hu.1,
    s11_connector_dilate hlam hΦ (hband a0 b0) hfi hfo hK hu.2⟩

/-! ### The unit-scale reduction on the source model -/

namespace S11SrcTemplate

variable {p : Parameters} {ε : ℕ → Scale} (T : S11SrcTemplate p ε)

/-- S11's events at the unit template `(0, 0)` and cutoff `s`. -/
def unitEvents (s : Scale) (C : ℝ≥0) : Set (Distribution p.d) :=
  {h | S11EventsAt p s h (s11AnnularInner T.a0 (s11DyadicAnnulus 0 0))
    (s11AnnularOuter T.b0 (s11DyadicAnnulus 0 0))
    (B_band (s11AnnularInner T.a1 (s11DyadicAnnulus 0 0))
      (s11AnnularOuter T.b1 (s11DyadicAnnulus 0 0))) (T.menu 0 0) C}

/-- Covariant menus: the menu at `(q, m)` contains the `2^{-m}`-scaled, `q`-translated unit menu. -/
def MenuCovariant : Prop :=
  ∀ q m, ∀ v ∈ T.menu 0 0, ∃ w ∈ T.menu q m, (dyScale m).1 • ratPt v + ratPt q = ratPt w

theorem fineFail_subset_unit (hmenu : T.MenuCovariant) (C : ℝ≥0) (m n : ℕ)
    (q : Fin p.d → ℚ) :
    T.fineFail C m n q ⊆ {ω | HigherDimLQGMetric.affineComp (dyScale m).1 (ratPt q)
      (srcFineAt p.d (e24SplitScale T.γ (dyScale m)) ω) ∉
        T.unitEvents (divScale (ε n) (dyScale m)) C} := by
  intro ω hω hu
  exact hω (s11Events_dyadic_of_unit p (ε n) _ T.a1 T.a0 T.b0 T.b1 (T.menu 0 0) (T.menu q m)
    q m (hmenu q m) hu)

/-- **Lemma 2.9's fine small-failure bound from Proposition 11.2 at unit scale.** -/
theorem small_of_unit (hmenu : T.MenuCovariant)
    (hmeas : ∀ s C, MeasurableSet (T.unitEvents s C))
    (hunit : ∀ qq : ℝ, 0 < qq → ∃ θ, ∀ m n, T.nmin m ≤ n →
      srcP.real {ω | srcFineAt p.d T.γ ω ∉
        T.unitEvents (divScale (ε n) (dyScale m)) (T.C0 θ)} ≤ qq) :
    ∀ qq : ℝ, 0 < qq → ∃ θ, ∀ m n (z : Fin p.d → ℚ), T.nmin m ≤ n →
      srcP.real (T.fineFail (T.C0 θ) m n z) ≤ qq := by
  intro qq hqq
  obtain ⟨θ, hθ⟩ := hunit qq hqq
  refine ⟨θ, fun m n z hn => ?_⟩
  set r := dyScale m
  have hc : e24SplitScale T.γ r = ⟨r.1 * T.γ.1, mul_pos r.2 T.γ.2⟩ :=
    Subtype.ext (mul_comm _ _)
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨r.1 * T.γ.1, mul_pos r.2 T.γ.2⟩
      (srcFineAt p.d (e24SplitScale T.γ r)) := by
    rw [hc]
    exact S13.srcFine_isFineVersion (srcW_spec p.d) (srcKernel p.d) (srcH_measurable p.d)
      (srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω) (srcY_measurable p.d)
      (srcY_ae p.d) _
  have hG : IsFineVersion srcP (srcW p.d) (srcKernel p.d) T.γ (srcFineAt p.d T.γ) :=
    S13.srcFine_isFineVersion (srcW_spec p.d) (srcKernel p.d) (srcH_measurable p.d)
      (srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω) (srcY_measurable p.d)
      (srcY_ae p.d) _
  have hid := S13.fine_affine_identDistrib (srcW_spec p.d) (srcW_spec p.d) (srcKernel p.d) r
    T.γ (ratPt z) hF hG
  have heq := hid.measure_mem_eq (hmeas (divScale (ε n) r) (T.C0 θ)).compl
  calc srcP.real (T.fineFail (T.C0 θ) m n z)
      ≤ srcP.real {ω | HigherDimLQGMetric.affineComp r.1 (ratPt z)
          (srcFineAt p.d (e24SplitScale T.γ r) ω) ∉
            T.unitEvents (divScale (ε n) r) (T.C0 θ)} :=
        measureReal_mono (T.fineFail_subset_unit hmenu (T.C0 θ) m n z)
    _ = srcP.real {ω | srcFineAt p.d T.γ ω ∉ T.unitEvents (divScale (ε n) r) (T.C0 θ)} := by
        simp only [measureReal_def]
        exact congrArg ENNReal.toReal heq
    _ ≤ qq := hθ m n hn

end S11SrcTemplate

/-- **Named inputs, unit-scale form**: the data, covariant menus, measurable unit events, and
Proposition 11.2 for the unit-scale fine field below `γ` at every allowed cutoff ratio. -/
structure S11SrcProp112UnitInput (p : Parameters) (ε : ℕ → Scale) where
  D : S11SrcProp112Data p ε
  menu_covariant : D.T.MenuCovariant
  measurable_unit : ∀ s C, MeasurableSet (D.T.unitEvents s C)
  /-- Named input: Proposition 11.2 for the unit-scale fine field below `γ`, uniformly over the
  allowed cutoff ratios `ε_n 2^m` (`n ≥ nmin m`). -/
  unit_small : ∀ qq : ℝ, 0 < qq → ∃ θ, ∀ m n, D.T.nmin m ≤ n →
    srcP.real {ω | srcFineAt p.d D.T.γ ω ∉
      D.T.unitEvents (divScale (ε n) (dyScale m)) (D.T.C0 θ)} ≤ qq

/-- `S11Prop112A` from the unit-scale form. -/
def S11SrcProp112UnitInput.toA {p : Parameters} {ε : ℕ → Scale}
    (I : S11SrcProp112UnitInput p ε) : S11Prop112A p ε :=
  I.D.toA (I.D.T.small_of_fine
    (I.D.T.small_of_unit I.menu_covariant I.measurable_unit I.unit_small))

theorem S11SrcProp112UnitInput.block {p : Parameters} {ε : ℕ → Scale}
    (I : S11SrcProp112UnitInput p ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → I.D.T.Θ₀ × ℕ, ∃ M : ℕ → ℝ,
      S11AnnularBlockInput (fieldLaw p) L (fun k n z m h => I.D.T.bit (θ k) (M k) n z m h) :=
  prop112A_block I.toA

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11Events_dyadic_of_unit
#print axioms PositiveQMetric.S11.S11SrcTemplate.small_of_unit
#print axioms PositiveQMetric.S11.S11SrcProp112UnitInput.toA
#print axioms PositiveQMetric.S11.S11SrcProp112UnitInput.block
