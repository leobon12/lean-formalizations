import ParameterizedWalk.Revised.S35Energy

/-!
# §5.1 of the revised paper: the data `b, f ∈ L^∞(D)`, the cell integrals (5.2) and the constants (5.3)

Packet PW2-S35. Revised paper (7 Dec 2026), §5.1, PDF p. 30: `b, f ∈ L^∞(D)` with `b ≥ 0`, `-Δu_C + b u_C = f`,
`b^G(v) = ∫_{P_v} b`, `f^G(v) = ∫_{P_v} f` (5.2), `M_b = ‖b‖_{L^∞(V)}`, `M_f = ‖f‖_{L^∞(V)}`, `M_{u_C} = ‖u_C‖_{L^∞(V)}`,
`M_{∇u_C} = ‖∇u_C‖_{L^∞(V)}` (5.3).

* `IsWeakSolutionDensity D b f u`: `-Δu + b u = f` weakly in `D` (test functions `C_c^∞(D)`), with densities;
* `cellIntegral T g v = ∫_{P_v} g` (5.2); `linftyNorm g V = ‖g‖_{L^∞(V)}` (5.3);
* `DensityData D b f`: `b, f ∈ L^∞(D)`, `b ≥ 0` a.e.; `DensityData.μ O`, `.ν₁ O`, `.ν₂ O`: the measures `b dx`, `f⁺ dx`,
  `f⁻ dx` on an open `O ⊆ D` (for bounded measurable representatives); `DensityData.isWeakSolution`: the weak equation in
  the library's form; `.cellMass_μ`, `.cellSource_eq`: the cell masses are `b^G`, `f^G`; bounds by `M_b Vol`, `M_f Vol`;
  decay of the measures;
* `abs_le_linftyNorm_of_continuousOn`: for continuous functions on open sets the `L^∞` norm bounds every value;
* `setEDist_ne_top`, `frontier_nonempty`: `d(∂U, ∂V) < ∞` for bounded non-empty open sets.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## The printed objects -/

/-- **`-Δu + b u = f` weakly in `D`**, with densities `b, f`: for every smooth `φ` with compact support in `D`,
`∫_D ∇u · ∇φ dx + ∫_D b u φ dx = ∫_D f φ dx`. -/
def IsWeakSolutionDensity (D : Set (Euc d)) (b f u : Euc d → ℝ) : Prop :=
  ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∫ x in D, ⟪gradient u x, gradient φ x⟫) + ∫ x in D, b x * u x * φ x = ∫ x in D, f x * φ x

/-- **(5.2)** `g^G(v) = ∫_{P_v} g(x) dx`. -/
noncomputable def cellIntegral (T : OrthogonalTiling d) (g : Euc d → ℝ) (v : T.V) : ℝ :=
  ∫ x in (T.cell v).carrier, g x

/-- **(5.3)** `‖g‖_{L^∞(V)}` (as a real number). -/
noncomputable def linftyNorm {E : Type*} [NormedAddCommGroup E] (g : Euc d → E) (V : Set (Euc d)) : ℝ :=
  (eLpNorm g ⊤ (volume.restrict V)).toReal

lemma linftyNorm_nonneg {E : Type*} [NormedAddCommGroup E] (g : Euc d → E) (V : Set (Euc d)) :
    0 ≤ linftyNorm g V := ENNReal.toReal_nonneg

/-- A function with finite `L^∞(V)` norm is a.e. bounded by it on `V`. -/
lemma ae_norm_le_linftyNorm' {E : Type*} [NormedAddCommGroup E] {g : Euc d → E} {V : Set (Euc d)}
    (hfin : eLpNorm g ⊤ (volume.restrict V) ≠ ⊤) : ∀ᵐ x ∂(volume.restrict V), ‖g x‖ ≤ linftyNorm g V := by
  rw [eLpNorm_exponent_top] at hfin
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict V)] with x hx
  rw [linftyNorm, eLpNorm_exponent_top]
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hx

lemma eLpNorm_restrict_ne_top {E : Type*} [NormedAddCommGroup E] {g : Euc d → E} {D V : Set (Euc d)}
    (hg : MemLp g ⊤ (volume.restrict D)) (hVD : V ⊆ D) : eLpNorm g ⊤ (volume.restrict V) ≠ ⊤ :=
  ((eLpNorm_mono_measure g (Measure.restrict_mono hVD le_rfl)).trans_lt hg.2).ne

/-- A function in `L^∞(D)` is a.e. bounded by its `L^∞(V)` norm on `V ⊆ D`. -/
lemma ae_norm_le_linftyNorm {E : Type*} [NormedAddCommGroup E] {g : Euc d → E} {D V : Set (Euc d)}
    (hg : MemLp g ⊤ (volume.restrict D)) (hVD : V ⊆ D) :
    ∀ᵐ x ∂(volume.restrict V), ‖g x‖ ≤ linftyNorm g V :=
  ae_norm_le_linftyNorm' (eLpNorm_restrict_ne_top hg hVD)

/-- **For a function continuous on an open set `V`, the `L^∞(V)` norm bounds every value on `V`** (when it is finite). -/
lemma norm_le_linftyNorm_of_continuousOn {E : Type*} [NormedAddCommGroup E] {g : Euc d → E} {V : Set (Euc d)}
    (hV : IsOpen V) (hg : ContinuousOn g V) (hfin : eLpNorm g ⊤ (volume.restrict V) ≠ ⊤) {x : Euc d} (hx : x ∈ V) :
    ‖g x‖ ≤ linftyNorm g V := by
  by_contra hlt
  push Not at hlt
  set O : Set (Euc d) := V ∩ g ⁻¹' {y | linftyNorm g V < ‖y‖} with hO
  have hOo : IsOpen O := hg.isOpen_inter_preimage hV (isOpen_lt continuous_const continuous_norm)
  have hOpos : 0 < volume O := hOo.measure_pos volume ⟨x, hx, hlt⟩
  have hae := ae_norm_le_linftyNorm' hfin
  rw [ae_restrict_iff' hV.measurableSet] at hae
  have h0 : volume O = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hyO
    exact absurd (hy hyO.1) (not_le.2 hyO.2)
  exact hOpos.ne' h0

/-! ## Distances between frontiers -/

lemma setEDist_ne_top {A B : Set (Euc d)} (hA : A.Nonempty) (hB : B.Nonempty) : setEDist A B ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  exact ne_top_of_le_ne_top (edist_ne_top x y) ((biInf_le _ hx).trans (biInf_le _ hy))

lemma le_setEDist {A B : Set (Euc d)} {r : ℝ≥0∞} (h : r ≤ setEDist A B) {x y : Euc d} (hx : x ∈ A) (hy : y ∈ B) :
    r ≤ edist x y := h.trans ((biInf_le _ hx).trans (biInf_le _ hy))

/-- A bounded non-empty subset of `ℝ^d` (`d ≥ 1`) has non-empty frontier. -/
lemma frontier_nonempty (hd : 1 ≤ d) {U : Set (Euc d)} (hne : U.Nonempty) (hb : Bornology.IsBounded U) :
    (frontier U).Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at h
  rcases isClopen_iff.1 h with h0 | h1
  · exact hne.ne_empty h0
  · exact NormedSpace.unbounded_univ ℝ (Euc d) (h1 ▸ hb)

/-! ## The data of §5.1 and the library's measures -/

/-- **The standing data of §5.1** (PDF p. 30): `b, f ∈ L^∞(D)` with `b ≥ 0` (a.e., as elements of `L^∞(D)`). -/
structure DensityData (D : Set (Euc d)) (b f : Euc d → ℝ) : Prop where
  memLp_b : MemLp b ⊤ (volume.restrict D)
  nonneg_b : 0 ≤ᵐ[volume.restrict D] b
  memLp_f : MemLp f ⊤ (volume.restrict D)

namespace DensityData

variable {D : Set (Euc d)} {b f : Euc d → ℝ} (h : DensityData D b f)

/-- A bounded measurable non-negative representative of `b`. -/
noncomputable def b' : Euc d → ℝ := (Revised.exists_bounded_measurable_of_memLp h.memLp_b).choose

/-- A bounded measurable representative of `f`. -/
noncomputable def f' : Euc d → ℝ := (Revised.exists_bounded_measurable_of_memLp h.memLp_f).choose

lemma measurable_b' : Measurable h.b' := (Revised.exists_bounded_measurable_of_memLp h.memLp_b).choose_spec.1

lemma measurable_f' : Measurable h.f' := (Revised.exists_bounded_measurable_of_memLp h.memLp_f).choose_spec.1

lemma bounded_b' : ∃ M, 0 ≤ M ∧ ∀ x, |h.b' x| ≤ M := by
  obtain ⟨M, hM⟩ := (Revised.exists_bounded_measurable_of_memLp h.memLp_b).choose_spec.2.1
  exact ⟨M, (abs_nonneg _).trans (hM 0), hM⟩

lemma bounded_f' : ∃ M, 0 ≤ M ∧ ∀ x, |h.f' x| ≤ M := by
  obtain ⟨M, hM⟩ := (Revised.exists_bounded_measurable_of_memLp h.memLp_f).choose_spec.2.1
  exact ⟨M, (abs_nonneg _).trans (hM 0), hM⟩

lemma ae_b' : h.b' =ᵐ[volume.restrict D] b := (Revised.exists_bounded_measurable_of_memLp h.memLp_b).choose_spec.2.2.1

lemma ae_f' : h.f' =ᵐ[volume.restrict D] f := (Revised.exists_bounded_measurable_of_memLp h.memLp_f).choose_spec.2.2.1

lemma nonneg_b' (x : Euc d) : 0 ≤ h.b' x :=
  (Revised.exists_bounded_measurable_of_memLp h.memLp_b).choose_spec.2.2.2 h.nonneg_b x

/-- The measure `b dx` on `O`. -/
noncomputable def μ (O : Set (Euc d)) : Measure (Euc d) :=
  (volume.restrict O).withDensity fun x => ENNReal.ofReal (h.b' x)

/-- The measure `f⁺ dx` on `O`. -/
noncomputable def ν₁ (O : Set (Euc d)) : Measure (Euc d) :=
  (volume.restrict O).withDensity fun x => ENNReal.ofReal (h.f' x)

/-- The measure `f⁻ dx` on `O`. -/
noncomputable def ν₂ (O : Set (Euc d)) : Measure (Euc d) :=
  (volume.restrict O).withDensity fun x => ENNReal.ofReal (-h.f' x)

/-- `∫ g d(c⁺ dx|_O) = ∫_O max(c, 0) g`, for a measurable `c`. -/
lemma integral_withDensity_ofReal {O : Set (Euc d)} {c : Euc d → ℝ} (hc : Measurable c) (g : Euc d → ℝ) :
    ∫ x, g x ∂((volume.restrict O).withDensity fun x => ENNReal.ofReal (c x)) = ∫ x in O, max (c x) 0 * g x := by
  have h1 := integral_withDensity_eq_integral_smul (μ := volume.restrict O) (hc.real_toNNReal) g
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']

/-- An integrand vanishing off `tsupport φ ⊆ O ⊆ D` has the same integral over `D` and `O`. -/
lemma setIntegral_D_eq {O : Set (Euc d)} (hOD : O ⊆ D) (hDm : MeasurableSet D) {φ : Euc d → ℝ}
    (hφO : tsupport φ ⊆ O) (g : Euc d → ℝ) : ∫ x in D, g x * φ x = ∫ x in O, g x * φ x :=
  setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hDm.nullMeasurableSet hOD (Eventually.of_forall fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun hxs => hx.2 (hφO hxs)), mul_zero])

/-- **The weak equation `-Δu + b u = f` on `D` gives the library's weak form** on every open `O ⊆ D`, with the measures
`b dx`, `f⁺ dx`, `f⁻ dx` on `O`. -/
theorem isWeakSolution {u : Euc d → ℝ} (hw : IsWeakSolutionDensity D b f u) {O : Set (Euc d)} (hOD : O ⊆ D)
    (hDm : MeasurableSet D) : IsWeakSolution O (h.μ O) (h.ν₁ O) (h.ν₂ O) u := by
  intro φ hφ hφc hφO
  have h₁ := hw φ hφ hφc (hφO.trans hOD)
  have hgrad : ∫ x in D, ⟪gradient u x, gradient φ x⟫ = ∫ x in O, ⟪gradient u x, gradient φ x⟫ := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hDm.nullMeasurableSet hOD
      (Eventually.of_forall fun x hx => ?_)
    have hxφ : x ∉ tsupport φ := fun hxs => hx.2 (hφO hxs)
    have : gradient φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hxφ, map_zero]
    rw [this, inner_zero_right]
  have hbO : ∀ᵐ x ∂(volume.restrict O), h.b' x = b x := ae_restrict_of_ae_restrict_of_subset hOD h.ae_b'
  have hfO : ∀ᵐ x ∂(volume.restrict O), h.f' x = f x := ae_restrict_of_ae_restrict_of_subset hOD h.ae_f'
  have hb : ∫ x in D, b x * u x * φ x = ∫ x, u x * φ x ∂(h.μ O) := by
    rw [μ, integral_withDensity_ofReal h.measurable_b', show (fun x => b x * u x * φ x) = fun x => (b x * u x) * φ x
      from rfl, setIntegral_D_eq hOD hDm hφO]
    refine integral_congr_ae ?_
    filter_upwards [hbO] with x hx
    rw [max_eq_left (h.nonneg_b' x), hx]
    ring
  -- `f'⁺ φ`, `f'⁻ φ` are integrable on `O`
  obtain ⟨Mf, -, hMf⟩ := h.bounded_f'
  have hφi : Integrable φ (volume.restrict O) := (hφ.continuous.integrable_of_hasCompactSupport hφc).restrict
  have hi₁ : Integrable (fun x => max (h.f' x) 0 * φ x) (volume.restrict O) :=
    hφi.bdd_mul (c := Mf) (h.measurable_f'.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hMf x)) ((abs_nonneg _).trans (hMf x)))
  have hi₂ : Integrable (fun x => max (-h.f' x) 0 * φ x) (volume.restrict O) :=
    hφi.bdd_mul (c := Mf) (h.measurable_f'.neg.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans (hMf x)) ((abs_nonneg _).trans (hMf x)))
  have hf : ∫ x in D, f x * φ x = (∫ x, φ x ∂(h.ν₁ O)) - ∫ x, φ x ∂(h.ν₂ O) := by
    rw [ν₁, ν₂, integral_withDensity_ofReal h.measurable_f',
      integral_withDensity_ofReal (c := fun x => -h.f' x) (h.measurable_f'.neg : Measurable fun x => -h.f' x),
      setIntegral_D_eq hOD hDm hφO, ← integral_sub hi₁ hi₂]
    refine integral_congr_ae ?_
    filter_upwards [hfO] with x hx
    rw [← hx, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [← hgrad, ← hb, ← hf]
  exact h₁

/-- The cell masses of `b dx` are the cell integrals `b^G(v)` (5.2), for `P_v ⊆ O ⊆ D`. -/
theorem cellMass_μ (T : OrthogonalTiling d) {O : Set (Euc d)} (hOD : O ⊆ D) {v : T.V}
    (hv : (T.cell v).carrier ⊆ O) : cellMass T (h.μ O) v = cellIntegral T b v := by
  have hPm := (T.cell v).compact.isClosed.measurableSet
  obtain ⟨M, -, hM⟩ := h.bounded_b'
  have hfin : volume (T.cell v).carrier < ⊤ := (T.cell v).compact.measure_lt_top
  have hint : Integrable h.b' (volume.restrict (T.cell v).carrier) := by
    have : IsFiniteMeasure (volume.restrict (T.cell v).carrier) := isFiniteMeasure_restrict.2 hfin.ne
    exact Integrable.of_bound h.measurable_b'.aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have hval : h.μ O (T.cell v).carrier = ENNReal.ofReal (∫ x in (T.cell v).carrier, h.b' x) := by
    rw [μ, withDensity_apply _ hPm, Measure.restrict_restrict hPm, inter_eq_left.2 hv,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => h.nonneg_b' x)]
  have hcongr : ∫ x in (T.cell v).carrier, h.b' x = cellIntegral T b v :=
    setIntegral_congr_ae hPm (ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (hv.trans hOD) h.ae_b'))
  rw [cellMass, hval, ENNReal.toReal_ofReal (integral_nonneg fun x => h.nonneg_b' x), hcongr]

/-- The cell values of `f dx = f⁺ dx - f⁻ dx` are the cell integrals `f^G(v)` (5.2), for `P_v ⊆ O ⊆ D`. -/
theorem cellSource_eq (T : OrthogonalTiling d) {O : Set (Euc d)} (hOD : O ⊆ D) {v : T.V}
    (hv : (T.cell v).carrier ⊆ O) : cellSource T (h.ν₁ O) (h.ν₂ O) v = cellIntegral T f v := by
  have hPm := (T.cell v).compact.isClosed.measurableSet
  obtain ⟨M, -, hM⟩ := h.bounded_f'
  have hfin : volume (T.cell v).carrier < ⊤ := (T.cell v).compact.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (T.cell v).carrier) := isFiniteMeasure_restrict.2 hfin.ne
  have hint₁ : Integrable (fun x => max (h.f' x) 0) (volume.restrict (T.cell v).carrier) :=
    Integrable.of_bound (h.measurable_f'.max measurable_const).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hM x)) ((abs_nonneg _).trans (hM x)))
  have hint₂ : Integrable (fun x => max (-h.f' x) 0) (volume.restrict (T.cell v).carrier) :=
    Integrable.of_bound (h.measurable_f'.neg.max measurable_const).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans (hM x)) ((abs_nonneg _).trans (hM x)))
  have hval : ∀ c : Euc d → ℝ, Measurable c →
      (volume.restrict O).withDensity (fun x => ENNReal.ofReal (c x)) (T.cell v).carrier =
        ∫⁻ x in (T.cell v).carrier, ENNReal.ofReal (c x) := fun c _ => by
    rw [withDensity_apply _ hPm, Measure.restrict_restrict hPm, inter_eq_left.2 hv]
  have hofmax : ∀ a : ℝ, ENNReal.ofReal (max a 0) = ENNReal.ofReal a := fun a => by
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos ha]
    · rw [max_eq_left ha]
  have h₁ : cellMass T (h.ν₁ O) v = ∫ x in (T.cell v).carrier, max (h.f' x) 0 := by
    have e1 : h.ν₁ O (T.cell v).carrier = ∫⁻ x in (T.cell v).carrier, ENNReal.ofReal (h.f' x) :=
      hval _ h.measurable_f'
    have e2 : ∫⁻ x in (T.cell v).carrier, ENNReal.ofReal (h.f' x) =
        ENNReal.ofReal (∫ x in (T.cell v).carrier, max (h.f' x) 0) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint₁ (Eventually.of_forall fun x => le_max_right _ _)]
      exact lintegral_congr fun x => (hofmax _).symm
    rw [cellMass, e1, e2, ENNReal.toReal_ofReal (setIntegral_nonneg hPm fun x _ => le_max_right _ _)]
  have h₂ : cellMass T (h.ν₂ O) v = ∫ x in (T.cell v).carrier, max (-h.f' x) 0 := by
    have e1 : h.ν₂ O (T.cell v).carrier = ∫⁻ x in (T.cell v).carrier, ENNReal.ofReal (-h.f' x) :=
      hval (fun x => -h.f' x) h.measurable_f'.neg
    have e2 : ∫⁻ x in (T.cell v).carrier, ENNReal.ofReal (-h.f' x) =
        ENNReal.ofReal (∫ x in (T.cell v).carrier, max (-h.f' x) 0) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint₂ (Eventually.of_forall fun x => le_max_right _ _)]
      exact lintegral_congr fun x => (hofmax _).symm
    rw [cellMass, e1, e2, ENNReal.toReal_ofReal (setIntegral_nonneg hPm fun x _ => le_max_right _ _)]
  rw [cellSource, h₁, h₂, ← integral_sub hint₁ hint₂]
  refine setIntegral_congr_ae hPm (ae_imp_of_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset (hv.trans hOD) ?_))
  filter_upwards [h.ae_f'] with x hx
  rw [max_zero_sub_max_neg_zero_eq_self, hx]

/-- **`(ν₁ - ν₂)(s) = ∫_{s ∩ O} f'`** for a measurable `s` of finite volume. -/
theorem toReal_ν₁_sub_ν₂ {O : Set (Euc d)} {s : Set (Euc d)} (hs : MeasurableSet s) (hsf : volume s < ⊤) :
    (h.ν₁ O s).toReal - (h.ν₂ O s).toReal = ∫ x in s ∩ O, h.f' x := by
  obtain ⟨M, -, hM⟩ := h.bounded_f'
  have hfin : volume (s ∩ O) < ⊤ := (measure_mono inter_subset_left).trans_lt hsf
  have : IsFiniteMeasure (volume.restrict (s ∩ O)) := isFiniteMeasure_restrict.2 hfin.ne
  have hint₁ : Integrable (fun x => max (h.f' x) 0) (volume.restrict (s ∩ O)) :=
    Integrable.of_bound (h.measurable_f'.max measurable_const).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hM x)) ((abs_nonneg _).trans (hM x)))
  have hint₂ : Integrable (fun x => max (-h.f' x) 0) (volume.restrict (s ∩ O)) :=
    Integrable.of_bound (h.measurable_f'.neg.max measurable_const).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans (hM x)) ((abs_nonneg _).trans (hM x)))
  have hofmax : ∀ a : ℝ, ENNReal.ofReal (max a 0) = ENNReal.ofReal a := fun a => by
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos ha]
    · rw [max_eq_left ha]
  have hval : ∀ c : Euc d → ℝ,
      (volume.restrict O).withDensity (fun x => ENNReal.ofReal (c x)) s =
        ∫⁻ x in s ∩ O, ENNReal.ofReal (c x) := fun c => by
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  have e₁ : (h.ν₁ O s).toReal = ∫ x in s ∩ O, max (h.f' x) 0 := by
    rw [ν₁, hval, ← lintegral_congr fun x => hofmax (h.f' x), ← ofReal_integral_eq_lintegral_ofReal hint₁
      (Eventually.of_forall fun x => le_max_right _ _), ENNReal.toReal_ofReal
      (integral_nonneg fun x => le_max_right (h.f' x) 0)]
  have e₂ : (h.ν₂ O s).toReal = ∫ x in s ∩ O, max (-h.f' x) 0 := by
    rw [ν₂, hval (fun x => -h.f' x), ← lintegral_congr fun x => hofmax (-h.f' x),
      ← ofReal_integral_eq_lintegral_ofReal hint₂ (Eventually.of_forall fun x => le_max_right _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun x => le_max_right (-h.f' x) 0)]
  rw [e₁, e₂, ← integral_sub hint₁ hint₂]
  exact integral_congr_ae (Eventually.of_forall fun x => max_zero_sub_max_neg_zero_eq_self _)

/-- The measure `b dx` on `O` has a bounded density (the library's `HasBoundedDensity`). -/
theorem hasBoundedDensity (O : Set (Euc d)) : HasBoundedDensity O (h.μ O) := by
  obtain ⟨M, -, hM⟩ := h.bounded_b'
  exact ⟨h.b', h.measurable_b', h.nonneg_b', ⟨M, fun x => (le_abs_self _).trans (hM x)⟩, rfl⟩

/-- `f dx = f⁺ dx - f⁻ dx` on `O` has a bounded signed density (the library's `HasBoundedSignedDensity`). -/
theorem hasBoundedSignedDensity (O : Set (Euc d)) : HasBoundedSignedDensity O (h.ν₁ O) (h.ν₂ O) := by
  obtain ⟨M, -, hM⟩ := h.bounded_f'
  exact ⟨h.f', h.measurable_f', ⟨M, hM⟩, fun s hs hsb => h.toReal_ν₁_sub_ν₂ hs hsb.measure_lt_top⟩

end DensityData

/-- **A measure with a bounded density on `O` satisfies the decay condition (1.15)** (with `δ = 0`). -/
lemma decayCondition_withDensity (hd : 1 ≤ d) (O : Set (Euc d)) {c : Euc d → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |c x| ≤ M) :
    DecayCondition O ((volume.restrict O).withDensity fun x => ENNReal.ofReal (c x)) 0
      ((M + 1) * (volume (Metric.ball (0 : Euc d) 1)).toReal) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hB1 : 0 < (volume (Metric.ball (0 : Euc d) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨le_rfl, one_pos, by positivity, fun z _ r hr _ => ?_⟩
  have hBm := (Metric.isOpen_ball (x := z) (ε := r)).measurableSet
  rw [withDensity_apply _ hBm]
  calc ∫⁻ x in Metric.ball z r, ENNReal.ofReal (c x) ∂(volume.restrict O)
      ≤ ∫⁻ x in Metric.ball z r, ENNReal.ofReal M ∂(volume.restrict O) :=
        setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x))
    _ = ENNReal.ofReal M * (volume.restrict O) (Metric.ball z r) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal M * volume (Metric.ball z r) := by
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal M * (ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : Euc d) 1)) := by
        rw [Measure.addHaar_ball volume z hr, finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal (M * r ^ d * (volume (Metric.ball (0 : Euc d) 1)).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM0, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          mul_assoc]
    _ ≤ ENNReal.ofReal ((M + 1) * (volume (Metric.ball (0 : Euc d) 1)).toReal * r ^ ((d : ℝ) - 0)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sub_zero, Real.rpow_natCast]
        have hrd : 0 ≤ r ^ d := pow_nonneg hr d
        nlinarith

/-- `|g^G(v)| ≤ ‖g‖_{L^∞(V)} Vol_d(P_v)` for `g ∈ L^∞(D)` and `P_v ⊆ V ⊆ D`. -/
lemma abs_cellIntegral_le (T : OrthogonalTiling d) {D V : Set (Euc d)} {g : Euc d → ℝ}
    (hg : MemLp g ⊤ (volume.restrict D)) (hVD : V ⊆ D) {v : T.V} (hv : (T.cell v).carrier ⊆ V) :
    |cellIntegral T g v| ≤ linftyNorm g V * (volume (T.cell v).carrier).toReal := by
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const_ae (T.cell v).compact.measure_lt_top
    (ae_restrict_of_ae_restrict_of_subset hv (ae_norm_le_linftyNorm hg hVD))

end ParameterizedWalk.Revised.S35
