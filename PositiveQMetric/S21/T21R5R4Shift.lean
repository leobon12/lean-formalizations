import PositiveQMetric.S21.T21R5R4
import PositiveQMetric.S21.ShiftInvariance
import HigherDimLQGMetric.LogEnergy.Affine
import HigherDimLQGMetric.LogEnergy.QuantCM

/-!
# T4d-R4: field 3's shift clauses on the R4 bundle (SV-21.14 and the charged visited count)

Task T4d-R4. The clauses of `T21R5cFieldInputsR4` (`S21/T21R5R4.lean`) that concern the counting
shifts, for the step data tied to the shape (`(X ε e b).f i = P.atLabel i b.2` on the zone
`t21r5r4Zone p r₁ r₂ b`, `0` off it).

* **CM clause** (`t21r5r4_cm_holds`): `∃ M₁ ≥ 0, ∀ ε e b i, Continuous (f i) ∧ IsCMBounded (f i) M₁`,
  from the shape's `cm` by `IsCMBounded.comp_affine` (exact invariance of the critical dual
  Cameron–Martin bound under translation and dilation). Only `cont` and `cm` of the profile are used;
  the per-label form `t21r5r4_cm_of_family` takes any family of profiles with one bound.
* **The first two conjuncts of `T21R5cShiftRest'`** (`t21r5r4_shiftEndpoints_ae`): almost surely the
  canonical metric is continuous and, for every finite `Z` (monochromatic or not), the endpoint sets
  are unchanged by the shift `h ↦ h + f_Z`: the profiles vanish off the working balls, which lie in the
  middle shell `{r₁ < ‖·‖_∞ < r₂}` (zone), hence on `U₁ ∪ U₂` (F3-U with `γ₁ ≤ r₁`, `r₂ ≤ γ₂`) and on
  the unit sphere (`1 ≤ r₁`), so the unit `S` and the internal `E`-distances in `U_i` are unchanged
  (`s21_endpointSet_shift_ae`'s Weyl argument, plus the case `q ∉ U_i`, where both sets are empty).
  Only `supp` of the profile is used.
* **The third conjunct (charged visited count) is not provable as typed** (verdict BLOCKED, report
  `planning/reports/T4d-R4.md`): (G1) the output event `event'` carries no cap `L ≤ A_H S`, so the
  `D_h`-length of the selected minimizer is not bounded by a deterministic multiple of `S`; (G2) the
  bundle passes the charge annulus `(P.ρ₁', P.ρ₂')`, which lies inside the profile's support annulus,
  so a visit need not cross it (probe `t21r5r4_visit_outside_hole`, for every shape).
* **Retype R5′, proved here**: the event with the cap (`T21R5cFieldData.eventCap`), the shift clause on it
  (`T21R5cShiftRestCap`, verbatim `T21R5cShiftRest'` otherwise; `t21r5r4_shiftRestCap_of_shiftRest'`:
  it asks less) and the charge annulus `(P.ρ₂, ρX)`, `P.ρ₂ < ρX < 4`, around the support:
  `t21r5r4_shiftRestCap_holds` (a.s., `AV = (m+1)^d·A_H/a_D`), through the deterministic
  `t21r5r4_charge_interval` (last entry into the cube before a visit pays the charge),
  `t21r5r4_chargedVisits_card_le(_colours)` (disjoint time intervals, `s21_visited_card_le`) and
  `t21r5r4_exists_originalPath` (the endpoint problem's minimizer as an `OriginalPath`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S19 LQGMetric.MetricGeometry
open HigherDimLQGMetric.DGZ (linfDist)

/-! ### The CM clause -/

/-- The zero function is Cameron–Martin bounded by any nonnegative constant. -/
theorem t21r5r4_isCMBounded_zero {d : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    IsCMBounded (fun _ : Space d => (0 : ℝ)) M := by
  intro φ
  simp only [zero_mul, integral_zero, abs_zero]
  exact mul_nonneg hM (logNorm_nonneg _)

/-- **The CM clause for any family of rescaled profiles** (robust to Q45's per-label profiles):
if every step profile is either `0` or `y ↦ φ ((64^j)⁻¹ • (y − z))` for a continuous `φ`
Cameron–Martin bounded by `M`, then all step profiles are continuous and bounded by `max M 0`. -/
theorem t21r5r4_cm_of_family {d : ℕ} {Y : Type*} (f : Y → Space d → Space d → ℝ) {M : ℝ}
    (hf : ∀ y i, f y i = (fun _ => 0) ∨ ∃ (φ : Space d → ℝ) (z : Space d) (j : ℤ),
      Continuous φ ∧ IsCMBounded φ M ∧ f y i = fun x => φ (((64 : ℝ) ^ j)⁻¹ • (x - z))) :
    ∃ M₁, 0 ≤ M₁ ∧ ∀ y i, Continuous (f y i) ∧ IsCMBounded (f y i) M₁ := by
  refine ⟨max M 0, le_max_right _ _, fun y i => ?_⟩
  rcases hf y i with h0 | ⟨φ, z, j, hφc, hφM, heq⟩
  · rw [h0]
    exact ⟨continuous_const, t21r5r4_isCMBounded_zero (le_max_right _ _)⟩
  · rw [heq]
    have h64 : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    refine ⟨hφc.comp (by fun_prop), ?_⟩
    exact (hφM.comp_affine hφc h64 z).mono (le_max_left _ _)

/-- **Target: the CM clause of `T21R5cFieldInputsR4`** for the step data tied to the shape
(`f i = P.atLabel i b.2` on the zone, `0` off it): from the shape's `cont` and `cm`. -/
theorem t21r5r4_cm_holds {p : Parameters} (P : T21R5ProfileShape p.d) (r₁ r₂ : ℝ)
    (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (hf : ∀ ε e b i, (X ε e b).f i =
      if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0) :
    ∃ M₁, 0 ≤ M₁ ∧ ∀ ε e b i, Continuous ((X ε e b).f i) ∧ IsCMBounded ((X ε e b).f i) M₁ := by
  obtain ⟨M₁, hM₁, h⟩ := t21r5r4_cm_of_family (Y := ℝ × ((Fin p.d → ℚ) × (Fin p.d → ℚ)) × (ℕ × ℤ))
    (fun y => (X y.1 y.2.1 y.2.2).f) (M := P.M₁) (fun y i => by
      rw [hf]
      split_ifs
      · exact Or.inr ⟨P.prof, i, y.2.2.2, P.cont, P.cm, rfl⟩
      · exact Or.inl rfl)
  exact ⟨M₁, hM₁, fun ε e b i => h (ε, e, b) i⟩

/-! ### The supports lie in the middle shell -/

/-- The cubical radius is at most the Euclidean norm. -/
theorem t21r5r4_cubicalRadius_le_norm {d : ℕ} (y : Space d) : cubicalRadius y ≤ ‖y‖ := by
  unfold cubicalRadius
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => ?_
  exact PiLp.norm_apply_le y i

/-- **A step profile tied to the shape is nonzero only in the middle shell** (only `supp` of the
profile is used): `f i y ≠ 0 → r₁ < ‖y‖_∞ < r₂`. -/
theorem t21r5r4_ne_zero_shell {p : Parameters} (P : T21R5ProfileShape p.d) {r₁ r₂ : ℝ}
    {b : ℕ × ℤ} {f : Space p.d → Space p.d → ℝ}
    (hf : ∀ i, f i = if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0)
    {i y : Space p.d} (hy : f i y ≠ 0) :
    r₁ < cubicalRadius (y - 0) ∧ cubicalRadius (y - 0) < r₂ := by
  rw [hf] at hy
  split_ifs at hy with hz
  · have h64 : (0 : ℝ) < (64 : ℝ) ^ b.2 := zpow_pos (by norm_num) b.2
    have hs := (P.supp _ hy).2
    have hball : cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2 := by
      have hsc : cubicalRadius (((64 : ℝ) ^ b.2)⁻¹ • (y - i)) =
          ((64 : ℝ) ^ b.2)⁻¹ * cubicalRadius (y - i) := by
        unfold cubicalRadius
        rw [show (fun k : Fin p.d => (((64 : ℝ) ^ b.2)⁻¹ • (y - i)) k) =
            ((64 : ℝ) ^ b.2)⁻¹ • (fun k : Fin p.d => (y - i) k) from rfl, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h64)]
      rw [hsc, inv_mul_le_iff₀ h64] at hs
      nlinarith [P.lt_four]
    simp only [t21r5r4Zone, Finset.mem_filter] at hz
    exact hz.2 y hball
  · exact absurd rfl hy

/-- The shifts `f_Z = Σ_{i∈Z} f_i` vanish outside the middle shell. -/
theorem t21r5r4_sum_eq_zero_off_shell {p : Parameters} (P : T21R5ProfileShape p.d) {r₁ r₂ : ℝ}
    {b : ℕ × ℤ} {f : Space p.d → Space p.d → ℝ}
    (hf : ∀ i, f i = if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0)
    (Z : Finset (Space p.d)) {y : Space p.d}
    (hy : cubicalRadius (y - 0) ≤ r₁ ∨ r₂ ≤ cubicalRadius (y - 0)) :
    ∑ i ∈ Z, f i y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hne
  have := t21r5r4_ne_zero_shell P hf hne
  rcases hy with h | h <;> linarith [this.1, this.2]

/-! ### Endpoint sets under the counting shifts (the first two conjuncts of `T21R5cShiftRest'`) -/

/-- The internal distance to a point outside the set is infinite. -/
theorem t21r5r4_internalEDist_eq_top {Y : Type*} [PseudoEMetricSpace Y] {A : Set Y} {x y : Y}
    (hy : y ∉ A) : internalEDist A x y = ⊤ := by
  unfold internalEDist
  have : IsEmpty {γ : Path x y // ∀ t, γ t ∈ A} :=
    ⟨fun γ => hy (by simpa using γ.2 1)⟩
  exact iInf_of_empty _

/-- An endpoint set whose base point lies outside its buffer is empty. -/
theorem t21r5r4_endpointSet_eq_empty {Y : Type*} (F : ExtMetric Y) (V U : Set Y) {q : Y}
    (hq : q ∉ U) (r : ℝ) : s21EndpointSet F V U q r = ∅ := by
  ext x
  simp only [s21EndpointSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro _ hle
  have hq' : F.pt q ∉ F.pt '' U := fun ⟨y, hy, hyq⟩ => hq ((show y = q from hyq) ▸ hy)
  rw [t21r5r4_internalEDist_eq_top hq'] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- **The unit `S = s21Unit p 1 0` is unchanged by a shift vanishing on the closed cubical unit
ball** (wherever the defining limit of the sphere average exists). -/
theorem t21r5r4_unit_shift_eq (p : Parameters) {h : Distribution p.d}
    (hconv : h ∈ convSet p.d) (F : C(Space p.d, ℝ))
    (hF : ∀ y : Space p.d, cubicalRadius (y - 0) ≤ 1 → F y = 0) :
    s21Unit p 1 0 (addFun h F) = s21Unit p 1 0 h := by
  obtain ⟨a, ha⟩ := hconv
  simp only [s21Unit]
  rw [sphereAvg_addFun_of_tendsto ha]
  have h0 : ∫ u, F (0 + (1 : ℝ) • u) ∂(unitSphereProb p.d) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_unitSphereProb_norm_le p.d] with u hu
    refine hF _ ?_
    rw [zero_add, one_smul, sub_zero]
    exact (t21r5r4_cubicalRadius_le_norm u).trans hu
  rw [h0, add_zero]

/-- **The endpoint sets of the shape's step data are invariant under every counting shift, almost
surely** (SV-21.14's endpoint part, F3-U): the canonical metric is a.s. continuous, and on one a.s.
event, for **every** finite `Z`, `K_i(h + f_Z) = K_i(h)`. Geometry: buffers `U₁ ⊆ {‖·‖_∞ ≤ r₁}`,
`U₂ ⊆ {r₂ ≤ ‖·‖_∞}` (F3-U with `γ₁ < r₁ < r₂ < γ₂`), `V_i ⊆ U_i`, and `1 ≤ r₁` (the unit sphere
lies in `{‖·‖_∞ ≤ 1}`). Only `supp` of the profile is used. -/
theorem t21r5r4_shiftEndpoints_ae (p : Parameters) (Ecan : Rule p) (hE : Strong p Ecan)
    (P : T21R5ProfileShape p.d) {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (b : ℕ × ℤ)
    (X : T21R5cFieldData p.d) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hVU₁ : V₁ ⊆ U₁)
    (hVU₂ : V₂ ⊆ U₂) (hU₁ : ∀ x ∈ U₁, cubicalRadius (x - 0) ≤ r₁)
    (hU₂ : ∀ x ∈ U₂, r₂ ≤ cubicalRadius (x - 0)) {q₁ q₂ : Space p.d} {c : ℝ}
    (hEm : ∀ G, X.Em G = (Ecan G).toExtMetric)
    (hK₁ : ∀ G, X.K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁ q₁ (c * s21Unit p 1 0 G))
    (hK₂ : ∀ G, X.K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂ q₂ (c * s21Unit p 1 0 G))
    (hf : ∀ i, X.f i = if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0)
    (hFz : ∀ Z x, X.Fz Z x = ∑ i ∈ Z, X.f i x) :
    ∀ᵐ h ∂normLGFLaw p.d, Continuous (X.Em h).val ∧ ∀ Z : Finset (Space p.d),
      X.K₁f (addFun h (X.Fz Z)) = X.K₁f h ∧ X.K₂f (addFun h (X.Fz Z)) = X.K₂f h := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hconv : ∀ᵐ g ∂normLGFLaw p.d, id g ∈ convSet p.d :=
    hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 one_pos 0
  filter_upwards [s21_endpointSet_shift_ae p Ecan hE _ id hnorm,
    s21_continuous_val_ae p Ecan hE _ id hnorm, hconv] with h hend hval hcv
  refine ⟨by rw [hEm]; exact hval, fun Z => ?_⟩
  have hzero : ∀ y, (cubicalRadius (y - 0) ≤ r₁ ∨ r₂ ≤ cubicalRadius (y - 0)) →
      X.Fz Z y = 0 := fun y hy => by
    rw [hFz]; exact t21r5r4_sum_eq_zero_off_shell P hf Z hy
  have hunit : s21Unit p 1 0 (addFun h (X.Fz Z)) = s21Unit p 1 0 h :=
    t21r5r4_unit_shift_eq p hcv (X.Fz Z) fun y hy => hzero y (Or.inl (hy.trans hr₁))
  have hK : ∀ (V U : Set (Space p.d)) (q : Space p.d), V ⊆ U → (∀ x ∈ U, X.Fz Z x = 0) →
      s21EndpointSet (Ecan (addFun h (X.Fz Z))).toExtMetric V U q
          (c * s21Unit p 1 0 (addFun h (X.Fz Z))) =
        s21EndpointSet (Ecan h).toExtMetric V U q (c * s21Unit p 1 0 h) := by
    intro V U q hVU h0
    rw [hunit]
    by_cases hq : q ∈ U
    · exact hend (X.Fz Z) V U q _ hVU hq h0
    · rw [t21r5r4_endpointSet_eq_empty _ _ _ hq, t21r5r4_endpointSet_eq_empty _ _ _ hq]
  refine ⟨?_, ?_⟩
  · rw [hK₁, hK₁]
    exact hK V₁ U₁ q₁ hVU₁ fun x hx => hzero x (Or.inl (hU₁ x hx))
  · rw [hK₂, hK₂]
    exact hK V₂ U₂ q₂ hVU₂ fun x hx => hzero x (Or.inr (hU₂ x hx))

/-! ### The charged visited count when the charge annulus surrounds the support (R5′) -/

/-- `weightedDistOn` is symmetric (reversal of curves, `weylDistOn_comm`). -/
theorem t21r5r4_weightedDistOn_comm {α : Type*} (D : ExtMetric α) (w : α → ℝ) (U : Set α)
    (x y : α) : D.weightedDistOn w U (x, y) = D.weightedDistOn w U (y, x) := by
  unfold ExtMetric.weightedDistOn
  exact weylDistOn_comm _ _

/-- **R5′'s crossing for one label.** An original path that starts outside the cube
`{‖·−i‖_∞ ≤ ρX·r}` and visits, at time `tv`, the hole `{‖·−i‖_∞ ≤ ρa·r}` (`ρa·r < ρX·r`) spends a time
interval `[s, tv]` just before the visit inside that cube (its last entry); if the cube lies in the
working region `R` and the label carries the own-region charge of the annulus `(ρa, ρX)`, that interval
has length at least the charge. -/
theorem t21r5r4_charge_interval {d : ℕ} {D : ExtMetric (Space d)} (O : OriginalPath D)
    {i : Space d} {r ρa ρX charge : ℝ} {R : Set (Space d)} {tv : ℝ}
    (htv : tv ∈ Icc 0 O.duration) (hvis : cubicalRadius (O.curve tv - i) ≤ ρa * r)
    (h0 : ρX * r ≤ cubicalRadius (O.curve 0 - i)) (hρ : ρa * r < ρX * r)
    (hball : ∀ y, cubicalRadius (y - i) ≤ ρX * r → y ∈ R)
    (hch : S21BOwnCharge D i r ρa ρX charge R) :
    ∃ s, 0 ≤ s ∧ s < tv ∧ (∀ t ∈ Icc s tv, O.curve t ∈ R) ∧
      ENNReal.ofReal charge ≤ ENNReal.ofReal (tv - s) := by
  set f : ℝ → ℝ := fun t => cubicalRadius (O.curve t - i) with hfdef
  have hfc : ContinuousOn f (Icc 0 tv) :=
    continuous_cubicalRadius.comp_continuousOn
      ((O.continuous.mono (Icc_subset_Icc le_rfl htv.2)).sub continuousOn_const)
  set A : Set ℝ := Icc 0 tv ∩ f ⁻¹' Ici (ρX * r) with hAdef
  have hAc : IsClosed A := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, htv.1⟩, h0⟩
  have hAbdd : BddAbove A := ⟨tv, fun t ht => ht.1.2⟩
  set s := sSup A with hsdef
  have hsA : s ∈ A := hAc.csSup_mem ⟨0, h0A⟩ hAbdd
  have hs0 : 0 ≤ s := le_csSup hAbdd h0A
  have hstv : s < tv := by
    refine lt_of_le_of_ne hsA.1.2 fun heq => ?_
    have h1 : ρX * r ≤ f s := hsA.2
    rw [heq] at h1
    exact absurd (h1.trans hvis) (not_le.mpr hρ)
  have hlt : ∀ t ∈ Ioc s tv, f t < ρX * r := by
    intro t ht
    by_contra hge
    have htA : t ∈ A := ⟨⟨hs0.trans ht.1.le, ht.2⟩, not_lt.mp hge⟩
    exact absurd (le_csSup hAbdd htA) (not_le.mpr ht.1)
  set B : Set ℝ := Icc s tv ∩ f ⁻¹' Iic (ρX * r) with hBdef
  have hBc : IsClosed B :=
    (hfc.mono (Icc_subset_Icc hs0 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hIocB : Ioc s tv ⊆ B := fun t ht => ⟨Ioc_subset_Icc_self ht, (hlt t ht).le⟩
  have hIccB : Icc s tv ⊆ B := by
    rw [← closure_Ioc hstv.ne]
    exact closure_minimal hIocB hBc
  have hmaps : MapsTo O.curve (Icc s tv) R := fun t ht => hball _ (hIccB ht).2
  refine ⟨s, hs0, hstv, fun t ht => hmaps ht, ?_⟩
  have hcurve : D.IsCurve O.curve s tv :=
    ⟨hstv.le, O.metric_curve.2.mono (Icc_subset_Icc hs0 htv.2)⟩
  calc ENNReal.ofReal charge ≤ D.weightedDistOn (fun _ => 1) R (O.curve tv, O.curve s) :=
        hch _ _ hvis hsA.2
    _ = D.weightedDistOn (fun _ => 1) R (O.curve s, O.curve tv) :=
        t21r5r4_weightedDistOn_comm _ _ _ _ _
    _ ≤ D.weightedLen (fun _ => 1) O.curve s tv :=
        D.weightedDistOn_le_weightedLen _ R hcurve hmaps
    _ = ENNReal.ofReal 1 * D.len O.curve s tv := D.weightedLen_const 1 hstv.le
    _ = ENNReal.ofReal (tv - s) := by
        rw [ENNReal.ofReal_one, one_mul, O.arclength s tv hs0 hstv.le htv.2]

open Classical in
/-- **R5′'s charged visited count in one colour class.** Labels with pairwise disjoint working regions,
each region containing the cube `{‖·−i‖_∞ ≤ ρX·r}`, each support inside the hole `{‖·−i‖_∞ ≤ ρa·r}`, and the
path starting outside every cube: the labels the path visits that carry the own-region charge
`a·q·S` of the annulus `(ρa, ρX)` number at most `A_H/(a q)` when the path has length `≤ A_H S`. -/
theorem t21r5r4_chargedVisits_card_le {d : ℕ} {D : ExtMetric (Space d)} (O : OriginalPath D)
    (W : Finset (Space d)) (f : Space d → Space d → ℝ) (R : Space d → Set (Space d))
    (hdisj : (↑W : Set (Space d)).PairwiseDisjoint R) {r ρa ρX a q S AH : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hS : 0 < S) (hT : O.duration ≤ AH * S) (hρ : ρa * r < ρX * r)
    (hsupp : ∀ i ∈ W, ∀ y, 0 < f i y → cubicalRadius (y - i) ≤ ρa * r)
    (hball : ∀ i ∈ W, (∃ x, 0 < f i x) → ∀ y, cubicalRadius (y - i) ≤ ρX * r → y ∈ R i)
    (hstart : ∀ i ∈ W, (∃ x, 0 < f i x) → ρX * r ≤ cubicalRadius (O.curve 0 - i)) :
    ((W.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
        S21BOwnCharge D i r ρa ρX (a * q * S) (R i)).card : ℝ) ≤ AH / (a * q) := by
  set Vis := W.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
    S21BOwnCharge D i r ρa ρX (a * q * S) (R i) with hVis
  have hex : ∀ i, ∃ H : Set ℝ, i ∈ Vis → MeasurableSet H ∧ H ⊆ Icc 0 O.duration ∧
      (∀ t ∈ H, O.curve t ∈ R i) ∧ ENNReal.ofReal (a * q * S) ≤ volume H := by
    intro i
    by_cases hi : i ∈ Vis
    · obtain ⟨hiW, ⟨tv, htv, hpos⟩, hch⟩ := Finset.mem_filter.mp hi
      obtain ⟨s, hs0, hstv, hR, hlen⟩ := t21r5r4_charge_interval O htv
        (hsupp i hiW _ hpos) (hstart i hiW ⟨_, hpos⟩) hρ (hball i hiW ⟨_, hpos⟩) hch
      refine ⟨Icc s tv, fun _ => ⟨measurableSet_Icc, Icc_subset_Icc hs0 htv.2, hR, ?_⟩⟩
      rw [Real.volume_Icc]
      exact hlen
    · exact ⟨∅, fun h => absurd h hi⟩
  choose H hH using hex
  have hVW : Vis ⊆ W := Finset.filter_subset _ _
  refine s21_visited_card_le Vis H O.duration_nonneg ha hq hS hT (fun i hi => (hH i hi).1)
    (fun i hi => (hH i hi).2.1) ?_ (fun i hi => (hH i hi).2.2.2)
  intro i hi j hj hij
  refine Set.disjoint_left.mpr fun t hti htj => ?_
  have hRi := (hH i hi).2.2.1 t hti
  have hRj := (hH j hj).2.2.1 t htj
  exact Set.disjoint_left.mp (hdisj (hVW hi) (hVW hj) hij) hRi hRj

open Classical in
/-- **R5′'s charged visited count over all colours**: `L` colours, each class with disjoint regions,
give at most `L·A_H/(a q)` charged visited labels. -/
theorem t21r5r4_chargedVisits_card_le_colours {d : ℕ} {D : ExtMetric (Space d)}
    (O : OriginalPath D) (U : Finset (Space d)) (f : Space d → Space d → ℝ)
    (R : Space d → Set (Space d)) (col : Space d → ℕ) (L : ℕ) (hcol : ∀ i ∈ U, col i < L)
    (hdisj : ∀ c, (↑(U.filter fun x => col x = c) : Set (Space d)).PairwiseDisjoint R)
    {r ρa ρX a q S AH : ℝ} (ha : 0 < a) (hq : 0 < q) (hS : 0 < S) (hT : O.duration ≤ AH * S)
    (hρ : ρa * r < ρX * r)
    (hsupp : ∀ i ∈ U, ∀ y, 0 < f i y → cubicalRadius (y - i) ≤ ρa * r)
    (hball : ∀ i ∈ U, (∃ x, 0 < f i x) → ∀ y, cubicalRadius (y - i) ≤ ρX * r → y ∈ R i)
    (hstart : ∀ i ∈ U, (∃ x, 0 < f i x) → ρX * r ≤ cubicalRadius (O.curve 0 - i)) :
    ((U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
        S21BOwnCharge D i r ρa ρX (a * q * S) (R i)).card : ℝ) ≤ L * AH / a / q := by
  set Pr : Space d → Prop := fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
    S21BOwnCharge D i r ρa ρX (a * q * S) (R i) with hPr
  have hsub : U.filter Pr ⊆ (Finset.range L).biUnion fun c =>
      (U.filter fun x => col x = c).filter Pr := by
    intro i hi
    obtain ⟨hiU, hPi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨col i, Finset.mem_range.mpr (hcol i hiU),
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hiU, rfl⟩, hPi⟩⟩
  have hper : ∀ c, (((U.filter fun x => col x = c).filter Pr).card : ℝ) ≤ AH / (a * q) :=
    fun c => t21r5r4_chargedVisits_card_le O _ f R (hdisj c) ha hq hS hT hρ
      (fun i hi => hsupp i (Finset.mem_filter.mp hi).1)
      (fun i hi => hball i (Finset.mem_filter.mp hi).1)
      (fun i hi => hstart i (Finset.mem_filter.mp hi).1)
  calc ((U.filter Pr).card : ℝ)
      ≤ (((Finset.range L).biUnion fun c => (U.filter fun x => col x = c).filter Pr).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Finset.range L, (((U.filter fun x => col x = c).filter Pr).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Finset.range L, AH / (a * q) := Finset.sum_le_sum fun c _ => hper c
    _ = L * AH / a / q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-! ### Probe: as typed, a visit need not cross the charge annulus `(ρ₁', ρ₂')` -/

/-- **Probe (R5 as typed, `T21R5cFieldInputsR4` passes the charge annulus `(P.ρ₁', P.ρ₂')`).** For every
shape, every label's profile is positive at a point outside the charge hole `{‖·−z‖_∞ ≤ ρ₁'·64^j}`: at
`y = z + (64^j ρ₂')·e₀` the profile is `≥ c₀ > 0` while `‖y − z‖_∞ = ρ₂'·64^j > ρ₁'·64^j`. A path that enters
the working ball from outside, touches `y` and leaves without entering the hole visits the label
(`0 < f_z(O t)`) and crosses nothing that `S21BOwnCharge … ρ₁' ρ₂' …` charges, so the clause's count of
visited charged labels is not bounded by the path's length (QAUDIT-9 §G2.4's "each is entered by `O`
from outside, so `O` pays `≥ aD q S`" does not follow). Only `lower` and the radii are used. -/
theorem t21r5r4_visit_outside_hole {d : ℕ} (hd : 1 ≤ d) (P : T21R5ProfileShape d) (z : Space d)
    (j : ℤ) :
    ∃ y : Space d, 0 < P.atLabel z j y ∧ P.ρ₁' * (64 : ℝ) ^ j < cubicalRadius (y - z) := by
  set e₀ : Space d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have h64 : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hρ : 0 < P.ρ₂' := by linarith [P.one_lt, P.lt_inner, P.inner_lt]
  refine ⟨z + ((64 : ℝ) ^ j * P.ρ₂') • e₀, ?_, ?_⟩
  · have hy : ((64 : ℝ) ^ j)⁻¹ • (z + ((64 : ℝ) ^ j * P.ρ₂') • e₀ - z) = P.ρ₂' • e₀ := by
      rw [add_sub_cancel_left, smul_smul, ← mul_assoc, inv_mul_cancel₀ h64.ne', one_mul]
    have hr : cubicalRadius (P.ρ₂' • e₀) = P.ρ₂' := by
      rw [t21r5r4_cubicalRadius_smul_single, abs_of_pos hρ]
    have := P.lower (P.ρ₂' • e₀) (by rw [hr]; exact P.inner_lt.le) (by rw [hr])
    unfold T21R5ProfileShape.atLabel
    rw [hy]
    linarith [P.c₀_pos]
  · rw [add_sub_cancel_left, t21r5r4_cubicalRadius_smul_single, abs_of_pos (mul_pos h64 hρ)]
    nlinarith [P.inner_lt]

/-! ### The minimizer of the endpoint problem as an original path -/

/-- **SV-21.7 as an `OriginalPath`.** For a lower-semicontinuous metric with continuous
metric-to-Euclidean identity, compact `K`, disjoint closed endpoint sets `K₁, K₂ ⊆ K` and a finite
constrained distance `L`, there is an arclength-parametrized constrained minimizer of duration
`L > 0` (`s21_exists_constrained_minimizing_path` + `s21BOriginalPath`). -/
theorem t21r5r4_exists_originalPath {d : ℕ} (D : LSCMetric (Space d))
    (hval : Continuous D.toExtMetric.val) {K K₁ K₂ : Set (Space d)} (hK : IsCompact K)
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K)
    (hdisj : Disjoint K₁ K₂) (hfin : s21SetDist D.toExtMetric K K₁ K₂ < ⊤) :
    ∃ O : OriginalPath D.toExtMetric,
      O.duration = (s21SetDist D.toExtMetric K K₁ K₂).toReal ∧ 0 < O.duration ∧
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) ∧ O.curve 0 ∈ K₁ ∧
      O.curve O.duration ∈ K₂ := by
  set L := s21SetDist D.toExtMetric K K₁ K₂ with hLdef
  obtain ⟨Pu, hP0, hP1, hspeed⟩ :=
    s21_exists_constrained_minimizing_path D hK hK₁ hK₂ hK₁K hK₂K hfin
  rw [← hLdef] at hspeed
  have hLr : L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hfin.ne).symm
  have hLpos : 0 < L.toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => ?_
    have h := hspeed 0 1
    rw [hLr, ← h0, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at h
    have heq : ((Pu 0 : K) : Space d) = (Pu 1 : Space d) := (D.toExtMetric.eq_zero_iff _ _).mp h
    exact Set.disjoint_left.mp hdisj hP0 (heq ▸ hP1)
  set W := D.toExtMetric with hW
  let Q : ℝ → Space d := fun t => (Pu (projIcc 0 1 zero_le_one t) : Space d)
  have hQ : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), Q s = (Pu ⟨s, hs⟩ : Space d) := by
    intro s hs
    simp [Q, projIcc_of_mem zero_le_one hs]
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      W (Q s, Q t) ≤ ENNReal.ofReal L.toReal * edist s t := by
    intro s hs t ht
    have h := hspeed ⟨s, hs⟩ ⟨t, ht⟩
    rw [← hLr, hQ s hs, hQ t ht]
    exact h.trans_eq (by rw [Subtype.edist_eq])
  have hLip : LipschitzOnWith L.toReal.toNNReal (W.pt ∘ Q) (Icc 0 1) := by
    intro s hs t ht
    exact hlip s hs t ht
  have hcW : W.IsCurve Q 0 1 := ⟨zero_le_one, hLip.continuousOn⟩
  have hcont : ContinuousOn Q (Icc 0 1) := hval.comp_continuousOn hcW.2
  have hKQ : MapsTo Q (Icc 0 1) K := fun t _ => (Pu (projIcc 0 1 zero_le_one t)).property
  have hQ0 : Q 0 ∈ K₁ := by simpa [Q] using hP0
  have hQ1 : Q 1 ∈ K₂ := by simpa [Q] using hP1
  have hle : W.len Q 0 1 ≤ ENNReal.ofReal L.toReal := by
    calc W.len Q 0 1 = eVariationOn ((W.pt ∘ Q) ∘ id) (Icc 0 1) := rfl
      _ ≤ (L.toReal.toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
          hLip.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal L.toReal := by
          rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]; rfl
  have hge : ENNReal.ofReal L.toReal ≤ W.len Q 0 1 := by
    rw [← hLr]
    calc L ≤ W.internal K (⟨Q 0, hK₁K hQ0⟩, ⟨Q 1, hK₂K hQ1⟩) :=
          (iInf₂_le _ hQ0).trans (iInf₂_le _ hQ1)
      _ ≤ W.len Q 0 1 := W.internal_le_len K hcW hKQ
  have htot : W.len Q 0 1 = ENNReal.ofReal L.toReal := le_antisymm hle hge
  refine ⟨s21BOriginalPath W Q hLpos hcont hcW hlip htot, rfl, hLpos,
    s21BOriginalPath_mapsTo W Q hLpos hcont hcW hlip htot hKQ, ?_, ?_⟩
  · rw [s21BOriginalPath_zero]; exact hQ0
  · rw [s21BOriginalPath_end]; exact hQ1

/-! ### R5′ (proposed retype): the cap in the output event, the charge annulus around the support -/

/-- **R5′'s output event**: `event'` together with the cap `D_{G−f_Z}[K](K₁(G), K₂(G)) ≤ A_H·S(G)` on
the discounted endpoint problem at the event's own field (paper (13.38): `L = D^{[K]}(K₁,K₂) ≤ M S`; the
discounted value is at most `L`). Path-free, so `hEv`'s measurability is unchanged in complexity. -/
def T21R5cFieldData.eventCap {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD AH : ℝ) (Z : Finset (Space d)) :
    Set (DistRd d) :=
  X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z ∩
    {G | s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G) ≤ ENNReal.ofReal (AH * X.Sf G)}

theorem T21R5cFieldData.eventCap_subset {d : ℕ} (X : T21R5cFieldData d)
    {C c₁ b₀ q κ cR εA qR Hr ρ₁ ρ₂ aD AH : ℝ} {Rsh : Space d → ℕ → ℝ} {rad : Space d → ℝ}
    (Z : Finset (Space d)) :
    X.eventCap C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD AH Z ⊆
      X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z :=
  inter_subset_left

open Classical in
/-- **R5′'s `T21R5cShiftRest'`** (verbatim copy, `S21/T21R5R4.lean:279`, with the hypothesis on
`eventCap`). In `T21R5cFieldInputsR4` R5′ also passes the charge annulus `(P.ρ₂, ρX)`, `P.ρ₂ < ρX < 4`
(around the support, inside the working ball), in place of `(P.ρ₁', P.ρ₂')`. -/
def T21R5cShiftRestCap {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr AV : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD AH : ℝ)
    (U : Finset (Space d)) (h : DistRd d) : Prop :=
  Continuous (X.Em h).val ∧
  (∀ Z ⊆ U, (∃ c, ∀ x ∈ Z, X.col x = c) →
    X.K₁f (addFun h (X.Fz Z)) = X.K₁f h ∧ X.K₂f (addFun h (X.Fz Z)) = X.K₂f h) ∧
  ((∃ Z ⊆ U, Z.Nonempty ∧
      addFun h (X.Fz Z) ∈ X.eventCap C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD AH Z) →
  ∃ O : OriginalPath (X.Dm h),
    O.duration = (s21SetDist (X.Dm h) X.K (X.K₁f h) (X.K₂f h)).toReal ∧ 0 < O.duration ∧
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) ∧ O.curve 0 ∈ X.K₁f h ∧
    O.curve O.duration ∈ X.K₂f h ∧
    ((U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ∧
        S21BOwnCharge (X.Dm h) i (rad i) ρ₁ ρ₂ (aD * q * X.Sf h) (X.R i)).card : ℝ) ≤ AV / q)

/-- R5′ asks less than R5 (the hypothesis is on a smaller event). -/
theorem t21r5r4_shiftRestCap_of_shiftRest' {d : ℕ} (X : T21R5cFieldData d)
    {C c₁ b₀ q κ cR εA qR Hr AV ρ₁ ρ₂ aD AH : ℝ} {Rsh : Space d → ℕ → ℝ} {rad : Space d → ℝ}
    {U : Finset (Space d)} {h : DistRd d}
    (hS : T21R5cShiftRest' X C c₁ b₀ q κ cR εA qR Hr AV Rsh rad ρ₁ ρ₂ aD U h) :
    T21R5cShiftRestCap X C c₁ b₀ q κ cR εA qR Hr AV Rsh rad ρ₁ ρ₂ aD AH U h :=
  ⟨hS.1, hS.2.1, fun ⟨Z, hZU, hZne, hZ⟩ => hS.2.2 ⟨Z, hZU, hZne, X.eventCap_subset Z hZ⟩⟩

/-- Scaling of the cubical radius. -/
theorem t21r5r4_cubicalRadius_inv_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (y : Space d) :
    cubicalRadius (r⁻¹ • y) = r⁻¹ * cubicalRadius y := by
  unfold cubicalRadius
  rw [show (fun k : Fin d => (r⁻¹ • y) k) = r⁻¹ • (fun k : Fin d => y k) from rfl, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]

/-- A positive value of a shape-tied step profile lies in the closed cube `ρ₂·64^{b.2}` around
its label, and the label is in the zone. -/
theorem t21r5r4_pos_supp {p : Parameters} (P : T21R5ProfileShape p.d) {r₁ r₂ : ℝ}
    {b : ℕ × ℤ} {f : Space p.d → Space p.d → ℝ}
    (hf : ∀ i, f i = if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0)
    {i y : Space p.d} (hy : 0 < f i y) :
    i ∈ t21r5r4Zone p r₁ r₂ b ∧ cubicalRadius (y - i) ≤ P.ρ₂ * (64 : ℝ) ^ b.2 := by
  rw [hf] at hy
  split_ifs at hy with hz
  · refine ⟨hz, ?_⟩
    have h64 : (0 : ℝ) < (64 : ℝ) ^ b.2 := zpow_pos (by norm_num) b.2
    have hs := (P.supp _ hy.ne').2
    rw [t21r5r4_cubicalRadius_inv_smul h64, inv_mul_le_iff₀ h64] at hs
    linarith
  · exact absurd hy (lt_irrefl 0)

/-- **R5′'s shift clause holds almost surely** for the step data tied to the shape, the canonical
rule and every strong competitor: continuity and invariant endpoint sets (as in
`t21r5r4_shiftEndpoints_ae`), and on the capped event a `D_h`-minimizer between the endpoint sets
(`t21r5r4_exists_originalPath`) visiting at most `AV/q` charged labels, `AV = (m+1)^d·A_H/a_D`, when the
charge annulus is `(P.ρ₂, ρX)` with `P.ρ₂ < ρX < 4` (every visit enters from outside the working ball
and crosses it: `t21r5r4_chargedVisits_card_le_colours`). -/
theorem t21r5r4_shiftRestCap_holds (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) (P : T21R5ProfileShape p.d) {r₁ r₂ ρX : ℝ} (hr₁ : 1 ≤ r₁)
    (hr₁₂ : r₁ < r₂) (hρX : P.ρ₂ < ρX) (hρX4 : ρX < 4) (m : ℕ) (b : ℕ × ℤ)
    (X : T21R5cFieldData p.d) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁c : IsCompact V₁)
    (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂) (hVU₁ : V₁ ⊆ U₁)
    (hVU₂ : V₂ ⊆ U₂) (hU₁ : ∀ x ∈ U₁, cubicalRadius (x - 0) ≤ r₁)
    (hU₂ : ∀ x ∈ U₂, r₂ ≤ cubicalRadius (x - 0))
    (hV₁K : V₁ ⊆ cappedConstraint 0 1) (hV₂K : V₂ ⊆ cappedConstraint 0 1)
    {q₁ q₂ : Space p.d} {c C c₁ b₀ q κ cR εA qR Hr aD AH : ℝ} (hq : 0 < q) (haD : 0 < aD)
    (hAH : 0 ≤ AH) (Rsh : Space p.d → ℕ → ℝ)
    (hDm : ∀ G, X.Dm G = (Dcomp G).toExtMetric) (hEm : ∀ G, X.Em G = (Ecan G).toExtMetric)
    (hDz : ∀ Z G, X.Dz Z G = (Dcomp (addFun G (-(X.Fz Z)))).toExtMetric)
    (hK : X.K = cappedConstraint (0 : Space p.d) 1)
    (hK₁ : ∀ G, X.K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁ q₁ (c * s21Unit p 1 0 G))
    (hK₂ : ∀ G, X.K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂ q₂ (c * s21Unit p 1 0 G))
    (hSf : ∀ G, X.Sf G = s21Unit p 1 0 G)
    (hf : ∀ i, X.f i = if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0)
    (hR : ∀ i, X.R i = if i ∈ t21r5r4Zone p r₁ r₂ b then
      {y | cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2} else ∅)
    (hFz : ∀ Z x, X.Fz Z x = ∑ i ∈ Z, X.f i x)
    (hcol : X.col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4))
    (hRloc : ∀ i ∈ s21BinUniverse p.d b, ∀ y ∈ X.R i, ∀ l,
      |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2) :
    ∀ᵐ h ∂normLGFLaw p.d, T21R5cShiftRestCap X C c₁ b₀ q κ cR εA qR Hr
      ((m + 1) ^ p.d * AH / aD) Rsh (fun _ => (64 : ℝ) ^ b.2) P.ρ₂ ρX aD AH
      (s21BinUniverse p.d b) h := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hconv : ∀ᵐ g ∂normLGFLaw p.d, id g ∈ convSet p.d :=
    hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 one_pos 0
  have h64 : (0 : ℝ) < (64 : ℝ) ^ b.2 := zpow_pos (by norm_num) b.2
  filter_upwards [t21r5r4_shiftEndpoints_ae p Ecan hE P hr₁ b X hVU₁ hVU₂ hU₁ hU₂ hEm hK₁ hK₂ hf
    hFz, s21_continuous_val_ae p Dcomp hD _ id hnorm, hconv] with h hEnd hvD hcv
  obtain ⟨hcE, hK12⟩ := hEnd
  refine ⟨hcE, fun Z _ _ => hK12 Z, ?_⟩
  rintro ⟨Z, hZU, hZne, -, hcap⟩
  -- the cap at the shifted field is the cap of `D_h` at `h`
  have hzero : ∀ y, (cubicalRadius (y - 0) ≤ r₁ ∨ r₂ ≤ cubicalRadius (y - 0)) →
      X.Fz Z y = 0 := fun y hy => by
    rw [hFz]; exact t21r5r4_sum_eq_zero_off_shell P hf Z hy
  have hunit : X.Sf (addFun h (X.Fz Z)) = X.Sf h := by
    rw [hSf, hSf]
    exact t21r5r4_unit_shift_eq p hcv (X.Fz Z) fun y hy => hzero y (Or.inl (hy.trans hr₁))
  have hDzh : X.Dz Z (addFun h (X.Fz Z)) = X.Dm h := by rw [hDz, addFun_neg, hDm]
  have hcapH : s21SetDist (X.Dm h) X.K (X.K₁f h) (X.K₂f h) ≤ ENNReal.ofReal (AH * X.Sf h) := by
    have hc := hcap
    simp only [mem_ofPred_eq] at hc
    rwa [hDzh, (hK12 Z).1, (hK12 Z).2, hunit] at hc
  have hfin : s21SetDist (X.Dm h) X.K (X.K₁f h) (X.K₂f h) < ⊤ :=
    hcapH.trans_lt ENNReal.ofReal_lt_top
  -- the endpoint sets: compact, in `K`, disjoint
  have hK₁c : IsClosed (X.K₁f h) := by
    rw [hK₁]; exact (s21EndpointSet_isCompact_of_compact (Ecan h) hV₁c hU₁c _ _).isClosed
  have hK₂c : IsClosed (X.K₂f h) := by
    rw [hK₂]; exact (s21EndpointSet_isCompact_of_compact (Ecan h) hV₂c hU₂c _ _).isClosed
  have hK₁V : X.K₁f h ⊆ V₁ := by rw [hK₁]; exact s21EndpointSet_subset _ _ _ _ _
  have hK₂V : X.K₂f h ⊆ V₂ := by rw [hK₂]; exact s21EndpointSet_subset _ _ _ _ _
  have hdisj : Disjoint (X.K₁f h) (X.K₂f h) := by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have h1 := hU₁ x (hVU₁ (hK₁V hx₁))
    have h2 := hU₂ x (hVU₂ (hK₂V hx₂))
    linarith
  have hKc : IsCompact X.K := by rw [hK]; exact isCompact_cappedConstraint _ _
  rw [hDm] at hfin ⊢
  obtain ⟨O, hdur, hTpos, hOK, hO₁, hO₂⟩ := t21r5r4_exists_originalPath (Dcomp h) hvD hKc hK₁c
    hK₂c (fun x hx => by rw [hK]; exact hV₁K (hK₁V hx))
    (fun x hx => by rw [hK]; exact hV₂K (hK₂V hx)) hdisj hfin
  refine ⟨O, hdur, hTpos, hOK, hO₁, hO₂, ?_⟩
  -- the count
  have hS : 0 < X.Sf h := by
    rw [hSf]
    simp only [s21Unit, abs_one, Real.one_rpow, one_mul]
    exact Real.exp_pos _
  have hT : O.duration ≤ AH * X.Sf h := by
    rw [hdur]
    rw [hDm] at hcapH
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hAH hS.le) hcapH
  have hcol' : ∀ i ∈ s21BinUniverse p.d b, X.col i < (m + 1) ^ p.d := fun i _ => by
    rw [hcol]; exact t21r5cGridCol_lt _ _ _ _
  have hdisjR : ∀ c', (↑((s21BinUniverse p.d b).filter fun x => X.col x = c') :
      Set (Space p.d)).PairwiseDisjoint X.R := fun c' => by
    rw [hcol]
    exact t21r5cGridCol_disjoint m (by positivity) _ _ hRloc c'
  have hρ : P.ρ₂ * (64 : ℝ) ^ b.2 < ρX * (64 : ℝ) ^ b.2 := mul_lt_mul_of_pos_right hρX h64
  have hsupp : ∀ i ∈ s21BinUniverse p.d b, ∀ y, 0 < X.f i y →
      cubicalRadius (y - i) ≤ P.ρ₂ * (64 : ℝ) ^ b.2 :=
    fun i _ y hy => (t21r5r4_pos_supp P hf hy).2
  have hball : ∀ i ∈ s21BinUniverse p.d b, (∃ x, 0 < X.f i x) → ∀ y,
      cubicalRadius (y - i) ≤ ρX * (64 : ℝ) ^ b.2 → y ∈ X.R i := by
    rintro i - ⟨x, hx⟩ y hy
    have hz := (t21r5r4_pos_supp P hf hx).1
    simp only [hR, hz, ↓reduceIte, mem_ofPred_eq]
    nlinarith
  have hstart : ∀ i ∈ s21BinUniverse p.d b, (∃ x, 0 < X.f i x) →
      ρX * (64 : ℝ) ^ b.2 ≤ cubicalRadius (O.curve 0 - i) := by
    rintro i - ⟨x, hx⟩
    have hz := (t21r5r4_pos_supp P hf hx).1
    by_contra hlt
    push Not at hlt
    have hin : cubicalRadius (O.curve 0 - i) < 4 * (64 : ℝ) ^ b.2 := by nlinarith
    simp only [t21r5r4Zone, Finset.mem_filter] at hz
    have h1 := (hz.2 _ hin).1
    have h2 := hU₁ _ (hVU₁ (hK₁V hO₁))
    linarith
  have hcount := t21r5r4_chargedVisits_card_le_colours O (s21BinUniverse p.d b) X.f X.R X.col
    ((m + 1) ^ p.d) hcol' hdisjR haD hq hS hT hρ hsupp hball hstart
  push_cast at hcount
  exact hcount

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4_isCMBounded_zero
#print axioms PositiveQMetric.t21r5r4_cm_of_family
#print axioms PositiveQMetric.t21r5r4_cm_holds
#print axioms PositiveQMetric.t21r5r4_cubicalRadius_le_norm
#print axioms PositiveQMetric.t21r5r4_ne_zero_shell
#print axioms PositiveQMetric.t21r5r4_sum_eq_zero_off_shell
#print axioms PositiveQMetric.t21r5r4_internalEDist_eq_top
#print axioms PositiveQMetric.t21r5r4_endpointSet_eq_empty
#print axioms PositiveQMetric.t21r5r4_unit_shift_eq
#print axioms PositiveQMetric.t21r5r4_shiftEndpoints_ae
#print axioms PositiveQMetric.t21r5r4_weightedDistOn_comm
#print axioms PositiveQMetric.t21r5r4_charge_interval
#print axioms PositiveQMetric.t21r5r4_chargedVisits_card_le
#print axioms PositiveQMetric.t21r5r4_chargedVisits_card_le_colours
#print axioms PositiveQMetric.t21r5r4_visit_outside_hole
#print axioms PositiveQMetric.t21r5r4_exists_originalPath
#print axioms PositiveQMetric.T21R5cFieldData.eventCap_subset
#print axioms PositiveQMetric.t21r5r4_shiftRestCap_of_shiftRest'
#print axioms PositiveQMetric.t21r5r4_cubicalRadius_inv_smul
#print axioms PositiveQMetric.t21r5r4_pos_supp
#print axioms PositiveQMetric.t21r5r4_shiftRestCap_holds
