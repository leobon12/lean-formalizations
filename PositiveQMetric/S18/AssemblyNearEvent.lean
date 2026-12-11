import PositiveQMetric.S18.AssemblyHybridData
import PositiveQMetric.S18.AssemblyCanonicalCommonSurvivor

/-!
# The near-maximal clause of the output events

The ledger's lower bound (`hlower` of `S18LedgerSceneSw` / `S18HybridLedgerData`) is
near-maximality **at the shifted field** `h + F_Z`; the output event must carry it. This file adds
the clause and proves what both scenes need from it.

* `s18NearEvent D E K x y C δ u = {g | C·D_g[K](x,y) ≤ E_g[K](x,y) + δ·u(g)}`;
  `s18_measurableSet_nearEvent` (A.2 for Borel rules); `s18_nearEvent_addConst_iff`
  (invariant under a common Weyl factor of `D`, `E` and the unit);
* `i11FullOutputEvent2 = i11FullOutputEvent ∩ s18NearEvent` with `hA`
  (`i11_fullOutputEvent2_hA`) and `hinv` (`i11_fullOutputEvent2_hinv`) for canonical pairs;
* survivor side: `i11_nearEvent_of_hnear` (the survivor scene's near-maximality at `h` puts `h` in
  the clause) and `S18SurvivorScene.and_out` (adding a `Z`-independent clause to a scene's output);
* ledger side: `i11_hlower_of_nearEvent` — if `h + F_Z` is in the clause, the Weyl identity
  `E_{h+F} = E_h^{e^{ξF}}`, `F ≥ 0` (so `D_{h+F}[K] ≥ D_h[K] = L`) and the unit invariance
  `u(h + F) = u(h)` give `hlower`: `C·L − δ·u(h) ≤ E_h^{e^{ξF}}[K](x, y)`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The near-maximal clause. -/
def s18NearEvent {p : Parameters} (D E : Rule p) (K : Set (Space p.d)) (x y : K) (C δ : ℝ)
    (u : Distribution p.d → ℝ) : Set (Distribution p.d) :=
  {g | ENNReal.ofReal C * (D g).toExtMetric.internal K (x, y) ≤
    (E g).toExtMetric.internal K (x, y) + ENNReal.ofReal (δ * u g)}

/-- **The near-maximal clause is Borel** (A.2). -/
theorem s18_measurableSet_nearEvent {p : Parameters} {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (C δ : ℝ)
    {u : Distribution p.d → ℝ} (hu : Measurable u) :
    MeasurableSet (s18NearEvent D E K x y C δ u) :=
  measurableSet_le (measurable_const.mul (s18_measurable_internal_rule hD hK x y))
    ((s18_measurable_internal_rule hE hK x y).add
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hu)))

/-- **Constant invariance of the near-maximal clause** under a common Weyl factor. -/
theorem s18_nearEvent_addConst_iff {p : Parameters} (D E : Rule p) (K : Set (Space p.d))
    (x y : K) (C δ : ℝ) (u : Distribution p.d → ℝ) (g : Distribution p.d)
    (c : ℝ) {l : ℝ} (hl : 0 < l)
    (hDg : (D (addConst g c)).toExtMetric = (D g).toExtMetric.scale l hl)
    (hEg : (E (addConst g c)).toExtMetric = (E g).toExtMetric.scale l hl)
    (hu : u (addConst g c) = l * u g) :
    addConst g c ∈ s18NearEvent D E K x y C δ u ↔ g ∈ s18NearEvent D E K x y C δ u := by
  simp only [s18NearEvent, mem_ofPred_eq]
  rw [hDg, hEg, ExtMetric.internal_scale, ExtMetric.internal_scale, hu]
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
  have hlt : ENNReal.ofReal l ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsplit : ENNReal.ofReal (δ * (l * u g)) = ENNReal.ofReal l * ENNReal.ofReal (δ * u g) := by
    rw [← ENNReal.ofReal_mul hl.le]; congr 1; ring
  rw [hsplit, ← mul_add, mul_left_comm]
  exact ENNReal.mul_le_mul_iff_right hl0 hlt

/-- The full output event with the near-maximal clause. -/
def i11FullOutputEvent2 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} (f : α → Space p.d → ℝ)
    (U : α → Set (Space p.d)) (Z : Finset α) (F : C(Space p.d, ℝ)) (K : Set (Space p.d))
    (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ) : Set (Distribution p.d) :=
  i11FullOutputEvent p D E Sel f U Z F K x y c R θ b c1 n ∩
    s18NearEvent D E K x y C δ (fun g => i11RawUnit p c R 0 g)

/-- **`hA` for the full output events with the near-maximal clause.** -/
theorem i11_fullOutputEvent2_hA (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (hSel : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable Sel μ)
    {α : Type*} (f : α → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : α → Set (Space p.d))
    (hU : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j)) (Z : Finset α)
    (F : C(Space p.d, ℝ)) {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (c : ℝ → ℝ)
    (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ) :
    NullMeasurableSet (i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ)
      ((i11Law p).map id) := by
  have hu : Measurable fun g : Distribution p.d => i11RawUnit p c R 0 g :=
    measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left R 0)))
  exact (i11_fullOutputEvent_hA p hD hE Sel hSel f hf U hU hUb Z F hK x y c R θ b c1 n).inter
    (s18_measurableSet_nearEvent hD hE hK x y C δ hu).nullMeasurableSet

/-- **`hinv` for the full output events with the near-maximal clause.** -/
theorem i11_fullOutputEvent2_hinv (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*}
    (f : α → Space p.d → ℝ) (U : α → Set (Space p.d)) (Z : Finset α) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (b c1 : ℝ) (n : ℕ) (C δ : ℝ) :
    ∀ᵐ h ∂i11Law p, ∀ c' : ℝ,
      addConst (addFun (id h) F) c' ∈ i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ ↔
        addFun (id h) F ∈ i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ := by
  have hh := i11_isNormalizedLGF_id p
  have hunit := s18b2_ae_unit_addConst (i11_two_le_dim p) hh F (J := Unit) p.ξ.1
    (fun _ => c R) (fun _ => R) (fun _ => 0) (fun _ => hR)
  filter_upwards [i11_fullOutputEvent_hinv p hDpre hEpre Sel f U Z F K x y c hR hθ b c1 n,
    s18b2_preStrong_addConst_scale hDpre hh F, s18b2_preStrong_addConst_scale hEpre hh F, hunit]
    with h h1 hDs hEs hu c'
  have hnear : addConst (addFun h F) c' ∈ s18NearEvent D E K x y C δ (fun g => i11RawUnit p c R 0 g) ↔
      addFun h F ∈ s18NearEvent D E K x y C δ (fun g => i11RawUnit p c R 0 g) := by
    refine s18_nearEvent_addConst_iff D E K x y C δ _ (addFun h F) c' (Real.exp_pos _)
      (hDs c') (hEs c') ?_
    have := hu c' ()
    simp only [i11RawUnit] at this ⊢
    exact this
  simp only [i11FullOutputEvent2, mem_inter_iff, id] at h1 ⊢
  exact and_congr (h1 c') hnear

/-- **Survivor side**: the scene's near-maximality at `h` puts `h` in the clause. -/
theorem i11_nearEvent_of_hnear (p : Parameters) (D E : Rule p) (h : Distribution p.d)
    (K : Set (Space p.d)) (x y : K) {C δ L S : ℝ} (hC : 0 ≤ C)
    (u : Distribution p.d → ℝ) (hS : u h = S)
    (hLint : (D h).toExtMetric.internal K (x, y) = ENNReal.ofReal L)
    (hnear : ENNReal.ofReal (C * L - δ * S) ≤ (E h).toExtMetric.internal K (x, y)) :
    h ∈ s18NearEvent D E K x y C δ u := by
  show ENNReal.ofReal C * (D h).toExtMetric.internal K (x, y) ≤
    (E h).toExtMetric.internal K (x, y) + ENNReal.ofReal (δ * u h)
  rw [hLint, hS, ← ENNReal.ofReal_mul hC]
  calc ENNReal.ofReal (C * L) = ENNReal.ofReal ((C * L - δ * S) + δ * S) := by ring_nf
    _ ≤ ENNReal.ofReal (C * L - δ * S) + ENNReal.ofReal (δ * S) := ENNReal.ofReal_add_le
    _ ≤ (E h).toExtMetric.internal K (x, y) + ENNReal.ofReal (δ * S) := add_le_add hnear le_rfl

/-- Adding a `Z`-independent clause to a survivor scene's output. -/
def S18SurvivorScene.and_out {X α : Type*} [DecidableEq α] {D E : ExtMetric X} {K : Set X}
    {S0 : Finset α} {k r : ℕ} {q : ℝ} {Out : Finset α → Prop}
    (sc : S18SurvivorScene D E K S0 k r q Out) (Out2 : Finset α → Prop)
    (h2 : ∀ Z ⊆ S0, Out2 Z) : S18SurvivorScene D E K S0 k r q (fun Z => Out Z ∧ Out2 Z) :=
  { sc with hout := fun Z hZ hc => ⟨sc.hout Z hZ hc, h2 Z hZ⟩ }

/-- **Ledger side**: `hlower` from the near-maximal clause at the shifted field. -/
theorem i11_hlower_of_nearEvent (p : Parameters) (D E : Rule p) (h : Distribution p.d)
    (K : Set (Space p.d)) (x y : K) (F : C(Space p.d, ℝ)) {C δ L S ξ : ℝ} (hC : 0 ≤ C)
    (hξ : 0 ≤ ξ) (hF : ∀ z, 0 ≤ F z) (hδS : 0 ≤ δ * S) (u : Distribution p.d → ℝ)
    (hmem : addFun h F ∈ s18NearEvent D E K x y C δ u)
    (hvD : Continuous ((fun z => Real.exp (ξ * F z)) ∘ (D h).toExtMetric.val))
    (hvE : Continuous ((fun z => Real.exp (ξ * F z)) ∘ (E h).toExtMetric.val))
    (hWD : (D (addFun h F)).toExtMetric =
      (D h).toExtMetric.weighted (fun z => Real.exp (ξ * F z)) hvD (fun _ => Real.exp_pos _))
    (hWE : (E (addFun h F)).toExtMetric =
      (E h).toExtMetric.weighted (fun z => Real.exp (ξ * F z)) hvE (fun _ => Real.exp_pos _))
    (hu : u (addFun h F) = S)
    (hLint : (D h).toExtMetric.internal K (x, y) = ENNReal.ofReal L) :
    ENNReal.ofReal (C * L - δ * S) ≤
      (E h).toExtMetric.weightedDistOn (fun z => Real.exp (ξ * F z)) K (x, y) := by
  have hm : ENNReal.ofReal C * (D (addFun h F)).toExtMetric.internal K (x, y) ≤
      (E (addFun h F)).toExtMetric.internal K (x, y) + ENNReal.ofReal (δ * u (addFun h F)) := hmem
  rw [hWD, hWE, ExtMetric.internal_weighted, ExtMetric.internal_weighted, hu] at hm
  -- `D_h^{e^{ξF}}[K] ≥ D_h[K] = L`
  have hge : ENNReal.ofReal L ≤
      (D h).toExtMetric.weightedDistOn (fun z => Real.exp (ξ * F z)) K (x, y) := by
    rw [← hLint]
    have h1 := (D h).toExtMetric.weightedDistOn_const K one_pos x y
    rw [ENNReal.ofReal_one, one_mul] at h1
    rw [← h1]
    exact (D h).toExtMetric.weightedDistOn_mono_weight K
      (fun z _ => Real.one_le_exp (mul_nonneg hξ (hF z))) _
  have hCL : ENNReal.ofReal (C * L) ≤
      (E h).toExtMetric.weightedDistOn (fun z => Real.exp (ξ * F z)) K (x, y) +
        ENNReal.ofReal (δ * S) := by
    rw [ENNReal.ofReal_mul hC]
    exact (mul_le_mul' le_rfl hge).trans hm
  calc ENNReal.ofReal (C * L - δ * S) = ENNReal.ofReal (C * L) - ENNReal.ofReal (δ * S) :=
        ENNReal.ofReal_sub _ hδS
    _ ≤ _ := tsub_le_iff_right.mpr hCL

end PositiveQMetric

#print axioms PositiveQMetric.s18_measurableSet_nearEvent
#print axioms PositiveQMetric.s18_nearEvent_addConst_iff
#print axioms PositiveQMetric.i11_fullOutputEvent2_hA
#print axioms PositiveQMetric.i11_fullOutputEvent2_hinv
#print axioms PositiveQMetric.i11_nearEvent_of_hnear
#print axioms PositiveQMetric.i11_hlower_of_nearEvent
