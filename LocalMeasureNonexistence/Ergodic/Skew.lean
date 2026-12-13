import LocalMeasureNonexistence.Defs.Scale
import LocalMeasureNonexistence.Ergodic.Maharam
import LocalMeasureNonexistence.Ergodic.Walk
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Group.Prod

/-!
# Packet ERG-CONS: the skew product `T` preserves `ν` and is conservative, as is `T⁻¹`

Source: `source/higher-dimensional-local-measure-nonexistence.txt` l. 263–267 (Lemma 3.1: `T` preserves `ν`; "changing
variables `c ↦ c + F_0(0)` and then shifting the iid sequence"), l. 289–292 (finite-measure strips, recurrent by the
recurrence of a centered Gaussian walk), l. 577–581 (Appendix A: the path sets `C_M` are finite, exhaust the space and recur
in both time directions, hence `T` and `T⁻¹` are conservative). Blueprint nodes A16, A17; graph nodes `LM:lem3.1#preserve`,
`LM:lem3.1#strips` (in `(Ω × ℝ)` form, `C_M = (ℤ → E) × [−M, M]`; GCR B4 retargets its `LM:eq11` edge to `LM:eq10`),
`LM:lem3.1#appA-conservative`.

Route (LM-A §5 step 3, SIMPLER than the note's inducing argument):
* preservation: `T` is the skew product over the shift `θ` (measure preserving for `μ^{⊗ℤ}` by
  `Measure.infinitePi_map_piCongrLeft`) with fibre maps `c ↦ c + Z(ω_0)` (preserving Lebesgue measure); likewise `T⁻¹`;
* recurrence of the strips: `T^[n](ω, c) = (θⁿω, c + ∑_{k<n} Z(ω_k))`, and `k ↦ Z(ω_k)` is an iid standard normal sequence
  under `μ^{⊗ℤ}` (`iIndepFun_infinitePi`), so the walk statement (ERG-WALK) puts a.e. orbit infinitely often in some strip;
* conservativity of `T`: ERG-MAH (`conservative_of_frequently_mem`);
* conservativity of `T⁻¹`: a point of `s` returning to `s` under `T^[m]` gives the point `T^[m] y ∈ s` returning to `s`
  under `(T⁻¹)^[m]` (no backward walk needed for this step).

The statements depending on the walk are first proved in the early-start form `_of` (rule D-6 of CR28), whose hypothesis
`hwalk` is exactly the probe statement of `ae_exists_frequently_abs_sum_le` (probe l. 254–258) at the universe of the marks;
ERG-WALK has landed (`LocalMeasureNonexistence/Ergodic/Walk.lean`), and the headline `skewT_preserving_conservative` and the
node theorem `skewT_strips` plug it in.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace LocalMeasureNonexistence.Ergodic

universe u

variable {E : Type u} [MeasurableSpace E]

/-! ### The shift and the skew product: measurability, inverses, measure preservation -/

theorem measurable_shiftZ : Measurable (shiftZ : (ℤ → E) → ℤ → E) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)

/-- The inverse shift `(θ⁻¹ω)_n = ω_{n-1}`. -/
theorem measurable_shiftZinv : Measurable (fun (ω : ℤ → E) (n : ℤ) => ω (n - 1)) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (n - 1)

/-- The shift preserves `μ^{⊗ℤ}` (reindexing of `infinitePi` along `n ↦ n + 1`). -/
theorem measurePreserving_shiftZ (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (shiftZ : (ℤ → E) → ℤ → E) (Measure.infinitePi fun _ : ℤ => μ)
      (Measure.infinitePi fun _ : ℤ => μ) := by
  refine ⟨measurable_shiftZ, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => E) (fun _ : ℤ => μ) (Equiv.subRight (1 : ℤ))
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) (Equiv.subRight (1 : ℤ)) : (ℤ → E) → ℤ → E) =
      shiftZ := by
    funext ω n
    rw [MeasurableEquiv.coe_piCongrLeft]
    have := Equiv.piCongrLeft_apply_apply (fun _ : ℤ => E) (Equiv.subRight (1 : ℤ)) ω (n + 1)
    simpa [shiftZ] using this
  rw [hfun] at h
  exact h

/-- The inverse shift preserves `μ^{⊗ℤ}`. -/
theorem measurePreserving_shiftZinv (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (ω : ℤ → E) (n : ℤ) => ω (n - 1)) (Measure.infinitePi fun _ : ℤ => μ)
      (Measure.infinitePi fun _ : ℤ => μ) := by
  refine ⟨measurable_shiftZinv, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => E) (fun _ : ℤ => μ) (Equiv.addRight (1 : ℤ))
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) (Equiv.addRight (1 : ℤ)) : (ℤ → E) → ℤ → E) =
      fun ω n => ω (n - 1) := by
    funext ω n
    rw [MeasurableEquiv.coe_piCongrLeft]
    have := Equiv.piCongrLeft_apply_apply (fun _ : ℤ => E) (Equiv.addRight (1 : ℤ)) ω (n - 1)
    simpa using this
  rw [hfun] at h
  exact h

theorem measurable_skewT {Z : E → ℝ} (hZ : Measurable Z) : Measurable (skewT Z) :=
  (measurable_shiftZ.comp measurable_fst).prodMk
    (measurable_snd.add (hZ.comp ((measurable_pi_apply 0).comp measurable_fst)))

theorem measurable_skewTinv {Z : E → ℝ} (hZ : Measurable Z) : Measurable (skewTinv Z) :=
  (measurable_shiftZinv.comp measurable_fst).prodMk
    (measurable_snd.sub (hZ.comp ((measurable_pi_apply (-1)).comp measurable_fst)))

omit [MeasurableSpace E] in
theorem skewTinv_skewT (Z : E → ℝ) (x : (ℤ → E) × ℝ) : skewTinv Z (skewT Z x) = x := by
  obtain ⟨ω, c⟩ := x
  simp [skewT, skewTinv, shiftZ]

omit [MeasurableSpace E] in
theorem skewT_skewTinv (Z : E → ℝ) (x : (ℤ → E) × ℝ) : skewT Z (skewTinv Z x) = x := by
  obtain ⟨ω, c⟩ := x
  refine Prod.ext (funext fun n => ?_) ?_
  · show ω (n + 1 - 1) = ω n
    rw [add_sub_cancel_right]
  · show c - Z (ω (-1)) + Z (ω (0 - 1)) = c
    rw [zero_sub, sub_add_cancel]

/-- Graph node `LM:lem3.1#preserve` (contract `lm.lem3.1#preserve` v1; source l. 263, proof l. 266–267): `T` preserves
`ν = P ⊗ dc` — the skew product over the iid shift with the Lebesgue-preserving fibre maps `c ↦ c + Z(ω_0)`. -/
theorem measurePreserving_skewT (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z) :
    MeasurePreserving (skewT Z) (scaleNu μ) (scaleNu μ) := by
  have hg : Measurable (Function.uncurry fun (ω : ℤ → E) (c : ℝ) => c + Z (ω 0)) :=
    measurable_snd.add (hZ.comp ((measurable_pi_apply 0).comp measurable_fst))
  exact (measurePreserving_shiftZ μ).skew_product hg
    (ae_of_all _ fun ω => (measurePreserving_add_right volume (Z (ω 0))).map_eq)

/-- `T⁻¹` preserves `ν` (same argument, fibre maps `c ↦ c − Z(ω_{−1})`). -/
theorem measurePreserving_skewTinv (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z) :
    MeasurePreserving (skewTinv Z) (scaleNu μ) (scaleNu μ) := by
  have hg : Measurable (Function.uncurry fun (ω : ℤ → E) (c : ℝ) => c - Z (ω (-1))) :=
    measurable_snd.sub (hZ.comp ((measurable_pi_apply (-1)).comp measurable_fst))
  exact (measurePreserving_shiftZinv μ).skew_product hg
    (ae_of_all _ fun ω => (measurePreserving_sub_right volume (Z (ω (-1)))).map_eq)

/-! ### Iterates: the second coordinate is the Gaussian walk -/

omit [MeasurableSpace E] in
theorem iterate_skewT (Z : E → ℝ) (x : (ℤ → E) × ℝ) (n : ℕ) :
    (skewT Z)^[n] x = (fun m => x.1 (m + n), x.2 + ∑ k ∈ Finset.range n, Z (x.1 k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ ?_
    · funext m
      simp only [skewT, shiftZ]
      rw [Nat.cast_succ, add_right_comm, add_assoc]
    · simp [skewT, Finset.sum_range_succ, add_assoc]

omit [MeasurableSpace E] in
theorem iterate_skewTinv (Z : E → ℝ) (x : (ℤ → E) × ℝ) (n : ℕ) :
    (skewTinv Z)^[n] x = (fun m => x.1 (m - n), x.2 - ∑ k ∈ Finset.range n, Z (x.1 (-((k : ℤ) + 1)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ ?_
    · funext m
      simp only [skewTinv]
      rw [Nat.cast_succ, sub_sub, add_comm (1 : ℤ)]
    · simp only [skewTinv, Finset.sum_range_succ]
      have : (-1 - (n : ℤ)) = -((n : ℤ) + 1) := by ring
      rw [this]
      ring

/-! ### The strips `C_M = (ℤ → E) × [−M, M]` -/

theorem measurableSet_scaleStrip (M : ℝ) : MeasurableSet ((univ : Set (ℤ → E)) ×ˢ Icc (-M) M) :=
  MeasurableSet.univ.prod measurableSet_Icc

theorem scaleNu_scaleStrip (μ : Measure E) [IsProbabilityMeasure μ] (M : ℝ) :
    scaleNu μ ((univ : Set (ℤ → E)) ×ˢ Icc (-M) M) = ENNReal.ofReal (2 * M) := by
  rw [scaleNu, Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]
  congr 1
  ring

omit [MeasurableSpace E] in
theorem iUnion_scaleStrip : (⋃ j : ℕ, (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  obtain ⟨j, hj⟩ := exists_nat_ge |x.2|
  exact ⟨j, mem_univ _, (abs_le.1 hj).1, (abs_le.1 hj).2⟩

/-- A `P`-a.e. property of the sequence is `P ⊗ dc`-a.e. -/
theorem ae_scaleNu_of_ae_fst (μ : Measure E) [IsProbabilityMeasure μ] {p : (ℤ → E) → Prop}
    (h : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ), p ω) : ∀ᵐ x ∂(scaleNu μ), p x.1 := by
  rw [ae_iff] at h ⊢
  refine measure_mono_null (t := {ω | ¬p ω} ×ˢ (univ : Set ℝ)) (fun x hx => ⟨hx, mem_univ _⟩) ?_
  rw [scaleNu, Measure.prod_prod, h, zero_mul]

/-- The marks `k ↦ Z(ω_{g k})` along an injective index map are iid standard normal under `μ^{⊗ℤ}`. -/
theorem iid_marks (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) {g : ℕ → ℤ} (hg : Function.Injective g) :
    (∀ k, Measurable fun ω : ℤ → E => Z (ω (g k))) ∧
      iIndepFun (fun k (ω : ℤ → E) => Z (ω (g k))) (Measure.infinitePi fun _ : ℤ => μ) ∧
      ∀ k, (Measure.infinitePi fun _ : ℤ => μ).map (fun ω : ℤ → E => Z (ω (g k))) = gaussianReal 0 1 := by
  refine ⟨fun k => hZ.comp (measurable_pi_apply (g k)), ?_, fun k => ?_⟩
  · exact (iIndepFun_infinitePi (P := fun _ : ℤ => μ) (X := fun _ : ℤ => Z) fun _ => hZ).precomp hg
  · calc (Measure.infinitePi fun _ : ℤ => μ).map (fun ω : ℤ → E => Z (ω (g k)))
        = ((Measure.infinitePi fun _ : ℤ => μ).map (fun ω : ℤ → E => ω (g k))).map Z :=
          (Measure.map_map hZ (measurable_pi_apply (g k))).symm
      _ = μ.map Z := by rw [Measure.infinitePi_map_eval]
      _ = gaussianReal 0 1 := hZlaw

/-- Forward recurrence of the strips (`LM:lem3.1#strips`, forward half; early-start form against ERG-WALK). -/
theorem ae_frequently_skewT_mem_scaleStrip_of
    (hwalk : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ζ : ℕ → Ω → ℝ} (_hmeas : ∀ k, Measurable (ζ k)) (_hind : iIndepFun ζ P)
      (_hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1),
      ∀ᵐ ω ∂P, ∃ M : ℝ, ∃ᶠ n in atTop, |∑ k ∈ Finset.range n, ζ k ω| ≤ M)
    (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    ∀ᵐ x ∂(scaleNu μ), ∃ j : ℕ, ∃ᶠ n in atTop, (skewT Z)^[n] x ∈ (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j := by
  obtain ⟨hm, hi, hl⟩ := iid_marks μ hZ hZlaw (g := fun k : ℕ => (k : ℤ)) Nat.cast_injective
  filter_upwards [ae_scaleNu_of_ae_fst μ (hwalk hm hi hl)] with x ⟨M, hM⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (|x.2| + M)
  refine ⟨j, hM.mono fun n hn => ?_⟩
  rw [iterate_skewT]
  have h : |x.2 + ∑ k ∈ Finset.range n, Z (x.1 k)| ≤ j :=
    (abs_add_le _ _).trans ((add_le_add le_rfl hn).trans hj)
  exact ⟨mem_univ _, (abs_le.1 h).1, (abs_le.1 h).2⟩

/-- Backward recurrence of the strips (`LM:lem3.1#strips`, backward half: the reversed walk `−Z(ω_{−k−1})` is again a
centered Gaussian walk; early-start form against ERG-WALK). -/
theorem ae_frequently_skewTinv_mem_scaleStrip_of
    (hwalk : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ζ : ℕ → Ω → ℝ} (_hmeas : ∀ k, Measurable (ζ k)) (_hind : iIndepFun ζ P)
      (_hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1),
      ∀ᵐ ω ∂P, ∃ M : ℝ, ∃ᶠ n in atTop, |∑ k ∈ Finset.range n, ζ k ω| ≤ M)
    (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    ∀ᵐ x ∂(scaleNu μ), ∃ j : ℕ, ∃ᶠ n in atTop, (skewTinv Z)^[n] x ∈ (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j := by
  have hinj : Function.Injective fun k : ℕ => -((k : ℤ) + 1) := fun a b h => by
    simpa using h
  obtain ⟨hm, hi, hl⟩ := iid_marks μ hZ hZlaw hinj
  filter_upwards [ae_scaleNu_of_ae_fst μ (hwalk hm hi hl)] with x ⟨M, hM⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (|x.2| + M)
  refine ⟨j, hM.mono fun n hn => ?_⟩
  rw [iterate_skewTinv]
  have h : |x.2 - ∑ k ∈ Finset.range n, Z (x.1 (-((k : ℤ) + 1)))| ≤ j :=
    (abs_sub _ _).trans ((add_le_add le_rfl hn).trans hj)
  exact ⟨mem_univ _, (abs_le.1 h).1, (abs_le.1 h).2⟩

/-- Early-start form of `skewT_strips` (graph node `LM:lem3.1#strips`): `hwalk` is exactly the probe statement of ERG-WALK
(`ae_exists_frequently_abs_sum_le`). -/
theorem strips_of
    (hwalk : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ζ : ℕ → Ω → ℝ} (_hmeas : ∀ k, Measurable (ζ k)) (_hind : iIndepFun ζ P)
      (_hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1),
      ∀ᵐ ω ∂P, ∃ M : ℝ, ∃ᶠ n in atTop, |∑ k ∈ Finset.range n, ζ k ω| ≤ M)
    (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    (∀ M : ℝ, MeasurableSet ((univ : Set (ℤ → E)) ×ˢ Icc (-M) M) ∧
        scaleNu μ ((univ : Set (ℤ → E)) ×ˢ Icc (-M) M) = ENNReal.ofReal (2 * M)) ∧
      (⋃ j : ℕ, (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) = univ ∧
      (∀ᵐ x ∂(scaleNu μ), ∃ j : ℕ, ∃ᶠ n in atTop, (skewT Z)^[n] x ∈ (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) ∧
      (∀ᵐ x ∂(scaleNu μ), ∃ j : ℕ, ∃ᶠ n in atTop, (skewTinv Z)^[n] x ∈ (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) :=
  ⟨fun M => ⟨measurableSet_scaleStrip M, scaleNu_scaleStrip μ M⟩, iUnion_scaleStrip,
    ae_frequently_skewT_mem_scaleStrip_of hwalk μ hZ hZlaw,
    ae_frequently_skewTinv_mem_scaleStrip_of hwalk μ hZ hZlaw⟩

/-! ### Conservativity of `T` and `T⁻¹` -/

/-- If `g` is a left inverse of `f`, quasi-measure-preserving, and `f` is conservative, then `g` is conservative: a point
`y ∈ s` with `f^[m] y ∈ s` gives the point `f^[m] y ∈ s` with `g^[m] (f^[m] y) = y ∈ s`. -/
theorem conservative_of_leftInverse {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → α}
    (hf : Conservative f ν) (hg : Measure.QuasiMeasurePreserving g ν ν) (hgf : Function.LeftInverse g f) :
    Conservative g ν := by
  refine ⟨hg, fun s hs hs0 => ?_⟩
  obtain ⟨y, hy, m, hm, hfy⟩ := hf.exists_mem_iterate_mem' hs hs0
  exact ⟨f^[m] y, hfy, m, hm, by rwa [(hgf.iterate m) y]⟩

/-- `T` is conservative (`LM:lem3.1#appA-conservative`, forward half; ERG-MAH applied to the strips). Early-start form. -/
theorem skewT_conservative_of
    (hwalk : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ζ : ℕ → Ω → ℝ} (_hmeas : ∀ k, Measurable (ζ k)) (_hind : iIndepFun ζ P)
      (_hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1),
      ∀ᵐ ω ∂P, ∃ M : ℝ, ∃ᶠ n in atTop, |∑ k ∈ Finset.range n, ζ k ω| ≤ M)
    (μ : Measure E) [IsProbabilityMeasure μ] {Z : E → ℝ} (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    Conservative (skewT Z) (scaleNu μ) := by
  -- `T` as a measurable equivalence with inverse `T⁻¹`
  let e : ((ℤ → E) × ℝ) ≃ᵐ ((ℤ → E) × ℝ) :=
    { toFun := skewT Z, invFun := skewTinv Z, left_inv := skewTinv_skewT Z, right_inv := skewT_skewTinv Z,
      measurable_toFun := measurable_skewT hZ, measurable_invFun := measurable_skewTinv hZ }
  have h := conservative_of_frequently_mem e (measurePreserving_skewT μ hZ)
    (C := fun j : ℕ => (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) (fun j => measurableSet_scaleStrip _)
    (fun j => by rw [scaleNu_scaleStrip]; exact ENNReal.ofReal_ne_top)
    (ae_frequently_skewT_mem_scaleStrip_of hwalk μ hZ hZlaw)
  exact h

/-- ERG-CONS headline in early-start form (rule D-6 of CR28): `hwalk` is exactly the probe statement of ERG-WALK
(`ae_exists_frequently_abs_sum_le`, probe l. 254–258) at the universe of `E`. Graph nodes `LM:lem3.1#preserve`
(conjuncts 1, 3) and `LM:lem3.1#appA-conservative` (conjuncts 2, 4; source l. 577–581). -/
theorem skewT_preserving_conservative_of
    (hwalk : ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ζ : ℕ → Ω → ℝ} (_hmeas : ∀ k, Measurable (ζ k)) (_hind : iIndepFun ζ P)
      (_hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1),
      ∀ᵐ ω ∂P, ∃ M : ℝ, ∃ᶠ n in atTop, |∑ k ∈ Finset.range n, ζ k ω| ≤ M)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) :
    MeasurePreserving (skewT Z) (scaleNu μ) (scaleNu μ) ∧ Conservative (skewT Z) (scaleNu μ) ∧
      MeasurePreserving (skewTinv Z) (scaleNu μ) (scaleNu μ) ∧ Conservative (skewTinv Z) (scaleNu μ) ∧
      (∀ x, skewTinv Z (skewT Z x) = x) ∧ (∀ x, skewT Z (skewTinv Z x) = x) := by
  have hcons := skewT_conservative_of hwalk μ hZ hZlaw
  exact ⟨measurePreserving_skewT μ hZ, hcons, measurePreserving_skewTinv μ hZ,
    conservative_of_leftInverse hcons (measurePreserving_skewTinv μ hZ).quasiMeasurePreserving
      (skewTinv_skewT Z),
    skewTinv_skewT Z, skewT_skewTinv Z⟩

/-! ### Unconditional statements (ERG-WALK plugged in) -/

/-- Graph node `LM:lem3.1#strips` (contract `lm.lem3.1#strips` v1, source l. 290–292 and l. 577–578), in `(Ω × ℝ)` form
with `C_M = (ℤ → E) × [−M, M]` (GCR B4; weak recurrence `∃ M` of contract GCR C1): every `C_M` has `ν`-measure `2M`, the
`C_j` exhaust the space, and `ν`-a.e. orbit of `T` and of `T⁻¹` visits some `C_j` infinitely often. -/
theorem skewT_strips (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → ℝ) (hZ : Measurable Z)
    (hZlaw : μ.map Z = gaussianReal 0 1) :
    (∀ M : ℝ, MeasurableSet ((univ : Set (ℤ → E)) ×ˢ Icc (-M) M) ∧
        scaleNu μ ((univ : Set (ℤ → E)) ×ˢ Icc (-M) M) = ENNReal.ofReal (2 * M)) ∧
      (⋃ j : ℕ, (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) = univ ∧
      (∀ᵐ x ∂(scaleNu μ), ∃ j : ℕ, ∃ᶠ n in atTop, (skewT Z)^[n] x ∈ (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) ∧
      (∀ᵐ x ∂(scaleNu μ), ∃ j : ℕ, ∃ᶠ n in atTop, (skewTinv Z)^[n] x ∈ (univ : Set (ℤ → E)) ×ˢ Icc (-(j : ℝ)) j) :=
  strips_of ae_exists_frequently_abs_sum_le μ Z hZ hZlaw

/-- ERG-CONS (A16, A17, `LM:lem3.1#preserve`, `#appA-conservative`): `T` and `T⁻¹` preserve `ν` and are conservative. -/
theorem skewT_preserving_conservative {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : E → ℝ) (hZ : Measurable Z) (hZlaw : μ.map Z = gaussianReal 0 1) :
    MeasurePreserving (skewT Z) (scaleNu μ) (scaleNu μ) ∧ Conservative (skewT Z) (scaleNu μ) ∧
      MeasurePreserving (skewTinv Z) (scaleNu μ) (scaleNu μ) ∧ Conservative (skewTinv Z) (scaleNu μ) ∧
      (∀ x, skewTinv Z (skewT Z x) = x) ∧ (∀ x, skewT Z (skewTinv Z x) = x) :=
  skewT_preserving_conservative_of ae_exists_frequently_abs_sum_le μ Z hZ hZlaw

end LocalMeasureNonexistence.Ergodic
