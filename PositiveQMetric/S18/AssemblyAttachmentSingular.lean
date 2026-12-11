import PositiveQMetric.S18.AssemblyAttachmentFalse
import PositiveQMetric.S18.AssemblyAttachmentMesh

/-!
# Ruling Q28: what the collar contact class "every nonsingular point" costs

The record consumes the menu access at **every nonsingular point** of the collars `{ρ = R}` and
`{ρ = 2R}` (`S18MenuOutput`, `s18RecBad`, `upper_capped_menu_transfer`), although its core lemma
`capped_to_menu_nearmax` uses it only at the two collar crossings `P u'`, `P v'` of the capped
witness geodesic. For this class, a finite menu at a fixed cost already forces the collar to
carry no singular point: `D` is lower semicontinuous, so `D(x, pt q) → ∞` as nonsingular `x`
approach a singular point, and fixed points are a.s. nonsingular, hence dense on the sphere.

* `s18_access_forces_nonsingular`: a.s., if every nonsingular point of `{ρ = r}` is within
  `t(ω)` of a finite menu, then every point of `{ρ = r}` is nonsingular;
* `s18_menuOutput_singular_le`: `S18MenuOutput` bounds the probability that `{ρ = R}` contains a
  singular point by `pUp/24`;
* `s18_collarMeshMenuInput_singular_null`: the restated input `S18CollarMeshMenuInput` forces
  `P(the collar {ρ = R} contains a singular point) = 0` for every `R`.

So the restated input at this class is consistent only if the collar spheres a.s. carry no
singular point; the class the record actually uses (crossings of a capped witness path, at
`D`-distance `≤ AUp s` from the other collar) is not subject to this obstruction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Access from every nonsingular collar point forces a nonsingular collar**: a.s., if every
nonsingular point of `{ρ = r}` is within `t(ω)` (internal distance in `UR`) of one of the finitely
many points `ptR v`, `v ∈ W`, then every point of `{ρ = r}` is nonsingular. -/
theorem s18_access_forces_nonsingular (p : Parameters)
    (hfin : I10DeterministicPointFinitenessInput p) {D : Rule p} (hD : Canonical p D) (r : ℝ)
    (W : Finset (Fin p.d → ℚ)) (ptR : (Fin p.d → ℚ) → Space p.d) (UR : Set (Space p.d))
    (t : Distribution p.d → ℝ) :
    ∀ᵐ ω ∂(i11Law p), (∀ x, cubicalRadius (x - 0) = r ∧ (i11Metric D ω).Nonsingular x →
      ∃ v ∈ W, PointAccess (i11Metric D ω) UR x (ptR v) (t ω)) →
      ∀ y, cubicalRadius (y - 0) = r → (i11Metric D ω).Nonsingular y := by
  set S : Set (Space p.d) := {x | cubicalRadius (x - 0) = r} with hS
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense S
  have : Countable T := hTc.to_subtype
  have hT : ∀ᵐ ω ∂(i11Law p), ∀ x : T, (i11Metric D ω).Nonsingular ((x : S) : Space p.d) :=
    ae_all_iff.2 fun x => s18_nonsingular_ae p hfin hD _
  filter_upwards [hT] with ω hTω hacc y hy
  by_contra hns
  have hinf : ∀ z, z ≠ y → (i11Metric D ω) (y, z) = ⊤ := by
    intro z hz
    by_contra hne
    exact hns ⟨z, hz, lt_top_iff_ne_top.mpr hne⟩
  -- an open neighbourhood of `y` far from every menu point other than `y`
  set N : Set (Space p.d) := ⋂ v ∈ W.filter (fun v => ptR v ≠ y),
    {x | ENNReal.ofReal (t ω) < (i11Metric D ω) (x, ptR v)} with hN
  have hlsc : LowerSemicontinuous (fun xy : Space p.d × Space p.d => (i11Metric D ω) xy) :=
    (D ω).lowerSemicontinuous
  have hNo : IsOpen N := by
    refine isOpen_biInter_finset fun v _ => ?_
    exact (hlsc.isOpen_preimage (ENNReal.ofReal (t ω))).preimage
      (continuous_id.prodMk continuous_const)
  have hyN : y ∈ N := by
    refine mem_iInter₂.2 fun v hv => ?_
    have hv' := (Finset.mem_filter.1 hv).2
    show ENNReal.ofReal (t ω) < (i11Metric D ω) (y, ptR v)
    rw [hinf _ hv']
    exact ENNReal.ofReal_lt_top
  obtain ⟨x, hxT, hxN⟩ := hTd.exists_mem_open (hNo.preimage continuous_subtype_val)
    ⟨⟨y, hy⟩, hyN⟩
  have hxns : (i11Metric D ω).Nonsingular (x : Space p.d) := hTω ⟨x, hxT⟩
  have hxy : (x : Space p.d) ≠ y := by
    intro h
    rw [h] at hxns
    exact hns hxns
  obtain ⟨v, hv, hxU, hvU, hle⟩ := hacc x ⟨x.2, hxns⟩
  have hD' : (i11Metric D ω) ((x : Space p.d), ptR v) ≤ ENNReal.ofReal (t ω) :=
    ((i11Metric D ω).le_internal UR (⟨x, hxU⟩, ⟨ptR v, hvU⟩)).trans hle
  by_cases hvy : ptR v = y
  · rw [hvy] at hD'
    apply hns
    refine ⟨x, hxy, ?_⟩
    show (i11Metric D ω) (y, x) < ⊤
    rw [(i11Metric D ω).comm]
    exact lt_of_le_of_lt hD' ENNReal.ofReal_lt_top
  · have hxv : ENNReal.ofReal (t ω) < (i11Metric D ω) ((x : Space p.d), ptR v) :=
      mem_iInter₂.1 hxN v (Finset.mem_filter.2 ⟨hv, hvy⟩)
    exact absurd hD' (not_le.mpr hxv)

/-- **`S18MenuOutput` bounds the singular collars**: the probability that the collar `{ρ = R}`
contains a singular point is at most `pUp/24`. -/
theorem s18_menuOutput_singular_le (p : Parameters)
    (hfin : I10DeterministicPointFinitenessInput p) {D : Rule p} (hD : Canonical p D)
    {c : ℝ → ℝ} {pUp : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d}
    {U₁ U₂ : ℝ → Set (Space p.d)} {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {Cm K₀ δ₀ : ℝ}
    (hM : S18MenuOutput p D c pUp pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀) {R : ℝ} (hR : 0 < R) :
    (i11Law p).real {ω | ¬ ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y} ≤
      pUp / 24 := by
  obtain ⟨-, hδ₀, -, -, hacc₁, -⟩ := hM
  have hδ : δ₀ / 2 ∈ Ioo 0 δ₀ := ⟨by positivity, by linarith⟩
  have hae := s18_access_forces_nonsingular p hfin hD R (Wm₁ (δ₀ / 2)) (pt₁ R) (U₁ R)
    (fun ω => δ₀ / 2 * i11RawUnit p c R 0 ω)
  have hnull := ae_iff.mp hae
  set fail : Set (Distribution p.d) := {ω | ¬ ∀ x, cubicalRadius (x - 0) = R →
    (i11Metric D ω).Nonsingular x → ∃ q ∈ Wm₁ (δ₀ / 2), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
      (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
        ENNReal.ofReal (δ₀ / 2 * i11RawUnit p c R 0 ω)} with hfail
  set nul : Set (Distribution p.d) := {ω | ¬ ((∀ x, cubicalRadius (x - 0) = R ∧
    (i11Metric D ω).Nonsingular x → ∃ v ∈ Wm₁ (δ₀ / 2),
      PointAccess (i11Metric D ω) (U₁ R) x (pt₁ R v) (δ₀ / 2 * i11RawUnit p c R 0 ω)) →
      ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y)} with hnul
  have hsub : {ω | ¬ ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y} ⊆
      fail ∪ nul := by
    intro ω hω
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hacc : ∀ x, cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ Wm₁ (δ₀ / 2), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ₀ / 2 * i11RawUnit p c R 0 ω) := not_not.mp hcon.1
    have himp := not_not.mp hcon.2
    exact hω (himp fun x hx => hacc x hx.1 hx.2)
  have hnul0 : (i11Law p) nul = 0 := hnull
  calc (i11Law p).real {ω | ¬ ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y}
      ≤ (i11Law p).real (fail ∪ nul) := measureReal_mono hsub
    _ ≤ (i11Law p).real fail + (i11Law p).real nul := measureReal_union_le _ _
    _ = (i11Law p).real fail := by rw [measureReal_def (s := nul), hnul0, ENNReal.toReal_zero,
          add_zero]
    _ ≤ pUp / 24 := hacc₁ _ hδ R hR

/-- **The restated collar input forces nonsingular collars**: under `S18CollarMeshMenuInput`, for
every `R` the collar `{ρ = R}` a.s. contains no singular point. -/
theorem s18_collarMeshMenuInput_singular_null (p : Parameters)
    (hfin : I10DeterministicPointFinitenessInput p) {D : Rule p} (hD : Canonical p D)
    {c : ℝ → ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    (hM : S18CollarMeshMenuInput p D c pt₁ pt₂ U₁ U₂) (R : ℝ) :
    (i11Law p) {ω | ¬ ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y} = 0 := by
  obtain ⟨nrm₁, -, B, hB, hB₁, -, hin₁, -⟩ := hM
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  obtain ⟨K₀, Cm, δ₀, -, hδ₀, -, hV⟩ := exists_mesh_contact_menus (i11Law p)
    (fun _ ω => i11Metric D ω) U₁ (fun R ω => i11RawUnit p c R 0 ω)
    (fun R ω x => cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) nrm₁ pt₁ hB hB₁
    hin₁ hε'
  obtain ⟨V, -, hVR⟩ := hV (δ₀ / 2) ⟨by positivity, by linarith⟩
  have hfail := hVR R
  have hnull := ae_iff.mp (s18_access_forces_nonsingular p hfin hD R V (pt₁ R) (U₁ R)
    (fun ω => δ₀ / 2 * i11RawUnit p c R 0 ω))
  set fail : Set (Distribution p.d) := {ω | ¬ ∀ x, cubicalRadius (x - 0) = R ∧
    (i11Metric D ω).Nonsingular x → ∃ v ∈ V,
      PointAccess (i11Metric D ω) (U₁ R) x (pt₁ R v) (δ₀ / 2 * i11RawUnit p c R 0 ω)} with hfailS
  set nul : Set (Distribution p.d) := {ω | ¬ ((∀ x, cubicalRadius (x - 0) = R ∧
    (i11Metric D ω).Nonsingular x → ∃ v ∈ V,
      PointAccess (i11Metric D ω) (U₁ R) x (pt₁ R v) (δ₀ / 2 * i11RawUnit p c R 0 ω)) →
      ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y)} with hnul
  have hsub : {ω | ¬ ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y} ⊆
      fail ∪ nul := by
    intro ω hω
    by_contra hcon
    rw [mem_union, not_or] at hcon
    exact hω ((not_not.mp hcon.2) (not_not.mp hcon.1))
  have hnul0 : (i11Law p) nul = 0 := hnull
  have hfail' : (i11Law p) fail ≤ ENNReal.ofReal ε := hfail
  calc (i11Law p) {ω | ¬ ∀ y, cubicalRadius (y - 0) = R → (i11Metric D ω).Nonsingular y}
      ≤ (i11Law p) (fail ∪ nul) := measure_mono hsub
    _ ≤ (i11Law p) fail + (i11Law p) nul := measure_union_le _ _
    _ ≤ ENNReal.ofReal ε + 0 := by rw [hnul0]; exact add_le_add hfail' le_rfl
    _ = ε := by rw [add_zero, ENNReal.ofReal_coe_nnreal]

end PositiveQMetric

#print axioms PositiveQMetric.s18_access_forces_nonsingular
#print axioms PositiveQMetric.s18_menuOutput_singular_le
#print axioms PositiveQMetric.s18_collarMeshMenuInput_singular_null
