import PositiveQMetric.S18.ContactMenus

/-!
# SV-18.3 menus uniform in the radius, for the assembly

`S18AssemblyData` needs menu index sets `W δ` that do **not** depend on the
radius `R` (the bundle's `menu ε` is a function of `ε` only), together with
the access event at every radius. `exists_polynomial_contact_menus`
(ContactMenus) builds the menu for one fixed family. Here the same construction
is run for a family indexed by `ι` (the radii), in normalized coordinates
`nrm i x` (for the radius `R`: `x ↦ R⁻¹x`). The local vertex sets `Vloc` of the
input are uniform in the family; the occupation and attachment events may
depend on it. Blueprint SV-18.3 (paper text lines 4404–4420): the grid of
candidate centres, the union bound and the polynomial menu size are literally
those of the fixed-radius theorem; uniformity in `R` is the scaling covariance
of the normalized pair, carried by the input.

* `S18UniformCoreAttachmentInput`, `PointAccess` (Inputs.lean; access to an
  arbitrary menu point `pt i v`, e.g. `R · ratPt v`);
* `exists_uniform_contact_menus`: one menu `V(δ)` for all family members, with
  failure `≤ ζ` for each;
* `assembly_menu_of_uniform_attachment`: the `hW` field and the access clause
  of `S18AssemblyData.hgood` at the collar `{ρ = ρ₀R}`, with access cost
  `η ε = ε^{B₀+1}`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.3 for a family: one deterministic polynomial menu `V(δ)` serving
every member, failure `≤ ζ` for each member. -/
theorem exists_uniform_contact_menus {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ι → Ω → ExtMetric (Space d))
    (U : ι → Set (Space d)) (s : ι → Ω → ℝ) (Contact : ι → Ω → Space d → Prop)
    (nrm : ι → Space d → Space d) (pt : ι → (Fin d → ℚ) → Space d)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i ω x, Contact i ω x → cubicalRadius (nrm i x) ≤ B)
    (hin : S18UniformCoreAttachmentInput P A U s Contact nrm pt) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ K₀ Cm δ₀ : ℝ, 0 ≤ Cm ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ V : Finset (Fin d → ℚ),
      (V.card : ℝ) ≤ Cm * δ ^ (-K₀) ∧ ∀ i,
      P {ω | ¬ ∀ x, Contact i ω x → ∃ v ∈ V, PointAccess (A i ω) (U i) x (pt i v) (δ * s i ω)}
        ≤ ENNReal.ofReal ζ := by
  classical
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hcard,
    hatt, htail⟩ := hin ζ hζ
  let f : (ι × {δ : ℝ // δ ∈ Ioo (0 : ℝ) 1} × Space d) → ℕ → ℝ := fun i m =>
    (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i.1 i.2.1.1 i.2.2 m'}).toReal
  have hexp := superexponential_tail_to_exponential f hC hc'
    (fun i m => htail i.1 i.2.1.1 i.2.1.2 i.2.2 m)
  set Aexp : ℝ := a * d + 2 with hAexp
  obtain ⟨CA, hCA, hCAb⟩ := hexp Aexp (by positivity)
  set Cg : ℝ := (2 * B / c + 5) ^ d with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨a * d + (C₂ + 1), Cg * C₁ * Real.exp (C₂ + 1),
    min (1 / 2) (ζ / (2 * Cg * CA + 1)), by positivity, lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 ((min_le_left _ _).trans (by norm_num))
  have hδζ : δ ≤ ζ / (2 * Cg * CA + 1) := hδ.2.le.trans (min_le_right _ _)
  set u : ℝ := c * δ ^ a with hu
  have hu0 : 0 < u := mul_pos hc (Real.rpow_pos_of_pos hδ0 a)
  set G := gridIndex d (⌈B / u⌉₊ + 1) with hG
  set mδ : ℕ := ⌈1 * Real.log δ⁻¹⌉₊ with hmδ
  let V : Finset (Fin d → ℚ) :=
    G.biUnion fun k => (Finset.range (mδ + 1)).biUnion fun m => Vloc (gridPoint u k) m
  refine ⟨V, ?_, ?_⟩
  · -- cardinality (as in `exists_polynomial_contact_menus`)
    have hGcard : (G.card : ℝ) ≤ Cg * δ ^ (-(a * d)) := gridIndex_card_le hB0 hc ha hδ0 hδ1
    have hloc : ∀ k m, m ∈ Finset.range (mδ + 1) →
        ((Vloc (gridPoint u k) m).card : ℝ) ≤ C₁ * Real.exp (C₂ * mδ) := by
      intro k m hm
      refine (hcard _ m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁)
      have : (m : ℝ) ≤ mδ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact mul_le_mul_of_nonneg_left this hC₂
    have hVcard : (V.card : ℝ) ≤ (G.card : ℝ) * ((mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ))) := by
      have h1 : V.card ≤ ∑ k ∈ G, ((Finset.range (mδ + 1)).biUnion
          fun m => Vloc (gridPoint u k) m).card := Finset.card_biUnion_le
      have h2 : ∀ k ∈ G, (((Finset.range (mδ + 1)).biUnion
          fun m => Vloc (gridPoint u k) m).card : ℝ) ≤ (mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) := by
        intro k _
        calc (((Finset.range (mδ + 1)).biUnion fun m => Vloc (gridPoint u k) m).card : ℝ)
            ≤ ∑ m ∈ Finset.range (mδ + 1), ((Vloc (gridPoint u k) m).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ Finset.range (mδ + 1), C₁ * Real.exp (C₂ * mδ) :=
              Finset.sum_le_sum fun m hm => hloc k m hm
          _ = (mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (V.card : ℝ) ≤ ∑ k ∈ G, (((Finset.range (mδ + 1)).biUnion
            fun m => Vloc (gridPoint u k) m).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _k ∈ G, ((mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) : ℝ) := Finset.sum_le_sum h2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdepth : ((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ) ≤
        Real.exp (C₂ + 1) * δ ^ (-(1 * (C₂ + 1))) := by
      have h1 : ((mδ + 1 : ℕ) : ℝ) ≤ Real.exp mδ := by
        push_cast; linarith [Real.add_one_le_exp (mδ : ℝ)]
      have h2 : ((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ) ≤ Real.exp ((C₂ + 1) * mδ) := by
        calc ((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ) ≤ Real.exp mδ * Real.exp (C₂ * mδ) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp ((C₂ + 1) * mδ) := by rw [← Real.exp_add]; ring_nf
      exact h2.trans (exponential_grid_cutoff_le_rpow hδ0 hδ1 (by norm_num) (by linarith))
    calc (V.card : ℝ) ≤ (G.card : ℝ) * ((mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ))) := hVcard
      _ = (G.card : ℝ) * C₁ * (((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ)) := by ring
      _ ≤ (Cg * δ ^ (-(a * d))) * C₁ * (Real.exp (C₂ + 1) * δ ^ (-(1 * (C₂ + 1)))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hGcard hC₁) hdepth (by positivity)
          exact mul_nonneg (mul_nonneg hCg0 (Real.rpow_nonneg hδ0.le _)) hC₁
      _ = Cg * C₁ * Real.exp (C₂ + 1) * δ ^ (-(a * d + (C₂ + 1))) := by
          rw [show -(a * d + (C₂ + 1)) = -(a * d) + -(1 * (C₂ + 1)) by ring,
            Real.rpow_add hδ0]
          ring
  · -- failure probability, for every family member
    intro i
    have hincl : {ω | ¬ ∀ x, Contact i ω x → ∃ v ∈ V,
        PointAccess (A i ω) (U i) x (pt i v) (δ * s i ω)} ⊆
        (Occ i)ᶜ ∪ ⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att i δ (gridPoint u k) m'} := by
      intro ω hω
      by_contra hnot
      have hOccω : ω ∈ Occ i := by
        by_contra h; exact hnot (Or.inl h)
      have hgood : ∀ k ∈ G, ∃ m' ≤ mδ, ω ∈ Att i δ (gridPoint u k) m' := by
        intro k hk
        by_contra hno
        exact hnot (Or.inr (mem_iUnion₂.mpr ⟨k, hk, hno⟩))
      apply hω
      intro x hx
      obtain ⟨k, hk, hxk⟩ := exists_gridPoint_near hu0 (hB i ω x hx)
      obtain ⟨m', hm', hatt'⟩ := hgood k hk
      obtain ⟨v, hv, hacc⟩ := hatt i δ (gridPoint u k) m' ω hOccω hatt' x hx
        (hxk.trans (by linarith))
      refine ⟨v, ?_, hacc⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr
        ⟨m', Finset.mem_range.mpr (Nat.lt_succ_of_le hm'), hv⟩⟩
    have htailk : ∀ k ∈ G, P {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att i δ (gridPoint u k) m'} ≤
        ENNReal.ofReal (CA * δ ^ (Aexp * 1)) := by
      intro k _
      have h1 := hCAb (i, ⟨δ, hδ0, hδ1⟩, gridPoint u k) mδ
      have h2 := exponential_depth_cutoff_le_rpow hδ0 hδ1 (by norm_num : (0 : ℝ) < 1)
        (by positivity : 0 ≤ Aexp)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      apply ENNReal.ofReal_le_ofReal
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCA.le)
    have hsum : ∑ _k ∈ G, ENNReal.ofReal (CA * δ ^ (Aexp * 1)) ≤ ENNReal.ofReal (ζ / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hGcard : (G.card : ℝ) ≤ Cg * δ ^ (-(a * d)) := gridIndex_card_le hB0 hc ha hδ0 hδ1
      have hpow : δ ^ (-(a * d)) * δ ^ (Aexp * 1) = δ ^ (2 : ℝ) := by
        rw [← Real.rpow_add hδ0, hAexp]; congr 1; ring
      have hδsq : δ ^ (2 : ℝ) ≤ δ := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith
      have hlhs : (G.card : ℝ) * (CA * δ ^ (Aexp * 1)) ≤ Cg * CA * δ := by
        calc (G.card : ℝ) * (CA * δ ^ (Aexp * 1)) ≤ (Cg * δ ^ (-(a * d))) * (CA * δ ^ (Aexp * 1)) :=
              mul_le_mul_of_nonneg_right hGcard (by positivity)
          _ = Cg * CA * (δ ^ (-(a * d)) * δ ^ (Aexp * 1)) := by ring
          _ = Cg * CA * δ ^ (2 : ℝ) := by rw [hpow]
          _ ≤ Cg * CA * δ := mul_le_mul_of_nonneg_left hδsq (by positivity)
      have hfin : Cg * CA * δ ≤ ζ / 2 := by
        have h1 : (2 * Cg * CA + 1) * δ ≤ ζ := by
          rwa [le_div_iff₀ (by positivity), mul_comm] at hδζ
        nlinarith
      linarith
    calc P {ω | ¬ ∀ x, Contact i ω x → ∃ v ∈ V,
          PointAccess (A i ω) (U i) x (pt i v) (δ * s i ω)}
        ≤ P ((Occ i)ᶜ ∪ ⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att i δ (gridPoint u k) m'}) :=
          measure_mono hincl
      _ ≤ P (Occ i)ᶜ + P (⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att i δ (gridPoint u k) m'}) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (ζ / 2) +
            ∑ k ∈ G, P {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att i δ (gridPoint u k) m'} :=
          add_le_add (hOcc i) (measure_biUnion_finset_le G _)
      _ ≤ ENNReal.ofReal (ζ / 2) + ∑ _k ∈ G, ENNReal.ofReal (CA * δ ^ (Aexp * 1)) :=
          add_le_add le_rfl (Finset.sum_le_sum htailk)
      _ ≤ ENNReal.ofReal (ζ / 2) + ENNReal.ofReal (ζ / 2) := add_le_add le_rfl hsum
      _ = ENNReal.ofReal ζ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

theorem cubicalRadius_smul {d : ℕ} (c : ℝ) (x : Space d) :
    cubicalRadius (c • x) = |c| * cubicalRadius x := by
  unfold cubicalRadius
  have : (fun i : Fin d => (c • x) i) = c • (fun i : Fin d => x i) := by
    funext i; simp
  rw [this, norm_smul, Real.norm_eq_abs]

open Classical in
/-- **SV-18.3 for `S18AssemblyData`**: from the radius-uniform attachment input at
the collar `{ρ(x) = ρ₀R}` (normalized coordinates `x ↦ R⁻¹x`), a radius-independent
menu `W δ` with `|W δ| ≤ Cm δ^{-K₀}` on `(0,δ₀)` and, for every `ε` with
`ε^{B₀+1} < δ₀` and every radius, the access clause of `S18AssemblyData.hgood`
(cost `ε^{B₀+1} s_R`) outside an event of probability `≤ ζ`. -/
theorem assembly_menu_of_uniform_attachment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (Ucol : ℝ → Set (Space d)) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (pt : ℝ → (Fin d → ℚ) → Space d)
    (hin : S18UniformCoreAttachmentInput P (fun _ : ℝ => D) Ucol s
      (fun R ω x => 0 < R ∧ cubicalRadius (x - 0) = ρ₀ * R ∧ (D ω).Nonsingular x)
      (fun R x => R⁻¹ • x) pt)
    {ζ : ℝ} (hζ : 0 < ζ) (B₀ : ℝ) :
    ∃ (W : ℝ → Finset (Fin d → ℚ)) (Cm K₀ δ₀ : ℝ), 0 ≤ Cm ∧ 0 < δ₀ ∧
      (∀ δ ∈ Ioo 0 δ₀, ((W δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) ∧
      ∀ ε : ℝ, 0 < ε → ε ^ (B₀ + 1) < δ₀ → ∀ R : ℝ, 0 < R →
        P.real {ω | ¬ ∀ x, cubicalRadius (x - 0) = ρ₀ * R → (D ω).Nonsingular x →
          ∃ q ∈ W (ε ^ (B₀ + 1)), ∃ (hx : x ∈ Ucol R) (hq : pt R q ∈ Ucol R),
            (D ω).internal (Ucol R) (⟨x, hx⟩, ⟨pt R q, hq⟩) ≤
              ENNReal.ofReal (ε ^ (B₀ + 1) * s R ω)} ≤ ζ := by
  have hB : ∀ (R : ℝ) (ω : Ω) (x : Space d),
      (0 < R ∧ cubicalRadius (x - 0) = ρ₀ * R ∧ (D ω).Nonsingular x) →
        cubicalRadius (R⁻¹ • x) ≤ ρ₀ := by
    rintro R ω x ⟨hR, hx, -⟩
    rw [cubicalRadius_smul, abs_of_pos (inv_pos.mpr hR), ← sub_zero x, hx]
    rw [mul_comm ρ₀ R, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  obtain ⟨K₀, Cm, δ₀, hCm, hδ₀, -, hmenu⟩ :=
    exists_uniform_contact_menus P (fun _ : ℝ => D) Ucol s _ (fun R x => R⁻¹ • x) pt hρ₀ hB
      hin hζ
  choose! V hVcard hVfail using hmenu
  refine ⟨V, Cm, K₀, δ₀, hCm, hδ₀, hVcard, fun ε hε hεδ R hR => ?_⟩
  have hδ : ε ^ (B₀ + 1) ∈ Ioo 0 δ₀ := ⟨Real.rpow_pos_of_pos hε _, hεδ⟩
  have hfail := hVfail _ hδ R
  have hsub : {ω | ¬ ∀ x, cubicalRadius (x - 0) = ρ₀ * R → (D ω).Nonsingular x →
          ∃ q ∈ V (ε ^ (B₀ + 1)), ∃ (hx : x ∈ Ucol R) (hq : pt R q ∈ Ucol R),
            (D ω).internal (Ucol R) (⟨x, hx⟩, ⟨pt R q, hq⟩) ≤
              ENNReal.ofReal (ε ^ (B₀ + 1) * s R ω)} ⊆
      {ω | ¬ ∀ x, (0 < R ∧ cubicalRadius (x - 0) = ρ₀ * R ∧ (D ω).Nonsingular x) →
          ∃ v ∈ V (ε ^ (B₀ + 1)), PointAccess (D ω) (Ucol R) x (pt R v)
            (ε ^ (B₀ + 1) * s R ω)} := by
    intro ω hω hall
    apply hω
    intro x hx hns
    exact hall x ⟨hR, hx, hns⟩
  calc P.real _ ≤ P.real {ω | ¬ ∀ x, (0 < R ∧ cubicalRadius (x - 0) = ρ₀ * R ∧
          (D ω).Nonsingular x) → ∃ v ∈ V (ε ^ (B₀ + 1)), PointAccess (D ω) (Ucol R) x (pt R v)
            (ε ^ (B₀ + 1) * s R ω)} := measureReal_mono hsub
    _ ≤ ζ := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal hζ.le hfail

end PositiveQMetric

#print axioms PositiveQMetric.exists_uniform_contact_menus
#print axioms PositiveQMetric.cubicalRadius_smul
#print axioms PositiveQMetric.assembly_menu_of_uniform_attachment
