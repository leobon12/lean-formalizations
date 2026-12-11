import PositiveQMetric.S18.AssemblyPairPredecessorFieldM

/-!
# Ruling Q28: the core attachment restated with mesh-indexed vertex sets

`S18UniformCoreAttachmentInput` is false for every canonical rule at the collar classes
(`s18_collarAttachment_false`, AssemblyAttachmentFalse.lean): its local vertex sets `Vloc z m` do not
depend on the accuracy `δ`. Here the attachment is restated with vertex sets `Vloc δ z m` which
depend on `δ`, with cardinality `≤ C₁ δ^{-K₁} e^{C₂ m}`:

* `S18MeshCoreAttachmentInput`: the restated input (the old input implies it with `K₁ = 0`,
  `s18_meshCoreAttachment_of_uniform`; the countability refutation does not apply to it, since the
  menu at a fixed point may grow as `δ → 0`);
* `exists_mesh_contact_menus`: SV-18.3's polynomial menus from it (the proof of
  `exists_uniform_contact_menus` with the extra factor `δ^{-K₁}` in the cardinality);
* `s18_recordMenus_of_meshCore`: the record's menu hypotheses at the two collars;
* `S18CollarMeshMenuInput`: the restated input at the collar contact classes consumed by the
  record (`ρ = R`, resp. `2R`, nonsingular), and `s18_collarMeshMenuInput_of_collarMenuInput`;
* `s18_asm5PairPredecessorField_of_meshMenus`: the field `pairPredecessors` from bounded balls,
  Corollary 13.9, the restated input and SV-18's data for every menu output.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **The core attachment input with mesh-indexed vertex sets**: as
`S18UniformCoreAttachmentInput`, except that the local vertex sets `Vloc δ z m` depend on the
accuracy `δ`, with `|Vloc δ z m| ≤ C₁ δ^{-K₁} e^{C₂ m}` for `δ ∈ (0, 1)`. -/
def S18MeshCoreAttachmentInput {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ι → Ω → ExtMetric (Space d)) (U : ι → Set (Space d))
    (s : ι → Ω → ℝ) (Contact : ι → Ω → Space d → Prop) (nrm : ι → Space d → Space d)
    (pt : ι → (Fin d → ℚ) → Space d) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ (c a C₁ C₂ K₁ C c' : ℝ) (Occ : ι → Set Ω)
      (Vloc : ℝ → Space d → ℕ → Finset (Fin d → ℚ)) (Att : ι → ℝ → Space d → ℕ → Set Ω),
    0 < c ∧ 0 < a ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ K₁ ∧ 0 < C ∧ 0 < c' ∧
    (∀ i, P (Occ i)ᶜ ≤ ENNReal.ofReal (ζ / 2)) ∧
    (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z m,
      ((Vloc δ z m).card : ℝ) ≤ C₁ * δ ^ (-K₁) * Real.exp (C₂ * m)) ∧
    (∀ i δ z m ω, ω ∈ Occ i → ω ∈ Att i δ z m → ∀ x, Contact i ω x →
      cubicalRadius (nrm i x - z) ≤ c * δ ^ a →
      ∃ v ∈ Vloc δ z m, PointAccess (A i ω) (U i) x (pt i v) (δ * s i ω)) ∧
    (∀ i, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z (m : ℕ),
      (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i δ z m'}).toReal ≤
        C * Real.exp (-c' * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))

/-- The old input is the special case `K₁ = 0` of the restated one. -/
theorem s18_meshCoreAttachment_of_uniform {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ι → Ω → ExtMetric (Space d)) (U : ι → Set (Space d))
    (s : ι → Ω → ℝ) (Contact : ι → Ω → Space d → Prop) (nrm : ι → Space d → Space d)
    (pt : ι → (Fin d → ℚ) → Space d)
    (hin : S18UniformCoreAttachmentInput P A U s Contact nrm pt) :
    S18MeshCoreAttachmentInput P A U s Contact nrm pt := by
  intro ζ hζ
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hcard, hatt,
    htail⟩ := hin ζ hζ
  refine ⟨c, a, C₁, C₂, 0, C, c', Occ, fun _ => Vloc, Att, hc, ha, hC₁, hC₂, le_rfl, hC, hc',
    hOcc, ?_, hatt, htail⟩
  intro δ _ z m
  rw [neg_zero, Real.rpow_zero, mul_one]
  exact hcard z m

/-- SV-18.3 for a family, from the mesh-indexed input: one deterministic polynomial menu `V(δ)`
serving every member, failure `≤ ζ` for each member. -/
theorem exists_mesh_contact_menus {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ι → Ω → ExtMetric (Space d))
    (U : ι → Set (Space d)) (s : ι → Ω → ℝ) (Contact : ι → Ω → Space d → Prop)
    (nrm : ι → Space d → Space d) (pt : ι → (Fin d → ℚ) → Space d)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i ω x, Contact i ω x → cubicalRadius (nrm i x) ≤ B)
    (hin : S18MeshCoreAttachmentInput P A U s Contact nrm pt) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ K₀ Cm δ₀ : ℝ, 0 ≤ Cm ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ V : Finset (Fin d → ℚ),
      (V.card : ℝ) ≤ Cm * δ ^ (-K₀) ∧ ∀ i,
      P {ω | ¬ ∀ x, Contact i ω x → ∃ v ∈ V, PointAccess (A i ω) (U i) x (pt i v) (δ * s i ω)}
        ≤ ENNReal.ofReal ζ := by
  classical
  obtain ⟨c, a, C₁, C₂, K₁, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hK₁, hC, hc', hOcc, hcard,
    hatt, htail⟩ := hin ζ hζ
  let f : (ι × {δ : ℝ // δ ∈ Ioo (0 : ℝ) 1} × Space d) → ℕ → ℝ := fun i m =>
    (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i.1 i.2.1.1 i.2.2 m'}).toReal
  have hexp := superexponential_tail_to_exponential f hC hc'
    (fun i m => htail i.1 i.2.1.1 i.2.1.2 i.2.2 m)
  set Aexp : ℝ := a * d + 2 with hAexp
  obtain ⟨CA, hCA, hCAb⟩ := hexp Aexp (by positivity)
  set Cg : ℝ := (2 * B / c + 5) ^ d with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨a * d + (C₂ + 1) + K₁, Cg * C₁ * Real.exp (C₂ + 1),
    min (1 / 2) (ζ / (2 * Cg * CA + 1)), by positivity, lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 ((min_le_left _ _).trans (by norm_num))
  have hδζ : δ ≤ ζ / (2 * Cg * CA + 1) := hδ.2.le.trans (min_le_right _ _)
  set C₁δ : ℝ := C₁ * δ ^ (-K₁) with hC₁δdef
  have hC₁δ : 0 ≤ C₁δ := mul_nonneg hC₁ (Real.rpow_nonneg hδ0.le _)
  set u : ℝ := c * δ ^ a with hu
  have hu0 : 0 < u := mul_pos hc (Real.rpow_pos_of_pos hδ0 a)
  set G := gridIndex d (⌈B / u⌉₊ + 1) with hG
  set mδ : ℕ := ⌈1 * Real.log δ⁻¹⌉₊ with hmδ
  let V : Finset (Fin d → ℚ) :=
    G.biUnion fun k => (Finset.range (mδ + 1)).biUnion fun m => Vloc δ (gridPoint u k) m
  refine ⟨V, ?_, ?_⟩
  · -- cardinality (as in `exists_polynomial_contact_menus`)
    have hGcard : (G.card : ℝ) ≤ Cg * δ ^ (-(a * d)) := gridIndex_card_le hB0 hc ha hδ0 hδ1
    have hloc : ∀ k m, m ∈ Finset.range (mδ + 1) →
        ((Vloc δ (gridPoint u k) m).card : ℝ) ≤ C₁δ * Real.exp (C₂ * mδ) := by
      intro k m hm
      refine (hcard δ ⟨hδ0, hδ1⟩ _ m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁δ)
      have : (m : ℝ) ≤ mδ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact mul_le_mul_of_nonneg_left this hC₂
    have hVcard : (V.card : ℝ) ≤ (G.card : ℝ) * ((mδ + 1 : ℕ) * (C₁δ * Real.exp (C₂ * mδ))) := by
      have h1 : V.card ≤ ∑ k ∈ G, ((Finset.range (mδ + 1)).biUnion
          fun m => Vloc δ (gridPoint u k) m).card := Finset.card_biUnion_le
      have h2 : ∀ k ∈ G, (((Finset.range (mδ + 1)).biUnion
          fun m => Vloc δ (gridPoint u k) m).card : ℝ) ≤ (mδ + 1 : ℕ) * (C₁δ * Real.exp (C₂ * mδ)) := by
        intro k _
        calc (((Finset.range (mδ + 1)).biUnion fun m => Vloc δ (gridPoint u k) m).card : ℝ)
            ≤ ∑ m ∈ Finset.range (mδ + 1), ((Vloc δ (gridPoint u k) m).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ Finset.range (mδ + 1), C₁δ * Real.exp (C₂ * mδ) :=
              Finset.sum_le_sum fun m hm => hloc k m hm
          _ = (mδ + 1 : ℕ) * (C₁δ * Real.exp (C₂ * mδ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (V.card : ℝ) ≤ ∑ k ∈ G, (((Finset.range (mδ + 1)).biUnion
            fun m => Vloc δ (gridPoint u k) m).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _k ∈ G, ((mδ + 1 : ℕ) * (C₁δ * Real.exp (C₂ * mδ)) : ℝ) := Finset.sum_le_sum h2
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
    calc (V.card : ℝ) ≤ (G.card : ℝ) * ((mδ + 1 : ℕ) * (C₁δ * Real.exp (C₂ * mδ))) := hVcard
      _ = (G.card : ℝ) * C₁δ * (((mδ + 1 : ℕ) : ℝ) * Real.exp (C₂ * mδ)) := by ring
      _ ≤ (Cg * δ ^ (-(a * d))) * C₁δ * (Real.exp (C₂ + 1) * δ ^ (-(1 * (C₂ + 1)))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hGcard hC₁δ) hdepth (by positivity)
          exact mul_nonneg (mul_nonneg hCg0 (Real.rpow_nonneg hδ0.le _)) hC₁δ
      _ = Cg * C₁ * Real.exp (C₂ + 1) * δ ^ (-(a * d + (C₂ + 1) + K₁)) := by
          rw [hC₁δdef, show -(a * d + (C₂ + 1) + K₁) = -(a * d) + -(1 * (C₂ + 1)) + -K₁ by ring,
            Real.rpow_add hδ0, Real.rpow_add hδ0]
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

/-- **The record's menu hypotheses from the mesh-indexed input**, one application per collar. -/
theorem s18_recordMenus_of_meshCore (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (nrm₁ nrm₂ : ℝ → Space p.d → Space p.d) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ R ω x, (cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₁ R x) ≤ B)
    (hB₂ : ∀ R ω x, (cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₂ R x) ≤ B)
    (hin₁ : S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₁
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) nrm₁ pt₁)
    (hin₂ : S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₂
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) nrm₂ pt₂)
    {pUp : ℝ} (hpUp : 0 < pUp) :
    ∃ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
      S18MenuOutput p D c pUp pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ := by
  have hζ : 0 < pUp / 24 := by positivity
  obtain ⟨K₁, C₁, δ₁, hC₁, hδ₁, hδ₁1, hV₁⟩ := exists_mesh_contact_menus (i11Law p)
    (fun _ ω => i11Metric D ω) U₁ (fun R ω => i11RawUnit p c R 0 ω)
    (fun R ω x => cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) nrm₁ pt₁ hB0 hB₁
    hin₁ hζ
  obtain ⟨K₂, C₂, δ₂, hC₂, hδ₂, hδ₂1, hV₂⟩ := exists_mesh_contact_menus (i11Law p)
    (fun _ ω => i11Metric D ω) U₂ (fun R ω => i11RawUnit p c R 0 ω)
    (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) nrm₂ pt₂ hB0
    hB₂ hin₂ hζ
  set δ₀ := min δ₁ δ₂ with hδ₀
  have hsub₁ : ∀ δ ∈ Ioo 0 δ₀, δ ∈ Ioo 0 δ₁ := fun δ hδ =>
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have hsub₂ : ∀ δ ∈ Ioo 0 δ₀, δ ∈ Ioo 0 δ₂ := fun δ hδ =>
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
  obtain ⟨W₁, hW₁⟩ := s18_menus_choose (d := p.d) (δ₀ := δ₀) _ fun δ hδ => hV₁ δ (hsub₁ δ hδ)
  obtain ⟨W₂, hW₂⟩ := s18_menus_choose (d := p.d) (δ₀ := δ₀) _ fun δ hδ => hV₂ δ (hsub₂ δ hδ)
  refine ⟨W₁, W₂, max C₁ C₂, max K₁ K₂, δ₀, hC₁.trans (le_max_left _ _), lt_min hδ₁ hδ₂,
    ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    have hδ1 : δ < 1 := lt_of_lt_of_le (hsub₁ δ hδ).2 hδ₁1.le
    calc ((W₁ δ).card : ℝ) ≤ C₁ * δ ^ (-K₁) := (hW₁ δ hδ).1
      _ ≤ max C₁ C₂ * δ ^ (-max K₁ K₂) :=
        mul_le_mul (le_max_left _ _) (s18_rpow_neg_mono hδ.1 hδ1 (le_max_left _ _))
          (Real.rpow_nonneg hδ.1.le _) (hC₁.trans (le_max_left _ _))
  · intro δ hδ
    have hδ1 : δ < 1 := lt_of_lt_of_le (hsub₂ δ hδ).2 hδ₂1.le
    calc ((W₂ δ).card : ℝ) ≤ C₂ * δ ^ (-K₂) := (hW₂ δ hδ).1
      _ ≤ max C₁ C₂ * δ ^ (-max K₁ K₂) :=
        mul_le_mul (le_max_right _ _) (s18_rpow_neg_mono hδ.1 hδ1 (le_max_right _ _))
          (Real.rpow_nonneg hδ.1.le _) (hC₂.trans (le_max_right _ _))
  · intro δ hδ R _
    have hP := (hW₁ δ hδ).2 R
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (ENNReal.toReal_le_of_le_ofReal hζ.le hP)
    intro ω hω hall
    apply hω
    intro x hxR hxN
    obtain ⟨v, hv, hx, hq, hle⟩ := hall x ⟨hxR, hxN⟩
    exact ⟨v, hv, hx, hq, hle⟩
  · intro δ hδ R _
    have hP := (hW₂ δ hδ).2 R
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (ENNReal.toReal_le_of_le_ofReal hζ.le hP)
    intro ω hω hall
    apply hω
    intro x hxR hxN
    obtain ⟨v, hv, hx, hq, hle⟩ := hall x ⟨hxR, hxN⟩
    exact ⟨v, hv, hx, hq, hle⟩

/-- **The restated input at the two collars** `ρ = R` and `ρ = 2R` (contacts: the nonsingular
points of the collar, the class the record consumes), with bounded normalized coordinates. -/
def S18CollarMeshMenuInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d)) : Prop :=
  ∃ (nrm₁ nrm₂ : ℝ → Space p.d → Space p.d) (B : ℝ), 0 ≤ B ∧
    (∀ R ω x, (cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₁ R x) ≤ B) ∧
    (∀ R ω x, (cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₂ R x) ≤ B) ∧
    S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₁
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) nrm₁ pt₁ ∧
    S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₂
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) nrm₂ pt₂

/-- The old collar input implies the restated one. -/
theorem s18_collarMeshMenuInput_of_collarMenuInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (h : S18CollarMenuInput p D c pt₁ pt₂ U₁ U₂) :
    S18CollarMeshMenuInput p D c pt₁ pt₂ U₁ U₂ := by
  obtain ⟨nrm₁, nrm₂, B, hB, hB₁, hB₂, hin₁, hin₂⟩ := h
  exact ⟨nrm₁, nrm₂, B, hB, hB₁, hB₂, s18_meshCoreAttachment_of_uniform _ _ _ _ _ _ _ hin₁,
    s18_meshCoreAttachment_of_uniform _ _ _ _ _ _ _ hin₂⟩

/-- **The field `pairPredecessors` from the restated attachment input**: bounded balls,
Corollary 13.9, the mesh-indexed attachment at the two collars (menu points and regions chosen
per rule and profile) and SV-18's per-pair data for every menu output. -/
theorem s18_asm5PairPredecessorField_of_meshMenus (p : Parameters)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S18CollarMeshMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutput p D c pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          S18PairPredecessorDataR p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀) :
    S01.ASM5PairPredecessorField p := by
  refine s18_asm5PairPredecessorField_of_cor139 p hB hcor
    (fun D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀ => ?_)
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ := hmenu D E hD hDpre hE hEpre c hc hprof
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hM⟩ :=
    s18_recordMenus_of_meshCore p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  exact ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, (X Wm₁ Wm₂ Cm K₀ δ₀ hM).toN hM⟩

end PositiveQMetric

#print axioms PositiveQMetric.s18_meshCoreAttachment_of_uniform
#print axioms PositiveQMetric.exists_mesh_contact_menus
#print axioms PositiveQMetric.s18_recordMenus_of_meshCore
#print axioms PositiveQMetric.s18_collarMeshMenuInput_of_collarMenuInput
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_meshMenus
