import PositiveQMetric.S21.T21R5a

/-!
# T21-R5R: `S21TransferCountData` from a repaired bundle `T21R5InputR`

T21-R5a (`S21/T21R5a.lean`) showed that `T21R5Input` / `T21R5InputW` / `T21R5InputFiber` are
uninhabited: their core-attachment conjunct `S18LocalCoreAttachmentInput … (fun _ x => x ∈ V_i)`
asks the **δ-independent** rational vertex sets `Vloc z m` to reach **every** point of the collar at
accuracy `δ s` for every `δ`, which fails at an irrational point (`t21r5a_not_input`). It also proved
the shell-quantile conjunct for every strong rule (`t21r5a_shellZero_strong`).

The repaired bundle `T21R5InputR` (this file) differs from `T21R5InputW` in two places only:
* the attachment conjunct is stated for the contact class the proof consumes, the good contacts
  `S21GoodContact (Dcomp ω) (Ecan ω) (cappedConstraint 0 1) V_i C` (as in
  `t21r5_transfer_fields_shell`), with **δ-indexed** vertex sets `Vloc δ z m`
  (`T21R5AttachmentInputR`; the paper, text 4235–4242: "choose successful annuli with radii a fixed
  power of δ and attach each eligible contact to a rational core vertex");
* the shell-quantile conjunct is dropped: `t21r5_transferCountDataR` discharges it by
  `t21r5a_shellZero_strong` (the canonical rule is strong in every consumer).

`T21R5AttachmentInputR` is implied by the old δ-independent input (`t21r5r_attachR_of_S18`), so
the repair only weakens the bundle. T21-R5a's refutation does not apply to it: that argument fixes a
depth `m` and lets `δ → 0` with the finite vertex set `⋃_{m' ≤ m} Vloc z m'` fixed, so some vertex
must lie at internal distance `≤ δ s` from an irrational point `z` that is a contact for **every**
field (the region predicate) — both features are gone (the vertex sets move with `δ`, and the
contact predicate holds only at actual good contacts of competitor geodesics).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-- **SV-18.3's local core attachment with δ-indexed vertex sets** (repair of
`S18LocalCoreAttachmentInput`): as that input, but the rational vertex sets `Vloc δ z m` of the
successful annulus about the centre `z` at depth `m` may depend on the accuracy `δ` (the annuli have
radii a fixed power of `δ`, paper text 4235–4242). -/
def T21R5AttachmentInputR {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (U : Set (Space d)) (s : Ω → ℝ)
    (Contact : Ω → Space d → Prop) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ (c a C₁ C₂ C c' : ℝ) (Occ : Set Ω)
      (Vloc : ℝ → Space d → ℕ → Finset (Fin d → ℚ)) (Att : ℝ → Space d → ℕ → Set Ω),
    0 < c ∧ 0 < a ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < C ∧ 0 < c' ∧
    P Occᶜ ≤ ENNReal.ofReal (ζ / 2) ∧
    (∀ δ z m, ((Vloc δ z m).card : ℝ) ≤ C₁ * Real.exp (C₂ * m)) ∧
    (∀ δ z m ω, ω ∈ Occ → ω ∈ Att δ z m → ∀ x, Contact ω x →
      cubicalRadius (x - z) ≤ c * δ ^ a →
      ∃ v ∈ Vloc δ z m, RationalAccess (A ω) U x v (δ * s ω)) ∧
    (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z (m : ℕ),
      (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att δ z m'}).toReal ≤
        C * Real.exp (-c' * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))

/-- The δ-independent input implies the δ-indexed one (the repair only weakens the bundle). -/
theorem t21r5r_attachR_of_S18 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {U : Set (Space d)} {s : Ω → ℝ}
    {Contact : Ω → Space d → Prop} (h : S18LocalCoreAttachmentInput P A U s Contact) :
    T21R5AttachmentInputR P A U s Contact := by
  intro ζ hζ
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hcard, hatt,
    htail⟩ := h ζ hζ
  exact ⟨c, a, C₁, C₂, C, c', Occ, fun _ => Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc,
    fun _ => hcard, hatt, htail⟩

/-- The δ-indexed input is monotone in the contact predicate. -/
theorem t21r5r_attachR_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {U : Set (Space d)} {s : Ω → ℝ}
    {Contact Contact' : Ω → Space d → Prop} (hsub : ∀ ω x, Contact' ω x → Contact ω x)
    (h : T21R5AttachmentInputR P A U s Contact) : T21R5AttachmentInputR P A U s Contact' := by
  intro ζ hζ
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hcard, hatt,
    htail⟩ := h ζ hζ
  exact ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hcard,
    fun δ z m ω hO hA x hx => hatt δ z m ω hO hA x (hsub ω x hx), htail⟩


/-- `exists_polynomial_contact_menus` from the δ-indexed attachment input: the menu at accuracy
`δ` is built from the vertex sets `Vloc δ · ·` of that accuracy (the proof only ever uses them). -/
theorem t21r5r_contact_menus {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d))
    (U : Set (Space d)) (s : Ω → ℝ) (Contact : Ω → Space d → Prop)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ ω x, Contact ω x → cubicalRadius x ≤ B)
    (hin : T21R5AttachmentInputR P A U s Contact) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ K₀ Cm δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ V : Finset (Fin d → ℚ),
      (V.card : ℝ) ≤ Cm * δ ^ (-K₀) ∧
      P {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)} ≤
        ENNReal.ofReal ζ := by
  classical
  obtain ⟨c, a, C₁, C₂, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hC, hc', hOcc, hcard,
    hatt, htail⟩ := hin ζ hζ
  -- exponential tails at every rate
  let f : ({δ : ℝ // δ ∈ Ioo (0 : ℝ) 1} × Space d) → ℕ → ℝ := fun i m =>
    (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i.1.1 i.2 m'}).toReal
  have hexp := superexponential_tail_to_exponential f hC hc' (fun i m => htail i.1.1 i.1.2 i.2 m)
  set Aexp : ℝ := a * d + 2 with hAexp
  obtain ⟨CA, hCA, hCAb⟩ := hexp Aexp (by positivity)
  set Cg : ℝ := (2 * B / c + 5) ^ d with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨a * d + (C₂ + 1), Cg * C₁ * Real.exp (C₂ + 1),
    min (1 / 2) (ζ / (2 * Cg * CA + 1)), lt_min (by norm_num) (by positivity),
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
    G.biUnion fun k => (Finset.range (mδ + 1)).biUnion fun m => Vloc δ (gridPoint u k) m
  refine ⟨V, ?_, ?_⟩
  · -- cardinality
    have hGcard : (G.card : ℝ) ≤ Cg * δ ^ (-(a * d)) := gridIndex_card_le hB0 hc ha hδ0 hδ1
    have hloc : ∀ k m, m ∈ Finset.range (mδ + 1) →
        ((Vloc δ (gridPoint u k) m).card : ℝ) ≤ C₁ * Real.exp (C₂ * mδ) := by
      intro k m hm
      refine (hcard δ _ m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁)
      have : (m : ℝ) ≤ mδ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact mul_le_mul_of_nonneg_left this hC₂
    have hVcard : (V.card : ℝ) ≤ (G.card : ℝ) * ((mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ))) := by
      have h1 : V.card ≤ ∑ k ∈ G, ((Finset.range (mδ + 1)).biUnion
          fun m => Vloc δ (gridPoint u k) m).card := Finset.card_biUnion_le
      have h2 : ∀ k ∈ G, (((Finset.range (mδ + 1)).biUnion
          fun m => Vloc δ (gridPoint u k) m).card : ℝ) ≤ (mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) := by
        intro k _
        calc (((Finset.range (mδ + 1)).biUnion fun m => Vloc δ (gridPoint u k) m).card : ℝ)
            ≤ ∑ m ∈ Finset.range (mδ + 1), ((Vloc δ (gridPoint u k) m).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ Finset.range (mδ + 1), C₁ * Real.exp (C₂ * mδ) :=
              Finset.sum_le_sum fun m hm => hloc k m hm
          _ = (mδ + 1 : ℕ) * (C₁ * Real.exp (C₂ * mδ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (V.card : ℝ) ≤ ∑ k ∈ G, (((Finset.range (mδ + 1)).biUnion
            fun m => Vloc δ (gridPoint u k) m).card : ℝ) := by exact_mod_cast h1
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
  · -- failure probability
    have hincl : {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)} ⊆
        Occᶜ ∪ ⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'} := by
      intro ω hω
      by_contra hnot
      have hOccω : ω ∈ Occ := by
        by_contra h; exact hnot (Or.inl h)
      have hgood : ∀ k ∈ G, ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m' := by
        intro k hk
        by_contra hno
        exact hnot (Or.inr (mem_iUnion₂.mpr ⟨k, hk, hno⟩))
      apply hω
      intro x hx
      obtain ⟨k, hk, hxk⟩ := exists_gridPoint_near hu0 (hB ω x hx)
      obtain ⟨m', hm', hatt'⟩ := hgood k hk
      obtain ⟨v, hv, hacc⟩ := hatt δ (gridPoint u k) m' ω hOccω hatt' x hx
        (hxk.trans (by linarith))
      refine ⟨v, ?_, hacc⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr
        ⟨m', Finset.mem_range.mpr (Nat.lt_succ_of_le hm'), hv⟩⟩
    have htailk : ∀ k ∈ G, P {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'} ≤
        ENNReal.ofReal (CA * δ ^ (Aexp * 1)) := by
      intro k _
      have h1 := hCAb (⟨δ, hδ0, hδ1⟩, gridPoint u k) mδ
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
    calc P {ω | ¬ ∀ x, Contact ω x → ∃ v ∈ V, RationalAccess (A ω) U x v (δ * s ω)}
        ≤ P (Occᶜ ∪ ⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'}) :=
          measure_mono hincl
      _ ≤ P Occᶜ + P (⋃ k ∈ G, {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'}) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (ζ / 2) + ∑ k ∈ G, P {ω | ¬ ∃ m' ≤ mδ, ω ∈ Att δ (gridPoint u k) m'} :=
          add_le_add hOcc (measure_biUnion_finset_le G _)
      _ ≤ ENNReal.ofReal (ζ / 2) + ∑ _k ∈ G, ENNReal.ofReal (CA * δ ^ (Aexp * 1)) :=
          add_le_add le_rfl (Finset.sum_le_sum htailk)
      _ ≤ ENNReal.ofReal (ζ / 2) + ENNReal.ofReal (ζ / 2) := add_le_add le_rfl hsum
      _ = ENNReal.ofReal ζ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Why the repair states the attachment for good contacts, not for the region** (δ-indexing
alone does not save the region form): the δ-indexed region form fails as soon as, with probability
`p₀ > 0`, some point of the bounded region `V` is at infinite internal distance in `U` from every
rational point of `U` — a singular point of the canonical metric in `V`, which exists with
positive probability in the supercritical range. Good contacts lie on finite-length competitor
geodesics and are not of this kind. -/
theorem t21r5r_regionR_false_of_singular {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ExtMetric (Space d))
    (U V : Set (Space d)) (s : Ω → ℝ) {B p₀ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ V, cubicalRadius x ≤ B) (hp₀ : 0 < p₀)
    (hsing : ENNReal.ofReal p₀ ≤ P {ω | ∃ x ∈ V, ∀ (hx : x ∈ U) (v : Fin d → ℚ)
      (hv : HigherDimLFPP.ratPt v ∈ U),
        (A ω).internal U (⟨x, hx⟩, ⟨HigherDimLFPP.ratPt v, hv⟩) = ⊤}) :
    ¬ T21R5AttachmentInputR P A U s (fun _ x => x ∈ V) := by
  intro h
  obtain ⟨K₀, Cm, δ₀, hδ₀, -, hmenu⟩ := t21r5r_contact_menus P A U s (fun _ x => x ∈ V) hB0
    (fun _ x hx => hB x hx) h (ζ := p₀ / 2) (by positivity)
  obtain ⟨W, -, hW⟩ := hmenu (δ₀ / 2) ⟨by positivity, by linarith⟩
  have hsub : {ω | ∃ x ∈ V, ∀ (hx : x ∈ U) (v : Fin d → ℚ) (hv : HigherDimLFPP.ratPt v ∈ U),
      (A ω).internal U (⟨x, hx⟩, ⟨HigherDimLFPP.ratPt v, hv⟩) = ⊤} ⊆
      {ω | ¬ ∀ x, x ∈ V → ∃ v ∈ W, RationalAccess (A ω) U x v (δ₀ / 2 * s ω)} := by
    rintro ω ⟨x, hxV, hinf⟩ hall
    obtain ⟨v, -, hx, hv, hle⟩ := hall x hxV
    rw [hinf hx v hv] at hle
    exact absurd hle (not_le.mpr ENNReal.ofReal_lt_top)
  have h1 := (hsing.trans (measure_mono hsub)).trans hW
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- `t21r5_visited_event_shell` with the δ-indexed attachment input `T21R5AttachmentInputR`. -/
theorem t21r5r_visited_event_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (S : Ω → ℝ) (hS : ∀ ω, 0 < S ω)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) S)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₁ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₂ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ℓ₀ ρm K₁ Cm₁ K₂ Cm₂ δ₀ : ℝ, 0 < ℓ₀ ∧ 0 < ρm ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀,
      ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ P bad ≤ ENNReal.ofReal ρ ∧
        ∀ (Work : Ω → Space d → ℤ → Prop) (J : Set ℤ),
          {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (S ω) AH} ⊆
          bad ∪ {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm} ∪
            {ω | T21R5VisitedMenuDataShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C (S ω) (δ / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))} := by
  have hβ₁0 : 0 < β₁ := by linarith
  have hβ₂0 : 0 < β₂ := by linarith
  -- the crossing part first (fixes `a₀`, `ℓ₀` before `δ`)
  obtain ⟨a₀, ℓ₀, ha₀, hℓ₀, hprob⟩ := t21r5_menu_crossing_prob P (fun ω => (D ω).toExtMetric)
    (fun ω => (E ω).toExtMetric) S (fun ω => (hS ω).le) hR hC hβ₁0 hβ₁' hβ₂0 hβ₂ hγ₁ hγ hV₁γ
    hV₂γ hshell hcomp (q := ρ / 12) (by positivity)
  -- the middle shell `{r₁ ≤ ρ ≤ r₂}` and its crossing quantile (repair 2)
  set r₁ := γ₁ * R + (γ₂ * R - γ₁ * R) / 4 with hr₁
  set r₂ := γ₂ * R - (γ₂ * R - γ₁ * R) / 4 with hr₂
  have hγR : γ₁ * R < γ₂ * R := mul_lt_mul_of_pos_right hγ hR
  have hγ₁R : 0 < γ₁ * R := mul_pos hγ₁ hR
  have hr : r₁ < r₂ := by linarith
  obtain ⟨b₄, hb₄, h₄⟩ := hshell (ρ / 4) (by positivity) r₁ r₂ (by linarith) hr
  set ℓ₁ := b₄ / C with hℓ₁
  have hℓ₁0 : 0 < ℓ₁ := by positivity
  set ρm := (γ₂ - γ₁) / 16 with hρm
  have hρm0 : 0 < ρm := by rw [hρm]; linarith
  have hρmR : 2 * ρm * R = (γ₂ * R - γ₁ * R) / 8 := by rw [hρm]; ring
  have hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) + 2 * ρm * R < r₁ := by
    intro x hx; have := hV₁γ x hx; rw [hρmR]; linarith
  have hV₂r : ∀ x ∈ V₂, r₂ + 2 * ρm * R < cubicalRadius (x - 0) := by
    intro x hx; have := hV₂γ x hx; rw [hρmR]; linarith
  have hρR : 0 ≤ ρm * R := by positivity
  have hB (V : Set (Space d)) : ∀ ω x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V C x → cubicalRadius x ≤ 4 * R := by
    rintro ω x ⟨-, L, Q, -, -, t, -, -, rfl⟩
    have h := (Q t).2.2
    rwa [sub_zero] at h
  obtain ⟨K₁, Cm₁, δ₁, hδ₁, -, hmenu₁⟩ := t21r5r_contact_menus P
    (fun ω => (E ω).toExtMetric) U₁ S _ (by positivity) (hB V₁) hatt₁ (ζ := ρ / 4) (by positivity)
  obtain ⟨K₂, Cm₂, δ₂, hδ₂, -, hmenu₂⟩ := t21r5r_contact_menus P
    (fun ω => (E ω).toExtMetric) U₂ S _ (by positivity) (hB V₂) hatt₂ (ζ := ρ / 4) (by positivity)
  refine ⟨min ℓ₀ (2 * ℓ₁), ρm, K₁, Cm₁, K₂, Cm₂, min (16 * min δ₁ δ₂) (C * ℓ₁ / 320),
    lt_min hℓ₀ (by positivity), hρm0, lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < 16 * min δ₁ δ₂ := hδ.2.trans_le (min_le_left _ _)
  have hδb : δ < C * ℓ₁ / 320 := hδ.2.trans_le (min_le_right _ _)
  have hδm : δ / 16 < min δ₁ δ₂ := by linarith
  obtain ⟨W₁, hW₁, hP₁⟩ := hmenu₁ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_left _ _)⟩
  obtain ⟨W₂, hW₂, hP₂⟩ := hmenu₂ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_right _ _)⟩
  obtain ⟨u, hu1, hu2, hbad, hδu⟩ := s21_menu_threshold (η := δ / 16) (δ := δ) hC hAH ha₀
    (by linarith)
  set Bc := {ω | ¬ S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
    β₁ β₁' β₂ β₂' V₁ V₂}
  set A₁ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₁ C x → ∃ v ∈ W₁, RationalAccess (E ω).toExtMetric U₁ x v (δ / 16 * S ω)}
  set A₂ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₂ C x → ∃ v ∈ W₂, RationalAccess (E ω).toExtMetric U₂ x v (δ / 16 * S ω)}
  set F₄ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ r₁ ∧ r₂ ≤ cubicalRadius (y - 0) ∧
    (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω)} with hF₄
  refine ⟨W₁, W₂, hW₁, hW₂, u, Bc ∪ (A₁ ∪ A₂) ∪ F₄, hu1, hu2, ?_, ?_⟩
  · calc P (Bc ∪ (A₁ ∪ A₂) ∪ F₄) ≤ P Bc + (P A₁ + P A₂) + P F₄ :=
          (measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))) le_rfl)
      _ ≤ ENNReal.ofReal (3 * (ρ / 12)) + (ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4)) +
            ENNReal.ofReal (ρ / 4) :=
          add_le_add (add_le_add hprob (add_le_add hP₁ hP₂)) h₄
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · intro Work J ω hω
    by_cases hb : ω ∈ Bc ∪ (A₁ ∪ A₂) ∪ F₄
    · exact Or.inl (Or.inl hb)
    by_cases hv : T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
        (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm
    swap
    · exact Or.inl (Or.inr hv)
    right
    simp only [mem_union, not_or] at hb
    obtain ⟨⟨hcω, h₁, h₂⟩, h₄ω⟩ := hb
    have hcr : S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
        β₁ β₁' β₂ β₂' V₁ V₂ := by
      by_contra h; exact hcω h
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcr
    have hat₁ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₁ U₁ C (δ / 16 * S ω) W₁ (by by_contra h; exact h₁ h)
    have hat₂ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₂ U₂ C (δ / 16 * S ω) W₂ (by by_contra h; exact h₂ h)
    have hdata := s21_menu_data_of_cappedWitness (D ω).toExtMetric (E ω).toExtMetric hR hC
      (hS ω) hu2.le hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' (by positivity) hbad hδu hV₁ hV₂ hU₁ hU₂ hc1 hc2 hc3
      hc4 hat₁ hat₂ hω
    have hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
        ENNReal.ofReal (ℓ₁ * S ω) ≤ (D ω).toExtMetric (x, y) := by
      intro x y hx hy
      have hE : ¬ (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω) :=
        fun hlt => h₄ω ⟨x, y, hx, hy, hlt⟩
      calc ENNReal.ofReal (ℓ₁ * S ω) = ENNReal.ofReal (b₄ * S ω / C) := by
            rw [hℓ₁, div_mul_eq_mul_div]
        _ ≤ (D ω).toExtMetric (x, y) := s21_lower_of_comparison hC (not_lt.mp hE) (hc1 x y)
    exact t21r5_visited_mass_of_menu_endpoint_shell (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω)
      J hC (hS ω) hAH hℓ₀ hδ0.le (by linarith) (min_le_left _ _) (min_le_right _ _) hr hρR
      hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hV₁r hV₂r hcross hc1 hdata hv

/-- `t21r5_transfer_fields_shell` with the δ-indexed attachment input `T21R5AttachmentInputR`. -/
theorem t21r5r_transfer_fields_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH) (hS : ∀ ω, 0 < Sfun R ω)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    {p₀ b : ℝ} (hp₀ : 0 < p₀) (hb : 1 ≤ b) :
    ∃ (εMax CM Ecost ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin d → ℚ)) (u : ℝ → ℝ),
      0 < εMax ∧ 0 < ℓ₀ ∧ 0 < ρm ∧
      (∀ ε ∈ Ioo 0 εMax,
        (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost) ∧ C / 2 ≤ u ε ∧ u ε < C) ∧
      ∀ (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ), S18DenseWorkingLabelConcentrationInput P Work G →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁,
          ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard < J.ncard →
          ∃ B : Set Ω, P.real B ≤ p₀ ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R (u ε) (Sfun R ω) AH} ⊆
              B ∪
            {ω | T21R5VisitedMenuDataShell (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (ε ^ b / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin d → ℚ)))} := by
  obtain ⟨ℓ₀, ρm, K₁, Cm₁, K₂, Cm₂, δ₀, hℓ₀, hρm, hδ₀, hmain⟩ := t21r5r_visited_event_shell P D E
    (Sfun R) hS
    sLoc hR hC hAH hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K
    hU₁ hU₂ hshell hcomp hatt₁ hatt₂ (ρ := p₀ / 4) (by positivity)
  choose! W₁ W₂ hW₁ hW₂ u bad hu1 hu2 hbad hincl using hmain
  set εMax := min (1 / 2) δ₀ with hεMax
  have hεMax0 : 0 < εMax := lt_min (by norm_num) hδ₀
  have hδε : ∀ ε ∈ Ioo 0 εMax, ε ^ b ∈ Ioo 0 δ₀ := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (by norm_num))
    have hεb : ε ^ b ≤ ε := by
      calc ε ^ b ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hb
        _ = ε := Real.rpow_one ε
    exact ⟨Real.rpow_pos_of_pos hε0 _, hεb.trans_lt (hε.2.trans_le (min_le_right _ _))⟩
  refine ⟨εMax, |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂), b * (K₁ + K₂), ℓ₀, ρm, fun ε => W₁ (ε ^ b),
    fun ε => W₂ (ε ^ b), fun ε => u (ε ^ b), hεMax0, hℓ₀, hρm, fun ε hε => ?_, ?_⟩
  · have hε0 : 0 < ε := hε.1
    have hδ := hδε ε hε
    refine ⟨?_, hu1 _ hδ, hu2 _ hδ⟩
    have hc1 := hW₁ _ hδ
    have hc2 := hW₂ _ hδ
    have hpow : ∀ K : ℝ, (ε ^ b / 16) ^ (-K) = 16 ^ K * ε ^ (-(b * K)) := by
      intro K
      rw [Real.div_rpow (Real.rpow_pos_of_pos hε0 _).le (by norm_num), ← Real.rpow_mul hε0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_eq_mul_inv, inv_inv, mul_comm]
      ring_nf
    rw [Finset.card_product]
    push_cast
    rw [hpow] at hc1 hc2
    have hb1 : ((W₁ (ε ^ b)).card : ℝ) ≤ |Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁))) :=
      hc1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hb2 : ((W₂ (ε ^ b)).card : ℝ) ≤ |Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂))) :=
      hc2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc ((W₁ (ε ^ b)).card : ℝ) * ((W₂ (ε ^ b)).card : ℝ)
        ≤ (|Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁)))) * (|Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂)))) :=
          mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)
      _ = |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂) * ε ^ (-(b * (K₁ + K₂))) := by
          rw [Real.rpow_add (by norm_num), show -(b * (K₁ + K₂)) = -(b * K₁) + -(b * K₂) by ring,
            Real.rpow_add hε0]
          ring
  · intro Work G hdense
    obtain ⟨Cw, aw, Cs, as, haw, has, henv⟩ := t21r5_env_shell_dense P
      (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric) sLoc Sfun Work G hAH hC hκc
      hratio hdense hcan hAH hρm
    set Cw' := max Cw 1 with hCw'
    set Cs' := max Cs 1 with hCs'
    have hCw'0 : 0 < Cw' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hCs'0 : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set N := max 0 (max (4 * Real.log (4 * Cw' / p₀) / aw) (Real.log (4 * Cs' / p₀) / as))
      with hN
    have hN0 : 0 ≤ N := le_max_left _ _
    set η₀ := min (1 / 64) (min (2 * ρm) ((64 : ℝ) ^ (-(N + 1)))) with hη₀
    have hη₀pos : 0 < η₀ :=
      lt_min (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
    refine ⟨min εMax η₀, lt_min hεMax0 hη₀pos, fun ε hε J hJW hJG hJcard => ?_⟩
    have hεM : ε ∈ Ioo 0 εMax := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hδ := hδε ε hεM
    have hη0 : 0 < ε := hε.1
    have hηη₀ : ε < η₀ := hε.2.trans_le (min_le_right _ _)
    have hη64 : ε < 1 / 64 := hηη₀.trans_le (min_le_left _ _)
    have hηρ : ε < 2 * ρm := hηη₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hηN : ε < (64 : ℝ) ^ (-(N + 1)) :=
      hηη₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsmall : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R, (64 : ℝ) ^ j / 2 ≤ ρm * R := by
      intro j hj
      have hup : (64 : ℝ) ^ j ≤ ε * R := hj.2
      have : ε * R ≤ 2 * ρm * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
      linarith
    have hbad' := henv R hR ε hη0 hη64 hsmall J hJW hJG hJcard
    set Bad' := {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
      (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * Sfun R ω) ρm} with hBad'
    have hWlong : N < ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) :=
      scaleWin_long hη0 hη64 hR hηN
    have hJlong : N / 4 < (J.ncard : ℝ) := by linarith
    have hw : Cw * Real.exp (-aw * J.ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cw' / p₀) ≤ aw * J.ncard := by
        have : 4 * Real.log (4 * Cw' / p₀) / aw ≤ N := (le_max_left _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ haw] at this
        nlinarith
      have e2 : Real.exp (-aw * J.ncard) ≤ p₀ / (4 * Cw') := by
        rw [show p₀ / (4 * Cw') = Real.exp (-Real.log (4 * Cw' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cw * Real.exp (-aw * J.ncard) ≤ Cw' * Real.exp (-aw * J.ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cw' * (p₀ / (4 * Cw')) := mul_le_mul_of_nonneg_left e2 hCw'0.le
        _ = p₀ / 4 := by field_simp
    have hs : Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cs' / p₀) ≤ as * (HigherDimLQGMetric.scaleWin ε R).ncard := by
        have : Real.log (4 * Cs' / p₀) / as ≤ N := (le_max_right _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ has] at this
        nlinarith
      have e2 : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / (4 * Cs') := by
        rw [show p₀ / (4 * Cs') = Real.exp (-Real.log (4 * Cs' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)
          ≤ Cs' * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cs' * (p₀ / (4 * Cs')) := mul_le_mul_of_nonneg_left e2 hCs'0.le
        _ = p₀ / 4 := by field_simp
    refine ⟨bad (ε ^ b) ∪ Bad', ?_, fun ω hω => ?_⟩
    · have h1 : P (bad (ε ^ b) ∪ Bad') ≤ ENNReal.ofReal p₀ := by
        calc P (bad (ε ^ b) ∪ Bad') ≤ P (bad (ε ^ b)) + P Bad' := measure_union_le _ _
          _ ≤ ENNReal.ofReal (p₀ / 4) + (ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4)) :=
              add_le_add (hbad _ hδ) (hbad'.trans (add_le_add
                (ENNReal.ofReal_le_ofReal hw) (ENNReal.ofReal_le_ofReal hs)))
          _ ≤ ENNReal.ofReal p₀ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      exact ENNReal.toReal_le_of_le_ofReal hp₀.le h1
    · rcases hincl _ hδ Work J hω with (hb | hv) | hd
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hd

open Classical in
/-- **The repaired bundle (body)**: `T21R5InputW` with the attachment repaired and the shell
quantile dropped, the working-label field `WL Work G` a parameter, with the working-label field `WL Work G` as a
parameter (canonical rule `Ecan`, competitor `Dcomp`, optimal constant `C`, cap `AH`; no
dependence on `p_*`):

* SV-21.6's geometry (bands `β`, collars `V_i`, buffers `U_i`) and constants (`κ`, `λ`, `a`,
  menu-accuracy exponent `b ≥ 1`);
* SV-18.3's local core attachment of the **good contacts** of the competitor's geodesics in each
  buffer (the contact class `t21r5_transfer_fields_shell` consumes), with δ-indexed vertex sets
  (`T21R5AttachmentInputR`; Prop. 11.2 / Lemma 12.9 / Lemma 13.13 / Prop. 3.3) — the shell
  crossing quantile of `T21R5InputW` is not asked: it holds for every strong rule
  (`t21r5a_shellZero_strong`);
* for every `ℓ₀, ρm > 0`, menu exponent `Ecost` and menus `W₁, W₂` (produced by the proved part
  `t21r5_transfer_fields_shell`): a grid-supported working predicate `Work` with the
  working-label field `WL Work G` (in `T21R5InputR` PR-SV-18's dense Lemma 2.9 input; SV-21.9,
  Lemma 13.26's working events refined by the upper-range environment at scale `ρm`,
  `s21_upperEnv_of_refined`), admissible level sets `Jf ε ⊆ G` of density `> 1/4`, and
  SV-21.10–.17's step conclusions for these objects, exactly the hypotheses `hmap` (output map on
  the visited bin data), `hEv`, `hinv`, `hF`, `hshift` of `s21_transferCountData_assembled`, with
  `k`, `r` chosen after `Ecost` (`Ecost < γ r`). -/
def T21R5InputRW (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ)
    (WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    (∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- SV-21.6 / SV-18.3: the local core attachment of the competitor's good contacts in each
    -- buffer, with δ-indexed vertex sets
    T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁ (s21Unit p 1 0)
      (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
        (cappedConstraint 0 1) V₁ C x) ∧
    T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂ (s21Unit p 1 0)
      (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
        (cappedConstraint 0 1) V₂ C x) ∧
    -- SV-21.9's working labels and SV-21.10–.17, once `ℓ₀`, `ρm`, `Ecost` and the menus are fixed
    ∀ (ℓ₀ ρm Ecost : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ WL Work G ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ε ∈ Ioo 0 εS, ∀ g,
          S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)) ∧
        ∃ (r k : ℕ)
          (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
          (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
          (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
          0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
            2 * (p.d : ℝ) * (1 - α) ∧
          Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
            2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
          -- SV-21.10–.13: the output map on the visited bin data
          (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
            e ∈ W₁ ε ×ˢ W₂ ε →
            b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
            V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
            S21VisitedBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g)
              (ε ^ bexp / 16) ℓ₀ AH (Jf ε) V₁ V₂ U₁ U₂ e b V →
            ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
              out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
          -- SV-21.17: null-measurability of the output events
          (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
          -- SV-21.17: invariance of the output events under the pinning constant
          (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
            ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
            ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
            ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
              (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
                addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
          -- SV-21.17: Cameron–Martin bound of the counting shifts
          (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
          -- SV-21.14–.16: the shifted count
          (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
            ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
            ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
            ((((s21BinUniverse p.d b).powersetCard m).filter
                (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
              K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

/-- **T21-R5's repaired named hypothesis**: `T21R5InputRW` with PR-SV-18's dense Lemma 2.9 input
`S18DenseWorkingLabelConcentrationInput` as the working-label field. -/
def T21R5InputR (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  T21R5InputRW p Ecan Dcomp C AH (S18DenseWorkingLabelConcentrationInput (normLGFLaw p.d))

/-- **T21-R5R: `S21TransferCountData` in IF-15's consumer form from the repaired bundle**, for every
`p_* > 0`, from the strength of the canonical rule (which gives the shell quantile,
`t21r5a_shellZero_strong`), the comparison `E ≤ C D`, SV-21.3's canonical density (`hcan`) and
`T21R5InputR`. -/
theorem t21r5_transferCountDataR (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hQ : 0 ≤ Q p := hE.1.le
  have hshell := t21r5a_shellZero_strong p hE
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hatt₁, hatt₂, hsteps⟩ := hin
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t21r5r_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    hatt₁ hatt₂
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  obtain ⟨ε₄, hε₄, hTJ⟩ := hTW Work G hdense
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 8)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρm hAH
  set εM := min ε₁ (min ε₄ (min εS (min ε₂ (min ε₃ (1 / 64))))) with hεM
  have hεM0 : 0 < εM :=
    lt_min hε₁ (lt_min hε₄ (lt_min hεS (lt_min hε₂ (lt_min hε₃ (by norm_num)))))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h4 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₄ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hS' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h64 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  exact t21r5_transferCountData_assembled p hQ Dcomp Ecan Work W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    Jf Ev F (CM := max CM 0)
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 8)
    (by linarith : pStar / 8 + pStar / 8 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0 hα1 hK hκ₂
    hγ' hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h64 ε hε)
      exact ⟨hu1, hu2, hTJ ε (h4 ε hε) (Jf ε) hJW hJG hJd⟩)
    (fun ε hε => (hJf ε hε.1 (h64 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε g => henv ε (hS' ε hε) g) hgrid
    (fun ε hε g e b V he hb hV h2k hd => hmap ε (hS' ε hε) g e b V he hb hV h2k hd) hEv
    (fun ε hε e he b hb m hm => hinv ε (hS' ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε (hS' ε hε) e he b hb m hm)

/-! ### IF-15's and `Theorem12OpenInputs6`'s consumer forms for the repaired bundle -/

namespace Interfaces

/-- IF-15's `I15S21Sublevel` (all `d`) with its last conjunct `S21TransferCountData` replaced by
T21-R5's named hypothesis `T21R5InputR` (every other conjunct verbatim). -/
def T21R5SublevelR (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          T21R5InputR p Ecan Dcomp C AH

/-- IF-15's `I15S21SublevelD3` (`d ≤ 3`) with `S21TransferCountData` replaced by `T21R5InputR`. -/
def T21R5SublevelRD3 (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          T21R5InputR p Ecan Dcomp C AH

/-- **R5 in IF-15's exact form (all `d`)**: `T21R5SublevelR` gives `I15S21Sublevel`; its last
conjunct `S21TransferCountData` is `t21r5_transferCountDataR`, with the canonical density from the
bundle's own SV-21.3 data (`s21_canonicalDensity_actual_annularMetric`). -/
theorem t21r5_sublevelR {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ} (hE : Strong p Ecan)
    (hopt : I15OptimalConstant p Ecan Dcomp C) (hsub : S21LocalSublevelInput p Ecan)
    (h : T21R5SublevelR p Ecan Dcomp C) : I15S21Sublevel p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric p hE.1.le Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hΛ hdec
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec,
    t21r5_transferCountDataR p Ecan Dcomp hE hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- **R5 in IF-15's exact form (`d ≤ 3`)**: `T21R5SublevelRD3` gives `I15S21SublevelD3`. -/
theorem t21r5_sublevelRD3 {p : Parameters} (hd3 : p.d ≤ 3) {Ecan Dcomp : Rule p} {C : ℝ}
    (hE : Strong p Ecan) (hopt : I15OptimalConstant p Ecan Dcomp C)
    (hsub : S21LocalSublevelInput p Ecan) (h : T21R5SublevelRD3 p Ecan Dcomp C) :
    I15S21SublevelD3 p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric_d3 p hE.1.le hd3 Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hLu hΛ
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ,
    t21r5_transferCountDataR p Ecan Dcomp hE hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- IF-15's `I15S21SublevelInputs` with `T21R5SublevelR` in place of `I15S21Sublevel`. -/
def T21R5SublevelRInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5SublevelR p Ecan Dcomp C

/-- IF-15's `I15S21SublevelD3Inputs` with `T21R5SublevelRD3` in place of `I15S21SublevelD3`. -/
def T21R5SublevelRD3Inputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5SublevelRD3 p Ecan Dcomp C

theorem t21r5_sublevelRInputs {p : Parameters} (h : T21R5SublevelRInputs p) :
    I15S21SublevelInputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevelR hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

theorem t21r5_sublevelRD3Inputs {p : Parameters} (hd3 : p.d ≤ 3) (h : T21R5SublevelRD3Inputs p) :
    I15S21SublevelD3Inputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevelRD3 hd3 hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

/-- **Theorem 1.2's field `strongRigidity` with R5 replaced by `T21R5InputR`** (all `d`):
`i15_holds_s21_sublevel_xferA` with `I15S21SublevelInputs` from `T21R5SublevelRInputs`. -/
theorem t21r5r_i15_holds_sublevel_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : T21R5SublevelRInputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_xferA p xfer (t21r5_sublevelRInputs hin)

/-- The same for `d ≤ 3` (`i15_holds_s21_sublevel_d3_xferA`). -/
theorem t21r5r_i15_holds_sublevel_d3_xferA (p : Parameters) (hd3 : p.d ≤ 3)
    (xfer : XferS11InputsA p) (hin : T21R5SublevelRD3Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_d3_xferA p hd3 xfer (t21r5_sublevelRD3Inputs hd3 hin)

/-- **T21-R5's named hypothesis in the per-template form of `Theorem12OpenInputs6`'s field
`transferCount`**: for every canonical, strong, normalized `Ecan`, strong competitor `Dcomp`,
optimal constant `C` and positive-probability template, there are caps `AH` above any threshold
at which `T21R5InputR` holds (it does not involve `κc` or `p_*`). -/
def T21R5InputFieldR (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5InputR p Ecan Dcomp C AH

/-- **R5 as `Theorem12OpenInputs6.transferCount`**: `T21R5InputFieldR` gives
`Asm6TransferCountField` (with `pStar := pS₀`), by `t21r5_transferCountDataR`. -/
theorem t21r5r_asm6TransferCountField (p : Parameters) (h : T21R5InputFieldR p) :
    Asm6TransferCountField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ κc AH₀ pS₀ hκc hpS₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, pS₀, hAH₀, hpS₀, le_rfl, fun hcan =>
    t21r5_transferCountDataR p Ecan Dcomp hE hopt.1 hAH hpS₀ hκc.le hopt.2.1 hcan hin⟩

end Interfaces

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r_attachR_of_S18
#print axioms PositiveQMetric.t21r5r_attachR_mono
#print axioms PositiveQMetric.t21r5r_contact_menus
#print axioms PositiveQMetric.t21r5r_regionR_false_of_singular
#print axioms PositiveQMetric.t21r5r_visited_event_shell
#print axioms PositiveQMetric.t21r5r_transfer_fields_shell
#print axioms PositiveQMetric.t21r5_transferCountDataR
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelRD3
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelRInputs
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelRD3Inputs
#print axioms PositiveQMetric.Interfaces.t21r5r_i15_holds_sublevel_xferA
#print axioms PositiveQMetric.Interfaces.t21r5r_i15_holds_sublevel_d3_xferA
#print axioms PositiveQMetric.Interfaces.t21r5r_asm6TransferCountField
