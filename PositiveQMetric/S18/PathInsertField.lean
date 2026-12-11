import PositiveQMetric.S18.GeoRecord
import PositiveQMetric.S18.PathInsertCores

/-!
# Ruling Q28: the per-pair record repaired (T18-PDc, T18-PDa) and the field `pairPredecessors`

Two independent findings showed that `S18PairPredecessorDataR` cannot be supplied as typed, and a
third (T08-PA) that the round-6 menus at one-sided path contacts cannot be supplied either.

* T18-PDc: the survivor label core's insertion field `hinsΓ` was asked between every two points of
  each contact ball, which forces the ball to contain no singular point
  (`t18pdc_core_false_of_singularDense`). Here the cores are `S18SurvivorLabelCoreRWSPc`
  (`PathInsertCores.lean`): S17's insertion on an eligible-pair set (`hinsE`), and two interior
  (two-sided) contact times `τ, τ' ∈ (0, L)` of the common path in a contact ball give an eligible
  pair (`heligP`, Lemma 13.23).
* T18-PDa F1: the record fixed one profile family `Gprof` for every threshold `b₂`. Here the record
  `S18PairPredecessorDataRP … b₂` is indexed by `b₂` and its transport clause is asked at `b₂` only.
* T08-PA: attachment at one-sided path contacts fails at thick points when `Q² < d − 1`. Here the
  menus come from `S08CollarGeodesicMenuInput` (two-sided contacts inside the parent geodesic of a
  capped witness), through the retyped transfer and scene record (`GeoTransfer.lean`,
  `GeoRecord.lean`).

Contents:

* `S18MenuOutputG`, `s18_recordMenus_of_geoMesh`: SV-18.3's menus at geodesic contacts, from the
  geodesic-contact input;
* `S18PairPredecessorDataRP`: the repaired record;
* `s18_sceneRecordAVisG_of_labelDataPc`: the scene record from survivor label data with insertion
  at interior path contacts;
* `i11_suppressionPredecessors_of_coresFLSgPc`: IF-11's predecessors at one threshold;
* **`s18_asm5PairPredecessorField_of_pathMenusP`**: the field `pairPredecessors` from the repaired
  record and `S08CollarGeodesicMenuInput`.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped _root_.ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **SV-18.3's menus at geodesic (two-sided) contacts**: cardinality `≤ Cm δ^{-K₀}` and access failure `≤ pUp/24`
at both collars for every mesh `δ < δ₀`, the access being asked only at the geodesic (two-sided) contacts
`S08GeodesicContact (D ω) R (AUp · s_R(0))`. -/
def S18MenuOutputG (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (AUp pUp : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ) : Prop :=
    (0 ≤ Cm) ∧
    (0 < δ₀) ∧
    (∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) ∧
    (∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) ∧
    (∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x → ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R), (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24) ∧
    (∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x → ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R), (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)

/-- **The record's geodesic-contact menus from the geodesic-contact input**, one application per collar. -/
theorem s18_recordMenus_of_geoMesh (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (A : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (nrm₁ nrm₂ : ℝ → Space p.d → Space p.d) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ R ω x, (cubicalRadius (x - 0) = R ∧ S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) →
      cubicalRadius (nrm₁ R x) ≤ B)
    (hB₂ : ∀ R ω x, (cubicalRadius (x - 0) = 2 * R ∧ S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) →
      cubicalRadius (nrm₂ R x) ≤ B)
    (hin₁ : S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₁
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = R ∧ S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) nrm₁ pt₁)
    (hin₂ : S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₂
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) nrm₂ pt₂)
    {pUp : ℝ} (hpUp : 0 < pUp) :
    ∃ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
      S18MenuOutputG p D c A pUp pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ := by
  have hζ : 0 < pUp / 24 := by positivity
  obtain ⟨K₁, C₁, δ₁, hC₁, hδ₁, hδ₁1, hV₁⟩ := exists_mesh_contact_menus (i11Law p)
    (fun _ ω => i11Metric D ω) U₁ (fun R ω => i11RawUnit p c R 0 ω)
    (fun R ω x => cubicalRadius (x - 0) = R ∧ S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) nrm₁ pt₁ hB0 hB₁
    hin₁ hζ
  obtain ⟨K₂, C₂, δ₂, hC₂, hδ₂, hδ₂1, hV₂⟩ := exists_mesh_contact_menus (i11Law p)
    (fun _ ω => i11Metric D ω) U₂ (fun R ω => i11RawUnit p c R 0 ω)
    (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) nrm₂ pt₂ hB0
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

open Classical in
/-- **SV-18's per-pair data given the menus, at one threshold `b₂`, with insertion at path contacts**:
`S18PairPredecessorDataRP` with (T18-PDc) the survivor label cores `S18SurvivorLabelCoreRWSPc`, whose
insertion clause is S17's insertion on eligible pairs plus "two contact times of the common path in
a contact ball are eligible" (Lemma 13.23), and (T18-PDa F1) the transport clause asked only at the
threshold `b₂` (all the data may depend on `b₂`). -/
inductive S18PairPredecessorDataRP (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ b₂ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (Gprof : Set ℤ)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      (badL : ℝ → ℝ → Set (Distribution p.d))
      (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ badL ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWSPc p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f (grid ε R e b) (((grid ε R e b).powersetCard m).filter fun Z => addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))) (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
      (htransport : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D) (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof)
      : S18PairPredecessorDataRP p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂

open Classical in
/-- The record from label-level data (geodesic-contact access). -/
theorem s18_sceneRecordAVisG_of_labelDataPc (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {C AUp pUp : ℝ} (hC : 0 < C) (hpUp : 0 < pUp)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (Good : ℝ → ℝ → Set (Distribution p.d))
    (hGood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂i11Law p, ω ∈ Good ε R)
    (hlab : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelDataVisPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
    (hlabL : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelData p D E (Sel R e)
        R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀)) :

    ∃ X : S18SceneDataSwAVisG (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) C AUp pUp, X.Gprof = Gprof ∧ X.σ = σ :=
  s18_sceneRecordAVisG_canonical p hD hDpre hE hEpre c hC hpUp hup pt₁ pt₂ hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁ hWm₂
    hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0 hα1 hκ
    hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy badL hbadL Good hGood
    (s18_hsurvL_of_labelDataVisPc p c hC pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U F Gprof r k θ
    v₀ κ θb bA c₁ εMax₀ badL Good hxy hlab) (fun Sel hSel ε hε R hR hdens e he b hb m hm =>
    (hlabL Sel hSel ε hε R hR hdens e he b hb m hm).mono fun _ hω => by obtain ⟨L⟩ := hω; exact
    L.inputs)

open Classical in
/-- **IF-11's predecessors at one threshold `b₂`** from the label cores with insertion at path
contacts (`S18SurvivorLabelCoreRWSPc`), a.s. good fields, access at geodesic (two-sided) contacts, and the transport
clause at `b₂` only. -/
theorem i11_suppressionPredecessors_of_coresFLSgPc (p : Parameters)
    {D E : Rule p} (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C AUp pUp ARev pRev : ℝ} (hCdef : C = i11Upper p D E)
    (hAUp : 0 < AUp) (hpUp : 0 < pUp)
    -- Corollary 13.9 for `(D, E)`
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPc p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreWV p D E (Sel R e)
        R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀ (F ε R e b m) c))
    (b₂ : ℝ)
    (htransport : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) :
    ∃ ι β L : Type, S18SuppressionPredecessors ι β L (i11Law p) id
      (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h)
      (i11Upper p D E) AUp pUp ARev pRev b₂ := by
  subst hCdef
  obtain ⟨hcpos, hcC, hae, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hCpos : 0 < i11Upper p D E := lt_of_lt_of_le hcpos hcC
  have hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) (i11Upper p D E) :=
    ⟨hcpos.le.trans hcC, hae.mono fun ω h x y => (h x y).2⟩
  have hAUp' := hAUp
  obtain ⟨X, hG, hσ⟩ := s18_sceneRecordAVisG_of_labelDataPc p hD hDpre hE hEpre c hCpos hpUp hup pt₁ pt₂ hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
    hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0
    hα1 hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy badL hbadL
    (fun _ _ => s18GoodSet p D E (i11Upper p D E)) (fun _ _ _ _ => s18GoodSet_ae_of_good p hgDae hgEae hup) (s18_hlab_of_coreRWSPc p c hc hCpos pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r k θ v₀ κ θb bA c₁ εMax₀ badL hxy hlabCR) (s18_hlabL_of_coreWVg p hgDae hgEae hD hDpre hE hEpre c hc hCpos hup pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U F Gprof r k θ κ θb bA hθb hc₁ hArest εMax₀ hxy hlabLCV)
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hCpos hAUp'
      (by rw [hG, hσ]; exact htransport)⟩

open Classical in
/-- **The field `pairPredecessors` from the repaired record**: bounded balls, Corollary 13.9, the
attachment input at geodesic (two-sided) contacts `S08CollarGeodesicMenuInput` (T08-PA; menu points
and regions chosen per rule and profile), and, for every resulting menu output and every threshold
`b₂` in the range, the repaired per-pair record `S18PairPredecessorDataRP … b₂` (survivor cores with
insertion at interior contact times of the common path; transport at `b₂` only). -/
theorem s18_asm5PairPredecessorField_of_pathMenusP (p : Parameters)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRP p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S01.ASM5PairPredecessorField p := by
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := hcor D E hD hDpre hE hEpre
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hAUp : 0 < AUp := hA₀.trans_le h1
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ :=
    hmenu D E hD hDpre hE hEpre c hc hprof AUp hAUp
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hM⟩ :=
    s18_recordMenus_of_geoMesh p D c AUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  refine ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b₂ hb1 hb2 hb3
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, Gprof, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, badL, hbadL, hlabCR, hlabLCV, htransport⟩ :=
    X Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3
  obtain ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ := hM
  exact
    i11_suppressionPredecessors_of_coresFLSgPc p (s18GoodField_ae_of_balls p hB hD hDpre)
      (s18GoodField_ae_of_balls p hB hE hEpre) hD hDpre hE hEpre c hc hCdef hAUp h2 hc₀ hlow
      hup₀ hnd (pt₁ D c) (pt₂ D c) hpt₁ hpt₂ (U₁ D c) (U₂ D c) hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
      hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0 hα1
      hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy badL hbadL hlabCR
      hlabLCV b₂ htransport

end PositiveQMetric

end

#print axioms PositiveQMetric.s18_recordMenus_of_geoMesh
#print axioms PositiveQMetric.S18PairPredecessorDataRP
#print axioms PositiveQMetric.s18_sceneRecordAVisG_of_labelDataPc
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_coresFLSgPc
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_pathMenusP
