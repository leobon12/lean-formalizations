import AlmostSureLFPP.StatementCutoffs
import NonposCharge.Proofs.S11FinA
import NonposCharge.Proofs.S09ApxRed

/-!
# The words of the proof, with their simple facts

The labels of the steps (B1, C6, J19, …) are explained in `JoinRest.lean`.

All words are for `F : ExtMetric (Space d)`. For `D : LSCMetric (Space d)` take `D.toExtMetric`; for the path metric of `e^{ψφ}`, `φ : C(Space d, ℝ)`, take `pathMet ψ φ`; for a multiple `smulMet c F`; for `(x,y) ↦ c F(z+rx,z+ry)` take `affMet c r z F` (all from `NonposCharge`).

| on paper | Lean |
|---|---|
| `Q_r(z)`, its interior, its boundary | `cbox z r`, `obox z r`, `lsph z r` (library) |
| shell `A_r(z) = {r ≤ |x-z| ≤ 2r}`, buffer `A°_r(z) = {3r/4 < |x-z| < 9r/4}` | `shl z r`, `buf z r` |
| trace of `P` on `[a,b]`, closed neighbourhood `M_ρ(A)` | `tr P a b`, `nb ρ A` |
| `len_F P`, `F(A,B;U)` | `F.len P a b`, `intSetDist F U A B` (library) |
| curve of finite length in `S` | `FinCurve F S P a b` |
| arm of `A_r(z)` | `IsArm F z r P a b` |
| `Contact F z r C` | the same name |
| `MixedContact F G s_F s_G z r C ρ` | `MixedContact F G κ z r C ρ`, `κ = s_G/s_F`: only the ratio matters |
| `LocalMatch F G s_F s_G z r cap η ζ` | the same name |
| "`P` has a `G`-partner, ends and trace within `δ`, length `≤ ℓ`" | `Partner G P a b δ ℓ` |
| geodesic among the curves in `S` | `IsGeod F S P a b` |

Orientation: an arm runs from the inner to the outer boundary; reversing a curve changes neither its trace nor its length.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Sets -/

/-- the closed shell `A_r(z) = {r ≤ |x-z| ≤ 2r}` (maximum norm) -/
def shl (z : Space d) (r : ℝ) : Set (Space d) := cbox z (2 * r) \ obox z r

/-- its buffer `A°_r(z) = {3r/4 < |x-z| < 9r/4}`, an open set which contains `A_r(z)` -/
def buf (z : Space d) (r : ℝ) : Set (Space d) := obox z (9 / 4 * r) \ cbox z (3 / 4 * r)

/-- the closed `ρ`-neighbourhood in the maximum norm (`ρ ≥ 0`; for compact `A` it is closed) -/
def nb (ρ : ℝ) (A : Set (Space d)) : Set (Space d) := {x | ∃ y ∈ A, x ∈ cbox y ρ}

/-- the trace of `P` on `[a,b]` -/
abbrev tr (P : ℝ → Space d) (a b : ℝ) : Set (Space d) := P '' Icc a b

theorem shl_subset_buf (z : Space d) {r : ℝ} (hr : 0 < r) : shl z r ⊆ buf z r := fun x hx =>
  ⟨fun i => (hx.1 i).trans_lt (by linarith), fun h => hx.2 fun i => (h i).trans_lt (by linarith)⟩

theorem self_subset_nb {ρ : ℝ} (hρ : 0 ≤ ρ) (A : Set (Space d)) : A ⊆ nb ρ A := fun x hx => ⟨x, hx, fun i => by simpa using hρ⟩

theorem nb_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') {A B : Set (Space d)} (hAB : A ⊆ B) : nb ρ A ⊆ nb ρ' B := fun _ ⟨y, hy, hx⟩ => ⟨y, hAB hy, fun i => (hx i).trans h⟩

theorem nb_nb (ρ ρ' : ℝ) (A : Set (Space d)) : nb ρ (nb ρ' A) ⊆ nb (ρ + ρ') A := by
  rintro x ⟨y, ⟨w, hw, hy⟩, hx⟩
  refine ⟨w, hw, fun i => ?_⟩
  have h1 := abs_add_le (x i - y i) (y i - w i)
  rw [sub_add_sub_cancel] at h1
  linarith [hx i, hy i]

theorem isOpen_buf (z : Space d) (r : ℝ) : IsOpen (buf z r) := (HigherDimLFPP.DGZ.isOpen_obox _ _).sdiff (isCompact_cbox _ _).isClosed

theorem isCompact_shl (z : Space d) (r : ℝ) : IsCompact (shl z r) := (isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

/-- Shells about one centre with ratio of the radii `≥ 3` have disjoint buffers. -/
theorem disjoint_buf (z : Space d) {r s : ℝ} (h : 3 * r ≤ s) : Disjoint (buf z r) (buf z s) :=
  disjoint_left.2 fun x h1 h2 => h2.2 fun i => (h1.1 i).le.trans (by linarith)

/-! ### Curves and arms -/

/-- `P : [a,b] → S` is an `F`-curve of finite length. (`F`-continuous; Euclidean continuity is not part of the definition, it holds for path metrics and for almost every realization of `D`.) -/
structure FinCurve (F : ExtMetric (Space d)) (S : Set (Space d)) (P : ℝ → Space d) (a b : ℝ) : Prop where
  curve : F.IsCurve P a b
  finite : F.len P a b ≠ ∞
  mapsTo : MapsTo P (Icc a b) S

/-- `P : [a,b] → ℝ^d` is an `F`-arm of `A_r(z)`: a curve of finite length in the closed shell from `|x-z| = r` to `|x-z| = 2r`. -/
structure IsArm (F : ExtMetric (Space d)) (z : Space d) (r : ℝ) (P : ℝ → Space d) (a b : ℝ) : Prop extends FinCurve F (shl z r) P a b where
  left : P a ∈ lsph z r
  right : P b ∈ lsph z (2 * r)

/-- `P : [a,b] → S` is a geodesic among the curves in `S`: its length is finite and is the distance of its ends in `S`. -/
structure IsGeod (F : ExtMetric (Space d)) (S : Set (Space d)) (P : ℝ → Space d) (a b : ℝ) : Prop extends FinCurve F S P a b where
  len_eq : F.len P a b = NonposCharge.intDist F S (P a) (P b)

/-- `P` on `[a,b]` has a `G`-partner: a `G`-curve of length `≤ ℓ`, with ends within `δ` of the ends of `P` (in the same order) and trace within `δ` of the trace of `P`. -/
def Partner (G : ExtMetric (Space d)) (P : ℝ → Space d) (a b δ : ℝ) (ℓ : ℝ≥0∞) : Prop :=
  ∃ (P' : ℝ → Space d) (a' b' : ℝ), G.IsCurve P' a' b' ∧ P' a' ∈ cbox (P a) δ ∧ P' b' ∈ cbox (P b) δ ∧ tr P' a' b' ⊆ nb δ (tr P a b) ∧ G.len P' a' b' ≤ ℓ

theorem Partner.mono {G : ExtMetric (Space d)} {P : ℝ → Space d} {a b δ δ' : ℝ} {ℓ ℓ' : ℝ≥0∞} (h : Partner G P a b δ ℓ) (hδ : δ ≤ δ') (hℓ : ℓ ≤ ℓ') : Partner G P a b δ' ℓ' := by
  obtain ⟨P', a', b', h1, h2, h3, h4, h5⟩ := h
  exact ⟨P', a', b', h1, fun i => (h2 i).trans hδ, fun i => (h3 i).trans hδ, h4.trans (nb_mono hδ Subset.rfl), h5.trans hℓ⟩

/-! ### The three properties of a shell -/

/-- **Contact**: two arms of `A_r(z)` are joined in the buffer at cost `≤ C` times the sum of their lengths. (If there is no arm it is true.) -/
def Contact (F : ExtMetric (Space d)) (z : Space d) (r C : ℝ) : Prop :=
  ∀ (P₁ : ℝ → Space d) (a₁ b₁ : ℝ) (P₂ : ℝ → Space d) (a₂ b₂ : ℝ), IsArm F z r P₁ a₁ b₁ → IsArm F z r P₂ a₂ b₂ →
    intSetDist F (buf z r) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂) ≤ ENNReal.ofReal C * (F.len P₁ a₁ b₁ + F.len P₂ a₂ b₂)

/-- **Mixed contact**: from a `G`-arm `A` a `G`-curve in the buffer leads to the `ρ`-neighbourhood of any `F`-arm `P`, at `G`-cost `≤ C(len_G A + κ len_F P)`; `κ = s_G/s_F` is the ratio of the units of `G` and `F` at `(z,r)`. -/
def MixedContact (F G : ExtMetric (Space d)) (κ : ℝ) (z : Space d) (r C ρ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm F z r P a b → IsArm G z r A a' b' →
    intSetDist G (buf z r) (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal C * (G.len A a' b' + ENNReal.ofReal κ * F.len P a b)

/-- **Local match**: every `F`-arm of length `≤ cap s_F` has a `G`-partner in the buffer with ends within `ηr` and `len_G P'/s_G ≤ (1+ζ) len_F P/s_F + ζ`. -/
def LocalMatch (F G : ExtMetric (Space d)) (sF sG : ℝ) (z : Space d) (r cap η ζ : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), IsArm F z r P a b → F.len P a b ≤ ENNReal.ofReal (cap * sF) →
    ∃ (P' : ℝ → Space d) (a' b' : ℝ), FinCurve G (buf z r) P' a' b' ∧ P' a' ∈ cbox (P a) (η * r) ∧ P' b' ∈ cbox (P b) (η * r) ∧
      G.len P' a' b' ≤ ENNReal.ofReal ((1 + ζ) * (sG / sF)) * F.len P a b + ENNReal.ofReal (ζ * sG)

variable {F G : ExtMetric (Space d)} {z : Space d} {r : ℝ}

theorem Contact.mono {C C' : ℝ} (h : Contact F z r C) (hC : C ≤ C') : Contact F z r C' := fun _ _ _ _ _ _ h₁ h₂ =>
  (h _ _ _ _ _ _ h₁ h₂).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

theorem intSetDist_mono_right (F : ExtMetric (Space d)) (U A : Set (Space d)) {B B' : Set (Space d)} (h : B ⊆ B') : intSetDist F U A B' ≤ intSetDist F U A B :=
  iInf₂_mono fun _ _ => biInf_mono h

theorem intSetDist_mono_left (F : ExtMetric (Space d)) (U B : Set (Space d)) {A A' : Set (Space d)} (h : A ⊆ A') : intSetDist F U A' B ≤ intSetDist F U A B :=
  biInf_mono h

theorem MixedContact.mono {κ C C' ρ ρ' : ℝ} (h : MixedContact F G κ z r C ρ) (hC : C ≤ C') (hρ : ρ ≤ ρ') : MixedContact F G κ z r C' ρ' := fun _ _ _ _ _ _ h₁ h₂ =>
  ((intSetDist_mono_right _ _ _ (nb_mono hρ Subset.rfl)).trans (h _ _ _ _ _ _ h₁ h₂)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

/-- Contact is mixed contact of a metric with itself, `κ = 1`, for every `ρ ≥ 0`. -/
theorem Contact.mixed {C ρ : ℝ} (h : Contact F z r C) (hρ : 0 ≤ ρ) : MixedContact F F 1 z r C ρ := fun _ _ _ _ _ _ h₁ h₂ => by
  rw [ENNReal.ofReal_one, one_mul]
  exact (intSetDist_mono_right _ _ _ (self_subset_nb hρ _)).trans (h _ _ _ _ _ _ h₂ h₁)

theorem LocalMatch.mono {sF sG cap cap' η η' ζ ζ' : ℝ} (hF : 0 < sF) (hG : 0 < sG) (hr : 0 ≤ r) (h : LocalMatch F G sF sG z r cap η ζ) (h1 : cap' ≤ cap) (h2 : η ≤ η') (h3 : ζ ≤ ζ') :
    LocalMatch F G sF sG z r cap' η' ζ' := fun P a b hP hl => by
  obtain ⟨P', a', b', hP', ha, hb, hlen⟩ := h P a b hP (hl.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  refine ⟨P', a', b', hP', fun i => (ha i).trans (by gcongr), fun i => (hb i).trans (by gcongr), hlen.trans ?_⟩
  gcongr

/-! ### Changes of coordinates and units -/

section Aff
variable {c ϱ : PosReal} {w : Space d} {s : ℝ}

private theorem cne (c : PosReal) : ENNReal.ofReal (c : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'

theorem affE_sub (x y : Space d) (i : Fin d) : |affE ϱ z x i - affE ϱ z y i| = ϱ * |x i - y i| := by
  rw [affE_coord, affE_coord, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos ϱ.2]

theorem affE_mem_cbox {x : Space d} {t : ℝ} : affE ϱ z x ∈ cbox (affE ϱ z w) (ϱ * t) ↔ x ∈ cbox w t :=
  forall_congr' fun i => by rw [affE_sub, mul_le_mul_iff_right₀ ϱ.2]

theorem affE_mem_obox {x : Space d} {t : ℝ} : affE ϱ z x ∈ obox (affE ϱ z w) (ϱ * t) ↔ x ∈ obox w t :=
  forall_congr' fun i => by rw [affE_sub, mul_lt_mul_iff_right₀ ϱ.2]

theorem affE_mem_lsph {x : Space d} {t : ℝ} : affE ϱ z x ∈ lsph (affE ϱ z w) (ϱ * t) ↔ x ∈ lsph w t :=
  and_congr affE_mem_cbox (not_congr affE_mem_obox)

theorem affE_mem_shl {x : Space d} : affE ϱ z x ∈ shl (affE ϱ z w) (ϱ * s) ↔ x ∈ shl w s := by
  rw [shl, shl, mul_left_comm]; exact and_congr affE_mem_cbox (not_congr affE_mem_obox)

theorem image_shl : affE ϱ z '' shl w s = shl (affE ϱ z w) (ϱ * s) := Set.ext fun y => by
  obtain ⟨x, rfl⟩ := (affE ϱ z).surjective y
  rw [(affE ϱ z).injective.mem_set_image, affE_mem_shl]

theorem image_buf : affE ϱ z '' buf w s = buf (affE ϱ z w) (ϱ * s) := Set.ext fun y => by
  obtain ⟨x, rfl⟩ := (affE ϱ z).surjective y
  rw [(affE ϱ z).injective.mem_set_image, buf, buf, mul_left_comm, mul_left_comm (3 / 4 : ℝ)]
  exact (and_congr affE_mem_obox (not_congr affE_mem_cbox)).symm

theorem image_nb {ρ : ℝ} {A : Set (Space d)} : affE ϱ z '' nb ρ A = nb (ϱ * ρ) (affE ϱ z '' A) := Set.ext fun y => by
  obtain ⟨x, rfl⟩ := (affE ϱ z).surjective y
  rw [(affE ϱ z).injective.mem_set_image]
  constructor
  · rintro ⟨u, hu, hx⟩; exact ⟨_, mem_image_of_mem _ hu, affE_mem_cbox.2 hx⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩; exact ⟨u, hu, affE_mem_cbox.1 hx⟩

theorem image_tr (P : ℝ → Space d) (a b : ℝ) : affE ϱ z '' tr P a b = tr (affE ϱ z ∘ P) a b := (image_comp _ _ _).symm

theorem intSetDist_aff (F : ExtMetric (Space d)) (S A B : Set (Space d)) :
    intSetDist (affMet c ϱ z F) S A B = ENNReal.ofReal c * intSetDist F (affE ϱ z '' S) (affE ϱ z '' A) (affE ϱ z '' B) := by
  simp only [intSetDist, iInf_image, affMet_intDist, ENNReal.mul_iInf_of_ne (cne c) ENNReal.ofReal_ne_top]

theorem isCurve_aff {P : ℝ → Space d} {a b : ℝ} : (affMet c ϱ z F).IsCurve P a b ↔ F.IsCurve (affE ϱ z ∘ P) a b := by
  refine ⟨fun h => ⟨h.1, ?_⟩, affMet_isCurve⟩
  let e : (affMet c ϱ z F).Space → F.Space := affE ϱ z
  have he : LipschitzWith ((c : ℝ)⁻¹).toNNReal e := fun x y => by
    have h1 : F (affE ϱ z x, affE ϱ z y) ≤ ENNReal.ofReal (c : ℝ)⁻¹ * (ENNReal.ofReal c * F (affE ϱ z x, affE ϱ z y)) := by
      rw [ENNReal.ofReal_inv_of_pos c.2, ENNReal.inv_mul_cancel_left (cne c) ENNReal.ofReal_ne_top]
    exact h1
  exact he.continuous.comp_continuousOn h.2

theorem finCurve_aff {S : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} : FinCurve (affMet c ϱ z F) S P a b ↔ FinCurve F (affE ϱ z '' S) (affE ϱ z ∘ P) a b := by
  have hl : (affMet c ϱ z F).len P a b ≠ ∞ ↔ F.len (affE ϱ z ∘ P) a b ≠ ∞ := by
    rw [affMet_len, ne_eq, ne_eq, ENNReal.mul_eq_top]; simp [cne c]
  exact ⟨fun h => ⟨isCurve_aff.1 h.1, hl.1 h.2, fun t ht => mem_image_of_mem _ (h.3 ht)⟩, fun h => ⟨isCurve_aff.2 h.1, hl.2 h.2, fun t ht => (affE ϱ z).injective.mem_set_image.1 (h.3 ht)⟩⟩

/-- Arms of `A_s(w)` for `c F(z+ϱ·,z+ϱ·)` are the arms of `A_{ϱs}(z+ϱw)` for `F`. -/
theorem isArm_aff {P : ℝ → Space d} {a b : ℝ} : IsArm (affMet c ϱ z F) w s P a b ↔ IsArm F (affE ϱ z w) (ϱ * s) (affE ϱ z ∘ P) a b := by
  have e : 2 * ((ϱ : ℝ) * s) = ϱ * (2 * s) := by ring
  constructor
  · intro h; exact ⟨image_shl (z := z) ▸ finCurve_aff.1 h.1, affE_mem_lsph.2 h.2, e ▸ affE_mem_lsph.2 h.3⟩
  · intro h; exact ⟨finCurve_aff.2 (image_shl (z := z) ▸ h.1), affE_mem_lsph.1 h.2, affE_mem_lsph.1 (e ▸ h.3)⟩

theorem symm_comp (P : ℝ → Space d) : affE ϱ z ∘ ((affE ϱ z).symm ∘ P) = P := funext fun _ => (affE ϱ z).apply_symm_apply _

private theorem all_curves {p : (ℝ → Space d) → Prop} : (∀ P, p (affE ϱ z ∘ P)) ↔ ∀ P, p P := ⟨fun h P => symm_comp (ϱ := ϱ) (z := z) P ▸ h _, fun h _ => h _⟩

private theorem ex_curves {p : (ℝ → Space d) → Prop} : (∃ P, p (affE ϱ z ∘ P)) ↔ ∃ P, p P := ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨P, h⟩ => ⟨_, (symm_comp (ϱ := ϱ) (z := z) P).symm ▸ h⟩⟩

/-- **Contact does not see the change of coordinates and the unit.** -/
theorem contact_aff {C : ℝ} : Contact (affMet c ϱ z F) w s C ↔ Contact F (affE ϱ z w) (ϱ * s) C := by
  unfold Contact
  refine Iff.trans ?_ (all_curves (ϱ := ϱ) (z := z))
  refine forall_congr' fun P₁ => forall_congr' fun a₁ => forall_congr' fun b₁ => ?_
  refine Iff.trans ?_ (all_curves (ϱ := ϱ) (z := z))
  refine forall_congr' fun P₂ => forall_congr' fun a₂ => forall_congr' fun b₂ => ?_
  rw [isArm_aff, isArm_aff, intSetDist_aff, image_buf, image_tr, image_tr, affMet_len, affMet_len, ← mul_add, mul_left_comm, ENNReal.mul_le_mul_iff_right (cne c) ENNReal.ofReal_ne_top]

/-- **Mixed contact in other coordinates and units**: the ratio `κ` is multiplied by `c'/c`. -/
theorem mixedContact_aff {c' : PosReal} {κ C ρ : ℝ} : MixedContact (affMet c ϱ z F) (affMet c' ϱ z G) (c' / c * κ) w s C ρ ↔ MixedContact F G κ (affE ϱ z w) (ϱ * s) C (ϱ * ρ) := by
  have hk : ENNReal.ofReal (c' / c * κ) * ENNReal.ofReal c = ENNReal.ofReal c' * ENNReal.ofReal κ := by
    have h1 : (0 : ℝ) < c := c.2
    rw [← ENNReal.ofReal_mul' h1.le, ← ENNReal.ofReal_mul c'.2.le]; congr 1; field_simp
  unfold MixedContact
  refine Iff.trans ?_ (all_curves (ϱ := ϱ) (z := z))
  refine forall_congr' fun P₁ => forall_congr' fun a₁ => forall_congr' fun b₁ => ?_
  refine Iff.trans ?_ (all_curves (ϱ := ϱ) (z := z))
  refine forall_congr' fun P₂ => forall_congr' fun a₂ => forall_congr' fun b₂ => ?_
  rw [isArm_aff, isArm_aff, intSetDist_aff, image_buf, image_nb, image_tr, image_tr, affMet_len, affMet_len, ← mul_assoc _ _ (F.len _ _ _), hk, mul_assoc, ← mul_add, mul_left_comm,
    ENNReal.mul_le_mul_iff_right (cne c') ENNReal.ofReal_ne_top]

/-- **Local match in other coordinates and units**: the units are multiplied by the factors `c`, `c'` of the metrics. -/
theorem localMatch_aff {c' : PosReal} {sF sG cap η ζ : ℝ} (hF : 0 < sF) : LocalMatch (affMet c ϱ z F) (affMet c' ϱ z G) (c * sF) (c' * sG) w s cap η ζ ↔ LocalMatch F G sF sG (affE ϱ z w) (ϱ * s) cap η ζ := by
  have hc : (0 : ℝ) < c := c.2
  have hc' : (0 : ℝ) < c' := c'.2
  unfold LocalMatch
  refine Iff.trans ?_ (all_curves (ϱ := ϱ) (z := z))
  refine forall_congr' fun P => forall_congr' fun a => forall_congr' fun b => ?_
  have h1 : ENNReal.ofReal (cap * (c * sF)) = ENNReal.ofReal c * ENNReal.ofReal (cap * sF) := by rw [← ENNReal.ofReal_mul hc.le]; congr 1; ring
  rw [isArm_aff, affMet_len, h1, ENNReal.mul_le_mul_iff_right (cne c) ENNReal.ofReal_ne_top]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  refine Iff.trans ?_ (ex_curves (ϱ := ϱ) (z := z))
  refine exists_congr fun P' => exists_congr fun a' => exists_congr fun b' => ?_
  have h2 : ENNReal.ofReal ((1 + ζ) * (c' * sG / (c * sF))) * (ENNReal.ofReal c * F.len (affE ϱ z ∘ P) a b) = ENNReal.ofReal c' * (ENNReal.ofReal ((1 + ζ) * (sG / sF)) * F.len (affE ϱ z ∘ P) a b) := by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul' hc.le, ← ENNReal.ofReal_mul hc'.le]; congr 2; field_simp
  have h3 : ENNReal.ofReal (ζ * (c' * sG)) = ENNReal.ofReal c' * ENNReal.ofReal (ζ * sG) := by rw [← ENNReal.ofReal_mul hc'.le]; congr 1; ring
  have h4 : η * ((ϱ : ℝ) * s) = ϱ * (η * s) := by ring
  rw [finCurve_aff, image_buf, affMet_len, h2, h3, ← mul_add, ENNReal.mul_le_mul_iff_right (cne c') ENNReal.ofReal_ne_top, h4]
  simp only [Function.comp_apply, affE_mem_cbox]

theorem affE_one : affE (1 : PosReal) (0 : Space d) = Equiv.refl _ := Equiv.ext fun x => by simp [affE_apply]

/-- `Contact` for a multiple of the metric. -/
theorem contact_smul {C : ℝ} : Contact (smulMet c F) w s C ↔ Contact F w s C := by
  rw [smulMet, contact_aff, affE_one]; simp

/-- **SELF, deterministic part**: if `F(z+ϱx, z+ϱy) = σ E(x,y)`, the shell `A_{ϱs}(z+ϱw)` has contact for `F` iff `A_s(w)` has it for `E`. -/
theorem contact_of_zoom {E : ExtMetric (Space d)} {σ : PosReal} (h : affMet 1 ϱ z F = smulMet σ E) {C : ℝ} : Contact F (affE ϱ z w) (ϱ * s) C ↔ Contact E w s C := by
  rw [← contact_aff (c := 1), h, contact_smul]

theorem mixedContact_of_zoom {E E' : ExtMetric (Space d)} {σ σ' : PosReal} (h : affMet 1 ϱ z F = smulMet σ E) (h' : affMet 1 ϱ z G = smulMet σ' E') {κ C ρ : ℝ} :
    MixedContact F G (σ' / σ * κ) (affE ϱ z w) (ϱ * s) C (ϱ * ρ) ↔ MixedContact E E' κ w s C ρ := by
  have h1 := mixedContact_aff (c := 1) (c' := 1) (ϱ := ϱ) (z := z) (w := w) (s := s) (F := F) (G := G) (κ := σ' / σ * κ) (C := C) (ρ := ρ)
  rw [← h1, h, h', smulMet, smulMet]
  have h2 := mixedContact_aff (c := σ) (c' := σ') (ϱ := 1) (z := 0) (w := w) (s := s) (F := E) (G := E') (κ := κ) (C := C) (ρ := ρ)
  rw [affE_one] at h2
  simpa using h2

theorem localMatch_of_zoom {E E' : ExtMetric (Space d)} {σ σ' : PosReal} (h : affMet 1 ϱ z F = smulMet σ E) (h' : affMet 1 ϱ z G = smulMet σ' E') {cap η ζ : ℝ} :
    LocalMatch F G σ σ' (affE ϱ z w) (ϱ * s) cap η ζ ↔ LocalMatch E E' 1 1 w s cap η ζ := by
  have h1 := localMatch_aff (c := 1) (c' := 1) (ϱ := ϱ) (z := z) (w := w) (s := s) (F := F) (G := G) (sF := σ) (sG := σ') (cap := cap) (η := η) (ζ := ζ) σ.2
  rw [← h1, h, h', smulMet, smulMet]
  have h2 := localMatch_aff (c := σ) (c' := σ') (ϱ := 1) (z := 0) (w := w) (s := s) (F := E) (G := E') (sF := 1) (sG := 1) (cap := cap) (η := η) (ζ := ζ) one_pos
  rw [affE_one] at h2
  simpa using h2

end Aff
end AlmostSureLFPP.Skel
