import AlmostSureLFPP.SkelJ1
import NonposCharge.Proofs.S11BindBasic

/-!
# Step B8, part 1: geodesics, and the tests at one level in the units of the metrics

* `geod_sub`: a part of a geodesic is a geodesic. `exists_par`: the parametrization of a geodesic by length.
* `root_lower`, `root_join`, `junc_at`, `match_at`: what `RootOK`, `JuncOK`, `LocalMatch` for the metrics in the coordinates and units of a level say about the metrics themselves.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (intDist_triangle isCurve_sub len_mono)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Con
variable {d : ℕ}

/-! ### Geodesics -/

theorem geod_sub {F : ExtMetric (Space d)} {S : Set (Space d)} {P : ℝ → Space d} {a b s t : ℝ} (h : IsGeod F S P a b) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) : IsGeod F S P s t := by
  have m : ∀ {u w}, a ≤ u → w ≤ b → MapsTo P (Icc u w) S := fun hu hw => h.mapsTo.mono_left (Icc_subset_Icc hu hw)
  have f : ∀ {u w}, a ≤ u → w ≤ b → F.len P u w ≠ ∞ := fun hu hw => ne_top_of_le_ne_top h.finite (len_mono F P hu hw)
  refine ⟨⟨isCurve_sub h.curve h1 h2 h3, f h1 h3, m h1 h3⟩, le_antisymm ?_ (Proofs.intDist_le_len (isCurve_sub h.curve h1 h2 h3) (m h1 h3))⟩
  have e1 := F.len_add P h1 (h2.trans h3)
  have e2 := F.len_add P h2 h3
  have h4 : F.len P a s + (F.len P s t + F.len P t b) ≤ F.len P a s + (NonposCharge.intDist F S (P s) (P t) + F.len P t b) := by
    rw [e2, e1, h.len_eq]
    refine (intDist_triangle F S _ (P s) _).trans (add_le_add (Proofs.intDist_le_len (isCurve_sub h.curve le_rfl h1 (h2.trans h3)) (m le_rfl (h2.trans h3))) ?_)
    exact (intDist_triangle F S _ (P t) _).trans (add_le_add le_rfl (Proofs.intDist_le_len (isCurve_sub h.curve (h1.trans h2) h3 le_rfl) (m (h1.trans h2) le_rfl)))
  exact (ENNReal.add_le_add_iff_right (f (h1.trans h2) le_rfl)).1 ((ENNReal.add_le_add_iff_left (f le_rfl (h2.trans h3))).1 h4)

/-- The parametrization of a geodesic by length. -/
theorem exists_par {F : ExtMetric (Space d)} {S : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (h : IsGeod F S P a b) :
    ∃ (Q : ℝ → Space d) (L : ℝ), 0 ≤ L ∧ ENNReal.ofReal L = F.len P a b ∧ IsGeod F S Q 0 L ∧ LenPar F Q L ∧ Q 0 = P a ∧ Q L = P b ∧ tr Q 0 L = tr P a b := by
  obtain ⟨Q, σ, hQ, hm, hi, he, hu⟩ := exists_length_param F h.curve h.finite
  set L := (F.len P a b).toReal with hL
  have hab := h.curve.1
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have ha : σ a = 0 := by
    obtain ⟨t, ht, e⟩ := hi.ge (left_mem_Icc.2 hL0)
    exact le_antisymm (e ▸ hm (left_mem_Icc.2 hab) ht ht.1) (hi.le (mem_image_of_mem σ (left_mem_Icc.2 hab))).1
  have hb : σ b = L := by
    obtain ⟨t, ht, e⟩ := hi.ge (right_mem_Icc.2 hL0)
    exact le_antisymm (hi.le (mem_image_of_mem σ (right_mem_Icc.2 hab))).2 (e.symm.le.trans (hm ht (right_mem_Icc.2 hab) ht.2))
  have htr : tr Q 0 L = tr P a b := by rw [tr, ← hi, ← image_comp]; exact (image_congr he).symm
  have e0 : Q 0 = P a := by rw [he (left_mem_Icc.2 hab), Function.comp_apply, ha]
  have e1 : Q L = P b := by rw [he (right_mem_Icc.2 hab), Function.comp_apply, hb]
  have e2 : ENNReal.ofReal L = F.len P a b := ENNReal.ofReal_toReal h.finite
  have e3 : F.len Q 0 L = F.len P a b := by rw [hu 0 L le_rfl hL0 le_rfl, sub_zero, e2]
  refine ⟨Q, L, hL0, e2, ⟨⟨hQ, e3 ▸ h.finite, mapsTo_iff_image_subset.2 (htr.le.trans (mapsTo_iff_image_subset.1 h.mapsTo))⟩, ?_⟩, fun s t => hu s t, e0, e1, htr⟩
  rw [e3, e0, e1, h.len_eq]

theorem partner_of_par {G : ExtMetric (Space d)} {P Q : ℝ → Space d} {a b L δ : ℝ} {ℓ : ℝ≥0∞} (h : Partner G Q 0 L δ ℓ) (e0 : Q 0 = P a) (e1 : Q L = P b) (e : tr Q 0 L = tr P a b) : Partner G P a b δ ℓ := by
  obtain ⟨P', a', b', h1, h2, h3, h4, h5⟩ := h
  exact ⟨P', a', b', h1, e0 ▸ h2, e1 ▸ h3, e ▸ h4, h5⟩

theorem GeoPart.mono {F G : ExtMetric (Space d)} {R M C C' δ δ' : ℝ} (h : GeoPart F G R M C δ) (hC : C ≤ C') (hδ : δ ≤ δ') : GeoPart F G R M C' δ' :=
  fun P a b h1 h2 h3 => (h P a b h1 h2 h3).mono hδ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

/-! ### Tests in the units of a level -/

theorem affE_zero (r : PosReal) (z : Space d) : affE r z 0 = z := by simp [affE_apply]

theorem inv_cancel (s : PosReal) (x : ℝ≥0∞) : ENNReal.ofReal (s : ℝ) * (ENNReal.ofReal ((s⁻¹ : PosReal) : ℝ) * x) = x := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul s.2.le, show (s : ℝ) * ((s⁻¹ : PosReal) : ℝ) = 1 from mul_inv_cancel₀ s.2.ne', ENNReal.ofReal_one, one_mul]

variable {F G : ExtMetric (Space d)} {z : Space d} {r s sF sG : PosReal}

theorem isArm_unit {t : ℝ} {Q : ℝ → Space d} {a b : ℝ} : IsArm (affMet s⁻¹ r z F) 0 t ((affE r z).symm ∘ Q) a b ↔ IsArm F z (r * t) Q a b := by
  rw [isArm_aff, symm_comp, affE_zero]

theorem len_unit (Q : ℝ → Space d) (a b : ℝ) : F.len Q a b = ENNReal.ofReal (s : ℝ) * (affMet s⁻¹ r z F).len ((affE r z).symm ∘ Q) a b := by
  rw [affMet_len, symm_comp, inv_cancel]

theorem root_lower {H τ : ℝ} (h : RootOK (affMet s⁻¹ r z F) H τ) (Q : ℝ → Space d) (a b : ℝ) (hQ : IsArm F z r Q a b) : ENNReal.ofReal (H⁻¹ * s) ≤ F.len Q a b := by
  have h1 := h.1 _ a b (isArm_unit.2 (by rwa [mul_one]))
  rw [len_unit (s := s) (r := r) (z := z), mul_comm H⁻¹, ENNReal.ofReal_mul s.2.le]
  exact mul_le_mul_right h1 _

theorem root_join {H τ : ℝ} (h : RootOK (affMet s⁻¹ r z F) H τ) (Q : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ) (hQ : IsArm F z (32 * r) Q a b) (hA : IsArm F z (32 * r) A a' b') :
    intSetDist F (buf z (32 * r)) (tr A a' b') (tr Q a b) ≤ ENNReal.ofReal (H * s) + ENNReal.ofReal τ * (F.len A a' b' + F.len Q a b) := by
  rw [mul_comm (32 : ℝ)] at hQ hA ⊢
  have h1 := h.2 _ a b _ a' b' (isArm_unit.2 hQ) (isArm_unit.2 hA)
  rw [intSetDist_aff, image_buf, affE_zero, image_tr, image_tr, symm_comp, symm_comp] at h1
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal (s : ℝ))
  rw [inv_cancel] at h2
  refine h2.trans (le_of_eq ?_)
  rw [len_unit (s := s) (r := r) (z := z) A, len_unit (s := s) (r := r) (z := z) Q, mul_comm H, ENNReal.ofReal_mul s.2.le]
  ring

theorem junc_at {η C : ℝ} {N : ℕ} (h : JuncOK (affMet s⁻¹ r z G) η C N) : ∀ x ∈ shl z r, ∃ (w : Fin N → Space d) (ρ : Fin N → ℝ),
    (∀ i, 3 * η * r ≤ ρ i ∧ x ∈ cbox (w i) (ρ i / 10) ∧ buf (w i) (ρ i) ⊆ cbox x (r / 40) ∧ Contact G (w i) (ρ i) C) ∧ Pairwise fun i k => Disjoint (buf (w i) (ρ i)) (buf (w k) (ρ k)) := by
  have hr : (0 : ℝ) < r := r.2
  intro x hx
  obtain ⟨x, rfl⟩ := (affE r z).surjective x
  have hx' : x ∈ shl (0 : Space d) 1 := by rw [← affE_mem_shl (ϱ := r) (z := z), affE_zero, mul_one]; exact hx
  obtain ⟨w, ρ, h1, h2, -⟩ := h x hx'
  refine ⟨fun i => affE r z (w i), fun i => r * ρ i, fun i => ⟨?_, ?_, ?_, contact_aff.1 (h1 i).2.2.2⟩, fun i k hik => ?_⟩
  · have := mul_le_mul_of_nonneg_left (h1 i).1 hr.le
    linarith
  · rw [mul_div_assoc]; exact affE_mem_cbox.2 (h1 i).2.1
  · rw [← image_buf]
    rintro _ ⟨y, hy, rfl⟩
    rw [show (r : ℝ) / 40 = r * (1 / 40) by ring]
    exact affE_mem_cbox.2 ((h1 i).2.2.1 hy)
  · change Disjoint (buf (affE r z (w i)) (r * ρ i)) (buf (affE r z (w k)) (r * ρ k))
    rw [← image_buf, ← image_buf]
    exact (disjoint_image_iff (affE r z).injective).2 (h2 hik)

theorem match_at {cap η ζ : ℝ} (h : LocalMatch (affMet sF⁻¹ r z F) (affMet sG⁻¹ r z G) 1 1 0 1 cap η ζ) : LocalMatch F G sF sG z r cap η ζ := by
  have e : ∀ s : PosReal, ((s⁻¹ : PosReal) : ℝ) * s = 1 := fun s => inv_mul_cancel₀ s.2.ne'
  have h1 := localMatch_aff (c := sF⁻¹) (c' := sG⁻¹) (ϱ := r) (z := z) (w := 0) (s := 1) (F := F) (G := G) (sF := sF) (sG := sG) (cap := cap) (η := η) (ζ := ζ) sF.2
  rw [e, e, affE_zero, mul_one] at h1
  exact h1.1 h

end AlmostSureLFPP.Con
