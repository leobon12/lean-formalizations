import StrongConfluence.TktLocal
import StrongConfluence.NrmCubes
import NonposCharge.Proofs.S11MarA

/-!
# Toolkit: crossings and successful shells

General sets first (`IsCrossing`, `Succ` of `TktDefs`), then the shells `z + r·A(a,b)` of `NrmCubes`:

| notion | Lean |
|---|---|
| crossing of `Σ = z + r·A(a,b)`, from the inner to the outer boundary | `ShCrossing D z r a b P u v` |
| `Cross(Σ)` | `shCross D z r a b` |
| `Succ(Σ,C)` | `ShSucc D z r a b C` |
| `D(z + r·)`, `c D` | `affMet c r z D`, `smulMet c D` (library `NonposCharge`) |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace StrongConfluence.Tkt
variable {d : ℕ} {D : ExtMetric (Space d)} {S T U A B : Set (Space d)} {P : ℝ → Space d} {u v a b C : ℝ} {z : Space d}

/-! ### General shells -/

theorem image_reflect (P : ℝ → Space d) (a b : ℝ) : (fun t => P (a + b - t)) '' Icc a b = P '' Icc a b := by
  have h : (fun t => a + b - t) '' Icc a b = Icc a b := by rw [image_const_sub_Icc]; congr 1 <;> ring
  rw [show (fun t => P (a + b - t)) = P ∘ fun t => a + b - t from rfl, image_comp, h]

/-- The crossing run backwards. Same image, same length (`image_reflect`, `ExtMetric.len_reverse`). -/
theorem IsCrossing.reverse (h : IsCrossing D S A B P a b) : IsCrossing D S B A (fun t => P (a + b - t)) a b := by
  have hm : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨h.curve.1, h.curve.2.comp (by fun_prop) hm⟩, by rw [D.len_reverse P h.curve.1]; exact h.finite, h.mapsTo.comp hm, ?_, ?_⟩
  · simpa using h.right
  · simpa using h.left

theorem IsArc.isCrossing {L : ℝ} (h : IsArc D S P L) (hA : P 0 ∈ A) (hB : P L ∈ B) : IsCrossing D S A B P 0 L :=
  ⟨h.isCurve, by rw [h.len]; exact ENNReal.ofReal_ne_top, h.mapsTo, hA, hB⟩

theorem IsCrossing.cross_le (h : IsCrossing D S A B P a b) : cross D S A B ≤ D.len P a b :=
  (iInf₂_le _ h.left).trans ((iInf₂_le _ h.right).trans (intDist_le_len h.curve h.mapsTo))

theorem Succ.mono {C' : ℝ} (h : Succ D U S A B C) (hC : C ≤ C') : Succ D U S A B C' := fun P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂ =>
  (h P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

theorem Succ.symm (h : Succ D U S A B C) : Succ D U S B A C := fun P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂ => by
  have h3 := h _ a₁ b₁ _ a₂ b₂ h₁.reverse h₂.reverse
  rwa [image_reflect, image_reflect, D.len_reverse _ h₁.curve.1, D.len_reverse _ h₂.curve.1] at h3

/-- The direction of the two crossings does not matter. -/
theorem Succ.le (h : Succ D U S A B C) {P₁ P₂ : ℝ → Space d} {a₁ b₁ a₂ b₂ : ℝ} (h₁ : IsCrossing D S A B P₁ a₁ b₁ ∨ IsCrossing D S B A P₁ a₁ b₁)
    (h₂ : IsCrossing D S A B P₂ a₂ b₂ ∨ IsCrossing D S B A P₂ a₂ b₂) :
    intSetDist D U (P₁ '' Icc a₁ b₁ ∩ U) (P₂ '' Icc a₂ b₂ ∩ U) ≤ ENNReal.ofReal (C / 2) * (D.len P₁ a₁ b₁ + D.len P₂ a₂ b₂) := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact h _ _ _ _ _ _ h₁ h₂
  · have h3 := h _ _ _ _ _ _ h₁ h₂.reverse; rwa [image_reflect, D.len_reverse _ h₂.curve.1] at h3
  · have h3 := h _ _ _ _ _ _ h₁.reverse h₂; rwa [image_reflect, D.len_reverse _ h₁.curve.1] at h3
  · exact h.symm _ _ _ _ _ _ h₁ h₂

/-- **Use of success**: a connecting arc in the open shell, from a point of `P₁` to a point of `P₂`, of length below any `K(ℓ(P₁)+ℓ(P₂))`, `K > C/2`, if crossings have positive cost. -/
theorem Succ.exists_arc (h : Succ D U S A B C) (hpos : 0 < cross D S A B) {K : ℝ} (hK0 : 0 < K) (hK : C / 2 < K) {P₁ P₂ : ℝ → Space d} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsCrossing D S A B P₁ a₁ b₁ ∨ IsCrossing D S B A P₁ a₁ b₁) (h₂ : IsCrossing D S A B P₂ a₂ b₂ ∨ IsCrossing D S B A P₂ a₂ b₂) :
    ∃ (Q : ℝ → Space d) (L : ℝ), IsArc D U Q L ∧ (∃ t ∈ Icc a₁ b₁, P₁ t = Q 0) ∧ (∃ t ∈ Icc a₂ b₂, P₂ t = Q L) ∧
      ENNReal.ofReal L < ENNReal.ofReal K * (D.len P₁ a₁ b₁ + D.len P₂ a₂ b₂) := by
  have hf₁ : D.len P₁ a₁ b₁ ≠ ∞ := h₁.elim (·.finite) (·.finite)
  have hf₂ : D.len P₂ a₂ b₂ ≠ ∞ := h₂.elim (·.finite) (·.finite)
  have hp : 0 < D.len P₁ a₁ b₁ := hpos.trans_le (h₁.elim (·.cross_le) fun h => (intSetDist_comm A B).le.trans h.cross_le)
  have hlt : ENNReal.ofReal (C / 2) * (D.len P₁ a₁ b₁ + D.len P₂ a₂ b₂) < ENNReal.ofReal K * (D.len P₁ a₁ b₁ + D.len P₂ a₂ b₂) :=
    ENNReal.mul_lt_mul_left (hp.trans_le le_self_add).ne' (ENNReal.add_ne_top.2 ⟨hf₁, hf₂⟩) ((ENNReal.ofReal_lt_ofReal_iff hK0).2 hK)
  obtain ⟨Q, L, hQ, h0, h1, hL⟩ := exists_arc_set_lt ((h.le h₁ h₂).trans_lt hlt)
  exact ⟨Q, L, hQ, h0.1, h1.1, hL⟩

/-- Crossings of `S` for `D^{[T]}`, `S ⊆ T`, are those for `D`. -/
theorem isCrossing_inMet_iff (hST : S ⊆ T) : IsCrossing (inMet D T) S A B P a b ↔ IsCrossing D S A B P a b := by
  constructor
  · intro h
    have hc := isCurve_of_inMet h.curve
    exact ⟨hc, by rw [← len_inMet hc (h.mapsTo.mono_right hST)]; exact h.finite, h.mapsTo, h.left, h.right⟩
  · intro h
    have hm := h.mapsTo.mono_right hST
    exact ⟨isCurve_inMet h.curve h.finite hm, by rw [len_inMet h.curve hm]; exact h.finite, h.mapsTo, h.left, h.right⟩

/-- **Success depends only on the internal metric** of any set `T` which contains the closed shell. -/
theorem succ_inMet_iff (hST : S ⊆ T) (hUT : U ⊆ T) : Succ (inMet D T) U S A B C ↔ Succ D U S A B C := by
  simp only [Succ, isCrossing_inMet_iff hST, intSetDist_inMet hUT]
  refine forall_congr' fun P₁ => forall_congr' fun a₁ => forall_congr' fun b₁ => forall_congr' fun P₂ => forall_congr' fun a₂ => forall_congr' fun b₂ =>
    forall_congr' fun h₁ => forall_congr' fun h₂ => ?_
  rw [len_inMet h₁.curve (h₁.mapsTo.mono_right hST), len_inMet h₂.curve (h₂.mapsTo.mono_right hST)]

/-! ### Change of coordinates and constants -/

variable {c r : PosReal}

theorem isCrossing_affMet_iff : IsCrossing (affMet c r z D) S A B P a b ↔ IsCrossing D (affE r z '' S) (affE r z '' A) (affE r z '' B) (affE r z ∘ P) a b := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  have hm : ∀ {X : Set (Space d)} {x : Space d}, affE r z x ∈ affE r z '' X ↔ x ∈ X := (affE r z).injective.mem_set_image
  have hl : (affMet c r z D).len P a b ≠ ∞ ↔ D.len (affE r z ∘ P) a b ≠ ∞ := by
    rw [affMet_len, ne_eq, ne_eq, ENNReal.mul_eq_top]; simp [hc]
  constructor
  · intro h; exact ⟨isCurve_of_affMet h.curve, hl.1 h.finite, fun t ht => hm.2 (h.mapsTo ht), hm.2 h.left, hm.2 h.right⟩
  · intro h; exact ⟨affMet_isCurve h.curve, hl.2 h.finite, fun t ht => hm.1 (h.mapsTo ht), hm.1 h.left, hm.1 h.right⟩

theorem intSetDist_affMet (S A B : Set (Space d)) :
    intSetDist (affMet c r z D) S A B = ENNReal.ofReal c * intSetDist D (affE r z '' S) (affE r z '' A) (affE r z '' B) := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  simp only [intSetDist, iInf_image, affMet_intDist, ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]

theorem succ_affMet_iff : Succ (affMet c r z D) U S A B C ↔ Succ D (affE r z '' U) (affE r z '' S) (affE r z '' A) (affE r z '' B) C := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  have himg : ∀ (P : ℝ → Space d) (a b : ℝ), affE r z '' (P '' Icc a b ∩ U) = (affE r z ∘ P) '' Icc a b ∩ affE r z '' U := fun P a b => by
    rw [image_inter (affE r z).injective, image_comp]
  have key : ∀ (P₁ : ℝ → Space d) (a₁ b₁ : ℝ) (P₂ : ℝ → Space d) (a₂ b₂ : ℝ),
      (intSetDist (affMet c r z D) U (P₁ '' Icc a₁ b₁ ∩ U) (P₂ '' Icc a₂ b₂ ∩ U) ≤ ENNReal.ofReal (C / 2) * ((affMet c r z D).len P₁ a₁ b₁ + (affMet c r z D).len P₂ a₂ b₂) ↔
      intSetDist D (affE r z '' U) ((affE r z ∘ P₁) '' Icc a₁ b₁ ∩ affE r z '' U) ((affE r z ∘ P₂) '' Icc a₂ b₂ ∩ affE r z '' U) ≤
        ENNReal.ofReal (C / 2) * (D.len (affE r z ∘ P₁) a₁ b₁ + D.len (affE r z ∘ P₂) a₂ b₂)) := fun P₁ a₁ b₁ P₂ a₂ b₂ => by
    rw [intSetDist_affMet, himg, himg, affMet_len, affMet_len, ← mul_add, mul_left_comm, ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top]
  constructor
  · intro h Q₁ a₁ b₁ Q₂ a₂ b₂ h₁ h₂
    have e : ∀ Q : ℝ → Space d, affE r z ∘ ((affE r z).symm ∘ Q) = Q := fun Q => funext fun t => (affE r z).apply_symm_apply _
    have h3 := (key ((affE r z).symm ∘ Q₁) a₁ b₁ ((affE r z).symm ∘ Q₂) a₂ b₂).1
      (h _ _ _ _ _ _ (isCrossing_affMet_iff.2 (by rwa [e])) (isCrossing_affMet_iff.2 (by rwa [e])))
    rwa [e, e] at h3
  · intro h P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
    exact (key _ _ _ _ _ _).2 (h _ _ _ _ _ _ (isCrossing_affMet_iff.1 h₁) (isCrossing_affMet_iff.1 h₂))

theorem affE_one_zero : affE (1 : PosReal) (0 : Space d) = Equiv.refl _ := Equiv.ext fun x => by simp [affE_apply]

/-- `Succ` does not change under multiplication of `D` by a constant. -/
theorem succ_smulMet_iff : Succ (smulMet c D) U S A B C ↔ Succ D U S A B C := by
  rw [smulMet, succ_affMet_iff, affE_one_zero]; simp

theorem intSetDist_smulMet (S A B : Set (Space d)) : intSetDist (smulMet c D) S A B = ENNReal.ofReal c * intSetDist D S A B := by
  rw [smulMet, intSetDist_affMet, affE_one_zero]; simp

/-! ### The shells `z + r·A(a,b)` -/

/-- A crossing of `z + r·A(a,b)`, from the inner to the outer boundary, on the time interval `[u,v]`. -/
abbrev ShCrossing (D : ExtMetric (Space d)) (z : Space d) (r a b : ℝ) (P : ℝ → Space d) (u v : ℝ) : Prop :=
  IsCrossing D (Nrm.cshl z r a b) (lsph z (r * a)) (lsph z (r * b)) P u v

/-- `Cross(z + r·A(a,b))` -/
abbrev shCross (D : ExtMetric (Space d)) (z : Space d) (r a b : ℝ) : ℝ≥0∞ := cross D (Nrm.cshl z r a b) (lsph z (r * a)) (lsph z (r * b))

/-- `Succ(z + r·A(a,b), C)` -/
abbrev ShSucc (D : ExtMetric (Space d)) (z : Space d) (r a b C : ℝ) : Prop := Succ D (Nrm.shl z r a b) (Nrm.cshl z r a b) (lsph z (r * a)) (lsph z (r * b)) C

/-- The exit cost for a shell: `Cross(Σ) > 0`. -/
theorem shCross_pos (hD : Reg D) (z : Space d) {r a b : ℝ} (hr : 0 < r) (hab : a < b) : 0 < shCross D z r a b := by
  refine intSetDist_pos hD (Nrm.isCompact_cshl z r a a) (Nrm.isClosed_cshl z r b b) (disjoint_left.2 fun x h1 h2 => ?_)
  exact h2.2 (Nrm.cbox_subset_obox z (mul_lt_mul_of_pos_left hab hr) h1.1)

theorem cont_supD (z : Space d) : Continuous (supD z) := continuous_norm.comp (by fun_prop)

/-- Two levels of a continuous function: a last visit to the lower one before the first visit to the upper one. -/
theorem exists_level_piece {f : ℝ → ℝ} {p q : ℝ} (huv : u ≤ v) (hf : ContinuousOn f (Icc u v)) (h0 : f u ≤ p) (hpq : p < q) (h1 : q ≤ f v) :
    ∃ s t, u ≤ s ∧ s ≤ t ∧ t ≤ v ∧ f s = p ∧ f t = q ∧ ∀ x ∈ Icc s t, p ≤ f x ∧ f x ≤ q := by
  obtain ⟨t, ht, htq, hmin⟩ := exists_first_hit hf (isClosed_singleton (x := q)) (by
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc huv hf ⟨h0.trans hpq.le, h1⟩; exact ⟨t, ht, h⟩)
  have hft : f t = q := htq
  have hsub : Icc u t ⊆ Icc u v := Icc_subset_Icc le_rfl ht.2
  obtain ⟨s₀, hs₀, hs₀p⟩ := intermediate_value_Icc ht.1 (hf.mono hsub) ⟨h0, by rw [hft]; exact hpq.le⟩
  have hcl : IsCompact (Icc u t ∩ f ⁻¹' {p}) := isCompact_Icc.of_isClosed_subset ((hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, ⟨hs, hsp⟩, hmax⟩ := hcl.exists_isGreatest ⟨s₀, hs₀, hs₀p⟩
  refine ⟨s, t, hs.1, hs.2, ht.2, hsp, hft, fun x hx => ⟨?_, ?_⟩⟩
  · by_contra hlt
    obtain ⟨y, hy, hyp⟩ := intermediate_value_Icc hx.2 (hf.mono (Icc_subset_Icc (hs.1.trans hx.1) ht.2)) ⟨(not_le.1 hlt).le, by rw [hft]; exact hpq.le⟩
    have h2 : y ≤ s := hmax ⟨⟨(hs.1.trans hx.1).trans hy.1, hy.2⟩, hyp⟩
    have h3 : x = s := le_antisymm (hy.1.trans h2) hx.1
    exact hlt (by rw [h3]; exact (show f s = p from hsp).ge)
  · by_contra hlt
    obtain ⟨y, hy, hyq⟩ := intermediate_value_Icc (hs.1.trans hx.1) (hf.mono (Icc_subset_Icc le_rfl (hx.2.trans ht.2))) ⟨h0.trans hpq.le, (not_le.1 hlt).le⟩
    have h2 : t ≤ y := by
      by_contra h3; exact hmin y ⟨hy.1, not_le.1 h3⟩ hyq
    have h3 : x = t := le_antisymm hx.2 (h2.trans hy.2)
    exact hlt (by rw [h3, hft])

/-- **Every path traversing the shell has such a subpath**: from inside the inner closed cube to outside the outer open cube. -/
theorem exists_shCrossing (hD : Reg D) (hP : D.IsCurve P u v) (hL : D.len P u v ≠ ∞) {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hab : a < b)
    (h0 : P u ∈ cbox z (r * a)) (h1 : P v ∉ obox z (r * b)) : ∃ s t, u ≤ s ∧ s ≤ t ∧ t ≤ v ∧ ShCrossing D z r a b P s t := by
  have hb := ha.trans hab
  have hc : ContinuousOn (fun t => supD z (P t)) (Icc u v) := (cont_supD z).comp_continuousOn (isCurve_continuousOn hD hP)
  obtain ⟨s, t, hs, hst, ht, hsa, htb, hm⟩ := exists_level_piece hP.1 hc ((supD_le_iff (mul_pos hr ha).le).2 h0) (mul_lt_mul_of_pos_left hab hr)
    (not_lt.1 fun h => h1 ((supD_lt_iff (mul_pos hr hb)).1 h))
  have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc hs ht
  exact ⟨s, t, hs, hst, ht, ⟨hst, hP.2.mono hsub⟩, ne_top_of_le_ne_top hL (eVariationOn.mono _ hsub), fun x hx => (Nrm.mem_cshl hr ha hb.le).2 (hm x hx),
    (Nrm.mem_lsph (mul_pos hr ha)).2 hsa, (Nrm.mem_lsph (mul_pos hr hb)).2 htb⟩

/-- The same for a path from outside to inside. -/
theorem exists_shCrossing' (hD : Reg D) (hP : D.IsCurve P u v) (hL : D.len P u v ≠ ∞) {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hab : a < b)
    (h0 : P u ∉ obox z (r * b)) (h1 : P v ∈ cbox z (r * a)) :
    ∃ s t, u ≤ s ∧ s ≤ t ∧ t ≤ v ∧ IsCrossing D (Nrm.cshl z r a b) (lsph z (r * b)) (lsph z (r * a)) P s t := by
  have hm : MapsTo (fun t => u + v - t) (Icc u v) (Icc u v) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨s, t, hs, hst, ht, h⟩ := exists_shCrossing (P := fun t => P (u + v - t)) (z := z) hD ⟨hP.1, hP.2.comp (by fun_prop) hm⟩
    (by rw [D.len_reverse P hP.1]; exact hL) hr ha hab (by simpa using h1) (by simpa using h0)
  refine ⟨u + v - t, u + v - s, by linarith, by linarith, by linarith, ?_⟩
  have hsub : Icc (u + v - t) (u + v - s) ⊆ Icc u v := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨⟨by linarith, hP.2.mono hsub⟩, ne_top_of_le_ne_top hL (eVariationOn.mono _ hsub), fun x hx => ?_, h.right, h.left⟩
  have h2 := h.mapsTo (⟨by linarith [hx.2], by linarith [hx.1]⟩ : u + v - x ∈ Icc s t)
  simpa using h2

/-- Coordinates `z + r·` for shells. -/
theorem shSucc_affMet_iff (w : Space d) (s a b : ℝ) : ShSucc (affMet c r z D) w s a b C ↔ ShSucc D (z + (r : ℝ) • w) (r * s) a b C := by
  have h1 : ∀ a b, affE r z '' Nrm.cshl w s a b = Nrm.cshl (z + (r : ℝ) • w) (r * s) a b := Nrm.image_cshl r.2 z w s
  have h2 : affE r z '' Nrm.shl w s a b = Nrm.shl (z + (r : ℝ) • w) (r * s) a b := Nrm.image_shl r.2 z w s a b
  rw [ShSucc, succ_affMet_iff, h1, h2]
  change Succ D _ _ (affE r z '' Nrm.cshl w s a a) (affE r z '' Nrm.cshl w s b b) C ↔ _
  rw [h1, h1]; rfl

theorem shCross_affMet (w : Space d) (s a b : ℝ) : shCross (affMet c r z D) w s a b = ENNReal.ofReal c * shCross D (z + (r : ℝ) • w) (r * s) a b := by
  have h1 : ∀ a b, affE r z '' Nrm.cshl w s a b = Nrm.cshl (z + (r : ℝ) • w) (r * s) a b := Nrm.image_cshl r.2 z w s
  rw [shCross, cross, intSetDist_affMet, h1]
  change _ * intSetDist D _ (affE r z '' Nrm.cshl w s a a) (affE r z '' Nrm.cshl w s b b) = _
  rw [h1, h1]; rfl

/-- **Scaling**: if `D(z + r u, z + r v) = σ E(u,v)` for all `u`, `v`, the shell `z + r·A(a,b)` is successful for `D` iff `A(a,b)` is for `E`, and `Cross` is multiplied by `σ`. -/
theorem shell_scaling {E : ExtMetric (Space d)} {σ : PosReal} (h : ∀ u v, D (z + (r : ℝ) • u, z + (r : ℝ) • v) = ENNReal.ofReal σ * E (u, v)) (a b C : ℝ) :
    (ShSucc D z r a b C ↔ ShSucc E 0 1 a b C) ∧ shCross D z r a b = ENNReal.ofReal σ * shCross E 0 1 a b := by
  have h1 : affMet 1 r z D = smulMet σ E := ExtMetric.ext fun p => by
    obtain ⟨u, v⟩ := p
    rw [affMet_apply, smulMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul, h]
  have h2 := shSucc_affMet_iff (D := D) (c := 1) (r := r) (z := z) (C := C) 0 1 a b
  have h3 := shCross_affMet (D := D) (c := 1) (r := r) (z := z) 0 1 a b
  rw [h1, smul_zero, add_zero, mul_one] at h2 h3
  rw [Positive.val_one, ENNReal.ofReal_one, one_mul] at h3
  exact ⟨h2.symm.trans succ_smulMet_iff, by rw [← h3]; exact intSetDist_smulMet _ _ _⟩

end StrongConfluence.Tkt
