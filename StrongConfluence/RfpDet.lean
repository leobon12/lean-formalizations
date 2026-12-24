import StrongConfluence.TktShell
import StrongConfluence.TktWeight
import StrongConfluence.TktMin

/-!
# The reference path, part 1: `F_hit`, `F_out` and the effect of a weight, one realization

| notion | Lean |
|---|---|
| `F_hit`: infimum over the paths from `A` to `B` which meet `C` | `hit E A C B` (`= inf E(a,x) + E(x,b)`, `x ∈ C`); `hit_le_len`, `exists_curve_hit_lt` |
| `F_out`: infimum over the paths from `A` to `B` in `S`, `S` off the support | `Tkt.intSetDist E S A B` |

* `hit_weyl`: **the effect of a weight** for any weight `w ≥ 1` with `w ≥ Λ` on the closed test shell `z + r·A(2,3)`: `F_hit(E) + (Λ-1) Cross_E ≤ F_hit(wE)`. `C ⊆ cbox z (2r)`, `A` off `obox z (3r)`. No condition on `B`.
* `hit_exp`: the form with `w = e^{ξτg}`, `τ ≥ 0`, `Λ = e^{ξ τ g_*}`.
* `out_weyl`: `F_out(wE) = F_out(E)` if `w = 1` on `S`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open StrongConfluence.Tkt
open scoped ENNReal

namespace StrongConfluence.Rfp
variable {d : ℕ} {E : ExtMetric (Space d)} {A B C S : Set (Space d)} {w : Space d → ℝ} {z : Space d} {r Λ : ℝ}

/-- `F_hit`: the infimum of the lengths of the paths from `A` to `B` which meet `C`. -/
def hit (E : ExtMetric (Space d)) (A C B : Set (Space d)) : ℝ≥0∞ := ⨅ x ∈ C, ⨅ a ∈ A, ⨅ b ∈ B, E (a, x) + E (x, b)

theorem hit_le {x a b : Space d} (hx : x ∈ C) (ha : a ∈ A) (hb : b ∈ B) : hit E A C B ≤ E (a, x) + E (x, b) :=
  (iInf₂_le x hx).trans ((iInf₂_le a ha).trans (iInf₂_le b hb))

theorem hit_symm : hit E A C B = hit E B C A := by
  have h : ∀ A B : Set (Space d), hit E B C A ≤ hit E A C B := fun A B => le_iInf₂ fun x hx => le_iInf₂ fun a ha => le_iInf₂ fun b hb => by
    rw [E.comm a x, E.comm x b, add_comm]; exact hit_le hx hb ha
  exact le_antisymm (h B A) (h A B)

/-- every path from `A` to `B` which meets `C` has length at least `F_hit` -/
theorem hit_le_len {P : ℝ → Space d} {u v t : ℝ} (h0 : P u ∈ A) (h1 : P v ∈ B) (ht : t ∈ Icc u v) (hC : P t ∈ C) : hit E A C B ≤ E.len P u v := by
  refine (hit_le hC h0 h1).trans ((add_le_add (E.le_len P ht.1) (E.le_len P ht.2)).trans_eq ?_)
  have h := eVariationOn.Icc_add_Icc (E.pt ∘ P) (s := univ) ht.1 ht.2 (mem_univ t)
  simp only [univ_inter] at h; exact h

/-- `F_hit` is the infimum over these paths. -/
theorem exists_curve_hit_lt (hE : E.IsLength) {c : ℝ≥0∞} (h : hit E A C B < c) : ∃ (P : ℝ → Space d) (v : ℝ), E.IsCurve P 0 v ∧ P 0 ∈ A ∧ P v ∈ B ∧ (∃ t ∈ Icc 0 v, P t ∈ C) ∧ E.len P 0 v < c := by
  simp only [hit, iInf_lt_iff] at h
  obtain ⟨x, hx, a, ha, b, hb, h⟩ := h
  have h1 : E (a, x) ≠ ∞ := fun h1 => by rw [h1, top_add] at h; exact not_top_lt h
  obtain ⟨c₁, hc₁, hc⟩ : ∃ c₁, E (a, x) < c₁ ∧ c₁ + E (x, b) < c := by
    obtain ⟨e, he, h2⟩ := ENNReal.exists_pos_sum_of_countable (ι := Unit) (tsub_pos_iff_lt.2 h).ne' |>.imp fun f hf => hf
    have he' := he ()
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h2
    refine ⟨_, ENNReal.lt_add_right h1 (ENNReal.coe_pos.2 he').ne', ?_⟩
    rw [add_right_comm, add_comm]; exact lt_tsub_iff_right.1 h2
  obtain ⟨c₂, hc₂, hc'⟩ : ∃ c₂, E (x, b) < c₂ ∧ c₁ + c₂ ≤ c := by
    have h3 : c₁ ≠ ∞ := fun h3 => by rw [h3, top_add] at hc; exact not_top_lt hc
    exact ⟨c - c₁, lt_tsub_iff_left.2 hc, by rw [add_tsub_cancel_of_le (le_self_add.trans hc.le)]⟩
  rw [← intDist_univ hE] at hc₁ hc₂
  obtain ⟨P, L, hP, hP0, hPL, hL⟩ := exists_arc_lt hc₁
  obtain ⟨Q, M, hQ, hQ0, hQM, hM⟩ := exists_arc_lt hc₂
  let R : ℝ → Space d := fun t => if t ≤ L then P t else Q (t - L)
  have e1 : EqOn R P (Icc 0 L) := fun t ht => ite_eq_left ht.2
  have e2 : EqOn R (fun t => Q (t - L)) (Icc L (L + M)) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · subst h; change (if L ≤ L then P L else _) = Q (L - L); rw [ite_eq_left le_rfl, sub_self, hPL, hQ0]
    · exact ite_eq_right (not_le.2 h)
  have hLM : L ≤ L + M := le_add_of_nonneg_right hQ.1
  have len1 : E.len R 0 L = ENNReal.ofReal L := (eVariationOn.eq_of_eqOn fun t ht => congrArg E.pt (e1 ht)).trans hP.len
  have len2 : E.len R L (L + M) = ENNReal.ofReal M := by
    refine (eVariationOn.eq_of_eqOn fun t ht => congrArg E.pt (e2 ht)).trans ?_
    have h4 := eVariationOn.comp_eq_of_monotoneOn (E.pt ∘ Q) (t := Icc L (L + M)) (fun t => t - L) fun _ _ _ _ h => sub_le_sub_right h L
    rw [image_sub_const_Icc, sub_self, add_sub_cancel_left] at h4
    exact h4.trans hQ.len
  have hadd : E.len R 0 L + E.len R L (L + M) = E.len R 0 (L + M) := by
    have h := eVariationOn.Icc_add_Icc (E.pt ∘ R) (s := univ) hP.1 hLM (mem_univ L)
    simp only [univ_inter] at h; exact h
  refine ⟨R, L + M, ⟨hP.1.trans hLM, ?_⟩, ?_, ?_, ⟨L, ⟨hP.1, hLM⟩, ?_⟩, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hP.1 hLM]
    refine ContinuousOn.union_of_isClosed (hP.isCurve.2.congr fun t ht => congrArg E.pt (e1 ht)) (ContinuousOn.congr (f := fun t => E.pt (Q (t - L))) ?_ fun t ht => congrArg E.pt (e2 ht)) isClosed_Icc isClosed_Icc
    exact hQ.isCurve.2.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [e1 (left_mem_Icc.2 hP.1), hP0]; exact ha
  · rw [e2 (right_mem_Icc.2 hLM)]; change Q (L + M - L) ∈ B; rw [add_sub_cancel_left, hQM]; exact hb
  · rw [e1 (right_mem_Icc.2 hP.1), hPL]; exact hx
  · rw [← hadd, len1, len2]; exact (ENNReal.add_lt_add hL hM).trans_le hc'

theorem hit_le_dist (hE : E.IsLength) {x : Space d} (hx : x ∈ C) : hit E A C B ≤ intSetDist E univ A {x} + intSetDist E univ {x} B := by
  simp only [intSetDist, iInf_singleton, intDist_univ hE, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf₂ fun b hb => le_iInf₂ fun a ha => hit_le hx ha hb

/-- `E(A,B) ≤ F_hit` -/
theorem dist_le_hit (hE : E.IsLength) : intSetDist E univ A B ≤ hit E A C B := le_iInf₂ fun x _ => le_iInf₂ fun a ha => le_iInf₂ fun b hb => by
  refine (iInf₂_le a ha).trans ((iInf₂_le b hb).trans ?_)
  rw [intDist_univ hE]; exact E.triangle _ _ _

/-! ### One half of a path -/

/-- A path from the outside of `obox z (3r)` to `x ∈ cbox z (2r)` pays for the test shell. -/
theorem pay (hE : Reg E) (hw : Continuous w) (h1 : ∀ x, 1 ≤ w x) (hr : 0 < r) (hΛ : 1 ≤ Λ) (hwΛ : ∀ x ∈ Nrm.cshl z r 2 3, Λ ≤ w x) {a x : Space d} (ha : a ∉ obox z (r * 3)) (hx : x ∈ cbox z (r * 2)) :
    E (a, x) + ENNReal.ofReal (Λ - 1) * shCross E z r 2 3 ≤ weylMet E w (a, x) := by
  have hpos : ∀ x, 0 < w x := fun x => one_pos.trans_le (h1 x)
  refine le_of_forall_gt fun c hc => ?_
  rw [← intDist_univ (hE.weyl hw hpos).isLength] at hc
  obtain ⟨P, L, hP, h0, hL, hlt⟩ := exists_arc_lt hc
  obtain ⟨hPc, hPf⟩ := (weylMet_curve hE hw hpos).1 ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
  obtain ⟨s, t, hs, hst, ht, hcr⟩ := exists_shCrossing' (z := z) hE hPc hPf hr two_pos (by norm_num : (2 : ℝ) < 3) (h0 ▸ ha) (hL ▸ hx)
  have piece : ∀ (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ L → ∀ l : ℝ, (∀ t ∈ Icc u v, l ≤ w (P t)) → ENNReal.ofReal l * E.len P u v ≤ ENNReal.ofReal (v - u) := fun u v hu huv hv l hl => by
    have hsub : Icc u v ⊆ Icc 0 L := Icc_subset_Icc hu hv
    have hc' : E.IsCurve P u v := ⟨huv, hPc.2.mono hsub⟩
    have hf' : E.len P u v ≠ ∞ := ne_top_of_le_ne_top hPf (eVariationOn.mono _ hsub)
    rw [← hP.len_eq u v hu huv hv, len_weylMet hE hw hpos hc' hf']
    exact NonposCharge.Proofs.Bind.le_arcIntegral hc' hf' hl
  have p1 := piece 0 s le_rfl hs (hst.trans ht) 1 fun t _ => h1 _
  have p2 := piece s t hs hst ht Λ fun u hu => hwΛ _ (hcr.mapsTo hu)
  have p3 := piece t L (hs.trans hst) ht le_rfl 1 fun t _ => h1 _
  rw [ENNReal.ofReal_one, one_mul] at p1 p3
  have hcross : shCross E z r 2 3 ≤ E.len P s t := (intSetDist_comm _ _).le.trans hcr.cross_le
  have htri : E (a, x) ≤ E.len P 0 s + E.len P s t + E.len P t L := by
    rw [← h0, ← hL]
    exact (E.triangle _ (P t) _).trans (add_le_add ((E.triangle _ (P s) _).trans (add_le_add (E.le_len P hs) (E.le_len P hst))) (E.le_len P ht))
  have hsplit : ENNReal.ofReal Λ = 1 + ENNReal.ofReal (Λ - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
  refine lt_of_le_of_lt ?_ hlt
  calc E (a, x) + ENNReal.ofReal (Λ - 1) * shCross E z r 2 3
      ≤ (E.len P 0 s + E.len P s t + E.len P t L) + ENNReal.ofReal (Λ - 1) * E.len P s t := add_le_add htri (mul_le_mul' le_rfl hcross)
    _ = E.len P 0 s + ENNReal.ofReal Λ * E.len P s t + E.len P t L := by rw [hsplit]; ring
    _ ≤ ENNReal.ofReal (s - 0) + ENNReal.ofReal (t - s) + ENNReal.ofReal (L - t) := add_le_add (add_le_add p1 p2) p3
    _ = ENNReal.ofReal L := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

theorem le_weyl_of_one_le (hE : Reg E) (hw : Continuous w) (h1 : ∀ x, 1 ≤ w x) (x y : Space d) : E (x, y) ≤ weylMet E w (x, y) := by
  have h := le_intDist_weylMet (S := univ) hE hw (fun x => one_pos.trans_le (h1 x)) one_pos (fun z _ => h1 z) x y
  rwa [ENNReal.ofReal_one, one_mul, intDist_univ hE.isLength, intDist_univ (hE.weyl hw fun x => one_pos.trans_le (h1 x)).isLength] at h

/-! ### The effect of a weight -/

/-- **The effect of a weight**, general form. -/
theorem hit_weyl (hE : Reg E) (hw : Continuous w) (h1 : ∀ x, 1 ≤ w x) (hr : 0 < r) (hΛ : 1 ≤ Λ) (hwΛ : ∀ x ∈ Nrm.cshl z r 2 3, Λ ≤ w x) (hC : C ⊆ cbox z (r * 2)) (hA : Disjoint A (obox z (r * 3))) :
    hit E A C B + ENNReal.ofReal (Λ - 1) * shCross E z r 2 3 ≤ hit (weylMet E w) A C B := le_iInf₂ fun x hx => le_iInf₂ fun a ha => le_iInf₂ fun b hb => by
  refine (add_le_add (hit_le hx ha hb) le_rfl).trans ?_
  rw [add_right_comm]
  exact add_le_add (pay hE hw h1 hr hΛ hwΛ (disjoint_left.1 hA ha) (hC hx)) (le_weyl_of_one_le hE hw h1 x b)

/-- **The effect of a weight**: `g ≥ 0`, `g ≥ g_*` on the closed test shell, `t' - t = τ ≥ 0`. -/
theorem hit_exp (hE : Reg E) {ξ τ gs : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 ≤ τ) (hgs : 0 ≤ gs) {g : Space d → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x) (hr : 0 < r) (hgΛ : ∀ x ∈ Nrm.cshl z r 2 3, gs ≤ g x)
    (hC : C ⊆ cbox z (r * 2)) (hA : Disjoint A (obox z (r * 3))) :
    hit E A C B + ENNReal.ofReal (Real.exp (ξ * gs * τ) - 1) * shCross E z r 2 3 ≤ hit (weylMet E fun x => Real.exp (ξ * (τ * g x))) A C B := by
  refine hit_weyl hE (by fun_prop) (fun x => Real.one_le_exp (mul_nonneg hξ (mul_nonneg hτ (h0 x)))) hr (Real.one_le_exp (by positivity)) (fun x hx => Real.exp_le_exp.2 ?_) hC hA
  rw [mul_assoc, mul_comm gs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgΛ x hx) hτ) hξ

/-- `F_out` does not feel a weight which is `1` on `S`. -/
theorem out_weyl (hE : Reg E) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (h : ∀ x ∈ S, w x = 1) (A B : Set (Space d)) : intSetDist (weylMet E w) S A B = intSetDist E S A B := by
  rw [← intSetDist_inMet (D := weylMet E w) Subset.rfl, ← intSetDist_inMet (D := E) Subset.rfl, inMet_weylMet_of_eq_one hE hw hpos h]

/-- **At most one tie**: if `F_hit = F_out < ∞` for `E` and for `wE`, where `w ≥ Λ > 1` on the test shell and `w = 1` on `S`, a contradiction. -/
theorem no_two_ties (hE : Reg E) (hw : Continuous w) (h1 : ∀ x, 1 ≤ w x) (hr : 0 < r) (hΛ : 1 < Λ) (hwΛ : ∀ x ∈ Nrm.cshl z r 2 3, Λ ≤ w x) (hwS : ∀ x ∈ S, w x = 1) (hC : C ⊆ cbox z (r * 2)) (hA : Disjoint A (obox z (r * 3)))
    (ht : hit E A C B = intSetDist E S A B) (hf : hit E A C B < ∞) (ht' : hit (weylMet E w) A C B = intSetDist (weylMet E w) S A B) : False := by
  have h := hit_weyl (B := B) hE hw h1 hr hΛ.le hwΛ hC hA
  rw [ht', out_weyl hE hw (fun x => one_pos.trans_le (h1 x)) hwS, ← ht] at h
  have h2 : 0 < ENNReal.ofReal (Λ - 1) * shCross E z r 2 3 := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hΛ)).ne' (shCross_pos hE z hr (by norm_num)).ne'
  exact absurd h (not_le.2 (ENNReal.lt_add_right hf.ne h2.ne'))

end StrongConfluence.Rfp
