import ChargeContinuity.A5Code
import StrongConfluence.TktDefs

/-!
# `StA5`, part 5: codes and curves

* `cLen_metric`, `cWLen_metric`, `weightedLen_eq_arcIntegral`: the partition sums of `A5Code` are the lengths and the integrals `∫_P w ds_D` of the libraries;
* `IsCode.len_eq`, `IsCode.isCurve`: a code is a curve, `len f|[s,t] = ℓ (t-s)`;
* `exists_code`: **every curve `P` of finite length on `[a,b]`, `a < b`, is `f ∘ φ` for a code `f` of constant speed and a monotone surjective `φ : [a,b] → [0,1]`**, and `len P|[u,v] = ℓ (φ(v) - φ(u))`. So nothing is lost by coding: subarcs, contacts, hits and lengths of subarcs
  correspond. (For `a = b` there is no such `φ`; the code is constant: `isCode_const`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs StrongConfluence.Tkt
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {d : ℕ} {D : ExtMetric (Space d)} {f : C(I, Space d)} {ℓ : ℝ} {P : ℝ → Space d} {a b : ℝ}

theorem cLen_metric (D : ExtMetric (Space d)) (f : C(I, Space d)) (u v : ℝ) : cLen (fun p => D p) f u v = D.len (ext f) u v := (D.len_eq_curveLengthWith _ _ _).symm

theorem cWLen_metric (D : ExtMetric (Space d)) (w : Space d → ℝ) (f : C(I, Space d)) (u v : ℝ) : cWLen (fun p => D p) w f u v = D.weightedLen w (ext f) u v :=
  (S17.weightedLen_eq_weightedLengthWith D w _ u v).symm

/-- `∫_P w ds_D` for a weight which is continuous along the path -/
theorem weightedLen_eq_arcIntegral {w : Space d → ℝ} (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (hw : ContinuousOn (w ∘ P) (Icc a b)) : D.weightedLen w P a b = arcIntegral D w P hP hL :=
  (lintegral_arclength_eq_weightedLength (v := w ∘ D.val) hP.1 hP.2 hL hw).symm

/-- equality in one of three terms -/
theorem eq_of_three {x y z : ℝ≥0∞} {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : x ≤ ENNReal.ofReal r) (hy : y ≤ ENNReal.ofReal s) (hz : z ≤ ENNReal.ofReal t)
    (h : ENNReal.ofReal (r + s + t) ≤ x + y + z) : y = ENNReal.ofReal s := by
  lift x to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  lift y to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
  lift z to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
  rw [← ENNReal.ofReal_coe_nnreal] at hx hy hz ⊢
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add x.coe_nonneg y.coe_nonneg, ← ENNReal.ofReal_add (by positivity) z.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [ENNReal.ofReal_le_ofReal_iff hr] at hx
  rw [ENNReal.ofReal_le_ofReal_iff hs] at hy
  rw [ENNReal.ofReal_le_ofReal_iff ht] at hz
  congr 1; linarith

theorem IsCode.lipschitz (h : IsCode (fun p => D p) f ℓ) : LipschitzOnWith ℓ.toNNReal (D.pt ∘ ext f) (Icc 0 1) := fun s hs t ht => by
  have h1 := h.lip ⟨s, hs⟩ ⟨t, ht⟩
  rw [ENNReal.ofReal_mul h.nonneg] at h1
  have e : ENNReal.ofReal |s - t| = edist s t := by rw [edist_dist, Real.dist_eq]
  simp only [e] at h1
  simp only [Function.comp_apply, ext, IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
  exact h1

theorem IsCode.isCurve (h : IsCode (fun p => D p) f ℓ) : D.IsCurve (ext f) 0 1 := ⟨zero_le_one, h.lipschitz.continuousOn⟩

theorem IsCode.len_le (h : IsCode (fun p => D p) f ℓ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) : D.len (ext f) s t ≤ ENNReal.ofReal (ℓ * (t - s)) := by
  have h1 := (h.lipschitz.mono (Icc_subset_Icc hs ht)).comp_eVariationOn_le (mapsTo_id (Icc s t))
  rw [eVariationOn_id_Icc] at h1
  rw [ENNReal.ofReal_mul h.nonneg]
  exact h1

/-- **The length of a subarc of a code.** -/
theorem IsCode.len_eq (h : IsCode (fun p => D p) f ℓ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : D.len (ext f) s t = ENNReal.ofReal (ℓ * (t - s)) := by
  have h1 := h.le_len
  rw [cLen_metric, ← D.len_add _ (hs.trans hst) ht, ← D.len_add _ hs hst] at h1
  refine eq_of_three (mul_nonneg h.nonneg (sub_nonneg.2 hs)) (mul_nonneg h.nonneg (sub_nonneg.2 hst)) (mul_nonneg h.nonneg (sub_nonneg.2 ht)) (h.len_le le_rfl (hst.trans ht)) (h.len_le hs ht)
    (h.len_le (hs.trans hst) le_rfl) (le_of_eq_of_le (congrArg _ ?_) h1)
  ring

theorem IsCode.len_total (h : IsCode (fun p => D p) f ℓ) : D.len (ext f) 0 1 = ENNReal.ofReal ℓ := by rw [h.len_eq le_rfl zero_le_one le_rfl, sub_zero, mul_one]

theorem isCode_const (D : ExtMetric (Space d)) (x : Space d) : IsCode (fun p => D p) (ContinuousMap.const I x) 0 :=
  ⟨le_rfl, fun _ _ => by simp [D.self x], by simp⟩

theorem isCode_of_lip_of_len (hℓ : 0 ≤ ℓ) (hlip : ∀ s t : I, D (f s, f t) ≤ ENNReal.ofReal (ℓ * |(s : ℝ) - t|)) (hlen : D.len (ext f) 0 1 = ENNReal.ofReal ℓ) : IsCode (fun p => D p) f ℓ :=
  ⟨hℓ, hlip, by rw [cLen_metric, hlen]⟩

/-- **Nothing is lost by coding.** -/
theorem exists_code (hD : Reg D) (hab : a < b) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) :
    ∃ (f : C(I, Space d)) (φ : ℝ → ℝ), IsCode (fun p => D p) f (D.len P a b).toReal ∧ MonotoneOn φ (Icc a b) ∧ φ '' Icc a b = Icc 0 1 ∧ φ a = 0 ∧ φ b = 1 ∧ EqOn P (ext f ∘ φ) (Icc a b) ∧
      ∀ u v, a ≤ u → u ≤ v → v ≤ b → D.len P u v = ENNReal.ofReal ((D.len P a b).toReal * (φ v - φ u)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  rcases (ENNReal.toReal_nonneg : 0 ≤ (D.len P a b).toReal).eq_or_lt with hL0 | hL0
  · have h0 : D.len P a b = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hL0.symm).resolve_right hL
    have hba : 0 < b - a := sub_pos.2 hab
    have hsub : ∀ u v, a ≤ u → u ≤ v → v ≤ b → D.len P u v = 0 := fun u v hu huv hv => by
      have h1 := D.len_add P hu huv
      have h2 := D.len_add P (hu.trans huv) hv
      rw [h0, ← h1] at h2
      exact (add_eq_zero.1 (add_eq_zero.1 h2).1).2
    refine ⟨ContinuousMap.const I (P a), fun t => (t - a) / (b - a), hL0 ▸ isCode_const D _, fun s _ t _ h => div_le_div_of_nonneg_right (sub_le_sub_right h a) hba.le, ?_, by simp, div_self hba.ne', fun t ht => ?_, fun u v hu huv hv => ?_⟩
    · ext s
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨div_nonneg (sub_nonneg.2 ht.1) hba.le, (div_le_one hba).2 (by linarith [ht.2])⟩
      · intro hs
        exact ⟨a + s * (b - a), ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, by field_simp; ring⟩
    · exact ((D.eq_zero_iff _ _).1 (le_zero_iff.1 ((D.le_len P ht.1).trans (hsub a t le_rfl ht.1 ht.2).le))).symm
    · rw [hsub u v hu huv hv, ← hL0, zero_mul, ENNReal.ofReal_zero]
  · obtain ⟨Q, τ, hQ, hτm, hτ, hPQ, hu⟩ := exists_length_param D hP hL
    set L := (D.len P a b).toReal with hLdef
    have h0 : τ a = 0 := by
      obtain ⟨t, ht, h0⟩ := (hτ ▸ left_mem_Icc.2 hL0.le : (0 : ℝ) ∈ τ '' Icc a b)
      exact le_antisymm (h0 ▸ hτm ha ht ht.1) (hτ ▸ mem_image_of_mem τ ha : τ a ∈ Icc 0 L).1
    have h1 : τ b = L := by
      obtain ⟨t, ht, h1⟩ := (hτ ▸ right_mem_Icc.2 hL0.le : L ∈ τ '' Icc a b)
      exact le_antisymm (hτ ▸ mem_image_of_mem τ hb : τ b ∈ Icc 0 L).2 (h1.symm.le.trans (hτm ht hb ht.2))
    have hmem : ∀ s : I, L * (s : ℝ) ∈ Icc 0 L := fun s => ⟨mul_nonneg hL0.le s.2.1, mul_le_of_le_one_right hL0.le s.2.2⟩
    have hτI : ∀ t ∈ Icc a b, τ t ∈ Icc 0 L := fun t ht => hτ ▸ mem_image_of_mem τ ht
    have hφI : ∀ t ∈ Icc a b, τ t / L ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨div_nonneg (hτI t ht).1 hL0.le, (div_le_one hL0).2 (hτI t ht).2⟩
    have harc : IsArc D univ Q L := ⟨hL0.le, fun _ _ => mem_univ _, hu⟩
    let f : C(I, Space d) := ⟨fun s => Q (L * s), (harc.continuousOn hD).comp_continuous (by fun_prop) hmem⟩
    have hfQ : ∀ s ∈ Icc (0 : ℝ) 1, ext f s = Q (L * s) := fun s hs => IccExtend_of_mem _ _ hs
    have hflen : D.len (ext f) 0 1 = ENNReal.ofReal L := by
      have h2 : D.len (ext f) 0 1 = D.len Q (L * 0) (L * 1) := by
        change eVariationOn (D.pt ∘ ext f) (Icc 0 1) = eVariationOn (D.pt ∘ Q) (Icc (L * 0) (L * 1))
        rw [eVariationOn.eq_of_eqOn (show EqOn (D.pt ∘ ext f) ((D.pt ∘ Q) ∘ (L * ·)) (Icc 0 1) from fun s hs => congrArg D.pt (hfQ s hs)), eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hL0.le,
          image_mul_left_Icc hL0.le zero_le_one]
      rw [h2, mul_zero, mul_one, harc.len]
    refine ⟨f, fun t => τ t / L, isCode_of_lip_of_len hL0.le (fun s t => ?_) hflen, fun s hs t ht h => div_le_div_of_nonneg_right (hτm hs ht h) hL0.le, ?_, by simp [h0], by simp [h1, hL0.ne'], fun t ht => ?_,
      fun u v hau huv hvb => ?_⟩
    · refine (harc.dist_le (hmem s) (hmem t)).trans (le_of_eq ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg hL0.le]
    · rw [← image_image (fun x => x / L) τ, hτ]
      ext s
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨div_nonneg ht.1 hL0.le, (div_le_one hL0).2 ht.2⟩
      · intro hs; exact ⟨L * s, hmem ⟨s, hs⟩, by field_simp⟩
    · rw [hPQ ht, Function.comp_apply, Function.comp_apply, hfQ _ (hφI t ht), mul_div_cancel₀ _ hL0.ne']
    · have hle : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → D.len P u v ≤ ENNReal.ofReal (τ v - τ u) := fun {u v} hu' huv' hv' => by
        have hmu : u ∈ Icc a b := ⟨hu', huv'.trans hv'⟩
        have hmv : v ∈ Icc a b := ⟨hu'.trans huv', hv'⟩
        have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu' hv'
        rw [← hu _ _ (hτI u hmu).1 (hτm hmu hmv huv') (hτI v hmv).2]
        change eVariationOn (D.pt ∘ P) (Icc u v) ≤ eVariationOn (D.pt ∘ Q) (Icc (τ u) (τ v))
        rw [eVariationOn.eq_of_eqOn (show EqOn (D.pt ∘ P) ((D.pt ∘ Q) ∘ τ) (Icc u v) from fun s hs' => congrArg D.pt (hPQ (hs hs')))]
        exact eVariationOn.comp_le_of_monotoneOn _ _ (hτm.mono hs) fun s hs' => ⟨hτm hmu (hs hs') hs'.1, hτm (hs hs') hmv hs'.2⟩
      have hmu : u ∈ Icc a b := ⟨hau, huv.trans hvb⟩
      have hmv : v ∈ Icc a b := ⟨hau.trans huv, hvb⟩
      have h2 : D.len P a b = D.len P a u + D.len P u v + D.len P v b := by rw [D.len_add P hau huv, D.len_add P (hau.trans huv) hvb]
      have h3 := eq_of_three (r := τ u - τ a) (s := τ v - τ u) (t := τ b - τ v) (sub_nonneg.2 (hτm ha hmu hau)) (sub_nonneg.2 (hτm hmu hmv huv)) (sub_nonneg.2 (hτm hmv hb hvb)) (hle le_rfl hau (huv.trans hvb))
        (hle hau huv hvb) (hle (hau.trans huv) hvb le_rfl) (by rw [← h2, h0, h1, ← ENNReal.ofReal_toReal hL]; exact ENNReal.ofReal_le_ofReal (by rw [← hLdef]; linarith))
      rw [h3]; congr 1; field_simp

end ChargeContinuity.A5
