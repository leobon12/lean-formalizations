import AlmostSureLFPP.SkelJ1
import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S02PathArm
import NonposCharge.Proofs.S09LocB

/-!
# Step J3, part 1: the time between the first and the last visit of `Q_{20r}(z)`

* `geod_le`: an interval of a geodesic is not longer than the distance of its ends in `S`.
* `crossing`: a curve which visits `Q_r(z)` and the outside of `Q_{2r}(z)` contains an arm, forwards or backwards.
* `bracket`: at a root the visits of `Q_{20r}(z)` lie in an interval of length `≤ 2Hs`. The two contacts are found in the shell of radius `32r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Imp
variable {d : ℕ} {F : ExtMetric (Space d)} {S : Set (Space d)} {P : ℝ → Space d} {L : ℝ}

theorem cbox_mono (z : Space d) {r r' : ℝ} (h : r ≤ r') : cbox z r ⊆ cbox z r' := fun _ hx i => (hx i).trans h

theorem geod_le (hG : IsGeod F S P 0 L) (hp : LenPar F P L) {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ L) :
    ENNReal.ofReal (q - p) ≤ NonposCharge.intDist F S (P p) (P q) := by
  have hc := hG.curve
  have hsub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ L → NonposCharge.intDist F S (P u) (P v) ≤ ENNReal.ofReal (v - u) := fun {u v} hu huv hv =>
    (NonposCharge.Proofs.intDist_le_len (NonposCharge.Proofs.Bind.isCurve_sub hc hu huv hv) (hG.mapsTo.mono_left (Icc_subset_Icc hu hv))).trans_eq (hp u v hu huv hv)
  have h1 : ENNReal.ofReal (L - 0) ≤ ENNReal.ofReal (p - 0) + (NonposCharge.intDist F S (P p) (P q) + ENNReal.ofReal (L - q)) := by
    rw [← hp 0 L le_rfl (h0.trans (hpq.trans hq)) le_rfl, hG.len_eq]
    exact (NonposCharge.Proofs.Bind.intDist_triangle F S _ (P p) _).trans (add_le_add (hsub le_rfl h0 (hpq.trans hq))
      ((NonposCharge.Proofs.Bind.intDist_triangle F S _ (P q) _).trans (add_le_add le_rfl (hsub (h0.trans hpq) hq le_rfl))))
  rcases eq_or_ne (NonposCharge.intDist F S (P p) (P q)) ∞ with h | h
  · rw [h]; exact le_top
  rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith), ← ENNReal.ofReal_add (by linarith) (add_nonneg ENNReal.toReal_nonneg (by linarith)),
    ENNReal.ofReal_le_ofReal_iff (by have := ENNReal.toReal_nonneg (a := NonposCharge.intDist F S (P p) (P q)); linarith)] at h1
  rw [← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem tr_rev (P : ℝ → Space d) (a b : ℝ) : tr (fun u => P (a + b - u)) a b = tr P a b := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨a + b - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨a + b - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp only [sub_sub_cancel]⟩

/-- A crossing of `A_r(z)` during `[u,v]`. -/
theorem crossing (hE : EucCont F) (hG : IsGeod F S P 0 L) (hp : LenPar F P L) {z : Space d} {r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : v ≤ L)
    (h₁ : ∃ t ∈ Icc u v, P t ∈ cbox z r) (h₂ : ∃ t ∈ Icc u v, P t ∉ obox z (2 * r)) :
    ∃ a b, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ MapsTo P (Icc a b) (shl z r) ∧ (IsArm F z r P a b ∨ IsArm F z r (fun u => P (a + b - u)) a b) := by
  have hcP : ContinuousOn P (Icc 0 L) := hE P 0 L hG.curve hG.finite
  obtain ⟨a, ha, b, hb, hab, hm, hh⟩ := NonposCharge.Proofs.exists_arm (hcP.mono (Icc_subset_Icc hu hv)) z hr (by linarith : r < 2 * r) h₁ h₂
  have hc : F.IsCurve P a b := NonposCharge.Proofs.Bind.isCurve_sub hG.curve (hu.trans ha.1) hab.le (hb.2.trans hv)
  have hf : F.len P a b ≠ ∞ := by rw [hp a b (hu.trans ha.1) hab.le (hb.2.trans hv)]; exact ENNReal.ofReal_ne_top
  refine ⟨a, b, ha.1, hab.le, hb.2, hm, ?_⟩
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨⟨hc, hf, hm⟩, h1, h2⟩
  · have hm' : MapsTo (fun u => P (a + b - u)) (Icc a b) (shl z r) := fun t ht => hm (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine .inr ⟨⟨NonposCharge.Proofs.Bind.isCurve_reverse hc, by rwa [F.len_reverse P hab.le], hm'⟩, ?_, ?_⟩
    · simpa only [add_sub_cancel_left] using h2
    · simpa only [add_sub_cancel_right] using h1

/-- the same with the direction forgotten -/
theorem crossing' (hE : EucCont F) (hG : IsGeod F S P 0 L) (hp : LenPar F P L) {z : Space d} {r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : v ≤ L)
    (h₁ : ∃ t ∈ Icc u v, P t ∈ cbox z r) (h₂ : ∃ t ∈ Icc u v, P t ∉ obox z (2 * r)) :
    ∃ a b Q, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ MapsTo P (Icc a b) (shl z r) ∧ IsArm F z r Q a b ∧ tr Q a b = tr P a b ∧ F.len Q a b = ENNReal.ofReal (b - a) := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := crossing hE hG hp hr hu hv h₁ h₂
  have hl := hp a b (hu.trans h1) h2 (h3.trans hv)
  rcases h5 with h | h
  · exact ⟨a, b, P, h1, h2, h3, h4, h, rfl, hl⟩
  · exact ⟨a, b, _, h1, h2, h3, h4, h, tr_rev P a b, (F.len_reverse P h2).trans hl⟩

/-- **The visits of `Q_{20r}(z)` take place during an interval of length `≤ 2Hs`.** -/
theorem bracket (hE : EucCont F) (hG : IsGeod F S P 0 L) (hp : LenPar F P L) {m H τ A₁ r s : ℝ} {z : Space d} (hH : 0 < H) (hτ : 0 ≤ τ) (hA : 0 ≤ A₁)
    (hτA : 4 * τ * A₁ ≤ 1) (hr : 0 < r) (hR : Root F P L m H τ A₁ z r s) (hS : buf z (32 * r) ⊆ S) (h0 : P 0 ∉ obox z (64 * r)) (hL : P L ∉ obox z (64 * r))
    {t : ℝ} (ht : t ∈ Icc 0 L) (htz : P t ∈ cbox z (20 * r)) :
    ∃ σ σ', {t ∈ Icc 0 L | P t ∈ cbox z (20 * r)} ⊆ Icc σ σ' ∧ σ' - σ ≤ 2 * H * s := by
  have hcP : ContinuousOn P (Icc 0 L) := hE P 0 L hG.curve hG.finite
  have hK : IsCompact {t ∈ Icc 0 L | P t ∈ cbox z (20 * r)} := by
    have h := hcP.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_cbox z (20 * r)).isClosed
    exact isCompact_Icc.of_isClosed_subset h inter_subset_left
  obtain ⟨σ, hσ, hσ1⟩ := hK.exists_isLeast ⟨t, ht, htz⟩
  obtain ⟨σ', hσ', hσ2⟩ := hK.exists_isGreatest ⟨t, ht, htz⟩
  have hsub : {t ∈ Icc 0 L | P t ∈ cbox z (20 * r)} ⊆ Icc σ σ' := fun u hu => ⟨hσ1 hu, hσ2 hu⟩
  have hle : σ ≤ σ' := hσ1 hσ'
  refine ⟨σ, σ', hsub, ?_⟩
  have e : 2 * (32 * r) = 64 * r := by ring
  have h32 : cbox z (20 * r) ⊆ cbox z (32 * r) := cbox_mono z (by linarith)
  obtain ⟨a₁, b₁, Q₁, h11, h12, h13, h14, h15, h16, h17⟩ := crossing' hE hG hp (z := z) (r := 32 * r) (u := 0) (v := σ) (by linarith) le_rfl hσ.1.2
    ⟨σ, ⟨hσ.1.1, le_rfl⟩, h32 hσ.2⟩ ⟨0, ⟨le_rfl, hσ.1.1⟩, by rwa [e]⟩
  obtain ⟨a₂, b₂, Q₂, h21, h22, h23, h24, h25, h26, h27⟩ := crossing' hE hG hp (z := z) (r := 32 * r) (u := σ') (v := L) (by linarith) hσ'.1.1 le_rfl
    ⟨σ', ⟨le_rfl, hσ'.1.2⟩, h32 hσ'.2⟩ ⟨L, ⟨hσ'.1.2, le_rfl⟩, by rwa [e]⟩
  -- the arms are short
  have hshl : shl z (32 * r) ⊆ cbox z (100 * r) := fun x hx => cbox_mono z (by linarith) hx.1
  have hvol : ENNReal.ofReal ((b₁ - a₁) + (b₂ - a₂)) ≤ ENNReal.ofReal (A₁ * (σ' - σ)) := by
    have hdis : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂) := disjoint_left.2 fun x hx hy => by linarith [hx.2, hy.1]
    have h1 : Ioo a₁ b₁ ∪ Ioo a₂ b₂ ⊆ {t ∈ Icc 0 L | P t ∈ cbox z (100 * r)} := by
      rintro x (hx | hx)
      · exact ⟨⟨by linarith [hx.1], by linarith [hx.2, hσ.1.2]⟩, hshl (h14 ⟨hx.1.le, hx.2.le⟩)⟩
      · exact ⟨⟨by linarith [hx.1, hσ'.1.1], by linarith [hx.2]⟩, hshl (h24 ⟨hx.1.le, hx.2.le⟩)⟩
    calc ENNReal.ofReal ((b₁ - a₁) + (b₂ - a₂)) = volume (Ioo a₁ b₁ ∪ Ioo a₂ b₂) := by
          rw [measure_union hdis measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo, ENNReal.ofReal_add (by linarith) (by linarith)]
      _ ≤ _ := measure_mono h1
      _ ≤ _ := hR.time
      _ ≤ ENNReal.ofReal A₁ * volume (Icc σ σ') := by gcongr
      _ = _ := by rw [Real.volume_Icc, ENNReal.ofReal_mul hA]
  have hvol' : (b₁ - a₁) + (b₂ - a₂) ≤ A₁ * (σ' - σ) := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (by linarith))).1 hvol
  -- the joining
  have hs : 0 < s := hR.pos
  have hj := hR.join Q₂ a₂ b₂ Q₁ a₁ b₁ h25 h15
  rw [h16, h26, h17, h27, ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_mul hτ, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hτ (by linarith))] at hj
  have hlow : ENNReal.ofReal (σ' - σ) ≤ intSetDist F (buf z (32 * r)) (tr P a₁ b₁) (tr P a₂ b₂) := by
    refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    obtain ⟨p, hp', rfl⟩ := hx
    obtain ⟨q, hq', rfl⟩ := hy
    refine (ENNReal.ofReal_le_ofReal (by linarith [hp'.2, hq'.1] : σ' - σ ≤ q - p)).trans ?_
    exact (geod_le hG hp (h11.trans hp'.1) (by linarith [hp'.2, hq'.1]) (hq'.2.trans h23)).trans (NonposCharge.Proofs.Bind.intDist_anti F hS _ _)
  have hfin := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (mul_nonneg hτ (by linarith)))).1 (hlow.trans hj)
  have h5 : τ * ((b₁ - a₁) + (b₂ - a₂)) ≤ τ * (A₁ * (σ' - σ)) := mul_le_mul_of_nonneg_left hvol' hτ
  have h6 : 4 * τ * A₁ * (σ' - σ) ≤ 1 * (σ' - σ) := mul_le_mul_of_nonneg_right hτA (by linarith)
  have h7 : 0 < H * s := mul_pos hH hs
  nlinarith

end AlmostSureLFPP.Imp
