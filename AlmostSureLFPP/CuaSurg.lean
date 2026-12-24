import AlmostSureLFPP.CuaLam
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.FstExit

/-!
# Step CUa, part 2: the surgery

`glue`: a piece `P [s,t]` is replaced by another curve, in the same time interval. `surg`: at one shell with contact, the part of `P` between the first entrance into `Q_r(z)` and the last exit is replaced by a connector in the buffer. `surgeries`: the same at finitely many shells with disjoint cubes `Q_{9r/4}(z)`.
The new length is counted by a superadditive set function `ν` which lives in the buffers.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cua
open Skel Ort
variable {d : ℕ} {F G : ExtMetric (Space d)} {P P' Q : ℝ → Space d} {a b s t : ℝ} {B : Set (Space d)}

/-- a curve in `[0,1]` between two sets -/
theorem exists_curve01 {V A B : Set (Space d)} {c : ℝ≥0∞} (h : intSetDist F V A B < c) :
    ∃ Q : ℝ → Space d, F.IsCurve Q 0 1 ∧ Q 0 ∈ A ∧ Q 1 ∈ B ∧ tr Q 0 1 ⊆ V ∧ F.len Q 0 1 < c := by
  simp only [intSetDist, iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  have e0 : (F.val ∘ γ.1.extend) 0 = x := congrArg F.val γ.1.extend_zero
  have e1 : (F.val ∘ γ.1.extend) 1 = y := congrArg F.val γ.1.extend_one
  refine ⟨F.val ∘ γ.1.extend, ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩, by rw [e0]; exact hx, by rw [e1]; exact hy, ?_, hγ⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, hz, hzt⟩ := γ.2 ⟨t, ht⟩
  change F.val (γ.1.extend t) ∈ V
  rw [γ.1.extend_apply ht, ← hzt]
  exact hz

theorem glue (hP : F.IsCurve P a b) (h1 : a ≤ s) (h2 : s < t) (h3 : t ≤ b) (hQ : F.IsCurve Q 0 1) (h0 : Q 0 = P s) (h1' : Q 1 = P t) :
    ∃ P' : ℝ → Space d, F.IsCurve P' a b ∧ EqOn P' P (Icc a s) ∧ EqOn P' P (Icc t b) ∧ tr P' s t ⊆ tr Q 0 1 ∧ F.len P' s t = F.len Q 0 1 := by
  classical
  set k : ℝ := (t - s)⁻¹ with hk
  have hts : 0 < t - s := sub_pos.2 h2
  have hk0 : 0 < k := inv_pos.2 hts
  have es : -s * k + k * s = 0 := by ring
  have et : -s * k + k * t = 1 := by rw [hk]; field_simp; ring
  set R : ℝ → Space d := fun u => Q (-s * k + k * u) with hR
  set P' : ℝ → Space d := (Icc s t).piecewise R P with hP'
  have e2 : EqOn P' R (Icc s t) := fun u hu => piecewise_eq_of_mem _ _ _ hu
  have e1 : EqOn P' P (Icc a s) := fun u hu => by
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h, e2 ⟨le_rfl, h2.le⟩, hR]; simp only [es, h0]
    · exact piecewise_eq_of_notMem _ _ _ fun h' => absurd h'.1 (not_le.2 h)
  have e3 : EqOn P' P (Icc t b) := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, e2 ⟨h2.le, le_rfl⟩, hR]; simp only [et, h1']
    · exact piecewise_eq_of_notMem _ _ _ fun h' => absurd h'.2 (not_le.2 h)
  have hm : MapsTo (fun u => -s * k + k * u) (Icc s t) (Icc 0 1) := fun u hu =>
    ⟨by have := mul_le_mul_of_nonneg_left hu.1 hk0.le; linarith, by have := mul_le_mul_of_nonneg_left hu.2 hk0.le; linarith⟩
  refine ⟨P', ⟨hP.1, ?_⟩, e1, e3, ?_, ?_⟩
  · have c1 : ContinuousOn (F.pt ∘ P') (Icc a s) := (hP.2.mono (Icc_subset_Icc le_rfl (h2.le.trans h3))).congr fun u hu => congrArg F.pt (e1 hu)
    have c3 : ContinuousOn (F.pt ∘ P') (Icc t b) := (hP.2.mono (Icc_subset_Icc (h1.trans h2.le) le_rfl)).congr fun u hu => congrArg F.pt (e3 hu)
    have c2 : ContinuousOn (F.pt ∘ P') (Icc s t) := (hQ.2.comp (f := fun u => -s * k + k * u) (by fun_prop) hm).congr fun u hu => congrArg F.pt (e2 hu)
    have c := (c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc).union_of_isClosed c3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc h1 h2.le, Icc_union_Icc_eq_Icc (h1.trans h2.le) h3] at c
  · rintro _ ⟨u, hu, rfl⟩
    rw [e2 hu]; exact mem_image_of_mem Q (hm hu)
  · rw [Cnt.len_congr e2, hR, Cnt.len_affine F Q _ k hk0, es, et]

/-- superadditive set functions -/
def SupAdd (μ : Set (Space d) → ℝ≥0∞) : Prop := ∀ B₁ B₂, Disjoint B₁ B₂ → μ B₁ + μ B₂ ≤ μ (B₁ ∪ B₂)

theorem supAdd_lam : SupAdd fun B => lam F P a b B := fun _ _ h => lam_add h

theorem SupAdd.add {μ ν : Set (Space d) → ℝ≥0∞} (h : SupAdd μ) (h' : SupAdd ν) : SupAdd fun B => μ B + ν B := fun B₁ B₂ hd => by
  rw [add_add_add_comm]; exact add_le_add (h _ _ hd) (h' _ _ hd)

theorem SupAdd.mono {μ : Set (Space d) → ℝ≥0∞} (h : SupAdd μ) {B₁ B₂ : Set (Space d)} (hB : B₁ ⊆ B₂) : μ B₁ ≤ μ B₂ := by
  have := h B₁ (B₂ \ B₁) disjoint_sdiff_right
  rw [union_sdiff_cancel hB] at this
  exact le_self_add.trans this

theorem SupAdd.sum {μ : Set (Space d) → ℝ≥0∞} (h : SupAdd μ) {ι : Type*} (S : Finset ι) (B : ι → Set (Space d)) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j)) :
    ∑ i ∈ S, μ (B i) ≤ μ (⋃ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    refine (add_le_add_right (ih fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)) _).trans (h _ _ ?_)
    exact disjoint_iUnion₂_right.2 fun j hj => hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) fun e => hi (e ▸ hj)

/-- **Surgery at one shell** -/
theorem surg (hF : EucCont F) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) {z : Space d} {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ) (hC : Contact F z r Λ)
    (ha : 2 * r ≤ sup z (P a)) (hb : 2 * r ≤ sup z (P b)) :
    ∃ (P' : ℝ → Space d) (ν : Set (Space d) → ℝ≥0∞), F.IsCurve P' a b ∧ F.len P' a b ≠ ∞ ∧ P' a = P a ∧ P' b = P b ∧ (∀ u ∈ Icc a b, P' u = P u ∨ P' u ∈ buf z r) ∧
      (∀ u ∈ Icc a b, P' u ∉ cbox z (3 / 4 * r)) ∧ SupAdd ν ∧ ν univ ≤ ENNReal.ofReal (Λ + 1) * lam F P a b (shl z r) ∧ (∀ B, Disjoint B (buf z r) → ν B = 0) ∧
      ∀ B, lam F P' a b B ≤ lam F P a b B + ν B := by
  have hin : ∀ x : Space d, x ∉ obox z r → x ∉ cbox z (3 / 4 * r) := fun x hx h => hx fun i => (h i).trans_lt (by linarith)
  by_cases hm : ∃ t₀ ∈ Icc a b, P t₀ ∈ obox z r
  swap
  · push Not at hm
    exact ⟨P, fun _ => 0, hP, hL, rfl, rfl, fun _ _ => Or.inl rfl, fun u hu => hin _ (hm u hu), fun _ _ _ => by simp, zero_le, fun _ _ => rfl, fun B => by simp⟩
  obtain ⟨t₀, ht₀, hm⟩ := hm
  have hmc : P t₀ ∈ cbox z r := fun i => (hm i).le
  have hout : ∀ x : Space d, 2 * r ≤ sup z x → x ∉ obox z (2 * r) := fun x hx h => absurd ((Ort.mem_obox_iff (by linarith)).1 h) (not_lt.2 hx)
  -- the last exit
  obtain ⟨u, v, h1, h2, h3, hA, h4⟩ := Fst.last_arm hF hP hL hr ht₀ hmc (hout _ hb)
  -- the first entrance: the last exit of the reversed curve
  set Pr : ℝ → Space d := fun w => P (a + b - w) with hPr
  have hPrL : F.len Pr a b ≠ ∞ := by rw [hPr, F.len_reverse P hP.1]; exact hL
  obtain ⟨u', v', g1, g2, g3, hA', g4⟩ := Fst.last_arm hF (Bind.isCurve_reverse hP) hPrL hr (t₀ := a + b - t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ (by simpa using hmc) (hout _ (by simpa using ha))
  have hlr : F.len Pr u' v' = F.len P (a + b - v') (a + b - u') := Bind.len_reverse' F P (a + b) g2
  have hl1 : F.len Pr u' v' + F.len P u v ≤ lam F P a b (shl z r) := by
    refine le_trans (add_le_add ?_ ?_) (lam_time (F := F) (P := P) (B := shl z r) (le_refl t₀) ht₀.1 ht₀.2)
    · rw [hlr]
      exact len_le_lam (by linarith) (by linarith) (by linarith) fun w hw => by simpa [hPr] using hA'.mapsTo (show a + b - w ∈ Icc u' v' from ⟨by linarith [hw.2], by linarith [hw.1]⟩)
    · exact len_le_lam h1 h2 h3 hA.mapsTo
  have hpos : 0 < F.len P u v := len_pos F h2 fun e => by
    have k1 := (mem_lsph_iff hr).1 hA.left
    have k2 := (mem_lsph_iff (by linarith)).1 hA.right
    rw [e, k2] at k1; linarith
  have hfin : F.len Pr u' v' + F.len P u v ≠ ∞ := ENNReal.add_ne_top.2 ⟨hA'.finite, hA.finite⟩
  have hlt : intSetDist F (buf z r) (tr Pr u' v') (tr P u v) < ENNReal.ofReal (Λ + 1) * (F.len Pr u' v' + F.len P u v) := by
    refine (hC _ _ _ _ _ _ hA' hA).trans_lt ?_
    rw [ENNReal.ofReal_add hΛ zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    exact ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hpos.trans_le le_add_self).ne'
  obtain ⟨Q, hQ, ⟨w', hw', hQ0⟩, ⟨t, ht, hQ1⟩, hQV, hQL⟩ := exists_curve01 hlt
  set s := a + b - w' with hs
  have hsP : P s ∉ obox z r := (hA'.mapsTo hw').2
  have hst : s < t := by
    refine lt_of_le_of_ne (by linarith [hw'.1, ht.1]) fun e => ?_
    have : s = t₀ := by linarith [hw'.1, ht.1]
    exact hsP (this ▸ hm)
  have has : a ≤ s := by linarith [hw'.2]
  have htb : t ≤ b := ht.2.trans h3
  obtain ⟨P', hP', e1, e3, hV, hl⟩ := glue hP has hst htb hQ hQ0.symm hQ1.symm
  have hVb : tr P' s t ⊆ buf z r := hV.trans hQV
  have cov : ∀ w ∈ Icc a b, w ∈ Icc a s ∨ w ∈ Icc s t ∨ w ∈ Icc t b := fun w hw => by
    rcases le_total w s with h | h
    · exact Or.inl ⟨hw.1, h⟩
    · rcases le_total w t with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h', hw.2⟩)
  refine ⟨P', fun B => lam F P' s t B, hP', ?_, e1 ⟨le_rfl, has⟩, e3 ⟨htb, le_rfl⟩, fun w hw => ?_, fun w hw => ?_, supAdd_lam, ?_, fun B hB => lam_zero (hB.mono_right hVb), fun B => ?_⟩
  · rw [← F.len_add P' has (hst.le.trans htb), ← F.len_add P' hst.le htb, hl, Cnt.len_congr e1, Cnt.len_congr e3]
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hL (Bind.len_mono F P le_rfl (hst.le.trans htb)), ENNReal.add_ne_top.2 ⟨(hQL.trans_le le_top).ne, ne_top_of_le_ne_top hL (Bind.len_mono F P (has.trans hst.le) le_rfl)⟩⟩
  · rcases cov w hw with h | h | h
    · exact Or.inl (e1 h)
    · exact Or.inr (hVb (mem_image_of_mem _ h))
    · exact Or.inl (e3 h)
  · rcases cov w hw with h | h | h
    · rw [e1 h]
      have := g4 (a + b - w) ⟨by linarith [h.2, hw'.1], by linarith [h.1]⟩
      exact hin _ (by simpa [hPr] using this)
    · exact (hVb (mem_image_of_mem _ h)).2
    · rw [e3 h]; exact hin _ (h4 w ⟨ht.1.trans h.1, h.2⟩)
  · exact (lam_le_len hst.le).trans ((hl.le.trans hQL.le).trans (mul_le_mul_right hl1 _))
  · calc lam F P' a b B ≤ lam F P' a s B + (lam F P' s t B + lam F P' t b B) := (lam_split has (hst.le.trans htb)).trans (add_le_add_right (lam_split hst.le htb) _)
      _ ≤ lam F P a s B + (lam F P' s t B + lam F P t b B) := add_le_add (lam_congr e1) (add_le_add_right (lam_congr e3) _)
      _ = (lam F P a s B + lam F P t b B) + lam F P' s t B := by ring
      _ ≤ _ := add_le_add_left (lam_time hst.le has htb) _

/-- **Surgery at finitely many shells with disjoint cubes** -/
theorem surgeries (hF : EucCont F) (hP : F.IsCurve P a b) (hL : F.len P a b ≠ ∞) {Λ : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*} (S : Finset ι) (z : ι → Space d) (r : ι → ℝ) (hr : ∀ i ∈ S, 0 < r i)
    (hC : ∀ i ∈ S, Contact F (z i) (r i) Λ) (ha : ∀ i ∈ S, 2 * r i ≤ sup (z i) (P a)) (hb : ∀ i ∈ S, 2 * r i ≤ sup (z i) (P b))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (cbox (z i) (9 / 4 * r i)) (cbox (z j) (9 / 4 * r j))) :
    ∃ (P' : ℝ → Space d) (ν : Set (Space d) → ℝ≥0∞), F.IsCurve P' a b ∧ F.len P' a b ≠ ∞ ∧ P' a = P a ∧ P' b = P b ∧ (∀ u ∈ Icc a b, P' u = P u ∨ ∃ i ∈ S, P' u ∈ buf (z i) (r i)) ∧
      (∀ i ∈ S, ∀ u ∈ Icc a b, P' u ∉ cbox (z i) (3 / 4 * r i)) ∧ SupAdd ν ∧ ν univ ≤ ENNReal.ofReal (Λ + 1) * ∑ i ∈ S, lam F P a b (shl (z i) (r i)) ∧
      (∀ B, (∀ i ∈ S, Disjoint B (buf (z i) (r i))) → ν B = 0) ∧ ∀ B, lam F P' a b B ≤ lam F P a b B + ν B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨P, fun _ => 0, hP, hL, rfl, rfl, fun _ _ => Or.inl rfl, by simp, fun _ _ _ => by simp, by simp, fun _ _ => rfl, fun B => by simp⟩
  | insert j S hj ih =>
    have hs : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have hjj := Finset.mem_insert_self j S
    obtain ⟨P₁, ν₁, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := ih (fun i hi => hr i (hs i hi)) (fun i hi => hC i (hs i hi)) (fun i hi => ha i (hs i hi)) (fun i hi => hb i (hs i hi))
      fun i hi l hl => hd i (hs i hi) l (hs l hl)
    obtain ⟨P₂, ν₂, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := surg hF k1 k2 (hr j hjj) hΛ (hC j hjj) (k3 ▸ ha j hjj) (k4 ▸ hb j hjj)
    have hbD : ∀ i, buf (z i) (r i) ⊆ cbox (z i) (9 / 4 * r i) := fun i x hx l => (hx.1 l).le
    have hdj : ∀ i ∈ S, Disjoint (cbox (z j) (9 / 4 * r j)) (cbox (z i) (9 / 4 * r i)) := fun i hi => hd j hjj i (hs i hi) fun e => hj (e ▸ hi)
    have hrj := hr j hjj
    have hsj : shl (z j) (r j) ⊆ cbox (z j) (9 / 4 * r j) := fun x hx l => (hx.1 l).trans (by linarith)
    refine ⟨P₂, fun B => ν₁ B + ν₂ B, m1, m2, m3.trans k3, m4.trans k4, fun u hu => ?_, fun i hi u hu => ?_, k7.add m7, ?_, fun B hB => ?_, fun B => ?_⟩
    · rcases m5 u hu with h | h
      · rcases k5 u hu with h' | ⟨i, hi, h'⟩
        · exact Or.inl (h.trans h')
        · exact Or.inr ⟨i, hs i hi, h ▸ h'⟩
      · exact Or.inr ⟨j, hjj, h⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact m6 u hu
      · rcases m5 u hu with h | h
        · rw [h]; exact k6 i hi u hu
        · exact fun h' => disjoint_left.1 (hdj i hi) (hbD j h) fun l => (h' l).trans (by linarith [hr i (hs i hi)])
    · have h1 : lam F P₁ a b (shl (z j) (r j)) ≤ lam F P a b (shl (z j) (r j)) := by
        refine (k10 _).trans (le_of_eq ?_)
        rw [k9 _ fun i hi => (hdj i hi).mono hsj (hbD i), add_zero]
      refine (add_le_add k8 (m8.trans (mul_le_mul_right h1 _))).trans (le_of_eq ?_)
      rw [Finset.sum_insert hj, mul_add, add_comm]
    · change ν₁ B + ν₂ B = 0
      rw [k9 B fun i hi => hB i (hs i hi), m9 B (hB j hjj), add_zero]
    · exact (m10 B).trans ((add_le_add_left (k10 B) _).trans (add_assoc _ _ _).le)

end AlmostSureLFPP.Cua
