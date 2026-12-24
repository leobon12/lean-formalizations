import AlmostSureLFPP.SkelJ3
import StrongConfluence.RfpMeas

/-!
# Step B2, deterministic part 1: crossing costs of compact sets `K ⊆ A_1(0)`

`crs M K` is the infimum of the `M`-lengths of curves in `K` from `|x| = 1` to `|x| = 2`. `Rel C D M`: along `M n` the numbers `crs · K` are asymptotically at least `C⁻¹ crs D K`, and connections in the buffer cost asymptotically at most `C` times those of `D`.
It holds for the constant sequence `D`, and by J19 (a0) for path metrics in the setting `Lim`. `contact_ev`: contact of `D` then gives near contact for pairs `F n`, `G n`. Long curves need no separate treatment: `crs D K = ∞` forces `crs (M n) K → ∞`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open StrongConfluence.Tkt
open scoped ENNReal

namespace AlmostSureLFPP.Bct
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-- the crossing cost of `K` -/
def crs (M : ExtMetric (Space d)) (K : Set (Space d)) : ℝ≥0∞ := intSetDist M K (K ∩ lsph 0 1) (K ∩ lsph 0 2)

structure Rel (C : ℝ) (D : ExtMetric (Space d)) (M : ℕ → ExtMetric (Space d)) : Prop where
  low : ∀ K, IsCompact K → ∀ x : ℝ≥0∞, ENNReal.ofReal C * x < crs D K → ∀ᶠ n in atTop, x < crs (M n) K
  up : ∀ (X Y : Set (Space d)) (m : ℝ≥0∞), intSetDist D (buf 0 1) X Y < m → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, intSetDist (M n) (buf 0 1) (nb ρ X) (nb ρ Y) ≤ ENNReal.ofReal C * m

theorem one_le_ofReal {C : ℝ} (hC : 1 ≤ C) : 1 ≤ ENNReal.ofReal C := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC

theorem le_ofReal_mul {C : ℝ} (hC : 1 ≤ C) (x : ℝ≥0∞) : x ≤ ENNReal.ofReal C * x := le_mul_of_one_le_left' (one_le_ofReal hC)

theorem Rel.const {C : ℝ} (hC : 1 ≤ C) (D : ExtMetric (Space d)) : Rel C D fun _ => D :=
  ⟨fun _ _ x hx => Eventually.of_forall fun _ => (le_ofReal_mul hC x).trans_lt hx,
    fun _ _ _ hm _ hρ => Eventually.of_forall fun _ => ((intSetDist_mono_sets (self_subset_nb hρ.le _) (self_subset_nb hρ.le _)).trans hm.le).trans (le_ofReal_mul hC _)⟩

theorem isClosed_lsph (z : Space d) (r : ℝ) : IsClosed (lsph z r) := (isCompact_cbox _ _).isClosed.sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _)

theorem crs_le_len {M : ExtMetric (Space d)} {K : Set (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : M.IsCurve P a b) (hK : MapsTo P (Icc a b) K) (h1 : P a ∈ lsph 0 1) (h2 : P b ∈ lsph 0 2) : crs M K ≤ M.len P a b :=
  (iInf₂_le _ ⟨hK (left_mem_Icc.2 hP.1), h1⟩).trans ((iInf₂_le _ ⟨hK (right_mem_Icc.2 hP.1), h2⟩).trans (intDist_le_len hP hK))

theorem crs_anti (M : ExtMetric (Space d)) {K K' : Set (Space d)} (h : K ⊆ K') : crs M K' ≤ crs M K :=
  (intSetDist_anti h _ _).trans (intSetDist_mono_sets (inter_subset_inter_left _ h) (inter_subset_inter_left _ h))

theorem crs_empty (M : ExtMetric (Space d)) : crs M ∅ = ∞ := by simp [crs, intSetDist]

/-! ### Path metrics in the setting of J19 -/

theorem Lim.comp {ψ C : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ C f D φ) {s : ℕ → ℕ} (hs : StrictMono s) : Lim ψ C f D fun n => φ (s n) :=
  ⟨h.pos, h.one_le, h.dir, h.length, h.cont, let ⟨E, h1, h2⟩ := h.lim; ⟨E, fun i => (h1 i).comp hs.tendsto_atTop, h2⟩⟩

theorem Rel.of_lim (h19a : StJ19a d) (h19b : StJ19b d) (hd : 2 ≤ d) {ψ C : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ C f D φ) :
    Rel C D.toExtMetric fun n => pathMet ψ (φ n) := by
  have hC0 : 0 < C := one_pos.trans_le h.one_le
  have hC1 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC0).ne'
  constructor
  · intro K hK x hx
    by_contra hcon
    have hf : ∃ᶠ n in atTop, crs (pathMet ψ (φ n)) K ≤ x := by simpa only [Filter.Frequently, not_le] using hcon
    obtain ⟨s, hs, hsx⟩ := extraction_of_frequently_atTop hf
    have hx1 : x < crs D.toExtMetric K / ENNReal.ofReal C := (ENNReal.lt_div_iff_mul_lt (.inl hC1) (.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
    obtain ⟨y, hxy, hy⟩ := exists_between hx1
    have hy1 : ENNReal.ofReal C * y < crs D.toExtMetric K := by rw [mul_comm]; exact (ENNReal.lt_div_iff_mul_lt (.inl hC1) (.inl ENNReal.ofReal_ne_top)).1 hy
    have hyt : y ≠ ∞ := hy.ne_top
    have key : ∀ n, ∃ (P : ℝ → Space d) (L : ℝ), IsArc (pathMet ψ (φ (s n))) K P L ∧ P 0 ∈ K ∩ lsph 0 1 ∧ P L ∈ K ∩ lsph 0 2 ∧ ENNReal.ofReal L < y := fun n => exists_arc_set_lt ((hsx n).trans_lt hxy)
    choose P L hP h0 h1 hL using key
    obtain ⟨t, Q, a', b', ht, hQ, hQl, ha, hb, -⟩ := h19b hd ψ C f D _ (Lim.comp h hs) K hK P (fun _ => 0) L (fun _ => y.toReal) y.toReal tendsto_const_nhds fun n =>
      ⟨⟨(hP n).isCurve, by rw [(hP n).len]; exact ENNReal.ofReal_ne_top, (hP n).mapsTo⟩, by rw [(hP n).len, ENNReal.ofReal_toReal hyt]; exact (hL n).le⟩
    have h2 : Q a' ∈ K ∩ lsph 0 1 := (hK.isClosed.inter (isClosed_lsph _ _)).mem_of_tendsto ha (Eventually.of_forall fun k => h0 _)
    have h3 : Q b' ∈ K ∩ lsph 0 2 := (hK.isClosed.inter (isClosed_lsph _ _)).mem_of_tendsto hb (Eventually.of_forall fun k => h1 _)
    rw [ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_toReal hyt] at hQl
    exact absurd ((crs_le_len hQ.curve hQ.mapsTo h2.2 h3.2).trans hQl) (not_le.2 hy1)
  · intro X Y m hm ρ hρ
    by_cases hmt : m = ∞
    · rw [hmt, ENNReal.mul_top hC1]; exact Eventually.of_forall fun _ => le_top
    obtain ⟨R, L, hR, h0, h1, hL⟩ := exists_arc_set_lt hm
    have hLm : L < m.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hR.1 hmt).1 hL
    have hfin : D.toExtMetric.len R 0 L ≠ ∞ := by rw [hR.len]; exact ENNReal.ofReal_ne_top
    have hcomp : IsCompact (tr R 0 L) := isCompact_Icc.image_of_continuousOn (h.cont R 0 L hR.isCurve hfin)
    obtain ⟨ρ', hρ', hsub⟩ : ∃ ρ' > 0, nb ρ' (tr R 0 L) ⊆ buf 0 1 := by
      obtain ⟨η, hη, hsub⟩ := hcomp.exists_cthickening_subset_open (isOpen_buf 0 1) (image_subset_iff.2 hR.mapsTo)
      refine ⟨η / (√d + 1), by positivity, ?_⟩
      rintro x ⟨y, hy, hx⟩
      refine hsub (Metric.mem_cthickening_of_dist_le x y η _ hy ?_)
      rw [EuclideanSpace.dist_eq]
      have h2 : ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, (η / (√d + 1)) ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hx i) 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      refine (Real.sqrt_le_sqrt h2).trans ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hη : 0 < C * (m.toReal - L) := mul_pos hC0 (sub_pos.2 hLm)
    filter_upwards [h19a hd ψ C f D φ h R 0 L (min ρ ρ') _ (lt_min hρ hρ') hη ⟨hR.isCurve, hfin, mapsTo_univ _ _⟩] with n hn
    obtain ⟨P', a', b', c1, c2, c3, c4, c5⟩ := hn
    have hmem : MapsTo P' (Icc a' b') (buf 0 1) := fun t ht => hsub (nb_mono (min_le_right _ _) Subset.rfl (c4 (mem_image_of_mem _ ht)))
    refine (iInf₂_le (P' a') ⟨R 0, h0, fun i => (c2 i).trans (min_le_left _ _)⟩).trans ((iInf₂_le (P' b') ⟨R L, h1, fun i => (c3 i).trans (min_le_left _ _)⟩).trans ((intDist_le_len c1 hmem).trans (c5.trans (le_of_eq ?_))))
    rw [hR.len, ← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_add (mul_nonneg hC0.le hR.1) hη.le]
    conv_rhs => rw [← ENNReal.ofReal_toReal hmt, ← ENNReal.ofReal_mul hC0.le]
    congr 1; ring

/-! ### Contact -/

/-- small cubes around points of the shell have finite distances in the buffer -/
def Fin' (D : ExtMetric (Space d)) : Prop := ∀ x ∈ shl (0 : Space d) 1, ∀ y ∈ shl (0 : Space d) 1, ∀ ρ : ℝ, 0 < ρ → intSetDist D (buf 0 1) (cbox x ρ) (cbox y ρ) < ∞

theorem crs_pos {D : ExtMetric (Space d)} {A : ℝ} (hA : 0 < A) (hlow : ENNReal.ofReal A⁻¹ ≤ crs D (shl 0 1)) {K : Set (Space d)} (hK : K ⊆ shl 0 1) : 0 < crs D K :=
  ((ENNReal.ofReal_pos.2 (inv_pos.2 hA)).trans_le hlow).trans_le (crs_anti D hK)

/-- contact of `D` in terms of crossing costs -/
theorem contact_crs {D : ExtMetric (Space d)} {A : ℝ} (hA : 0 < A) (hc : Contact D 0 1 A) (hlow : ENNReal.ofReal A⁻¹ ≤ crs D (shl 0 1)) {K K' : Set (Space d)} (hK : K ⊆ shl 0 1) (hK' : K' ⊆ shl 0 1)
    (h : crs D K ≠ ∞) (h' : crs D K' ≠ ∞) : intSetDist D (buf 0 1) K K' ≤ ENNReal.ofReal A * (2 * (crs D K + crs D K')) := by
  have key : ∀ {K : Set (Space d)}, K ⊆ shl 0 1 → crs D K ≠ ∞ → ∃ (P : ℝ → Space d) (L : ℝ), IsArm D 0 1 P 0 L ∧ tr P 0 L ⊆ K ∧ D.len P 0 L ≤ 2 * crs D K := fun {K} hK h => by
    have h0 := crs_pos hA hlow hK
    have h1 : crs D K < 2 * crs D K := by rw [two_mul]; exact ENNReal.lt_add_right h h0.ne'
    obtain ⟨P, L, hP, h2, h3, hL⟩ := exists_arc_set_lt h1
    exact ⟨P, L, ⟨⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top, hP.mapsTo.mono_right hK⟩, h2.2, by simpa using h3.2⟩, image_subset_iff.2 hP.mapsTo, hP.len ▸ hL.le⟩
  obtain ⟨P, L, hP, h1, h2⟩ := key hK h
  obtain ⟨P', L', hP', h1', h2'⟩ := key hK' h'
  refine (intSetDist_mono_sets h1 h1').trans ((hc _ _ _ _ _ _ hP hP').trans ?_)
  rw [mul_add (2 : ℝ≥0∞)]
  exact mul_le_mul_right (add_le_add h2 h2') _

/-- **near contact for the pair `F n`, `G n`** at two fixed compact sets -/
theorem contact_ev {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) {D : ExtMetric (Space d)} {F G : ℕ → ExtMetric (Space d)} (hF : Rel C D F) (hG : Rel C D G) (hc : Contact D 0 1 A)
    (hlow : ENNReal.ofReal A⁻¹ ≤ crs D (shl 0 1)) (hfin : Fin' D) {K K' : Set (Space d)} (hK : IsCompact K) (hK' : IsCompact K') (hs : K ⊆ shl 0 1) (hs' : K' ⊆ shl 0 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, intSetDist (G n) (buf 0 1) (nb ρ K) (nb ρ K') ≤ ENNReal.ofReal (8 * A * C ^ 2) * (crs (G n) K + crs (F n) K') := by
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  have hC₁ : 1 ≤ 8 * A * C ^ 2 := by nlinarith [mul_le_mul hA (one_le_pow₀ hC (n := 2)) zero_le_one hA0.le]
  by_cases h : crs D K ≠ ∞ ∧ crs D K' ≠ ∞
  · obtain ⟨h, h'⟩ := h
    have p := crs_pos hA0 hlow hs
    have p' := crs_pos hA0 hlow hs'
    set c := (crs D K).toReal with hcd
    set c' := (crs D K').toReal with hcd'
    have e : crs D K = ENNReal.ofReal c := (ENNReal.ofReal_toReal h).symm
    have e' : crs D K' = ENNReal.ofReal c' := (ENNReal.ofReal_toReal h').symm
    have hc0 : 0 < c := ENNReal.toReal_pos p.ne' h
    have hc0' : 0 < c' := ENNReal.toReal_pos p'.ne' h'
    have h1 : intSetDist D (buf 0 1) K K' < ENNReal.ofReal (4 * A * (c + c')) := by
      refine (contact_crs hA0 hc hlow hs hs' h h').trans_lt ?_
      rw [e, e', ← ENNReal.ofReal_add hc0.le hc0'.le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul hA0.le]
      have : 0 < A * (c + c') := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have hx : ∀ {x : ℝ}, 0 < x → ENNReal.ofReal C * ENNReal.ofReal (x / (2 * C)) < ENNReal.ofReal x := fun {x} hx => by
      rw [← ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_lt_ofReal_iff hx]
      have : C * (x / (2 * C)) = x / 2 := by field_simp
      linarith
    filter_upwards [hG.up K K' _ h1 ρ hρ, hG.low K hK _ (e ▸ hx hc0), hF.low K' hK' _ (e' ▸ hx hc0')] with n g1 g2 g3
    refine g1.trans (le_trans (le_of_eq ?_) (mul_le_mul_right (add_le_add g2.le g3.le) _))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · refine Eventually.of_forall fun n => ?_
    rw [crs_empty, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']; exact le_top
  rcases K'.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · refine Eventually.of_forall fun n => ?_
    rw [crs_empty, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']; exact le_top
  -- one of the two costs is infinite, the distance stays bounded
  have h1 := hfin x (hs hx) y (hs' hy) (ρ / 2) (by linarith)
  obtain ⟨m, hm1, hm⟩ := exists_between h1
  set B := ENNReal.ofReal C * m
  have hB : ENNReal.ofReal C * B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm)
  have hsub : ∀ {K : Set (Space d)} {x : Space d}, x ∈ K → nb (ρ / 2) (cbox x (ρ / 2)) ⊆ nb ρ K := fun {K x} hx => by
    rintro u ⟨v, hv, hu⟩
    refine ⟨x, hx, fun i => ?_⟩
    have := abs_sub_le (u i) (v i) (x i)
    linarith [hu i, hv i]
  have h2 : ∀ᶠ n in atTop, B ≤ crs (G n) K + crs (F n) K' := by
    by_cases h3 : crs D K = ∞
    · exact (hG.low K hK B (h3 ▸ hB)).mono fun n hn => hn.le.trans le_self_add
    · have h4 : crs D K' = ∞ := by by_contra h5; exact h ⟨h3, h5⟩
      exact (hF.low K' hK' B (h4 ▸ hB)).mono fun n hn => hn.le.trans le_add_self
  filter_upwards [hG.up _ _ m hm1 (ρ / 2) (by linarith), h2] with n g1 g2
  exact (intSetDist_mono_sets (hsub hx) (hsub hy)).trans (g1.trans (g2.trans (le_ofReal_mul hC₁ _)))

end AlmostSureLFPP.Bct
