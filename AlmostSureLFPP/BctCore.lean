import AlmostSureLFPP.BctDet
import AlmostSureLFPP.FstExit
import AlmostSureLFPP.LocMain

/-!
# Step B2, deterministic part 2: the package from finitely many compact sets

`TPart D T C δ W`: the part of `NearPkg` which concerns `T`, with arms replaced by the finitely many sets `fam δ s`, `s ⊆ W` (unions of small cubes around centres in a finite set `W`). `nearPkg_of`: it gives `NearPkg`. `tpart_ev`: in the setting of J19 it holds for `n` large, with a constant which depends on
the constants of `D` and of the comparison only, not on `δ`.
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

/-! ### Small geometry -/

theorem lsph1_sub : lsph (0 : Space d) 1 ⊆ shl 0 1 := fun _ hx => ⟨fun i => (hx.1 i).trans (by norm_num), hx.2⟩

theorem lsph2_sub : lsph (0 : Space d) 2 ⊆ shl 0 1 := fun _ hx => ⟨fun i => (hx.1 i).trans (by norm_num), fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

theorem crs_shl (M : ExtMetric (Space d)) : crs M (shl 0 1) = intSetDist M (shl 0 1) (lsph 0 1) (lsph 0 2) := by
  rw [crs, inter_eq_self_of_subset_right lsph1_sub, inter_eq_self_of_subset_right lsph2_sub]

/-- `(t, 0, …, 0)` -/
def ax (d : ℕ) (t : ℝ) : Space d := WithLp.toLp 2 fun i => if i.1 = 0 then t else 0

theorem abs_ax {t : ℝ} (hd : 0 < d) {x : Space d} (hx : x ∈ cbox (ax d t) (1 / 16)) : |x ⟨0, hd⟩ - t| ≤ 1 / 16 ∧ ∀ i : Fin d, |x i| ≤ |t| + 1 / 16 := by
  refine ⟨by simpa [ax] using hx ⟨0, hd⟩, fun i => ?_⟩
  have h1 := hx i
  have h2 : |ax d t i| ≤ |t| := by simp only [ax]; split_ifs <;> simp
  have h3 := abs_sub_abs_le_abs_sub (x i) (ax d t i)
  linarith

theorem inner_solid (hd : 0 < d) : ax d (14 / 16) ∈ solidCtr d ∧ cbox (ax d (14 / 16)) (1 / 16) ⊆ cbox 0 1 := by
  refine ⟨⟨⟨fun i => if i.1 = 0 then 14 else 0, fun i => ?_⟩, fun x hx => ?_⟩, fun x hx i => ?_⟩
  · simp only [ax]; split_ifs <;> simp
  · obtain ⟨h1, h2⟩ := abs_ax hd hx
    refine ⟨fun i => ?_, fun h => ?_⟩
    · have := h2 i; rw [PiLp.zero_apply, sub_zero]; norm_num at this ⊢; linarith
    · have h3 := h ⟨0, hd⟩; rw [PiLp.zero_apply, sub_zero] at h3
      have := abs_le.1 h1; have := abs_le.1 h3; linarith
  · have := (abs_ax hd hx).2 i; rw [PiLp.zero_apply, sub_zero]; norm_num at this ⊢; linarith

theorem outer_solid (hd : 0 < d) : ax d (34 / 16) ∈ solidCtr d ∧ ∀ x ∈ cbox (ax d (34 / 16)) (1 / 16), x ∉ obox 0 2 := by
  refine ⟨⟨⟨fun i => if i.1 = 0 then 34 else 0, fun i => ?_⟩, fun x hx => ?_⟩, fun x hx h => ?_⟩
  · simp only [ax]; split_ifs <;> simp
  · obtain ⟨h1, h2⟩ := abs_ax hd hx
    refine ⟨fun i => ?_, fun h => ?_⟩
    · have := h2 i; rw [PiLp.zero_apply, sub_zero]; norm_num at this ⊢; linarith
    · have h3 := h ⟨0, hd⟩; rw [PiLp.zero_apply, sub_zero] at h3
      have := abs_le.1 h1; have := abs_le.1 h3; linarith
  · have h3 := h ⟨0, hd⟩; rw [PiLp.zero_apply, sub_zero] at h3
    have := abs_le.1 (abs_ax hd hx).1; have := abs_lt.1 h3; linarith

theorem finite_solidCtr (d : ℕ) : (solidCtr d).Finite := by
  have hf : (Set.pi univ fun _ : Fin d => (Icc (-36) 36 : Set ℤ)).Finite := Set.Finite.pi fun _ => finite_Icc _ _
  refine (hf.image fun k => (WithLp.toLp 2 fun i => (k i : ℝ) / 16 : Space d)).subset ?_
  rintro w ⟨⟨k, hk⟩, hw⟩
  refine ⟨k, fun i _ => ?_, PiLp.ext fun i => (hk i).symm⟩
  have h1 := (hw (fun i => by simp : w ∈ cbox w (1 / 16))).1 i
  rw [PiLp.zero_apply, sub_zero, hk i] at h1
  have h2 := abs_lt.1 h1
  constructor
  · have : (-36 : ℝ) ≤ k i := by linarith
    exact_mod_cast this
  · have : (k i : ℝ) ≤ 36 := by linarith
    exact_mod_cast this

/-- a connection from inside `|x| ≤ 1` to outside `|x| < 2` contains an arm of `A_1(0)` -/
theorem crs_le_of_cross {M : ExtMetric (Space d)} (hM : EucCont M) {U X Y : Set (Space d)} (hX : X ⊆ cbox 0 1) (hY : ∀ y ∈ Y, y ∉ obox (0 : Space d) 2) : crs M (shl 0 1) ≤ intSetDist M U X Y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨P, L, hP, h0, h1, hL⟩ := exists_arc_set_lt hc
  have hlen : M.len P 0 L ≠ ∞ := by rw [hP.len]; exact ENNReal.ofReal_ne_top
  obtain ⟨u, v, h2, h3, h4, hA, -⟩ := Fst.last_arm hM hP.isCurve hlen one_pos (left_mem_Icc.2 hP.1) (hX h0) (by rw [mul_one]; exact hY _ h1)
  have h5 := crs_le_len hA.curve hA.mapsTo hA.left (by simpa using hA.right)
  exact (h5.trans (NonposCharge.Proofs.Bind.len_mono M P h2 h4)).trans_lt (hP.len ▸ hL)

/-! ### Finitely many compact sets -/

/-- the part of the shell covered by the cubes of radius `δ/4` with centres in `s` -/
def fam (δ : ℝ) (s : Finset (Space d)) : Set (Space d) := shl 0 1 ∩ ⋃ w ∈ s, cbox w (δ / 4)

theorem isCompact_fam (δ : ℝ) (s : Finset (Space d)) : IsCompact (fam δ s) := (isCompact_shl 0 1).inter_right (s.finite_toSet.isClosed_biUnion fun w _ => (isCompact_cbox w _).isClosed)

theorem exists_cover {δ : ℝ} (hδ : 0 < δ) : ∃ W : Finset (Space d), shl (0 : Space d) 1 ⊆ ⋃ w ∈ W, cbox w (δ / 4) := by
  obtain ⟨W, hW⟩ := (isCompact_shl (0 : Space d) 1).elim_finite_subcover (fun w => obox w (δ / 4)) (fun w => HigherDimLFPP.DGZ.isOpen_obox w _) fun x _ => mem_iUnion.2 ⟨x, fun i => by simp; linarith⟩
  exact ⟨W, hW.trans (iUnion₂_mono fun w _ x hx i => (hx i).le)⟩

open Classical in
/-- every set in the shell is approximated from above by one of the sets `fam δ s` -/
theorem exists_fam {δ : ℝ} {W : Finset (Space d)} (hW : shl (0 : Space d) 1 ⊆ ⋃ w ∈ W, cbox w (δ / 4)) {A : Set (Space d)} (hA : A ⊆ shl 0 1) : ∃ s ∈ W.powerset, A ⊆ fam δ s ∧ nb (δ / 2) (fam δ s) ⊆ nb δ A := by
  refine ⟨W.filter fun w => (cbox w (δ / 4) ∩ A).Nonempty, Finset.mem_powerset.2 (Finset.filter_subset _ _), fun x hx => ⟨hA hx, ?_⟩, ?_⟩
  · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hW (hA hx))
    exact mem_iUnion₂.2 ⟨w, Finset.mem_filter.2 ⟨hw, x, hxw, hx⟩, hxw⟩
  · rintro x ⟨y, ⟨-, hy⟩, hx⟩
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hy
    obtain ⟨-, a, haw, ha⟩ := Finset.mem_filter.1 hw
    refine ⟨a, ha, fun i => ?_⟩
    have h1 := abs_sub_le (x i) (y i) (a i)
    have h2 := abs_sub_le (y i) (w i) (a i)
    have h3 := haw i
    rw [abs_sub_comm] at h3
    linarith [hx i, hyw i]

/-- near contact at the sets of the family -/
def FamC (F G : ExtMetric (Space d)) (C δ : ℝ) (W : Finset (Space d)) : Prop :=
  ∀ s ∈ W.powerset, ∀ s' ∈ W.powerset, intSetDist G (buf 0 1) (nb (δ / 2) (fam δ s)) (nb (δ / 2) (fam δ s')) ≤ ENNReal.ofReal C * (crs G (fam δ s) + crs F (fam δ s'))

theorem FamC.near {F G : ExtMetric (Space d)} {C δ : ℝ} {W : Finset (Space d)} (h : FamC F G C δ W) (hW : shl (0 : Space d) 1 ⊆ ⋃ w ∈ W, cbox w (δ / 4)) : NearContact F G C δ := by
  intro P a b A a' b' hP hA
  have key : ∀ {M : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} {K : Set (Space d)}, IsArm M 0 1 P a b → tr P a b ⊆ K → crs M K ≤ M.len P a b := fun hP hK =>
    crs_le_len hP.curve (image_subset_iff.1 hK) hP.left (by simpa using hP.right)
  obtain ⟨s, hs, h1, h2⟩ := exists_fam hW (image_subset_iff.2 hA.mapsTo)
  obtain ⟨s', hs', h1', h2'⟩ := exists_fam hW (image_subset_iff.2 hP.mapsTo)
  exact (intSetDist_mono_sets h2 h2').trans ((h s hs s' hs').trans (mul_le_mul_right (add_le_add (key hA h1) (key hP h1')) _))

/-- the part of the package which concerns `T` -/
structure TPart (D T : ExtMetric (Space d)) (C δ : ℝ) (W : Finset (Space d)) : Prop where
  low : ENNReal.ofReal C⁻¹ ≤ crs T (shl 0 1)
  upp : crs T (shl 0 1) ≤ ENNReal.ofReal C
  sol : ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist T (buf 0 1) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal C
  tt : FamC T T C δ W
  dt : FamC D T C δ W
  td : FamC T D C δ W

theorem nearPkg_of {D T : ExtMetric (Space d)} {A C δ : ℝ} {W : Finset (Space d)} (hA : 0 < A) (hAC : A ≤ C) (hD : Half D A) (h : TPart D T C δ W) (hW : shl (0 : Space d) 1 ⊆ ⋃ w ∈ W, cbox w (δ / 4)) : NearPkg D T C δ :=
  ⟨hD.mono hA hAC, crs_shl T ▸ h.low, crs_shl T ▸ h.upp, h.sol, h.tt.near hW, h.dt.near hW, h.td.near hW⟩

/-- what is needed of one realization of the limit metric -/
structure Gd (D : ExtMetric (Space d)) (A : ℝ) : Prop where
  half : Half D A
  sol : ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist D (buf 0 1) (cbox w (1 / 32)) (cbox w' (1 / 32)) ≤ ENNReal.ofReal A

/-- **B2 for one realization**: the constant `8 A C²` does not depend on `δ`. -/
theorem tpart_ev (hd : 2 ≤ d) {ψ C A : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ C f D φ) (hA : 1 ≤ A) (hG : Gd D.toExtMetric A) (hF : Fin' D.toExtMetric) {δ : ℝ} (hδ : 0 < δ)
    (W : Finset (Space d)) : ∀ᶠ n in atTop, TPart D.toExtMetric (pathMet ψ (φ n)) (8 * A * C ^ 2) δ W := by
  have hC := h.one_le
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  have hT := Rel.of_lim (Loc.main_a d) (Loc.main_b d) hd h
  have hc := Rel.const hC D.toExtMetric
  have hlow : ENNReal.ofReal A⁻¹ ≤ crs D.toExtMetric (shl 0 1) := crs_shl D.toExtMetric ▸ hG.half.cross_lower
  have e1 : ENNReal.ofReal C * ENNReal.ofReal (1 / (2 * C * A)) < crs D.toExtMetric (shl 0 1) := by
    refine lt_of_lt_of_le ?_ hlow
    rw [← ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hA0)]
    have : C * (1 / (2 * C * A)) = A⁻¹ / 2 := by field_simp
    linarith [inv_pos.2 hA0]
  have hsol : ∀ᶠ n in atTop, ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist (pathMet ψ (φ n)) (buf 0 1) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal (8 * A * C ^ 2) := by
    refine (finite_solidCtr d).eventually_all.2 fun w hw => (finite_solidCtr d).eventually_all.2 fun w' hw' => ?_
    have h1 : intSetDist D.toExtMetric (buf 0 1) (cbox w (1 / 32)) (cbox w' (1 / 32)) < ENNReal.ofReal (2 * A) := (hG.sol w hw w' hw').trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    have hsub : ∀ w : Space d, nb (1 / 32) (cbox w (1 / 32)) ⊆ cbox w (1 / 16) := fun w => by
      rintro x ⟨y, hy, hx⟩ i
      have := abs_sub_le (x i) (y i) (w i)
      linarith [hx i, hy i]
    filter_upwards [hT.up _ _ _ h1 (1 / 32) (by norm_num)] with n hn
    refine (intSetDist_mono_sets (hsub w) (hsub w')).trans (hn.trans ?_)
    rw [← ENNReal.ofReal_mul hC0.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hA0 hC0, mul_le_mul_of_nonneg_left hC (mul_pos hA0 hC0).le])
  have hfam : ∀ {F G : ℕ → ExtMetric (Space d)}, Rel C D.toExtMetric F → Rel C D.toExtMetric G → ∀ᶠ n in atTop, FamC (F n) (G n) (8 * A * C ^ 2) δ W := fun hF' hG' =>
    (Filter.eventually_all_finset _).2 fun s _ => (Filter.eventually_all_finset _).2 fun s' _ =>
      contact_ev hC hA hF' hG' hG.half.contact hlow hF (isCompact_fam δ s) (isCompact_fam δ s') inter_subset_left inter_subset_left (by linarith)
  filter_upwards [hT.low _ (isCompact_shl 0 1) _ e1, hsol, hfam hT hT, hfam hc hT, hfam hT hc] with n g1 g2 g3 g4 g5
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) g1.le, ?_, g2, g3, g4, g5⟩
  · rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith [mul_pos hA0 hC0, mul_le_mul_of_nonneg_left hC (mul_pos hA0 hC0).le])
  · have hd0 : 0 < d := by omega
    have hE : EucCont (pathMet ψ (φ n)) := fun P a b hP _ => ((NonposCharge.Proofs.pathMet_isCurve_iff ψ (φ n) P a b).1 hP).2
    exact (crs_le_of_cross hE (inner_solid hd0).2 (outer_solid hd0).2).trans (g2 _ (inner_solid hd0).1 _ (outer_solid hd0).1)

end AlmostSureLFPP.Bct
