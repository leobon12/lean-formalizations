import NonposCharge.Proofs.S11Con

/-!
# Proposition 11.17 (`prop:count`), part C2: weights which are sums of bumps, and paths in the coordinates of a sub-label
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con
open NonposCharge.Proofs.Bind (UnitPath)

variable {d : ℕ}

/-- Continuous bounded functions `h ≥ 0`, the exponents of the weights `e^{-ξh}`. -/
structure IsWt (h : Space d → ℝ) : Prop where
  cont : Continuous h
  nonneg : ∀ x, 0 ≤ h x
  bdd : ∃ m, ∀ x, h x ≤ m

theorem IsWt.zero : IsWt (fun _ : Space d => (0 : ℝ)) := ⟨continuous_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩

theorem IsWt.wt_cont {ξ : ℝ} {h : Space d → ℝ} (hh : IsWt h) : Continuous fun x => Real.exp (-ξ * h x) := by
  have := hh.cont; fun_prop

theorem IsWt.regular {ξ : ℝ} {h : Space d → ℝ} (hh : IsWt h) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) : IsLocallyRegular (discMet ξ h X) :=
  weylMet_isLocallyRegular hX hh.wt_cont fun _ => Real.exp_pos _

theorem disc_zero {ξ : ℝ} {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) : discMet ξ (fun _ => 0) X = X := by
  have h := tilt_zero (d := d) ξ hX
  rw [tiltMet] at h
  rw [discMet]
  simpa only [mul_zero] using h

variable {ξ : ℝ} {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ}

/-- `X_h`-paths of finite length are `X`-paths. -/
theorem IsWt.curve {h : Space d → ℝ} (hh : IsWt h) (hX : IsLocallyRegular X) (hP : (discMet ξ h X).IsCurve P a b) (hL : (discMet ξ h X).len P a b ≠ ∞) :
    X.IsCurve P a b ∧ X.len P a b ≠ ∞ := (weylMet_curve_iff hX hh.wt_cont (fun _ => Real.exp_pos _) P a b).1 ⟨hP, hL⟩

theorem IsWt.curve' {h : Space d → ℝ} (hh : IsWt h) (hX : IsLocallyRegular X) (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) :
    (discMet ξ h X).IsCurve P a b ∧ (discMet ξ h X).len P a b ≠ ∞ := (weylMet_curve_iff hX hh.wt_cont (fun _ => Real.exp_pos _) P a b).2 ⟨hP, hL⟩

theorem IsWt.len {h : Space d → ℝ} (hh : IsWt h) (hX : IsLocallyRegular X) (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) :
    (discMet ξ h X).len P a b = arcIntegral X (fun x => Real.exp (-ξ * h x)) P hP hL := weylMet_len hX hh.wt_cont (fun _ => Real.exp_pos _) P a b hP hL

theorem arcIntegral_congr {w w' : Space d → ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) (h : ∀ t ∈ Icc a b, w (P t) = w' (P t)) :
    arcIntegral X w P hP hL = arcIntegral X w' P hP hL :=
  lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => by dsimp only; rw [h t (Ioc_subset_Icc_self ht)]))

/-- The length depends on the weight on the path only. -/
theorem IsWt.len_congr {h h' : Space d → ℝ} (hh : IsWt h) (hh' : IsWt h') (hX : IsLocallyRegular X) (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞)
    (e : ∀ s ∈ Icc a b, h (P s) = h' (P s)) : (discMet ξ h X).len P a b = (discMet ξ h' X).len P a b := by
  rw [hh.len hX hP hL, hh'.len hX hP hL]
  exact arcIntegral_congr (w := fun x => Real.exp (-ξ * h x)) (w' := fun x => Real.exp (-ξ * h' x)) hP hL fun s hs => by rw [e s hs]

/-- A larger exponent gives a smaller metric. -/
theorem wt_anti (hξ : 0 < ξ) {h h' : Space d → ℝ} (hh : IsWt h) (hh' : IsWt h') (hle : ∀ x, h' x ≤ h x) (hX : IsLocallyRegular X) {S S' : Set (Space d)} (hS : S ⊆ S') (x y : Space d) :
    intDist (discMet ξ h X) S' x y ≤ intDist (discMet ξ h' X) S x y := by
  refine le_of_forall_gt fun e he => ?_
  obtain ⟨l, P, hl, hPS, h0, h1, hle', hlip⟩ := exists_unit_path he
  have hlip' := lip_iff.2 hlip
  have hP : (discMet ξ h' X).IsCurve P 0 l := ⟨hl, hlip'.continuousOn⟩
  have hlen : (discMet ξ h' X).len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hlip'
  have hL : (discMet ξ h' X).len P 0 l ≠ ∞ := (hlen.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨k1, k2⟩ := hh'.curve hX hP hL
  have h3 := intDist_le_len (hh.curve' (ξ := ξ) hX k1 k2).1 (hPS.mono_right hS)
  rw [h0, h1] at h3
  refine lt_of_le_of_lt (h3.trans (le_trans ?_ hlen)) hle'
  rw [hh.len hX k1 k2, hh'.len hX k1 k2]
  exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hle (P t)]))

theorem disc_eq_tilt (ξ : ℝ) (h : Space d → ℝ) (X : ExtMetric (Space d)) : discMet ξ h X = tiltMet ξ (fun x => -h x) X := by
  rw [discMet, tiltMet]; congr 1; funext x; congr 1; ring

theorem IsWt.len_ne_top (hξ : 0 < ξ) {h : Space d → ℝ} (hh : IsWt h) (hX : IsLocallyRegular X) (hL : (discMet ξ h X).len P a b ≠ ∞) : X.len P a b ≠ ∞ := by
  obtain ⟨m, hm⟩ := hh.bdd
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(ξ * m)) := ⟨_, rfl⟩
  have hc' : 0 < c := hc ▸ Real.exp_pos _
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc').ne'
  have h1 : LipschitzOnWith c.toNNReal⁻¹ (fun z : (discMet ξ h X).Space => X.pt ((discMet ξ h X).val z)) univ := fun z _ z' _ => by
    change X (z, z') ≤ _ * discMet ξ h X (z, z')
    have h2 := le_tilt (a := m) hξ hX (g := fun x => -h x) hh.cont.neg (fun x => by rw [abs_neg, abs_of_nonneg (hh.nonneg x)]; exact hm x) (z, z')
    have h3 : ((c.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ := ENNReal.coe_inv (Real.toNNReal_pos.2 hc').ne'
    rw [h3, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm, disc_eq_tilt, hc]
    exact h2
  have h2 := h1.comp_eVariationOn_le (g := (discMet ξ h X).pt ∘ P) (s := Icc a b) (fun _ _ => mem_univ _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hL) h2

/-- On the parts of a path where the exponent is `0` the duration bounds the length for `E`. -/
theorem kept (hξ : 0 < ξ) {h : Space d → ℝ} (hh : IsWt h) (hX : IsLocallyRegular X) {E : ExtMetric (Space d)} (hle : ∀ p, E p ≤ X p) {U : Set (Space d)} {L : ℝ} (hP : UnitPath ξ h X P 0 L) (hU : MapsTo P (Icc 0 L) U)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) (hz : ∀ r ∈ Ioo s t, h (P r) = 0) : intDist E U (P s) (P t) ≤ ENNReal.ofReal (t - s) := by
  rcases hst.eq_or_lt with rfl | hst'
  · rw [Bind.intDist_self E (hU ⟨h0, ht⟩)]; exact zero_le
  have hP' := hP.sub h0 hst ht
  have hc : ContinuousOn P (Icc s t) := isCurve_continuousOn hX hP'.curve
  have hz' : ∀ r ∈ Icc s t, h (P r) = 0 := by
    have hcl : IsClosed {x | h x = 0} := isClosed_eq hh.cont continuous_const
    exact Bind.mapsTo_Icc_of_Ioo hst' hc hcl hz
  have hu := hP'.unit s t le_rfl hst le_rfl
  have hLX : X.len P s t ≠ ∞ := hh.len_ne_top hξ hX (hu ▸ ENNReal.ofReal_ne_top)
  have h1 : X.len P s t = ENNReal.ofReal (t - s) := by
    rw [← hu, hh.len_congr IsWt.zero hX hP'.curve hLX hz', disc_zero hX]
  have hlip : LipschitzWith 1 (E.pt ∘ X.val : X.Space → E.Space) := fun x y => by
    rw [ENNReal.coe_one, one_mul]; exact hle _
  have hcur : E.IsCurve P s t := ⟨hst, hlip.continuous.comp_continuousOn hP'.curve.2⟩
  refine (intDist_le_len hcur (hU.mono_left (Icc_subset_Icc h0 ht))).trans ?_
  rw [← h1]
  have h2 := (hlip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := X.pt ∘ P) (s := Icc s t) fun _ _ => mem_univ _
  rwa [ENNReal.coe_one, one_mul] at h2

/-! ### The coordinates of a sub-label -/

/-- The path `P` from the time `a` on, in the coordinates of a sub-label with center `z`, scale `r` and unit `s`. -/
def pb (r s : PosReal) (z : Space d) (P : ℝ → Space d) (a : ℝ) (t : ℝ) : Space d := (affE r z).symm (P (a + s * t))

theorem isWt_bump {f : Space d → ℝ} (hf : NonposCharge.IsBump f) : IsWt f := by
  obtain ⟨m, hm⟩ := (isCompact_cbox (0 : Space d) 6.5).exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨hf.continuous, hf.nonneg, max m 0, fun x => ?_⟩
  by_cases hx : x ∈ cbox (0 : Space d) 6.5
  · exact ((Real.le_norm_self _).trans (hm x hx)).trans (le_max_left _ _)
  · rw [hf.zero_off x fun h' => hx fun i => (h'.2 i).le]; exact le_max_right _ _

theorem symm_affE (r : PosReal) (z x : Space d) : (affE r z).symm x = (r : ℝ)⁻¹ • (x - z) := by
  rw [Equiv.symm_apply_eq, affE_apply, smul_inv_smul₀ r.2.ne']; abel

theorem continuous_symm_affE (r : PosReal) (z : Space d) : Continuous fun x : Space d => (affE r z).symm x := by
  simp only [symm_affE]; fun_prop

theorem isWt_pull {f : Space d → ℝ} (hf : IsWt f) (r : PosReal) (z : Space d) : IsWt fun x => f ((affE r z).symm x) :=
  ⟨hf.cont.comp (continuous_symm_affE r z), fun _ => hf.nonneg _, hf.bdd.imp fun _ h _ => h _⟩

theorem disc_aff {f : Space d → ℝ} (hf : IsWt f) (hX : IsLocallyRegular X) (c r : PosReal) (z : Space d) :
    discMet ξ f (affMet c r z X) = affMet c r z (discMet ξ (fun x => f ((affE r z).symm x)) X) := by
  have h := weyl_affMet hX c r z (isWt_pull hf r z).wt_cont (w := fun x => Real.exp (-ξ * f ((affE r z).symm x))) fun _ => Real.exp_pos _
  rw [discMet, discMet, ← h]
  congr 1; funext x
  simp only [Function.comp, Equiv.symm_apply_apply]

theorem len_affine (Y : ExtMetric (Space d)) (P : ℝ → Space d) (a s : ℝ) (hs : 0 < s) (u v : ℝ) : Y.len (fun t => P (a + s * t)) u v = Y.len P (a + s * u) (a + s * v) := by
  have h1 : MonotoneOn (fun t : ℝ => a + s * t) (Icc u v) := fun x _ y _ hxy => by dsimp only; nlinarith
  have h2 : (fun t : ℝ => a + s * t) '' Icc u v = Icc (a + s * u) (a + s * v) := by
    have : (fun t : ℝ => a + s * t) = (fun t => a + t) ∘ fun t => s * t := rfl
    rw [this, image_comp, image_mul_left_Icc' hs, image_const_add_Icc]
  have h3 := eVariationOn.comp_eq_of_monotoneOn (Y.pt ∘ P) (fun t : ℝ => a + s * t) h1
  rw [h2] at h3
  exact h3

/-- A path with unit speed for `X_h` is admissible in the coordinates of a sub-label, if `h` is the bump of this sub-label in its cube. -/
theorem adm_of_run (hξ : 0 < ξ) {f h : Space d → ℝ} (hf : NonposCharge.IsBump f) (hh : IsWt h) (hX : IsLocallyRegular X) {r s : PosReal} {z : Space d} (he : ∀ x ∈ cbox z (16 * r), h x = f ((affE r z).symm x))
    {L : ℝ} (hP : UnitPath ξ h X P a L) (h0 : P a ∉ cbox z (8 * r)) (hL : P L ∉ cbox z (8 * r)) (hm : ∃ t ∈ Icc a L, P t ∈ cbox z (6.5 * r)) :
    IsAdmissible ξ f (affMet s⁻¹ r z X) (pb r s z P a) ((L - a) / s) := by
  have hs : (0 : ℝ) < s := s.2
  have hr : (0 : ℝ) < r := r.2
  have hc : ContinuousOn P (Icc a L) := isCurve_continuousOn hX hP.curve
  have hmem : ∀ (x : Space d) (k : ℝ), (affE r z).symm x ∈ cbox 0 k ↔ x ∈ cbox z (k * r) := fun x k => by
    have := affE_mem_cbox (r := r) (z := z) (x := (affE r z).symm x) (ρ := k)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hmap : MapsTo (fun t => a + s * t) (Icc 0 ((L - a) / s)) (Icc a L) := fun t ht => by
    have h1 := (le_div_iff₀ hs).1 ht.2
    exact ⟨by nlinarith [ht.1], by nlinarith⟩
  have hend : a + s * ((L - a) / s) = L := by field_simp; ring
  refine ⟨(continuous_symm_affE r z).comp_continuousOn (hc.comp (by fun_prop) hmap), ?_, ?_, ?_, fun u v h1 h2 h3 hmp => ?_⟩
  · rw [pb, mul_zero, add_zero, hmem]; exact h0
  · rw [pb, hend, hmem]; exact hL
  · obtain ⟨t, ht, hPt⟩ := hm
    refine ⟨(t - a) / s, ⟨div_nonneg (by linarith [ht.1]) hs.le, div_le_div_of_nonneg_right (by linarith [ht.2]) hs.le⟩, ?_⟩
    rw [pb, show a + s * ((t - a) / s) = t by field_simp; ring, hmem]; exact hPt
  · have hu := hmap ⟨h1, h2.trans h3⟩
    have hv := hmap ⟨h1.trans h2, h3⟩
    have huv : a + s * u ≤ a + s * v := by nlinarith
    have hP' := hP.sub hu.1 huv hv.2
    have hlen := hP'.unit _ _ le_rfl huv le_rfl
    have hLX : X.len P (a + s * u) (a + s * v) ≠ ∞ := hh.len_ne_top hξ hX (hlen ▸ ENNReal.ofReal_ne_top)
    have hcomp : affE r z ∘ pb r s z P a = fun t => P (a + s * t) := funext fun t => (affE r z).apply_symm_apply _
    refine ⟨affMet_isCurve ?_, ?_⟩
    · rw [hcomp]
      exact ⟨h2, hP.curve.2.comp (by fun_prop) fun t ht => hmap ⟨h1.trans ht.1, ht.2.trans h3⟩⟩
    · rw [disc_aff (isWt_bump hf) hX, affMet_len, hcomp, len_affine _ _ _ _ hs,
        (isWt_pull (isWt_bump hf) r z).len_congr hh hX hP'.curve hLX, hlen, ← ENNReal.ofReal_mul (s⁻¹).2.le]
      · congr 1
        rw [Positive.coe_inv]; field_simp; ring
      · intro t ht
        have h4 := hmp (x := (t - a) / s) ⟨by rw [le_div_iff₀ hs]; linarith [ht.1], by rw [div_le_iff₀ hs]; linarith [ht.2]⟩
        rw [pb, show a + s * ((t - a) / s) = t by field_simp; ring] at h4
        exact (he _ ((hmem _ _).1 h4.1)).symm

end NonposCharge.Proofs.Cnt
