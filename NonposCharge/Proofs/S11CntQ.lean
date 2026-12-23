import NonposCharge.Proofs.S11CntP

/-!
# Proposition 11.17 (`prop:count`), part C5: the claim of Step 5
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

/-- What is used at one sub-label with center `z`, scale `r`, unit `s`. -/
structure Cell (ξ : ℝ) (f : Space d → ℝ) (D E : ExtMetric (Space d)) (U : Set (Space d)) (r s : PosReal) (u As b₁ : ℝ) (M : ℕ) (ε₀ : ℝ) (z : Space d) : Prop where
  lo : u ≤ s
  hi : (s : ℝ) ≤ 2 * u
  sub : cbox z (8 * r) ⊆ U
  res : ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ), NonposCharge.IsBump f → IsAdmissible ξ f (affMet s⁻¹ r z X) P T →
      ∀ τm τp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm → IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp →
      ∃ σm ∈ Icc 0 τm, ∃ σp ∈ Icc τp T, P σm ∈ cbox 0 8 \ obox 0 7 ∧ P σp ∈ cbox 0 8 \ obox 0 7 ∧
        intDist (affMet s⁻¹ r z E) (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc τp σp ∧ P s ∈ cbox 0 7 \ obox 0 6.5}
  bind : IsBinding ξ f (1 - 1 / (M : ℝ)) (1 / (M : ℝ)) ε₀ (affMet s⁻¹ r z D) (affMet s⁻¹ r z E)

/-- `z ∈ Act`, for the path `P : [0,l] → U`. -/
def ActP (E : ExtMetric (Space d)) (U : Set (Space d)) (r : PosReal) (u : ℝ) (M : ℕ) (P : ℝ → Space d) (l : ℝ) (z : Space d) : Prop :=
  ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ l ∧ intDist E U (P s₁) (P s₂) ≤ ENNReal.ofReal ((1 - 1 / (M : ℝ)) * (s₂ - s₁)) ∧
    ENNReal.ofReal (u / M) ≤ volume {t | t ∈ Icc s₁ s₂ ∧ (affE r z).symm (P t) ∈ (ringR : Set (Space d))}

/-- The event `𝒯_{Z'}` for the pair `(D,E)`, for all geodesics. -/
def TP (D E : ExtMetric (Space d)) (U B₁ B₂ : Set (Space d)) (r : PosReal) (u b₁ AQ e : ℝ) (M n₁ : ℕ) (W : Finset (Space d)) : Prop :=
  intSetDist D U B₁ B₂ ≤ ENNReal.ofReal AQ ∧ ∀ (P : ℝ → Space d) (l : ℝ), IsGeo D U B₁ B₂ P l → ENNReal.ofReal (l - e) ≤ intSetDist E U B₁ B₂ ∧
    (∀ z ∈ W, ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc 0 l ∧ P t ∈ cbox z (8 * r)}) ∧ ∃ S ⊆ W, n₁ ≤ S.card ∧ ∀ z ∈ S, ActP E U r u M P l z

variable {f : Space d → ℝ} {r : PosReal} {D E : ExtMetric (Space d)} {U B₁ B₂ : Set (Space d)} {ξ : ℝ} {W Z : Finset (Space d)}

theorem setDist_anti (hξ : 0 < ξ) (hf : NonposCharge.IsBump f) (hD : IsLocallyRegular D) (h : W ⊆ Z) : intSetDist (discMet ξ (fS f r Z) D) U B₁ B₂ ≤ intSetDist (discMet ξ (fS f r W) D) U B₁ B₂ :=
  iInf₂_mono fun x _ => iInf₂_mono fun y _ => wt_anti hξ (isWt_fS hf Z) (isWt_fS hf W) (fS_mono hf h) hD subset_rfl x y

/-- The exponential of a sum of bumps with disjoint supports. -/
theorem one_sub_exp (hs : Sep r Z) (hf : NonposCharge.IsBump f) (x : Space d) : 1 - Real.exp (-ξ * fS f r Z x) = ∑ z ∈ Z, (1 - Real.exp (-ξ * f ((affE r z).symm x))) := by
  by_cases h : ∃ z ∈ Z, x ∈ cbox z (16 * r)
  · obtain ⟨z, hz, hx⟩ := h
    rw [fS_cube hf hs hz x hx]
    refine (Finset.sum_eq_single (s := Z) (f := fun z => 1 - Real.exp (-ξ * f ((affE r z).symm x))) z (fun z' hz' hne => ?_) fun h => absurd hz h).symm
    rw [zero_of_notMem fun h => disjoint_left.1 (hs z' hz' z hz hne) (cube_mono (by norm_num) (mem_pull.1 (tsupport_bump hf h))) hx, mul_zero, Real.exp_zero, sub_self]
  · have h0 : ∀ z ∈ Z, f ((affE r z).symm x) = 0 := fun z hz => zero_of_notMem fun h' => h ⟨z, hz, cube_mono (by norm_num) (mem_pull.1 (tsupport_bump hf h'))⟩
    rw [fS, Finset.sum_eq_zero h0, mul_zero, Real.exp_zero, sub_self]
    exact (Finset.sum_eq_zero fun z hz => by rw [h0 z hz, mul_zero, Real.exp_zero, sub_self]).symm

/-- (11.x) `D_Z(B₁,B₂;U) ≤ l - G`, where `G` is the total gain. -/
theorem gain_all (hf : NonposCharge.IsBump f) (hD : IsLocallyRegular D) (hs : Sep r Z) {P : ℝ → Space d} {l : ℝ} (hP : IsGeo D U B₁ B₂ P l) {g : ℝ}
    (hg : ∀ z ∈ Z, g ≤ ∫ t in (0 : ℝ)..l, (1 - Real.exp (-ξ * f ((affE r z).symm (P t))))) :
    0 ≤ l - Z.card * g ∧ intSetDist (discMet ξ (fS f r Z) D) U B₁ B₂ ≤ ENNReal.ofReal (l - Z.card * g) := by
  have hl : 0 ≤ l := hP.curve.1
  have hc : ContinuousOn P (Icc 0 l) := isCurve_continuousOn hD hP.curve
  have hL : D.len P 0 l ≠ ∞ := by rw [hP.len le_rfl hl le_rfl]; exact ENNReal.ofReal_ne_top
  have hw := isWt_fS (r := r) hf Z
  have hi : ∀ h : Space d → ℝ, IsWt h → IntervalIntegrable (fun t => Real.exp (-ξ * h (P t))) volume 0 l := fun h hh =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hl]; exact hh.wt_cont.comp_continuousOn hc)
  have h1 : ∫ t in (0 : ℝ)..l, Real.exp (-ξ * fS f r Z (P t)) = l - ∑ z ∈ Z, ∫ t in (0 : ℝ)..l, (1 - Real.exp (-ξ * f ((affE r z).symm (P t)))) := by
    rw [← intervalIntegral.integral_finsetSum fun z _ => intervalIntegrable_const.sub (hi _ (isWt_pull (isWt_bump hf) r z))]
    simp only [← one_sub_exp hs hf]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi _ hw), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..l, Real.exp (-ξ * fS f r Z (P t)) := intervalIntegral.integral_nonneg hl fun _ _ => (Real.exp_pos _).le
  have h3 : ∫ t in (0 : ℝ)..l, Real.exp (-ξ * fS f r Z (P t)) ≤ l - Z.card * g := by
    have := Finset.sum_le_sum hg
    rw [Finset.sum_const, nsmul_eq_mul] at this
    linarith
  refine ⟨h2.trans h3, ?_⟩
  refine (setDist_le_len (hw.curve' (ξ := ξ) hD hP.curve hL).1 hP.start hP.stop hP.maps).trans (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h3))
  rw [hw.len hD hP.curve hL, arcIntegral_unit hP.curve hL (fun s s' h0 h1 h2 => hP.len h0 h1 h2), intervalIntegral.integral_of_le hl,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).1 (hi _ hw)) (Eventually.of_forall fun _ => (Real.exp_pos _).le)]

theorem step_five (hd : 2 ≤ d) (hξ : 0 < ξ) (hf : NonposCharge.IsBump f) (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hle : ∀ p, E p ≤ D p) (hU : IsCompact U) (hUA : U ⊆ annA)
    (h1 : IsCompact B₁) (h2 : IsCompact B₂) (hs : Sep r Z) {s : Space d → PosReal} {u As b₁ ε₀ ℓ₀ δ AQ : ℝ} {M : ℕ} (hu : 0 < u) (hAs : 1 ≤ As) (hb₁ : 0 < b₁) (hε : ε₀ = ℓ₀ / 16)
    (hcell : ∀ z ∈ Z, Cell ξ f D E U r (s z) u As b₁ M ε₀ z) (hB₁ : ∀ z ∈ Z, Disjoint (cbox z (8 * r)) B₁) (hB₂ : ∀ z ∈ Z, Disjoint (cbox z (8 * r)) B₂)
    {P : ℝ → Space d} {l : ℝ} (hP : IsGeo D U B₁ B₂ P l) (hl : l ≤ AQ) (hext : ENNReal.ofReal (l - δ) ≤ intSetDist E U B₁ B₂)
    (hgain : ∀ z ∈ Z, 1 / 2 * ℓ₀ * s z ≤ ∫ t in (0 : ℝ)..l, (1 - Real.exp (-ξ * f ((affE r z).symm (P t))))) (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8 * ℓ₀ * Z.card * u) {n₁ : ℕ} (hn₁ : (n₁ : ℝ) < ℓ₀ / (8 * As) * Z.card + 1) :
    ∃ Z' ⊆ Z, TP (discMet ξ (fS f r Z') D) (discMet ξ (fS f r Z') E) U B₁ B₂ r u b₁ AQ (δ + 4 * As * Z.card * u) M n₁ Z' := by
  classical
  obtain ⟨g0, g1⟩ := gain_all hf hD hs hP (g := 1 / 2 * ℓ₀ * u) fun z hz => (mul_le_mul_of_nonneg_left (hcell z hz).lo (by linarith)).trans (hgain z hz)
  let 𝒞 : Finset (Finset (Space d)) := Z.powerset.filter fun W => intSetDist (discMet ξ (fS f r W) D) U B₁ B₂ = intSetDist (discMet ξ (fS f r Z) D) U B₁ B₂
  obtain ⟨Z', hZ', hmin⟩ := 𝒞.exists_min_image Finset.card ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, rfl⟩⟩
  obtain ⟨hZ1, hZ2⟩ := Finset.mem_filter.1 hZ'
  have hsub := Finset.mem_powerset.1 hZ1
  have hs' : Sep r Z' := fun z hz z' hz' => hs z (hsub hz) z' (hsub hz')
  have hw := isWt_fS (r := r) hf Z'
  have hcard : (Z'.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hsub
  have hku : 0 ≤ (Z.card : ℝ) * u := by positivity
  have hout : ∀ z ∈ Z', ∀ x, x ∈ B₁ ∨ x ∈ B₂ → x ∉ cbox z (8 * r) := fun z hz x hx hx' =>
    hx.elim (fun h => disjoint_left.1 (hB₁ z (hsub hz)) hx' h) fun h => disjoint_left.1 (hB₂ z (hsub hz)) hx' h
  -- restoration at one center for a path of unit speed
  have hrest : ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ (Q : ℝ → Space d) (L : ℝ), UnitPath ξ (fS f r Z') X Q 0 L → Q L ∈ B₂ → ∀ z ∈ Z', ∀ a, 0 ≤ a → a ≤ L → Q a ∉ cbox z (8 * r) →
      (∃ t ∈ Icc a L, (affE r z).symm (Q t) ∈ tsupport f) → ∃ s₁ s₂ : ℝ, a ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ L ∧ (∀ t ∈ Icc a L, (affE r z).symm (Q t) ∈ tsupport f → s₁ ≤ t ∧ t ≤ s₂) ∧
        Q s₂ ∈ cbox z (8 * r) ∧ intDist E U (Q s₁) (Q s₂) ≤ ENNReal.ofReal (s₂ - s₁) + ENNReal.ofReal (2 * u * As) ∧
        ENNReal.ofReal (u * b₁) ≤ volume {t | t ∈ Icc a L ∧ Q t ∈ cbox z (8 * r)} := by
    intro X hX Q L hQ hQL z hz a ha haL hQa hm
    have hc := hcell z (hsub hz)
    have hXr : IsLocallyRegular X := by rcases hX with rfl | rfl <;> assumption
    obtain ⟨s₁, s₂, e1, e2, e3, e4, -, e6, e7, e8⟩ := cell_restore (E := E) hξ hf hw hXr (fS_cube hf hs' hz) (hQ.sub ha haL le_rfl) hQa (hout z hz _ (Or.inr hQL))
      (hm.imp fun t ht => ⟨ht.1, mem_pull.1 (tsupport_bump hf ht.2)⟩) hc.sub (hc.res X hX)
    refine ⟨s₁, s₂, e1, e2, e3, fun t ht h => e4 t ht (mem_pull.1 (tsupport_bump hf h)), e6, e7.trans ?_, le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc.lo hb₁.le)) e8⟩
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hc.hi])
  have hconst : ∀ (S : Finset (Space d)) (c : ℝ), 0 ≤ c → ∑ _z ∈ S, ENNReal.ofReal c = ENNReal.ofReal (S.card * c) := fun S c _ => by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ⟨Z', hsub, hZ2.trans_le (g1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))), fun P' l' hP' => ?_⟩
  have hun := hP'.unit hw hD
  have hl0 : 0 ≤ l' := hP'.curve.1
  have hl' : l' ≤ l - Z.card * (1 / 2 * ℓ₀ * u) := by
    have := hP'.eq ▸ hZ2.trans_le g1
    exact (ENNReal.ofReal_le_ofReal_iff g0).1 this
  -- the path meets all supports
  have hmeet : ∀ z ∈ Z', ∃ t ∈ Icc 0 l', (affE r z).symm (P' t) ∈ tsupport f := by
    intro z hz
    by_contra hno
    push Not at hno
    have hLD : D.len P' 0 l' ≠ ∞ := hw.len_ne_top hξ hD (by rw [hP'.len le_rfl hl0 le_rfl]; exact ENNReal.ofReal_ne_top)
    have h3 : (discMet ξ (fS f r (Z'.erase z)) D).len P' 0 l' = ENNReal.ofReal l' := by
      rw [(isWt_fS (r := r) hf (Z'.erase z)).len_congr hw hD hun.curve hLD, hP'.len le_rfl hl0 le_rfl, sub_zero]
      intro t ht
      rw [fS, fS, ← Finset.add_sum_erase _ _ hz, zero_of_notMem (hno t ht), zero_add]
    have h4 := setDist_le_len ((isWt_fS (r := r) hf (Z'.erase z)).curve' (ξ := ξ) hD hun.curve hLD).1 hP'.start hP'.stop hP'.maps
    rw [h3, ← hP'.eq, hZ2] at h4
    have h5 : Z'.erase z ∈ 𝒞 := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hsub), le_antisymm h4 (setDist_anti hξ hf hD ((Finset.erase_subset _ _).trans hsub))⟩
    exact absurd (hmin _ h5) (not_le.2 (Finset.card_erase_lt_of_mem hz))
  refine ⟨?_, fun z hz => ?_, ?_⟩
  · -- near extremality
    by_cases htop : intSetDist (discMet ξ (fS f r Z') E) U B₁ B₂ = ∞
    · rw [htop]; exact le_top
    obtain ⟨Q, L, hQ⟩ := exists_geo hd (hw.regular hE) hU hUA h1 h2 htop
    have hQu := hQ.unit hw hE
    have h3 := hybrid_run (E := E) hξ hf hE (fun p => le_rfl) hs' hQu hQ.maps (fun z hz => hout z hz _ (Or.inl hQ.start)) (A := fun _ => ENNReal.ofReal (2 * u * As)) fun z hz a ha haL hQa hm => by
      obtain ⟨s₁, s₂, e1, e2, e3, e4, e5, e6, -⟩ := hrest E (Or.inr rfl) Q L hQu hQ.stop z hz a ha haL hQa hm
      exact ⟨s₁, s₂, e1, e2, e3, e4, e5, e6⟩
    rw [hconst _ _ (by positivity), ← ENNReal.ofReal_add hQ.curve.1 (by positivity)] at h3
    have h4 := (hext.trans (Bind.intSetDist_le hQ.start hQ.stop)).trans h3
    have hL0 : 0 ≤ L := hQ.curve.1
    have h5 : l - δ ≤ L + Z'.card * (2 * u * As) := by
      by_contra h
      have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
      exact h h6
    rw [hQ.eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : (Z'.card : ℝ) * (2 * u * As) ≤ Z.card * (2 * u * As) := mul_le_mul_of_nonneg_right hcard (by positivity)
    have h7 : 0 ≤ (Z.card : ℝ) * (u * As) := by positivity
    nlinarith [mul_nonneg hku hℓ₀.le]
  · obtain ⟨-, -, -, -, -, -, -, -, e⟩ := hrest D (Or.inl rfl) P' l' hun hP'.stop z hz 0 le_rfl hl0 (hout z hz _ (Or.inl hP'.start)) (hmeet z hz)
    exact e
  · -- active sub-labels
    let S : Finset (Space d) := Z'.filter fun z => ActP (discMet ξ (fS f r Z') E) U r u M P' l' z
    have hε0 : 0 ≤ ε₀ := by rw [hε]; positivity
    refine ⟨S, Finset.filter_subset _ _, ?_, fun z hz => (Finset.mem_filter.1 hz).2⟩
    have h3 := hybrid_run (E := E) hξ hf hD hle hs' hun hP'.maps (fun z hz => hout z hz _ (Or.inl hP'.start)) (A := fun z => ENNReal.ofReal (if z ∈ S then 2 * u * As else 2 * u * ε₀)) fun z hz a ha haL hQa hm => by
      by_cases hzS : z ∈ S
      · obtain ⟨s₁, s₂, e1, e2, e3, e4, e5, e6, -⟩ := hrest D (Or.inl rfl) P' l' hun hP'.stop z hz a ha haL hQa hm
        exact ⟨s₁, s₂, e1, e2, e3, e4, e5, by rw [ite_eq_left hzS]; exact e6⟩
      · have hc := hcell z (hsub hz)
        rcases cell_binding hξ hw hD hE (fS_cube hf hs' hz) (hun.sub ha haL le_rfl) hQa (hout z hz _ (Or.inr hP'.stop)) hm hc.sub hc.bind with ⟨s₁, s₂, e1, e2, e3, e4, e5⟩ | ⟨s₁, s₂, e1, e2, e3, e4, e5, e6⟩
        · refine absurd (Finset.mem_filter.2 ⟨hz, s₁, s₂, ha.trans e1, e2.le, e3, le_trans ?_ e4, le_trans (ENNReal.ofReal_le_ofReal ?_) e5⟩) hzS
          · exact wt_anti hξ hw (isWt_pull (isWt_bump hf) r z) (fun x => le_fS hf hz x) hE subset_rfl _ _
          · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hc.lo (by positivity)
        · refine ⟨s₁, s₂, e1, e2, e3, e4, e5, e6.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self)⟩
          rw [ite_eq_right hzS]
          exact mul_le_mul_of_nonneg_right hc.hi hε0
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> positivity, ← ENNReal.ofReal_add hl0 (Finset.sum_nonneg fun z _ => by split_ifs <;> positivity)] at h3
    have h4 := (hext.trans (Bind.intSetDist_le hP'.start hP'.stop)).trans h3
    have h5 : ∑ z ∈ Z', (if z ∈ S then 2 * u * As else 2 * u * ε₀) ≤ S.card * (2 * u * As) + Z.card * (2 * u * ε₀) := by
      calc ∑ z ∈ Z', (if z ∈ S then 2 * u * As else 2 * u * ε₀) ≤ ∑ z ∈ Z', ((if z ∈ S then 2 * u * As else 0) + 2 * u * ε₀) := Finset.sum_le_sum fun z _ => by
            split_ifs
            · have : 0 ≤ 2 * u * ε₀ := by positivity
              linarith
            · linarith
        _ = S.card * (2 * u * As) + Z'.card * (2 * u * ε₀) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 3
            exact congrArg _ (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 (Finset.filter_subset _ _)))
        _ ≤ _ := by
            have : (Z'.card : ℝ) * (2 * u * ε₀) ≤ Z.card * (2 * u * ε₀) := mul_le_mul_of_nonneg_right hcard (by positivity)
            linarith
    have h6 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hl0 (Finset.sum_nonneg fun z _ => by split_ifs <;> positivity))).1 h4
    have h7 : 1 / 4 * ℓ₀ * (Z.card * u) ≤ S.card * (2 * u * As) := by
      have h10 := h6.trans (add_le_add le_rfl h5)
      rw [hε] at h10
      nlinarith
    have h8 : ℓ₀ / (8 * As) * Z.card ≤ S.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      by_contra h
      push Not at h
      nlinarith [mul_lt_mul_of_pos_right h hu]
    have h9 : (n₁ : ℝ) < S.card + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h9)

end NonposCharge.Proofs.Cnt
