import NonposCharge.Proofs.S11CntO
import NonposCharge.Proofs.S11CntL
import NonposCharge.Proofs.S11CntA

/-!
# Proposition 11.17 (`prop:count`), part C4: sums of bumps, geodesics between compact sets, the hybrid path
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

/-! ### Sums of bumps -/

/-- `f_W = ∑_{z ∈ W} f((x-z)/r)`. -/
def fS (f : Space d → ℝ) (r : PosReal) (W : Finset (Space d)) (x : Space d) : ℝ := ∑ z ∈ W, f ((affE r z).symm x)

variable {f : Space d → ℝ} {r : PosReal} {W W' : Finset (Space d)}

theorem isWt_fS (hf : NonposCharge.IsBump f) (W : Finset (Space d)) : IsWt (fS f r W) := by
  choose m hm using fun z : Space d => (isWt_pull (isWt_bump hf) r z).bdd
  exact ⟨continuous_finsetSum _ fun z _ => (isWt_pull (isWt_bump hf) r z).cont, fun x => Finset.sum_nonneg fun z _ => hf.nonneg _, ∑ z ∈ W, m z, fun x => Finset.sum_le_sum fun z _ => hm z x⟩

theorem fS_mono (hf : NonposCharge.IsBump f) (h : W' ⊆ W) (x : Space d) : fS f r W' x ≤ fS f r W x :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => hf.nonneg _

theorem le_fS (hf : NonposCharge.IsBump f) {z : Space d} (hz : z ∈ W) (x : Space d) : f ((affE r z).symm x) ≤ fS f r W x :=
  Finset.single_le_sum (f := fun z => f ((affE r z).symm x)) (fun _ _ => hf.nonneg _) hz

/-- The cubes of the centers are disjoint. -/
def Sep (r : PosReal) (W : Finset (Space d)) : Prop := ∀ z ∈ W, ∀ z' ∈ W, z ≠ z' → Disjoint (cbox z (16 * r)) (cbox z' (16 * r))

theorem cube_mono {z x : Space d} {k k' : ℝ} (hk : k ≤ k') (h : x ∈ cbox z (k * r)) : x ∈ cbox z (k' * r) := fun i =>
  (h i).trans (mul_le_mul_of_nonneg_right hk r.2.le)

theorem zero_of_notMem {z x : Space d} (h : (affE r z).symm x ∉ tsupport f) : f ((affE r z).symm x) = 0 := image_eq_zero_of_notMem_tsupport h

theorem fS_cube (hf : NonposCharge.IsBump f) (hs : Sep r W) {z : Space d} (hz : z ∈ W) : ∀ x ∈ cbox z (16 * r), fS f r W x = f ((affE r z).symm x) := fun x hx =>
  Finset.sum_eq_single z (fun z' hz' hne => zero_of_notMem fun h => disjoint_left.1 (hs z' hz' z hz hne)
    (cube_mono (by norm_num) (mem_pull.1 (tsupport_bump hf h))) hx) fun h => absurd hz h

/-! ### Geodesics between compact sets -/

/-- `P : [0,l] → U` is a path from `B₁` to `B₂` run with speed at most `1`, and `l = X(B₁,B₂;U)`. -/
structure IsGeo (X : ExtMetric (Space d)) (U B₁ B₂ : Set (Space d)) (P : ℝ → Space d) (l : ℝ) : Prop where
  curve : X.IsCurve P 0 l
  le : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ l → X.len P s s' ≤ ENNReal.ofReal (s' - s)
  start : P 0 ∈ B₁
  stop : P l ∈ B₂
  maps : MapsTo P (Icc 0 l) U
  min : ENNReal.ofReal l ≤ intSetDist X U B₁ B₂

variable {X E : ExtMetric (Space d)} {U B₁ B₂ : Set (Space d)} {P : ℝ → Space d} {l ξ : ℝ}

theorem setDist_le_len (hP : X.IsCurve P 0 l) (h0 : P 0 ∈ B₁) (h1 : P l ∈ B₂) (hU : MapsTo P (Icc 0 l) U) : intSetDist X U B₁ B₂ ≤ X.len P 0 l :=
  (Bind.intSetDist_le h0 h1).trans (intDist_le_len hP hU)

theorem IsGeo.eq (h : IsGeo X U B₁ B₂ P l) : intSetDist X U B₁ B₂ = ENNReal.ofReal l :=
  le_antisymm ((setDist_le_len h.curve h.start h.stop h.maps).trans (by simpa using h.le 0 l le_rfl h.curve.1 le_rfl)) h.min

theorem IsGeo.len (h : IsGeo X U B₁ B₂ P l) {s s' : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ s') (h2 : s' ≤ l) : X.len P s s' = ENNReal.ofReal (s' - s) := by
  refine le_antisymm (h.le s s' h0 h1 h2) ?_
  have e1 : X.len P 0 l = X.len P 0 s + X.len P s s' + X.len P s' l := by
    rw [X.len_add P h0 h1, X.len_add P (h0.trans h1) h2]
  have e2 := h.min.trans (setDist_le_len h.curve h.start h.stop h.maps)
  have e3 : ENNReal.ofReal l = ENNReal.ofReal (s - 0) + ENNReal.ofReal (s' - s) + ENNReal.ofReal (l - s') := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  rw [e1, e3] at e2
  have e4 := e2.trans (add_le_add (add_le_add (h.le 0 s le_rfl h0 (h1.trans h2)) le_rfl) (h.le s' l (h0.trans h1) h2 le_rfl))
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 e4)

theorem IsGeo.param (h : IsGeo X U B₁ B₂ P l) : IsLengthParam X P l := ⟨h.curve, fun _ _ h0 h1 h2 => h.len h0 h1 h2⟩

theorem IsGeo.unit {h : Space d → ℝ} (hh : IsWt h) (hX : IsLocallyRegular X) (hg : IsGeo (discMet ξ h X) U B₁ B₂ P l) : UnitPath ξ h X P 0 l :=
  ⟨(hh.curve hX hg.curve (by rw [hg.len le_rfl hg.curve.1 le_rfl]; exact ENNReal.ofReal_ne_top)).1, fun _ _ h0 h1 h2 => hg.len h0 h1 h2⟩

theorem exists_geo (hd : 2 ≤ d) (hX : IsLocallyRegular X) (hU : IsCompact U) (hUA : U ⊆ annA) (h1 : IsCompact B₁) (h2 : IsCompact B₂) (h : intSetDist X U B₁ B₂ ≠ ∞) :
    ∃ P l, IsGeo X U B₁ B₂ P l := by
  have hne : (B₁ ×ˢ B₂).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty, prod_eq_empty_iff] at hem
    refine h ?_
    rcases hem with rfl | rfl <;> simp [intSetDist]
  have hl := lscA (T := Unit) (D := fun _ => X) hd (fun _ => hX) continuous_const (ξ := 0) le_rfl (g := fun _ => 0) continuous_const hU.isClosed hUA
  have e : tiltMet 0 ((0 : C(Space d, ℝ)) : Space d → ℝ) X = X := tilt_zero 0 hX
  simp only [e] at hl
  have hl' : LowerSemicontinuous fun q : Space d × Space d => intDist X U q.1 q.2 := hl.comp (g := fun q : Space d × Space d => ((), q)) (by fun_prop)
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := (hl'.lowerSemicontinuousOn _).exists_isMinOn hne (h1.prod h2)
  have hle : intDist X U x y ≤ intSetDist X U B₁ B₂ := le_iInf₂ fun x' hx' => le_iInf₂ fun y' hy' => hmin (mk_mem_prod hx' hy')
  obtain ⟨Q, a, b, k1, k2, k3, k4, k5⟩ := exists_geodesic_compact hX hU (x := x) (y := y) (hle.trans_lt (lt_top_iff_ne_top.2 h))
  have hL : X.len Q a b ≠ ∞ := by rw [k5]; exact (hle.trans_lt (lt_top_iff_ne_top.2 h)).ne
  obtain ⟨P, σ, m1, m2, m3, m4, m5⟩ := exists_length_param X k1 hL
  have hσ : ∀ t ∈ Icc a b, σ t ∈ Icc 0 (X.len Q a b).toReal := fun t ht => m3 ▸ mem_image_of_mem σ ht
  have hσ' : ∀ s ∈ Icc 0 (X.len Q a b).toReal, ∃ t ∈ Icc a b, σ t = s := fun s hs => by rw [← m3] at hs; exact hs
  have ha : a ∈ Icc a b := left_mem_Icc.2 k1.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 k1.1
  have e0 : σ a = 0 := by
    obtain ⟨t, ht, h0⟩ := hσ' 0 (left_mem_Icc.2 ENNReal.toReal_nonneg)
    exact le_antisymm (h0 ▸ m2 ha ht ht.1) (hσ a ha).1
  have e1 : σ b = (X.len Q a b).toReal := by
    obtain ⟨t, ht, h0⟩ := hσ' _ (right_mem_Icc.2 ENNReal.toReal_nonneg)
    exact le_antisymm (hσ b hb).2 (h0 ▸ m2 ht hb ht.2)
  refine ⟨P, _, m1, fun s s' h0 h1 h2 => (m5 s s' h0 h1 h2).le, ?_, ?_, fun s hs => ?_, ?_⟩
  · have := m4 ha
    rw [Function.comp_apply, e0, k3] at this
    exact this ▸ hxy.1
  · have := m4 hb
    rw [Function.comp_apply, e1, k4] at this
    exact this ▸ hxy.2
  · obtain ⟨t, ht, rfl⟩ := hσ' s hs
    have := m4 ht
    rw [Function.comp_apply] at this
    exact this ▸ k2 ht
  · rw [ENNReal.ofReal_toReal hL, k5]; exact hle

/-! ### The hybrid path -/

theorem hybrid_run (hξ : 0 < ξ) (hf : NonposCharge.IsBump f) (hX : IsLocallyRegular X) (hle : ∀ p, E p ≤ X p) (hs : Sep r W) {L : ℝ} (hP : UnitPath ξ (fS f r W) X P 0 L) (hU : MapsTo P (Icc 0 L) U)
    (h0 : ∀ z ∈ W, P 0 ∉ cbox z (8 * r)) {A : Space d → ℝ≥0∞}
    (hc : ∀ z ∈ W, ∀ a, 0 ≤ a → a ≤ L → P a ∉ cbox z (8 * r) → (∃ t ∈ Icc a L, (affE r z).symm (P t) ∈ tsupport f) → ∃ s₁ s₂ : ℝ, a ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ L ∧
      (∀ t ∈ Icc a L, (affE r z).symm (P t) ∈ tsupport f → s₁ ≤ t ∧ t ≤ s₂) ∧ P s₂ ∈ cbox z (8 * r) ∧ intDist E U (P s₁) (P s₂) ≤ ENNReal.ofReal (s₂ - s₁) + A z) :
    intDist E U (P 0) (P L) ≤ ENNReal.ofReal L + ∑ z ∈ W, A z := by
  classical
  have hcont : ContinuousOn P (Icc 0 L) := isCurve_continuousOn hX hP.curve
  have h := hybrid (ι := Space d) (I := fun a b => intDist E U (P a) (P b)) (fun a b c => Bind.intDist_triangle E U _ _ _) (S := fun z => {t | (affE r z).symm (P t) ∈ tsupport f})
    (C := fun z => {t | P t ∈ cbox z (8 * r)}) (W := W) (L := L) (A := A)
    (fun z hz z' hz' hne => disjoint_left.2 fun t ht ht' => disjoint_left.1 (hs z hz z' hz' hne) (cube_mono (by norm_num) ht) (cube_mono (by norm_num) ht'))
    (fun z _ => isCompact_Icc.of_isClosed_subset (((continuous_symm_affE r z).comp_continuousOn hcont).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_tsupport f)) inter_subset_left)
    (fun a b ha hab hb hav => kept hξ (isWt_fS hf W) hX hle hP hU ha hab hb fun t ht => Finset.sum_eq_zero fun z hz => zero_of_notMem (hav t ht z hz))
    (fun z hz a ha haC tm htm => by
      have haL : a ≤ L := htm.1.1.1.trans htm.1.1.2
      obtain ⟨s₁, s₂, e1, e2, e3, e4, e5, e6⟩ := hc z hz a ha haL haC ⟨tm, htm.1⟩
      have e7 := e4 tm htm.1.1 htm.1.2
      exact ⟨s₁, s₂, e1, e7.1, e7.2, e3, fun t ht => (e4 t ht.1 ht.2).2, e5, e6⟩)
    W subset_rfl 0 le_rfl hP.curve.1 (fun z hz => h0 z hz) (fun s _ z hz hz' => absurd hz hz')
  simpa using h

end NonposCharge.Proofs.Cnt
