import PositiveQMetric.S08.OrthantBranch
import PositiveQMetric.S08.FallbackBranchFull

/-!
# SV-08.11: the smooth fallback (SV-08.9) in a clipped orthant

The fallback lattice of the clipped band: at mesh `h`, the annular lattice with clipped coordinates
restricted to `s_i z_i ≥ 1` (so the lattice lies strictly inside the orthant). It is connected
(`smoothFallback_core` with an anchor at the far corner; the held-coordinate argument is unchanged),
lies in `band ∩ orthant`, has the interior mass bound, and every point of the clipped test band is
within `3h/2` of a lattice vertex by a straight segment in `cbox ∩ orthant`.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- Lower and upper index bounds of the clipped fallback lattice. -/
def orthLower (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (U : ℤ) : Zd d :=
  fun i => if i ∈ clipped then (if sg i = 1 then 1 else -U) else -U

def orthUpper (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (U : ℤ) : Zd d :=
  fun i => if i ∈ clipped then (if sg i = 1 then U else -1) else U

/-- The far corner of the clipped lattice. -/
def orthAnchor (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (U : ℤ) : Zd d :=
  fun i => if i ∈ clipped then (if sg i = 1 then U else -U) else U

/-- The neighbour of the far corner, one step inward. -/
def orthNext (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (U : ℤ) : Zd d :=
  fun i => if i ∈ clipped then (if sg i = 1 then U - 1 else -U + 1) else U - 1

/-- Case analysis of the clipped bounds at one coordinate. -/
theorem orth_bounds_cases {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg)
    (U : ℤ) (i : Fin d) :
    (orthLower clipped sg U i = 1 ∧ orthUpper clipped sg U i = U ∧ orthAnchor clipped sg U i = U ∧
        orthNext clipped sg U i = U - 1 ∧ i ∈ clipped ∧ sg i = 1) ∨
      (orthLower clipped sg U i = -U ∧ orthUpper clipped sg U i = -1 ∧
        orthAnchor clipped sg U i = -U ∧ orthNext clipped sg U i = -U + 1 ∧ i ∈ clipped ∧
        sg i = -1) ∨
      (orthLower clipped sg U i = -U ∧ orthUpper clipped sg U i = U ∧
        orthAnchor clipped sg U i = U ∧ orthNext clipped sg U i = U - 1 ∧ i ∉ clipped) := by
  unfold orthLower orthUpper orthAnchor orthNext
  by_cases hi : i ∈ clipped
  · rcases hsg i hi with h | h
    · left; simp [hi, h]
    · right; left; simp [hi, h]
  · right; right; simp [hi]

/-- The clipped fallback lattice at the fallback depth `J`. -/
def orthFbLattice (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (r₀ r₁ η : ℝ) (J : ℕ) :
    PolygonalTrace (Space d) :=
  fbLattice (0 : Space d) (rscale_pos J) (orthLower clipped sg (fbOuterIdx r₁ η (rscale J) : ℤ))
    (orthUpper clipped sg (fbOuterIdx r₁ η (rscale J) : ℤ)) (fbInnerIdx r₀ η (rscale J))

/-- **The clipped fallback grid.** -/
theorem s08_orthant_fallback_grid (hd : 3 ≤ d) {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) {r₀ r₁ η h : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) (hh : 0 < h) (hhη : h ≤ η / 4) (hhr : h ≤ r₀ / 4)
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞) (hw : ∀ x ∈ cbox (0 : Space d) (r₁ + η), w x ≤ Mw) :
    let U : ℤ := fbOuterIdx r₁ η h
    let G := fbLattice (0 : Space d) hh (orthLower clipped sg U) (orthUpper clipped sg U)
      (fbInnerIdx r₀ η h)
    IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
      G.mass w ≤ ((2 * d * (2 * fbOuterIdx r₁ η h + 1) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal h * Mw ∧
      ∀ p ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ v ∈ G.trace,
        segment ℝ p v ⊆ cbox p ((1 + 1 / 2) * h) := by
  intro U G
  set Ui : ℕ := fbOuterIdx r₁ η h with hUi
  set In : ℕ := fbInnerIdx r₀ η h with hIn
  have hUge : (r₁ + η / 2) / h ≤ (Ui : ℝ) := Nat.le_ceil _
  have hUlt : (Ui : ℝ) < (r₁ + η / 2) / h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
  have hUc : ((U : ℤ) : ℝ) = (Ui : ℝ) := by simp only [U, Ui, Int.cast_natCast]
  have hInle : (In : ℝ) ≤ (r₀ - η / 2) / h := Nat.floor_le (by
    apply div_nonneg _ hh.le; linarith)
  have hhU : r₁ + η / 2 ≤ h * Ui := by rw [div_le_iff₀ hh] at hUge; linarith
  have hhU' : h * Ui < r₁ + η / 2 + h := by
    have := (lt_div_iff₀ hh).mp (show (Ui : ℝ) - 1 < (r₁ + η / 2) / h by linarith)
    linarith
  have hhIn : h * In ≤ r₀ - η / 2 := by rw [le_div_iff₀ hh] at hInle; linarith
  have hIn1 : 1 ≤ In := by
    have : (1 : ℝ) ≤ (r₀ - η / 2) / h := by rw [le_div_iff₀ hh]; linarith
    exact Nat.le_floor (by simpa using this)
  have hInU : In ≤ Ui := by
    have : (In : ℝ) ≤ Ui := by
      have : (r₀ - η / 2) / h ≤ (r₁ + η / 2) / h :=
        div_le_div_of_nonneg_right (by linarith) hh.le
      linarith
    exact_mod_cast this
  have hU4 : 4 ≤ Ui := by
    have : (4 : ℝ) ≤ (r₁ + η / 2) / h := by rw [le_div_iff₀ hh]; linarith
    exact_mod_cast (this.trans hUge)
  have hUU : U = (Ui : ℤ) := rfl
  have hIngt : (r₀ - η / 2) / h < (In : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhIn' : r₀ - η / 2 - h < h * In := by
    have := (div_lt_iff₀ hh).mp hIngt
    linarith
  -- index bounds
  have hlo : ∀ i, -(Ui : ℤ) ≤ orthLower clipped sg U i ∧ orthLower clipped sg U i ≤ 1 := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> omega
  have hup : ∀ i, -1 ≤ orthUpper clipped sg U i ∧ orthUpper clipped sg U i ≤ (Ui : ℤ) := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1] <;> omega
  -- the anchor at the far corner and a second vertex
  have hanchor : ∀ i, orthLower clipped sg U i ≤ orthAnchor clipped sg U i ∧
      orthAnchor clipped sg U i ≤ orthUpper clipped sg U i := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;>
      rw [h1, h2, h3] <;> omega
  have habs : ∀ i, |orthAnchor clipped sg U i| = U := by
    intro i
    rcases orth_bounds_cases hsg U i with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ <;>
      rw [h3] <;>
      first
      | exact abs_of_nonneg (by omega)
      | (rw [abs_neg]; exact abs_of_nonneg (by omega))
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let z₀ : Zd d := Function.update (orthAnchor clipped sg U) i₀ (orthNext clipped sg U i₀)
  have hz₀ : z₀ ∈ armAnnularGrid (orthLower clipped sg U) (orthUpper clipped sg U) (In : ℤ) := by
    refine ⟨fun i => ?_, i₁, ?_⟩
    · by_cases h1 : i = i₀
      · rw [h1]
        simp only [z₀, Function.update_self]
        rcases orth_bounds_cases hsg U i₀ with ⟨e1, e2, -, e4, -⟩ | ⟨e1, e2, -, e4, -⟩ |
          ⟨e1, e2, -, e4, -⟩ <;> rw [e1, e2, e4] <;> omega
      · simp only [z₀, Function.update_of_ne h1]; exact hanchor i
    · simp only [z₀, Function.update_of_ne hi01.symm]
      rw [habs, hUU]; exact_mod_cast hInU
  have hne : z₀ ≠ orthAnchor clipped sg U := by
    intro h'
    have h2 := congrFun h' i₀
    simp only [z₀, Function.update_self] at h2
    rcases orth_bounds_cases hsg U i₀ with ⟨-, -, e3, e4, -⟩ | ⟨-, -, e3, e4, -⟩ |
      ⟨-, -, e3, e4, -⟩ <;> rw [e3, e4] at h2 <;> omega
  have hbox : ∀ x : Space d, (∀ i, h * (orthLower clipped sg U i : ℝ) ≤ x i - (0 : Space d) i ∧
      x i - (0 : Space d) i ≤ h * (orthUpper clipped sg U i : ℝ)) → ∀ i, |x i| ≤ h * Ui := by
    intro x hx i
    have h1 := hx i
    have h2 := hlo i
    have h3 := hup i
    have h2' : -(Ui : ℝ) ≤ (orthLower clipped sg U i : ℝ) := by exact_mod_cast h2.1
    have h3' : (orthUpper clipped sg U i : ℝ) ≤ Ui := by exact_mod_cast h3.2
    simp only [PiLp.zero_apply, sub_zero] at h1
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hconn, hband, hmass, hatt⟩ := smoothFallback_core (by omega) (0 : Space d) hh
    (orthLower clipped sg U) (orthUpper clipped sg U) (orthAnchor clipped sg U) (In : ℤ) (by exact_mod_cast hIn1)
    hanchor (fun i => by rw [habs, hUU]; exact_mod_cast hInU)
    hz₀ hne Ui (fun i => ⟨(hlo i).1, (hup i).2⟩) (K := 1) zero_le_one w Mw
    (fun x hx _ => hw x (fun i => by
      have := hbox x hx i
      simp only [PiLp.zero_apply, sub_zero]
      linarith))
    (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg)
    (fun p hp => by
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := abs_le.mp (hp.1.1 i)
        have hpd1 : -(Ui : ℝ) ≤ p i / h := by rw [le_div_iff₀ hh]; nlinarith
        have hpd2 : p i / h ≤ Ui := by rw [div_le_iff₀ hh]; nlinarith
        simp only [PiLp.zero_apply, sub_zero]
        rcases orth_bounds_cases hsg U i with ⟨e1, e2, -, -, hi, hs1⟩ | ⟨e1, e2, -, -, hi, hs1⟩ |
          ⟨e1, e2, -, -, -⟩ <;> rw [e1, e2] <;> push_cast <;> rw [hUc]
        · have hpi := hp.2 i hi
          rw [hs1] at hpi; push_cast at hpi
          have : 0 ≤ p i / h := div_nonneg (by linarith) hh.le
          constructor <;> linarith
        · have hpi := hp.2 i hi
          rw [hs1] at hpi; push_cast at hpi
          have : p i / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
          constructor <;> linarith
        · constructor <;> linarith
      · obtain ⟨j, hj⟩ := hp.1.2
        refine ⟨j, ?_⟩
        simp only [PiLp.zero_apply, sub_zero, Int.cast_natCast]
        rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
        nlinarith)
    (fun p hp x hx => hw x (fun i => by
      have h1 := hx i
      have h2 := hp.1.1 i
      simp only [PiLp.zero_apply, sub_zero]
      have := abs_sub_abs_le_abs_sub (x i) (p i)
      nlinarith))
  refine ⟨hconn, fun x hx => ?_, hmass, fun p hp => ?_⟩
  · obtain ⟨h1, j, hj⟩ := hband x hx
    refine ⟨⟨fun i => ?_, j, ?_⟩, fun i hi => ?_⟩
    · have := hbox x h1 i
      linarith
    · simp only [PiLp.zero_apply, sub_zero, Int.cast_natCast] at hj
      linarith
    · have h2 := h1 i
      simp only [PiLp.zero_apply, sub_zero] at h2
      rcases orth_bounds_cases hsg U i with ⟨e1, -, -, -, -, hs1⟩ | ⟨-, e2, -, -, -, hs1⟩ |
        ⟨-, -, -, -, hni⟩
      · rw [e1] at h2; rw [hs1]; push_cast at h2 ⊢; nlinarith
      · rw [e2] at h2; rw [hs1]; push_cast at h2 ⊢; nlinarith
      · exact absurd hi hni
  · obtain ⟨v, hv, hseg, -⟩ := hatt p hp
    exact ⟨v, hv, hseg⟩


/-- **SV-08.9 in a clipped orthant.** The canonical clipped fallback lattice at the fallback depth:
connected, inside `band ∩ orthant`, with the interior mass bound, and every crossing arm of the
clipped test band attached at relative cost `(3√d/2)/(r₁-r₀) · 2^{-bL}` (straight segment from the
arm's start inside `obox ∩ orthant`; the metric comparison is for relatively open subsets of the
orthant). -/
theorem s08_orthant_fallback_branch (hd : 3 ≤ d) {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (N L : ℕ) (φ : C(Space d, ℝ)) :
    IsConnected (orthFbLattice clipped sg r₀ r₁ η (armFallbackDepth N L J₀ b ξ
        (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η))))).trace ∧
      (orthFbLattice clipped sg r₀ r₁ η (armFallbackDepth N L J₀ b ξ
        (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η))))).trace ⊆
        s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
      (orthFbLattice clipped sg r₀ r₁ η (armFallbackDepth N L J₀ b ξ
        (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η))))).mass
          (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤ ENNReal.ofReal (B N) *
        ENNReal.ofReal (s08FallbackBudget (s08FallbackCf d r₁ η) B d N L J₀ b ξ
          (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η)))) ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ (orthFbLattice clipped sg
        r₀ r₁ η (armFallbackDepth N L J₀ b ξ (sSup (φ '' cbox 0 (r₁ + η)))
          (sInf (φ '' cbox 0 (r₁ + η))))).trace, y ∈ cbox x (η / 2)) ∧
      ∀ D : ExtMetric (Space d),
      (∀ (W : Set (Space d)), IsOpen W → ∀ (x y : Space d)
        (hx : x ∈ W ∩ s08Orthant clipped sg) (hy : y ∈ W ∩ s08Orthant clipped sg),
        D.internal (W ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hy⟩) ≤
          weightedDistanceIn ξ φ (W ∩ s08Orthant clipped sg) x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ (orthFbLattice clipped sg r₀ r₁ η (armFallbackDepth N L J₀ b ξ
              (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η))))).trace} ≤
          ENNReal.ofReal (Real.sqrt d * (3 / 2) / (r₁ - r₀) * Real.exp (-(b * L) * Real.log 2)) *
            D.len Parm 0 1 := by
  set Ω₀ : Set (Space d) := cbox 0 (r₁ + η) with hΩ₀
  have hΩc : IsCompact Ω₀ := isCompact_cbox _ _
  have hΩne : Ω₀.Nonempty := ⟨0, fun i => by simp; linarith⟩
  set S := sSup (φ '' Ω₀) with hS
  set I := sInf (φ '' Ω₀) with hI
  have hbdd := (hΩc.image φ.continuous).bddAbove
  have hbddb := (hΩc.image φ.continuous).bddBelow
  have hle_S : ∀ x ∈ Ω₀, φ x ≤ S := fun x hx => le_csSup hbdd (mem_image_of_mem _ hx)
  have hI_le : ∀ x ∈ Ω₀, I ≤ φ x := fun x hx => csInf_le hbddb (mem_image_of_mem _ hx)
  have hIS : I ≤ S := (hI_le 0 (fun i => by simp; linarith)).trans (hle_S 0 (fun i => by
    simp; linarith))
  set J := armFallbackDepth N L J₀ b ξ S I with hJ
  set h := rscale J with hhdef
  have hh : 0 < h := rscale_pos J
  have hJJ₀ : J₀ ≤ J := by rw [hJ]; unfold armFallbackDepth; omega
  have hhJ₀ : h ≤ rscale J₀ := rscale_le_of_le hJJ₀
  have hh1 : h ≤ 1 := by rw [hhdef]; unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hconn, hsub, hmass, hnear⟩ := s08_orthant_fallback_grid hd hsg hr₀ hr hη hηr hh
    (hhJ₀.trans hJ₀η) (hhJ₀.trans hJ₀r) (fun z => ENNReal.ofReal (Real.exp (ξ * φ z)))
    (ENNReal.ofReal (Real.exp (ξ * S))) (fun x hx => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle_S x hx) hξ.le)))
  refine ⟨hconn, hsub, ?_, fun x hx => ?_, ?_⟩
  rotate_left
  · obtain ⟨v, hv, hseg⟩ := hnear x hx
    refine ⟨v, hv, fun i => ((hseg (right_mem_segment ℝ _ _)) i).trans ?_⟩
    linarith [hhJ₀.trans hJ₀η]
  rotate_right
  · -- the mass is at most `B_N F_{N,L}`
    refine hmass.trans ?_
    set Ui := fbOuterIdx r₁ η h
    have hUlt : (Ui : ℝ) < (r₁ + η / 2) / h + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
    have hbase : 2 * (Ui : ℝ) + 1 ≤ (2 * r₁ + η + 3) / h := by
      rw [le_div_iff₀ hh]
      have := (lt_div_iff₀ hh).mp (show (Ui : ℝ) - 1 < (r₁ + η / 2) / h by linarith)
      nlinarith
    have hpow : (2 * (Ui : ℝ) + 1) ^ d * h ≤ (2 * r₁ + η + 3) ^ d * (2 : ℝ) ^ ((d - 1) * J) := by
      calc (2 * (Ui : ℝ) + 1) ^ d * h ≤ ((2 * r₁ + η + 3) / h) ^ d * h := by gcongr
        _ = (2 * r₁ + η + 3) ^ d * (h⁻¹) ^ (d - 1) := by
          rw [div_pow, div_eq_mul_inv, mul_assoc, ← inv_pow]
          congr 1
          have hd1 : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd1]
          rw [pow_succ, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one]
        _ = (2 * r₁ + η + 3) ^ d * (2 : ℝ) ^ ((d - 1) * J) := by
          congr 1
          rw [hhdef]; unfold rscale
          rw [show ((2 : ℝ)⁻¹ ^ J)⁻¹ = 2 ^ J by rw [inv_pow, inv_inv], ← pow_mul, mul_comm]
    have hB0 := hB N
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB0.le]
    apply ENNReal.ofReal_le_ofReal
    unfold s08FallbackBudget s08FallbackCf
    rw [← hJ]
    push_cast
    have hBinv : B N * (B N)⁻¹ = 1 := mul_inv_cancel₀ hB0.ne'
    calc 2 * (d : ℝ) * (2 * (Ui : ℝ) + 1) ^ d * h * Real.exp (ξ * S)
        = 2 * d * ((2 * (Ui : ℝ) + 1) ^ d * h) * Real.exp (ξ * S) := by ring
      _ ≤ 2 * d * ((2 * r₁ + η + 3) ^ d * (2 : ℝ) ^ ((d - 1) * J)) * Real.exp (ξ * S) := by
          gcongr
      _ = B N * (2 * d * (2 * r₁ + η + 3) ^ d * (B N)⁻¹ * (2 : ℝ) ^ ((d - 1) * J) *
          Real.exp (ξ * S)) := by
          rw [show B N * (2 * d * (2 * r₁ + η + 3) ^ d * (B N)⁻¹ * (2 : ℝ) ^ ((d - 1) * J) *
            Real.exp (ξ * S)) = (B N * (B N)⁻¹) * (2 * d * (2 * r₁ + η + 3) ^ d *
            (2 : ℝ) ^ ((d - 1) * J) * Real.exp (ξ * S)) by ring, hBinv]
          ring
  · -- every arm attaches at relative cost `C 2^{-bL}`
    intro D hDup hDlow Parm hcurve hband hstart hend
    have hp : Parm 0 ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg :=
      hband ⟨le_rfl, zero_le_one⟩
    obtain ⟨v, hvG, hseg⟩ := hnear (Parm 0) hp
    have hvC : v ∈ cbox (Parm 0) ((1 + 1 / 2) * h) := hseg (right_mem_segment ℝ _ _)
    have hpO : Parm 0 ∈ obox (Parm 0) (2 * h) := HigherDimLFPP.DGZ.mem_obox_self _ (by positivity)
    have hvO : v ∈ obox (Parm 0) (2 * h) := fun i => by
      have := hvC i; rw [abs_sub_comm] at this ⊢; linarith
    set V' : Set (Space d) := obox (Parm 0) (2 * h) ∩ s08Orthant clipped sg with hV'
    have hV'c : Convex ℝ V' :=
      (HigherDimLFPP.DGZ.convex_obox _ _).inter (convex_s08Orthant clipped sg)
    have hpV' : Parm 0 ∈ V' := ⟨hpO, hp.2⟩
    have hvV' : v ∈ V' := ⟨hvO, (hsub hvG).2⟩
    have hV'V : V' ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg := fun y hy =>
      ⟨cbox_subset_s08Band (by linarith [hhJ₀.trans hJ₀η]) hp.1 (fun i => (hy.1 i).le), hy.2⟩
    have hV'Ω : V' ⊆ Ω₀ := fun y hy i => by
      have h1 := (hy.1 i).le
      have h2 := hp.1.1 i
      simp only [PiLp.zero_apply, sub_zero]
      have := abs_sub_abs_le_abs_sub (y i) (Parm 0 i)
      linarith [hhJ₀.trans hJ₀η]
    -- the cost of the straight attachment
    have hcost : D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
        {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
        {y | (y : Space d) ∈ (orthFbLattice clipped sg r₀ r₁ η J).trace} ≤
        ENNReal.ofReal (Real.sqrt d * (3 / 2) * h * Real.exp (ξ * S)) := by
      have h1 := D.internalSetDist_le (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
        (K₁ := {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s})
        (K₂ := {y | (y : Space d) ∈ (orthFbLattice clipped sg r₀ r₁ η J).trace})
        (x := ⟨Parm 0, hV'V hpV'⟩) (y := ⟨v, hsub hvG⟩) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hvG
      have h2 := D.internal_anti hV'V ⟨Parm 0, hpV'⟩ ⟨v, hvV'⟩
      have h3 := hDup _ (HigherDimLFPP.DGZ.isOpen_obox _ _) (Parm 0) v hpV' hvV'
      have h4 : weightedDistanceIn ξ φ V' (Parm 0) v ≤
          ENNReal.ofReal (Real.exp (ξ * S) * ‖v - Parm 0‖) := by
        rw [weightedDistanceIn_eq_ofReal ξ φ.continuous (PcwJoined.of_convex hV'c hpV' hvV')]
        exact ENNReal.ofReal_le_ofReal (HigherDimLQGMetric.DGZ.lfppDistOn_le_exp_mul_norm_of_convex
          φ.continuous hV'c hpV' hvV'
          (fun z hz => mul_le_mul_of_nonneg_left (hle_S z (hV'Ω hz)) hξ.le))
      have h5 : ‖v - Parm 0‖ ≤ Real.sqrt d * ((1 + 1 / 2) * h) :=
        HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hvC
      refine h1.trans (h2.trans (h3.trans (h4.trans (ENNReal.ofReal_le_ofReal ?_))))
      calc Real.exp (ξ * S) * ‖v - Parm 0‖ ≤ Real.exp (ξ * S) * (Real.sqrt d * ((1 + 1 / 2) * h)) :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = _ := by ring
    -- the arm length lower bound
    obtain ⟨i, hi⟩ := hend
    have hP1 : Parm 1 ∉ obox (0 : Space d) r₁ := fun hin => by
      have := hin i; simp only [PiLp.zero_apply, sub_zero] at this; linarith
    have hP0 : Parm 0 ∈ cbox (0 : Space d) r₀ := fun j => by
      simp only [PiLp.zero_apply, sub_zero]; exact hstart j
    have hlen1 := acrossDist_le_len_of_subarc D φ.continuous hDlow hr zero_le_one hP0 hP1
    have hlen2 := exp_mul_le_acrossDist (ξ := ξ) (c := (0 : Space d)) (by omega : 0 < d)
      φ.continuous hr₀.le hr
      (m := ξ * I) (fun z hz => mul_le_mul_of_nonneg_left (hI_le z (show z ∈ cbox 0 (r₁ + η) from
        fun j => by
          have := hz.1 j; simp only [PiLp.zero_apply, sub_zero] at this ⊢; linarith)) hξ.le)
    have hold : ENNReal.ofReal (Real.exp (ξ * I) * (r₁ - r₀)) ≤ D.len Parm 0 1 :=
      (ENNReal.ofReal_le_ofReal hlen2).trans hlen1
    -- combine with the mesh choice
    have hrel := fallback_attachment_le (N := N) (L := L) (J₀ := J₀) (b := b) (ξ := ξ) (S := S)
      (I := I) (C := Real.sqrt d * (3 / 2)) (w := r₁ - r₀) (upper := Real.sqrt d * (3 / 2) * h *
        Real.exp (ξ * S)) (old := Real.exp (ξ * I) * (r₁ - r₀)) (by positivity)
      (by linarith) (by rw [hhdef, hJ]) (by rw [mul_comm]) 
    refine hcost.trans ((ENNReal.ofReal_le_ofReal hrel).trans ?_)
    rw [ENNReal.ofReal_mul (by
      have : 0 < r₁ - r₀ := by linarith
      positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hold
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : 0 ≤ Real.sqrt d * (3 / 2) / (r₁ - r₀) := by
      have : 0 < r₁ - r₀ := by linarith
      positivity
    apply mul_le_mul_of_nonneg_left _ hdiv
    apply Real.exp_le_exp.mpr
    have : 0 ≤ ((N : ℝ) + J₀) * Real.log 2 := by positivity
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s08_orthant_fallback_grid
#print axioms PositiveQMetric.s08_orthant_fallback_branch
