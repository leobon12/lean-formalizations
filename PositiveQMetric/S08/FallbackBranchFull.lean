import PositiveQMetric.S08.SmoothFallback
import PositiveQMetric.S08.FallbackMoments
import PositiveQMetric.S08.GoodBranch
import PositiveQMetric.S08.LowerCharge

/-!
# SV-08.9 and SV-08.13 on the fallback branches, at the actual mesh

Proposition 8.2, proof, paper text lines 1720–1735 (PDF p. 32).

`s08_fallback_grid`: for the cubical template and a mesh `h ≤ min(η, r₀)/4`, the entire lattice annulus
`{h z : ‖z‖_∞ ≤ U, ‖z‖_∞ ≥ inner}` with `U = ⌈(r₁+η/2)/h⌉`, `inner = ⌊(r₀-η/2)/h⌋` is a connected
exact polygonal trace inside the buffered region, of mass at most `2d(2r₁+η+3)^d h^{1-d} M_w`, and every
test-band point is within sup-distance `h/2` of one of its points.

`s08_fallback_branch`: on any outcome, with the terminal field `φ = X_N`, its maximum `S` and minimum
`I` on the compact buffer `[-r₁-η, r₁+η]^d`, and `h = 2^{-J}` for the fallback depth
`J = N + ⌈bL + ξ(S-I)/log 2⌉ + J₀`: the core mass is at most `B_N F_{N,L}` (the normalized budget of
SV-08.10) and every crossing arm is within internal distance `C 2^{-bL} len_D(P)` of the core, for any
prelimit metric `D` dominated above by the LFPP distances of `φ` and dominating the whole-space LFPP
distance. The arm length is bounded below by the across distance of the test band
(`acrossDist_le_len_of_subarc`), so no derivative of the arm is used.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The outer index of the fallback grid. -/
def fbOuterIdx (r₁ η h : ℝ) : ℕ := ⌈(r₁ + η / 2) / h⌉₊

/-- The inner index of the fallback grid. -/
def fbInnerIdx (r₀ η h : ℝ) : ℕ := ⌊(r₀ - η / 2) / h⌋₊

/-- **The fallback grid for the cubical template.** -/
theorem s08_fallback_grid (hd : 3 ≤ d) {r₀ r₁ η h : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) (hh : 0 < h) (hhη : h ≤ η / 4) (hhr : h ≤ r₀ / 4)
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞) (hw : ∀ x ∈ cbox (0 : Space d) (r₁ + η), w x ≤ Mw) :
    let U : ℤ := fbOuterIdx r₁ η h
    let G := fbLattice (0 : Space d) hh (fun _ => -U) (fun _ => U) (fbInnerIdx r₀ η h)
    IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      G.mass w ≤ ((2 * d * (2 * fbOuterIdx r₁ η h + 1) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal h * Mw ∧
      ∀ p ∈ s08TestBand (d := d) r₀ r₁, ∃ v ∈ G.trace, v ∈ cbox p (h / 2) := by
  intro U G
  set Ui : ℕ := fbOuterIdx r₁ η h with hUi
  set In : ℕ := fbInnerIdx r₀ η h with hIn
  have hUge : (r₁ + η / 2) / h ≤ (Ui : ℝ) := Nat.le_ceil _
  have hUlt : (Ui : ℝ) < (r₁ + η / 2) / h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
  have hUc : ((U : ℤ) : ℝ) = (Ui : ℝ) := by simp only [U, Ui, Int.cast_natCast]
  have hInle : (In : ℝ) ≤ (r₀ - η / 2) / h := Nat.floor_le (by
    apply div_nonneg _ hh.le; linarith)
  have hIngt : (r₀ - η / 2) / h < (In : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhU : r₁ + η / 2 ≤ h * Ui := by rw [div_le_iff₀ hh] at hUge; linarith
  have hhU' : h * Ui < r₁ + η / 2 + h := by
    have := (lt_div_iff₀ hh).mp (show (Ui : ℝ) - 1 < (r₁ + η / 2) / h by linarith)
    linarith
  have hhIn : h * In ≤ r₀ - η / 2 := by rw [le_div_iff₀ hh] at hInle; linarith
  have hhIn' : r₀ - η / 2 - h < h * In := by
    have := (div_lt_iff₀ hh).mp hIngt
    linarith
  have hIn1 : 1 ≤ In := by
    have : (1 : ℝ) ≤ (r₀ - η / 2) / h := by rw [le_div_iff₀ hh]; linarith
    exact Nat.le_floor (by simpa using this)
  have hInU : In ≤ Ui := by
    have : (In : ℝ) ≤ Ui := by
      have : (r₀ - η / 2) / h ≤ (r₁ + η / 2) / h :=
        div_le_div_of_nonneg_right (by linarith) hh.le
      linarith
    exact_mod_cast this
  have hU1 : 1 ≤ Ui := hIn1.trans hInU
  -- the anchor and a second vertex
  let anchor : Zd d := fun _ => U
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let z₀ : Zd d := Function.update anchor i₀ (U - 1)
  have hUz : (U : ℤ) = (Ui : ℤ) := rfl
  have hz₀ : z₀ ∈ armAnnularGrid (fun _ => -U) (fun _ => U) (In : ℤ) := by
    refine ⟨fun i => ?_, i₁, ?_⟩
    · by_cases h1 : i = i₀
      · subst h1; simp only [z₀, Function.update_self]; omega
      · simp only [z₀, Function.update_of_ne h1, anchor]; omega
    · simp only [z₀, Function.update_of_ne hi01.symm, anchor]
      rw [abs_of_nonneg (by omega)]; omega
  have hne : z₀ ≠ anchor := by
    intro h'
    have := congrFun h' i₀
    simp [z₀, anchor] at this
  obtain ⟨hconn, hband, hmass, hatt⟩ := smoothFallback_core (by omega) (0 : Space d) hh
    (fun _ => -U) (fun _ => U) anchor (In : ℤ) (by exact_mod_cast hIn1)
    (fun i => ⟨by simp only [anchor]; omega, le_rfl⟩)
    (fun i => by
      simp only [anchor, U]; rw [abs_of_nonneg (by omega)]; exact_mod_cast hInU)
    hz₀ hne Ui (fun i => ⟨le_rfl, le_rfl⟩) (K := 0) le_rfl w Mw
    (fun x hx _ => hw x (fun i => by
      have h1 := hx i
      simp only [PiLp.zero_apply, sub_zero, Int.cast_neg, hUc] at h1 ⊢
      rw [abs_le]; constructor <;> nlinarith))
    (s08TestBand r₀ r₁)
    (fun p hp => by
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := hp.1 i
        simp only [PiLp.zero_apply, sub_zero, Int.cast_neg, hUc, sub_zero, add_zero]
        rw [abs_le] at h1
        constructor
        · rw [le_div_iff₀ hh]; nlinarith
        · rw [div_le_iff₀ hh]; nlinarith
      · obtain ⟨j, hj⟩ := hp.2
        refine ⟨j, ?_⟩
        simp only [PiLp.zero_apply, sub_zero, add_zero, Int.cast_natCast]
        rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
        nlinarith)
    (fun p hp x hx => hw x (fun i => by
      have h1 := hx i
      have h2 := hp.1 i
      simp only [PiLp.zero_apply, sub_zero]
      have := abs_sub_abs_le_abs_sub (x i) (p i)
      linarith))
  refine ⟨hconn, ?_, hmass, fun p hp => ?_⟩
  · intro x hx
    obtain ⟨h1, j, hj⟩ := hband x hx
    refine ⟨fun i => ?_, j, ?_⟩
    · have := h1 i
      simp only [PiLp.zero_apply, sub_zero, Int.cast_neg, hUc] at this
      rw [abs_lt]; constructor <;> nlinarith
    · simp only [PiLp.zero_apply, sub_zero, Int.cast_natCast] at hj
      linarith
  · obtain ⟨v, hv, hseg, -⟩ := hatt p hp
    refine ⟨v, hv, ?_⟩
    have := hseg (right_mem_segment ℝ p v)
    simp only [zero_add] at this
    convert this using 2
    ring

/-- The fallback constant of the core mass. -/
def s08FallbackCf (d : ℕ) (r₁ η : ℝ) : ℝ := 2 * d * (2 * r₁ + η + 3) ^ d

/-- The fallback lattice at mesh `2^{-J}`: a deterministic function of the integer `J`
(SV-08.12: "at each value the finite fallback graph is deterministic"). -/
def s08FbLattice (r₀ r₁ η : ℝ) (J : ℕ) : PolygonalTrace (Space d) :=
  fbLattice (0 : Space d) (rscale_pos J) (fun _ => -((fbOuterIdx r₁ η (rscale J) : ℕ) : ℤ))
    (fun _ => ((fbOuterIdx r₁ η (rscale J) : ℕ) : ℤ)) (fbInnerIdx r₀ η (rscale J))

/-- **SV-08.9/SV-08.13 on the fallback branch, canonical core**: the core is the fallback lattice
at the fallback depth `J = armFallbackDepth N L J₀ b ξ (sup φ) (inf φ)`. -/
theorem s08_fallback_branch_canon (hd : 3 ≤ d) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (N L : ℕ) (φ : C(Space d, ℝ)) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧
      G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤ ENNReal.ofReal (B N) *
        ENNReal.ofReal (s08FallbackBudget (s08FallbackCf d r₁ η) B d N L J₀ b ξ
          (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η)))) ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G.trace, y ∈ cbox x (η / 4)) ∧
      G = s08FbLattice r₀ r₁ η (armFallbackDepth N L J₀ b ξ (sSup (φ '' cbox 0 (r₁ + η)))
        (sInf (φ '' cbox 0 (r₁ + η)))) ∧
      ∀ D : ExtMetric (Space d),
      (∀ (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
        D.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ φ U x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ G.trace} ≤
          ENNReal.ofReal (Real.sqrt d / 2 / (r₁ - r₀) * Real.exp (-(b * L) * Real.log 2)) *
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
  obtain ⟨hconn, hsub, hmass, hnear⟩ := s08_fallback_grid hd hr₀ hr hη hηr hh
    (hhJ₀.trans hJ₀η) (hhJ₀.trans hJ₀r) (fun z => ENNReal.ofReal (Real.exp (ξ * φ z)))
    (ENNReal.ofReal (Real.exp (ξ * S))) (fun x hx => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle_S x hx) hξ.le)))
  refine ⟨_, hconn, hsub, ?_, fun x hx => ?_, rfl, ?_⟩
  rotate_left
  · obtain ⟨v, hv, hvx⟩ := hnear x hx
    refine ⟨v, hv, fun i => (hvx i).trans ?_⟩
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
    have hp : Parm 0 ∈ s08TestBand (d := d) r₀ r₁ := hband ⟨le_rfl, zero_le_one⟩
    obtain ⟨v, hvG, hvp⟩ := hnear (Parm 0) hp
    have hVopen : IsOpen (obox (Parm 0) h) := HigherDimLFPP.DGZ.isOpen_obox _ _
    have hpO : Parm 0 ∈ obox (Parm 0) h := HigherDimLFPP.DGZ.mem_obox_self _ hh
    have hvO : v ∈ obox (Parm 0) h := fun i => by
      have := hvp i; rw [abs_sub_comm] at this ⊢; linarith
    have hOV : obox (Parm 0) h ⊆ s08Band (r₀ - η) (r₁ + η) := fun y hy =>
      cbox_subset_s08Band (by linarith [hhJ₀.trans hJ₀η]) hp (fun i => (hy i).le)
    have hOΩ : obox (Parm 0) h ⊆ Ω₀ := fun y hy i => by
      have h1 := (hy i).le
      have h2 := hp.1 i
      simp only [PiLp.zero_apply, sub_zero]
      have := abs_sub_abs_le_abs_sub (y i) (Parm 0 i)
      linarith [hhJ₀.trans hJ₀η]
    -- the cost of the straight attachment
    have hcost : D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
        {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
        {y | (y : Space d) ∈ (fbLattice (0 : Space d) hh (fun _ => -(fbOuterIdx r₁ η h : ℤ))
          (fun _ => (fbOuterIdx r₁ η h : ℤ)) (fbInnerIdx r₀ η h)).trace} ≤
        ENNReal.ofReal (Real.sqrt d / 2 * h * Real.exp (ξ * S)) := by
      have h1 := D.internalSetDist_le (s08Band (r₀ - η) (r₁ + η))
        (K₁ := {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s})
        (K₂ := {y | (y : Space d) ∈ (fbLattice (0 : Space d) hh
          (fun _ => -(fbOuterIdx r₁ η h : ℤ)) (fun _ => (fbOuterIdx r₁ η h : ℤ))
          (fbInnerIdx r₀ η h)).trace})
        (x := ⟨Parm 0, hOV hpO⟩) (y := ⟨v, hsub hvG⟩) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hvG
      have h2 := D.internal_anti hOV ⟨Parm 0, hpO⟩ ⟨v, hvO⟩
      have h3 := hDup _ hVopen (Parm 0) v hpO hvO
      have h4 : weightedDistanceIn ξ φ (obox (Parm 0) h) (Parm 0) v ≤
          ENNReal.ofReal (Real.exp (ξ * S) * ‖v - Parm 0‖) := by
        rw [weightedDistanceIn_eq_ofReal ξ φ.continuous
          (PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox _ _) hpO hvO)]
        exact ENNReal.ofReal_le_ofReal (HigherDimLQGMetric.DGZ.lfppDistOn_le_exp_mul_norm_of_convex
          φ.continuous (HigherDimLFPP.DGZ.convex_obox _ _) hpO hvO
          (fun z hz => mul_le_mul_of_nonneg_left (hle_S z (hOΩ hz)) hξ.le))
      have h5 : ‖v - Parm 0‖ ≤ Real.sqrt d * (h / 2) :=
        HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hvp
      refine h1.trans (h2.trans (h3.trans (h4.trans (ENNReal.ofReal_le_ofReal ?_))))
      calc Real.exp (ξ * S) * ‖v - Parm 0‖ ≤ Real.exp (ξ * S) * (Real.sqrt d * (h / 2)) :=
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
      (I := I) (C := Real.sqrt d / 2) (w := r₁ - r₀) (upper := Real.sqrt d / 2 * h *
        Real.exp (ξ * S)) (old := Real.exp (ξ * I) * (r₁ - r₀)) (by positivity)
      (by linarith) (by rw [hhdef, hJ]) (by rw [mul_comm]) 
    refine hcost.trans ((ENNReal.ofReal_le_ofReal hrel).trans ?_)
    rw [ENNReal.ofReal_mul (by
      have : 0 < r₁ - r₀ := by linarith
      positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hold
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : 0 ≤ Real.sqrt d / 2 / (r₁ - r₀) := by
      have : 0 < r₁ - r₀ := by linarith
      positivity
    apply mul_le_mul_of_nonneg_left _ hdiv
    apply Real.exp_le_exp.mpr
    have : 0 ≤ ((N : ℝ) + J₀) * Real.log 2 := by positivity
    nlinarith


/-- **SV-08.9/SV-08.13 on the fallback branch** (one outcome, terminal field `φ`), with the
density clause used for the coordinate crossing. -/
theorem s08_fallback_branch_dense (hd : 3 ≤ d) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (N L : ℕ) (φ : C(Space d, ℝ)) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧
      G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤ ENNReal.ofReal (B N) *
        ENNReal.ofReal (s08FallbackBudget (s08FallbackCf d r₁ η) B d N L J₀ b ξ
          (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η)))) ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G.trace, y ∈ cbox x (η / 4)) ∧
      ∀ D : ExtMetric (Space d),
      (∀ (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
        D.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ φ U x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ G.trace} ≤
          ENNReal.ofReal (Real.sqrt d / 2 / (r₁ - r₀) * Real.exp (-(b * L) * Real.log 2)) *
            D.len Parm 0 1 := by
  obtain ⟨G, h1, h2, h3, h4, -, h5⟩ := s08_fallback_branch_canon hd hr₀ hr hη hηr hξ hb J₀ hJ₀η
    hJ₀r B hB N L φ
  exact ⟨G, h1, h2, h3, h4, h5⟩
/-- **SV-08.9/SV-08.13 on the fallback branch** (one outcome, terminal field `φ`). -/
theorem s08_fallback_branch (hd : 3 ≤ d) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (N L : ℕ) (φ : C(Space d, ℝ)) :
    ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧
      G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤ ENNReal.ofReal (B N) *
        ENNReal.ofReal (s08FallbackBudget (s08FallbackCf d r₁ η) B d N L J₀ b ξ
          (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η)))) ∧
      ∀ D : ExtMetric (Space d),
      (∀ (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
        D.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ φ U x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ G.trace} ≤
          ENNReal.ofReal (Real.sqrt d / 2 / (r₁ - r₀) * Real.exp (-(b * L) * Real.log 2)) *
            D.len Parm 0 1 := by
  obtain ⟨G, h1, h2, h3, -, h5⟩ := s08_fallback_branch_dense hd hr₀ hr hη hηr hξ hb J₀ hJ₀η
    hJ₀r B hB N L φ
  exact ⟨G, h1, h2, h3, h5⟩

end PositiveQMetric

#print axioms PositiveQMetric.s08_fallback_grid
#print axioms PositiveQMetric.s08_fallback_branch_dense
#print axioms PositiveQMetric.s08_fallback_branch
#print axioms PositiveQMetric.s08_fallback_branch_canon
