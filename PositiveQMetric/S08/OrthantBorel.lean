import PositiveQMetric.S08.Proposition82Orthant
import PositiveQMetric.S08.Proposition82Borel

/-!
# SV-08.12 in a clipped orthant: Borel and local good cores

The orthant analogue of `BorelGood.lean`. The validity test reads rational test points in the
*open* orthant and constrained LFPP distances in the open set `band ∩ open orthant` (so it is a Borel
event). Arm points may lie on a face, where the half-open dyadic cell of the point can miss the open
orthant; the reduction `orth_internalSetDist_le_of_rat` therefore uses a rational point within one
finest mesh step (in a neighbouring cell), whose cell budget is dominated by the budget of the arm
point with the cube constant enlarged by `3` (`s08CellBudget_le_of_near`).
-/

noncomputable section
open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The open orthant. -/
def s08OrthantInt (clipped : Finset (Fin d)) (s : Fin d → ℤ) : Set (Space d) :=
  {x | ∀ i ∈ clipped, 0 < (s i : ℝ) * x i}

theorem isOpen_s08OrthantInt (clipped : Finset (Fin d)) (s : Fin d → ℤ) :
    IsOpen (s08OrthantInt (d := d) clipped s) := by
  have : s08OrthantInt (d := d) clipped s =
      ⋂ i ∈ clipped, {x : Space d | 0 < (s i : ℝ) * x i} := by ext x; simp [s08OrthantInt]
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

theorem s08OrthantInt_subset (clipped : Finset (Fin d)) (s : Fin d → ℤ) :
    s08OrthantInt (d := d) clipped s ⊆ s08Orthant clipped s := fun _ hx i hi => (hx i hi).le

theorem convex_s08OrthantInt (clipped : Finset (Fin d)) (s : Fin d → ℤ) :
    Convex ℝ (s08OrthantInt (d := d) clipped s) := by
  intro x hx y hy a b ha hb hab i hi
  have h1 := hx i hi
  have h2 := hy i hi
  have : (s i : ℝ) * (a • x + b • y) i = a * ((s i : ℝ) * x i) + b * ((s i : ℝ) * y i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simp only [zero_mul, zero_add, one_mul]; exact h2
  · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]

theorem inward_mem_orthantInt {clipped : Finset (Fin d)} {s : Fin d → ℤ}
    (hs : IsSignVec clipped s) {h : ℝ} (hh : 0 < h) {a : Zd d}
    (ha : a ∈ inwardRegion clipped s (orthB s)) :
    obox (latPt h a) (2 * h) ⊆ s08OrthantInt clipped s ∧ latPt h a ∈ s08OrthantInt clipped s := by
  constructor
  · intro y hy i hi
    have h1 := abs_lt.mp (hy i)
    have h2 := (mem_inward_iff hs).mp ha i hi
    have h2' : (8 : ℝ) ≤ (s i : ℝ) * (a i : ℝ) := by exact_mod_cast h2
    rw [HigherDimLFPP.DGZ.latPt_apply] at h1
    rcases hs i hi with hsi | hsi <;> rw [hsi] at h2' ⊢ <;> push_cast at h2' ⊢ <;> nlinarith
  · intro i hi
    have h2 := (mem_inward_iff hs).mp ha i hi
    have h2' : (8 : ℝ) ≤ (s i : ℝ) * (a i : ℝ) := by exact_mod_cast h2
    rw [HigherDimLFPP.DGZ.latPt_apply]
    nlinarith

/-- Points near the clipped test band. -/
def s08NearBandO (r₀ r₁ η : ℝ) (clipped : Finset (Fin d)) (s : Fin d → ℤ) : Set (Space d) :=
  {y | ∃ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped s, y ∈ cbox x (η / 8)}

theorem s08NearBandO_subset (r₀ r₁ η : ℝ) (clipped : Finset (Fin d)) (s : Fin d → ℤ) :
    s08NearBandO (d := d) r₀ r₁ η clipped s ⊆ s08NearBand r₀ r₁ η :=
  fun _ ⟨x, hx, hyx⟩ => ⟨x, hx.1, hyx⟩

/-- A cell charge at a point is dominated by the charge, with cube constant `+3`, of any point
within one finest mesh step. -/
theorem s08U_le_of_near {ξ : ℝ} (hξ : 0 ≤ ξ) {Cch : ℝ} (hC : 0 ≤ Cch) (G : C(Space d, ℝ))
    {bℓ : ℝ} (hb : 0 ≤ bℓ) {A : ℝ} (hA : 0 ≤ A) {ℓ : ℕ} {x y : Space d}
    (hxy : ∀ i, |y i - x i| ≤ rscale ℓ) :
    s08U ξ Cch G bℓ A ℓ (armCellIndex ℓ y) ≤ s08U ξ Cch G bℓ (A + 3) ℓ (armCellIndex ℓ x) := by
  unfold s08U
  have hr := rscale_pos ℓ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hξ
  apply csSup_le_csSup ((isCompact_cbox _ _).image G.continuous).bddAbove
    ((show (cbox (latPt (rscale ℓ) (armCellIndex ℓ y)) (upCubeR A ℓ)).Nonempty from
      ⟨latPt (rscale ℓ) (armCellIndex ℓ y), fun i => by
        rw [sub_self, abs_zero]; unfold upCubeR
        exact mul_nonneg (add_nonneg (mul_nonneg hA (sq_nonneg _)) zero_le_one)
          (rscale_pos ℓ).le⟩).image G)
  apply image_mono
  intro z hz i
  have h1 := hz i
  have h2 := mem_cbox_cellCorner ℓ y i
  have h3 := mem_cbox_cellCorner ℓ x i
  have h4 := hxy i
  have hp : (1 : ℝ) ≤ (1 + (ℓ : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have t1 := abs_sub_le (z i) (latPt (rscale ℓ) (armCellIndex ℓ y) i) (y i)
  have t2 := abs_sub_le (z i) (y i) (x i)
  have t3 := abs_sub_le (z i) (x i) (latPt (rscale ℓ) (armCellIndex ℓ x) i)
  rw [abs_sub_comm (latPt (rscale ℓ) (armCellIndex ℓ y) i) (y i)] at t1
  unfold upCubeR at h1 ⊢
  have : (A * (1 + (ℓ : ℝ)) ^ 2 + 1) * rscale ℓ + 3 * rscale ℓ ≤
      ((A + 3) * (1 + (ℓ : ℝ)) ^ 2 + 1) * rscale ℓ := by nlinarith
  linarith

theorem s08CellBudget_le_of_near {ξ : ℝ} (hξ : 0 ≤ ξ) {Cch : ℝ} (hC : 0 ≤ Cch)
    (Hs : ℕ → C(Space d, ℝ)) (XN : C(Space d, ℝ)) (bq : ℕ → ℝ) (hbq : ∀ k, 0 ≤ bq k)
    {A : ℝ} (hA : 0 ≤ A) {m N : ℕ} {x y : Space d} (hxy : ∀ i, |y i - x i| ≤ rscale N) :
    s08CellBudget ξ Cch Hs XN bq A m N y ≤ s08CellBudget ξ Cch Hs XN bq (A + 3) m N x := by
  unfold s08CellBudget
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    have hjN : j ≤ N := (Finset.mem_Ico.mp hj).2.le
    exact s08U_le_of_near hξ hC _ (hbq _) hA fun i => (hxy i).trans (rscale_le_of_le hjN)
  · exact s08U_le_of_near hξ hC _ zero_le_one hA hxy

/-- **Rational reduction in a clipped orthant (SV-08.12).** -/
theorem orth_internalSetDist_le_of_rat {ξ : ℝ} (hξ : 0 ≤ ξ) (f : C(Space d, ℝ))
    (D : ExtMetric (Space d)) {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) {V : Set (Space d)} (hV : IsOpen V)
    (hDup : ∀ (W : Set (Space d)), IsOpen W → ∀ (x y : Space d)
      (hx : x ∈ W ∩ s08Orthant clipped sg) (hy : y ∈ W ∩ s08Orthant clipped sg),
      D.internal (W ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hy⟩) ≤
        weightedDistanceIn ξ f (W ∩ s08Orthant clipped sg) x y)
    (T : Set (Space d)) (b bplus : Space d → ℝ≥0∞) {x : Space d}
    (hx : x ∈ V ∩ s08Orthant clipped sg) {hN : ℝ} (hhN : 0 < hN)
    (hb : ∀ y, (∀ i, |y i - x i| ≤ hN) → b y ≤ bplus x)
    {rW : ℝ} (hrW : 0 < rW)
    (hrat : ∀ y ∈ range HigherDimLFPP.ratPt, y ∈ V ∩ s08OrthantInt clipped sg →
      y ∈ cbox x rW → ∃ v ∈ T, ∃ _ : v ∈ V ∩ s08OrthantInt clipped sg,
        weightedDistanceIn ξ f (V ∩ s08OrthantInt clipped sg) y v ≤ b y) :
    D.internalSetDist (V ∩ s08Orthant clipped sg) {(⟨x, hx⟩ : ↥(V ∩ s08Orthant clipped sg))}
      {y | (y : Space d) ∈ T} ≤ bplus x := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV x hx.1
  set M : ℝ := sSup (f '' cbox x 2) with hM
  have hfM : ∀ z ∈ cbox x 2, f z ≤ M := fun z hz =>
    le_csSup ((isCompact_cbox x 2).image f.continuous).bddAbove (mem_image_of_mem f hz)
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hε' : (0 : ℝ) < ε := hε
  have he : 0 < Real.exp (ξ * M) := Real.exp_pos _
  -- the step `s`
  set s : ℝ := min (min (min 1 rW) (r / (4 * (Real.sqrt d + 1))))
    (min (ε / (2 * Real.exp (ξ * M) * (Real.sqrt d + 1))) (hN / 2)) with hsdef
  have hs0 : 0 < s := by
    simp only [hsdef]
    refine lt_min (lt_min (lt_min one_pos hrW) (by positivity)) (lt_min (by positivity) (by linarith))
  have hs1 : s ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsW : s ≤ rW := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsr : s ≤ r / (4 * (Real.sqrt d + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hsε : s ≤ ε / (2 * Real.exp (ξ * M) * (Real.sqrt d + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsN : s ≤ hN / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- a rational point of the open orthant within `s` of `x`
  let e : Space d := WithLp.toLp 2 (fun i => if i ∈ clipped then (sg i : ℝ) else 0)
  have he1 : ∀ i, |e i| ≤ 1 := by
    intro i
    simp only [e, PiLp.toLp_apply]
    split_ifs with hi
    · rcases hsg i hi with h | h <;> rw [h] <;> norm_num
    · simp
  set O : Set (Space d) := {y | ∀ i, |y i - x i| < s} ∩ s08OrthantInt clipped sg with hOdef
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_s08OrthantInt clipped sg)
    have : {y : Space d | ∀ i, |y i - x i| < s} =
        ⋂ i, (fun y : Space d => y i) ⁻¹' {t | |t - x i| < s} := by ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt (by fun_prop) continuous_const).preimage
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  have hOne : O.Nonempty := by
    refine ⟨x + (s / 2) • e, fun i => ?_, fun i hi => ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos (by linarith)]
      have := he1 i
      nlinarith
    · have hxi := hx.2 i hi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.toLp_apply, hi, if_true]
      have hsq1 : (sg i : ℝ) * (sg i : ℝ) = 1 := by
        rcases hsg i hi with h | h <;> rw [h] <;> norm_num
      nlinarith
  obtain ⟨y, hyQ, hyO⟩ := HigherDimLFPP.dense_range_ratPt.exists_mem_open hO hOne
  have hyc : y ∈ cbox x s := fun i => (hyO.1 i).le
  have hcV : cbox x (2 * s) ⊆ V := by
    intro z hz
    apply hrV
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := norm_sub_le_of_forall_abs_le (x := z) (y := x) (s := 2 * s) fun i => hz i
    have h2 : Real.sqrt d * (2 * s) ≤ Real.sqrt d * (2 * (r / (4 * (Real.sqrt d + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) hsq
    have h3 : Real.sqrt d * (2 * (r / (4 * (Real.sqrt d + 1)))) < r := by
      rw [show Real.sqrt d * (2 * (r / (4 * (Real.sqrt d + 1)))) =
        r * (Real.sqrt d / (2 * (Real.sqrt d + 1))) by field_simp; ring]
      have : Real.sqrt d / (2 * (Real.sqrt d + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    linarith
  have hyV : y ∈ V := hcV fun i => (hyc i).trans (by linarith)
  obtain ⟨v, hvT, hvVI, hbound⟩ := hrat y hyQ ⟨hyV, hyO.2⟩ (fun i => (hyc i).trans hsW)
  have hbxy : b y ≤ bplus x := hb y fun i => (hyc i).trans (by linarith)
  have hyO' : y ∈ V ∩ s08Orthant clipped sg := ⟨hyV, s08OrthantInt_subset _ _ hyO.2⟩
  have hvO' : v ∈ V ∩ s08Orthant clipped sg := ⟨hvVI.1, s08OrthantInt_subset _ _ hvVI.2⟩
  -- the short segment from `x` to `y` inside `obox x (2s) ∩ orthant`
  set W' : Set (Space d) := obox x (2 * s) ∩ s08Orthant clipped sg with hW'
  have hW'c : Convex ℝ W' := (HigherDimLFPP.DGZ.convex_obox _ _).inter (convex_s08Orthant _ _)
  have hxW' : x ∈ W' := ⟨HigherDimLFPP.DGZ.mem_obox_self _ (by positivity), hx.2⟩
  have hyW' : y ∈ W' := ⟨fun i => (hyc i).trans_lt (by linarith),
    s08OrthantInt_subset _ _ hyO.2⟩
  have hW'V : W' ⊆ V ∩ s08Orthant clipped sg := fun z hz =>
    ⟨hcV fun i => (hz.1 i).le, hz.2⟩
  have hseg : D.internal (V ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hyO'⟩) ≤ (ε : ℝ≥0∞) := by
    have h1 := D.internal_anti hW'V ⟨x, hxW'⟩ ⟨y, hyW'⟩
    have h2 := hDup _ (HigherDimLFPP.DGZ.isOpen_obox _ _) x y hxW' hyW'
    have h3 : weightedDistanceIn ξ f W' x y ≤ ENNReal.ofReal (Real.exp (ξ * M) * ‖y - x‖) := by
      rw [weightedDistanceIn_eq_ofReal ξ f.continuous (PcwJoined.of_convex hW'c hxW' hyW')]
      exact ENNReal.ofReal_le_ofReal (lfppDistOn_le_exp_mul_norm_of_convex f.continuous hW'c
        hxW' hyW' fun z hz => mul_le_mul_of_nonneg_left
          (hfM z fun i => ((hz.1 i).le).trans (by linarith)) hξ)
    have h4 : Real.exp (ξ * M) * ‖y - x‖ ≤ ε := by
      have hn := norm_sub_le_of_forall_abs_le (x := y) (y := x) (s := s) fun i => hyc i
      have : Real.exp (ξ * M) * (Real.sqrt d * s) ≤ ε := by
        have := mul_le_mul_of_nonneg_left hsε (by positivity :
          (0 : ℝ) ≤ 2 * Real.exp (ξ * M) * (Real.sqrt d + 1))
        rw [mul_div_cancel₀ _ (by positivity)] at this
        nlinarith
      calc Real.exp (ξ * M) * ‖y - x‖ ≤ Real.exp (ξ * M) * (Real.sqrt d * s) :=
            mul_le_mul_of_nonneg_left hn he.le
        _ ≤ ε := this
    exact h1.trans (h2.trans (h3.trans ((ENNReal.ofReal_le_ofReal h4).trans
      (le_of_eq ENNReal.ofReal_coe_nnreal))))
  -- from `y` to `v` inside the open set `V ∩ open orthant`
  have hVI : IsOpen (V ∩ s08OrthantInt clipped sg) := hV.inter (isOpen_s08OrthantInt _ _)
  have hVIO : (V ∩ s08OrthantInt clipped sg) ∩ s08Orthant clipped sg =
      V ∩ s08OrthantInt clipped sg :=
    inter_eq_left.mpr fun z hz => s08OrthantInt_subset _ _ hz.2
  have hyVI : y ∈ (V ∩ s08OrthantInt clipped sg) ∩ s08Orthant clipped sg := by
    rw [hVIO]; exact ⟨hyV, hyO.2⟩
  have hvVI' : v ∈ (V ∩ s08OrthantInt clipped sg) ∩ s08Orthant clipped sg := by
    rw [hVIO]; exact hvVI
  have hsub : (V ∩ s08OrthantInt clipped sg) ∩ s08Orthant clipped sg ⊆
      V ∩ s08Orthant clipped sg := fun z hz => ⟨hz.1.1, hz.2⟩
  have hyv : D.internal (V ∩ s08Orthant clipped sg) (⟨y, hyO'⟩, ⟨v, hvO'⟩) ≤ bplus x := by
    have h1 := D.internal_anti hsub ⟨y, hyVI⟩ ⟨v, hvVI'⟩
    have h2 := hDup _ hVI y v hyVI hvVI'
    have h2' : weightedDistanceIn ξ f ((V ∩ s08OrthantInt clipped sg) ∩ s08Orthant clipped sg)
        y v = weightedDistanceIn ξ f (V ∩ s08OrthantInt clipped sg) y v := by rw [hVIO]
    exact h1.trans (h2.trans ((le_of_eq h2').trans (hbound.trans hbxy)))
  calc D.internalSetDist (V ∩ s08Orthant clipped sg) {(⟨x, hx⟩ : ↥(V ∩ s08Orthant clipped sg))}
        {y | (y : Space d) ∈ T}
      ≤ D.internal (V ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨v, hvO'⟩) :=
        D.internalSetDist_le _ rfl hvT
    _ ≤ D.internal (V ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hyO'⟩) +
          D.internal (V ∩ s08Orthant clipped sg) (⟨y, hyO'⟩, ⟨v, hvO'⟩) :=
        D.internal_triangle _ _ _ _
    _ ≤ (ε : ℝ≥0∞) + bplus x := add_le_add hseg hyv
    _ = bplus x + ε := add_comm _ _

set_option maxHeartbeats 1600000 in
/-- **SV-08.5–SV-08.6 for any target set, clipped orthant.** On the record outcome, if every test-band point is
within internal distance (in the band) of a set `T` bounded by its cell-indexed upper budget, then
every crossing arm is within `C_rel R_N 2^{-cm} len(P)` of `T`. The constants are fixed before
`N, m, ω`, the metric and `T`. -/
theorem s08_orthant_branch_target (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2) (clipped : Finset (Fin d)) (sg : Fin d → ℤ) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d Rρ Rin) Cn Rin Rw
        N m →
      ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ T : Set (Space d),
      (∀ x (hx : x ∈ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg),
        x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
          {(⟨x, hx⟩ : ↥(s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg))}
          {y | (y : Space d) ∈ T} ≤
          ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
            (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N x)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ T} ≤
          ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
            D.len Parm 0 1 := by
  classical
  -- constants fixed before `N, m, ω`
  obtain ⟨Kq0, hKq0, hquant⟩ := pointQuantile_le_envelope hd P (fun k => X k) (fun k => hX k) hp
    (fun n => combinedEnvelope_pos hCn n) hmom74
  set Kq : ℝ := Kq0 ^ (1 / p) * (1 - q) ^ (-1 / p) with hKqdef
  have hKq : 0 < Kq := mul_pos (Real.rpow_pos_of_pos hKq0 _)
    (Real.rpow_pos_of_pos (by linarith) _)
  have hbq : ∀ n, pointQuantile P (fun k => X k) ξ q n ≤ Kq * combinedEnvelope Am Cn n :=
    fun n => hquant q hq0 hq1 n
  set θ := ε + ξ * δ with hθdef
  obtain ⟨C₀, c, hC₀, hc, hrel⟩ := relative_attachment_of_cancelled_charges (2 * d) 0 hθ
  set Cch := orthChainConstant d with hCch
  have hCch0 : 0 < Cch := orthChainConstant_pos d
  set Kc := Cch * (Kq + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  set CJ : ℝ := (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ) with hCJ
  have hCJ0 : 0 ≤ CJ := Nat.cast_nonneg _
  set τ := (r₁ - r₀) / 4 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  refine ⟨C₀ * Kc * (CJ + 1) / (2 * τ), c, by positivity, hc, ?_⟩
  intro N m ω hm2 hmN hsmall hω D hDlow T hT
  -- the records
  obtain ⟨⟨hsrc, hrec⟩, hoscX⟩ := hω
  have hrecℓ : ∀ ℓ ∈ Finset.Ico (m + 1) N,
      ω ∈ s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ ∧
        ω ∈ s08OscRec (H ℓ) Rw (s08OscConst d Rρ Rin) δ ℓ := by
    intro ℓ hℓ
    have := mem_iInter₂.mp hrec ℓ hℓ
    exact ⟨this.1, this.2⟩
  -- geometric smallness at every level `ℓ ≥ m`
  have hΛ : 27 ≤ s08Lambda Rρ Rin := by
    unfold s08Lambda chainTubeConstant
    have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
    linarith
  have hsm : ∀ ℓ, m ≤ ℓ → s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ η / 4 ∧
      s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ (r₁ - r₀) / 64 := by
    intro ℓ hℓ
    have hanti := poly_rscale_anti hm2 hℓ
    have hΛ0 : 0 ≤ s08Lambda Rρ Rin := by linarith
    have h1 : s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤
        s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hanti hΛ0
    exact ⟨h1.trans (hsmall.trans (min_le_left _ _)), h1.trans (hsmall.trans (min_le_right _ _))⟩
  have hpoly1 : ∀ ℓ : ℕ, (1 : ℝ) ≤ (1 + (ℓ : ℝ)) ^ 2 := fun ℓ => by
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  set V₂ : Set (Space d) := s08Band (r₀ - η) (r₁ + η) with hV₂
  set V₁ : Set (Space d) := s08Band (r₀ - η / 2) (r₁ + η / 2) with hV₁
  have hV₂o : IsOpen V₂ := isOpen_s08Band _ _
  have hV₂W : V₂ ⊆ cbox 0 (r₁ + η + 1) := by
    intro x hx i
    have := s08Band_subset_cbox (d := d) (r₀ - η) (r₁ + η) hx i
    linarith
  -- the cell charges
  set Ach := chainTubeConstant Rρ with hAch
  let bq : ℕ → ℝ := pointQuantile P (fun k => X k) ξ q
  have hbq0 : ∀ k, 0 ≤ bq k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  let thr : ℕ → ℝ := fun ℓ => if ℓ < N then rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ)))
    else Rin * rscale N
  let Gf : ℕ → C(Space d, ℝ) := fun ℓ => if ℓ < N then H ℓ ω else X N ω
  let bℓ : ℕ → ℝ := fun ℓ => if ℓ < N then bq (N - ℓ) else 1
  let Uf : ℕ → Zd d → ℝ := fun ℓ z => s08U ξ Cch (Gf ℓ) (bℓ ℓ) Ach ℓ z
  let Lf : ℕ → Zd d → ℝ := fun ℓ z => s08L ξ (Gf ℓ) (thr ℓ) Rin Rρ ℓ z
  let U : ℕ → Zd d → ℝ≥0∞ := fun ℓ z =>
    if z ∈ s08Cells (d := d) r₁ ℓ then ENNReal.ofReal (Uf ℓ z) else 0
  let l : ℕ → Zd d → ℝ≥0∞ := fun ℓ z =>
    if z ∈ s08Cells (d := d) r₁ ℓ then ENNReal.ofReal (Lf ℓ z) else 0
  have hRN : 1 ≤ recordRatio Am Cn N := one_le_recordRatio Am Cn N
  have hRin1 : (1 : ℝ) ≤ Rin := by exact_mod_cast hRin
  have hr₁0 : 0 ≤ r₁ := by linarith
  -- (U ≤ A l) on every level and cell
  have hupper : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ z, U ℓ z ≤
      ENNReal.ofReal (Kc * recordRatio Am Cn N * (1 + (ℓ : ℝ)) ^ (2 * d) * Real.exp (θ * ℓ)) *
        l ℓ z := by
    intro ℓ hℓ z
    have hℓ' := Finset.mem_Icc.mp hℓ
    by_cases hz : z ∈ s08Cells (d := d) r₁ ℓ
    · simp only [U, l, hz, if_true]
      have hs := rscale_pos ℓ
      by_cases hℓN : ℓ < N
      · have hosc := s08_osc_cube hRρ hr₁0 hRw ((hsm ℓ (by omega)).1) (H ℓ ω)
          (hrecℓ ℓ (Finset.mem_Ico.mpr ⟨hℓ'.1, hℓN⟩)).2 z hz
        have hthr : 0 < rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ))) :=
          mul_pos hs (mul_pos (hCn _) (Real.exp_pos _))
        have hratio := s08_charge_ratio hξ.le hCch0.le (hbq0 (N - ℓ))
          (by unfold chainTubeConstant; linarith) hthr (Nat.cast_nonneg Rin) hRρ
          (H ℓ ω) ℓ z hosc
        have hcoef := s08_coef_nonterminal (d := d) ℓ hCch0.le hKq.le hs (hCn (N - ℓ))
          (ε := ε) (ξ := ξ) (δ := δ) (hbq (N - ℓ)) (recordRatio_monotone Am Cn (Nat.sub_le N ℓ))
          (recordRatio_pos Am Cn _).le
        have hLf0 : 0 ≤ Lf ℓ z := by
          simp only [Lf, s08L, thr, Gf, hℓN, if_true]; positivity
        refine s08_upper_le (coef := Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * bq (N - ℓ) /
          (rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ)))) * Real.exp (ξ * (δ * ℓ)))
          (by positivity) hLf0 ?_ ?_
        · simpa only [Uf, Lf, Gf, bℓ, thr, hℓN, if_true] using hratio
        · rw [hKc]
          convert hcoef using 1
      · have hℓeq : ℓ = N := by omega
        subst hℓeq
        have hosc := s08_osc_cube hRρ hr₁0 hRw ((hsm ℓ (by omega)).1) (X ℓ ω) hoscX z hz
        have hthr : 0 < (Rin : ℝ) * rscale ℓ := by positivity
        have hratio := s08_charge_ratio hξ.le hCch0.le zero_le_one
          (by unfold chainTubeConstant; linarith) hthr (Nat.cast_nonneg Rin) hRρ
          (X ℓ ω) ℓ z hosc
        have hcoef := s08_coef_terminal (d := d) ℓ (ξ := ξ) (δ := δ) hCch0.le hKq.le hs hRin1 hRN
          hε.le
        have hLf0 : 0 ≤ Lf ℓ z := by
          simp only [Lf, s08L, thr, Gf, lt_irrefl, if_false]; positivity
        refine s08_upper_le (coef := Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * 1 /
          ((Rin : ℝ) * rscale ℓ) * Real.exp (ξ * (δ * ℓ))) (by positivity) hLf0 ?_ ?_
        · simpa only [Uf, Lf, Gf, bℓ, thr, lt_irrefl, if_false] using hratio
        · rw [hKc]
          convert hcoef using 1
    · simp only [U, hz, if_false]
      exact bot_le
  -- completed shell crossings are charged at least `l`
  have hlower : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ z (Parm : ℝ → Space d) s t, 0 ≤ s → s < t → t ≤ 1 →
      Parm s ∈ cbox (latPt (rscale ℓ) z) (Rin * rscale ℓ) \
        obox (latPt (rscale ℓ) z) (Rin * rscale ℓ) →
      Parm t ∈ cbox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ) \
        obox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ) →
      l ℓ z ≤ D.len Parm s t := by
    intro ℓ hℓ z Parm s t _ hst _ hs ht
    have hℓ' := Finset.mem_Icc.mp hℓ
    by_cases hz : z ∈ s08Cells (d := d) r₁ ℓ
    · simp only [l, hz, if_true]
      by_cases hℓN : ℓ < N
      · have hrec1 := (hrecℓ ℓ (Finset.mem_Ico.mpr ⟨hℓ'.1, hℓN⟩)).1
        have hzW : z ∈ s08Cells (d := d) Rw ℓ := s08Cells_mono (by linarith) ℓ hz
        have hthr := (mem_iInter.mp hrec1 hℓN.le) z hzW
        have hsplit : ∀ w, X N ω w = mollify ρ (dyadicScale N)
            (HigherDimLQGMetric.ofCont (H ℓ ω)) w + F (natCutoffs ℓ N hℓN.le) ω w :=
          regularSplitEvent_split hsrc.1 ℓ N hℓN.le
        have := s08_lower_nonterminal ρ hRρ hρ D hξ.le hℓN.le (X N ω)
          (F (natCutoffs ℓ N hℓN.le) ω) (H ℓ ω) hsplit hDlow hRin z hthr hst.le hs.1 ht.2
        simpa only [Lf, Gf, thr, hℓN, if_true] using this
      · have hℓeq : ℓ = N := by omega
        subst hℓeq
        have := s08_lower_terminal (by omega) hRρ D hξ.le (X ℓ ω) hDlow hRin ℓ z hst.le hs.1 ht.2
        simpa only [Lf, Gf, thr, lt_irrefl, if_false] using this
    · simp only [l, hz, if_false]
      exact bot_le
  -- every arm
  intro Parm hcurve hlen hcont hband hstart hend
  set V₂O : Set (Space d) := V₂ ∩ s08Orthant clipped sg with hV₂O
  have hPV : MapsTo Parm (Icc 0 1) V₂O := fun t ht =>
    ⟨cbox_subset_s08Band hη (hband ht).1 (fun i => by simp), (hband ht).2⟩
  obtain ⟨i, hi⟩ := hend
  set σ : ℝ := if 0 ≤ Parm 1 i then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 ≤ Parm 1 i
    · left; simp [hσdef, h]
    · right; simp [hσdef, h]
  have hσ1 : σ * Parm 1 i = |Parm 1 i| := by
    by_cases h : 0 ≤ Parm 1 i
    · simp [hσdef, h, abs_of_nonneg h]
    · simp [hσdef, h, abs_of_neg (not_le.mp h)]
  have hσ0 : σ * Parm 0 i ≤ r₀ := by
    have h0 := hstart i
    by_cases h : 0 ≤ Parm 1 i
    · simp only [hσdef, h, if_true, one_mul]; exact (le_abs_self _).trans h0
    · simp only [hσdef, h, if_false, neg_one_mul]; exact (neg_le_abs _).trans h0
  have hab : r₀ + τ < r₁ - τ := by rw [hτ]; linarith
  have hγ : 0 < τ / 2 := by linarith
  have hst' : σ * (Parm 0).ofLp i < r₀ + τ - τ / 2 := by
    change σ * Parm 0 i < _; linarith
  have hen' : r₁ - τ + τ / 2 < σ * (Parm 1).ofLp i := by
    change _ < σ * Parm 1 i; rw [hσ1]; linarith
  -- the attachment of every arm point at the cell charges
  have hattach : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), σ * (Parm s).ofLp i ∈ Icc (r₀ + τ) (r₁ - τ) →
      D.internalSetDist V₂O {(⟨Parm s, hPV hs⟩ : V₂O)} {y : V₂O | (y : Space d) ∈ T} ≤
        ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) := by
    intro s hs _
    have hxB : Parm s ∈ s08TestBand (d := d) r₀ r₁ := (hband hs).1
    have hcells : ∀ ℓ, armCellIndex ℓ (Parm s) ∈ s08Cells (d := d) r₁ ℓ :=
      fun ℓ => armCellIndex_mem_s08Cells ℓ hxB.1
    have hnn : ∀ j ∈ Finset.Ico (m + 1) N, 0 ≤ s08U ξ Cch (H j ω) (bq (N - j))
        (chainTubeConstant Rρ) j (armCellIndex j (Parm s)) := by
      intro j _; unfold s08U; have := rscale_pos j; have := hbq0 (N - j); positivity
    have hT0 : 0 ≤ s08U ξ Cch (X N ω) 1 (chainTubeConstant Rρ) N (armCellIndex N (Parm s)) := by
      unfold s08U; have := rscale_pos N; positivity
    have hsum : ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) =
        ENNReal.ofReal ((∑ j ∈ Finset.Ico (m + 1) N, s08U ξ Cch (H j ω) (bq (N - j))
          (chainTubeConstant Rρ) j (armCellIndex j (Parm s))) +
          s08U ξ Cch (X N ω) 1 (chainTubeConstant Rρ) N (armCellIndex N (Parm s))) := by
      rw [sum_Icc_eq_Ico_add _ (by omega : m + 1 ≤ N), ENNReal.ofReal_add
        (Finset.sum_nonneg hnn) hT0, ENNReal.ofReal_sum_of_nonneg hnn]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hjN : j < N := (Finset.mem_Ico.mp hj).2
        simp only [U, hcells j, if_true, Uf, Gf, bℓ, hjN, if_true, hAch]
      · simp only [U, hcells N, if_true, Uf, Gf, bℓ, lt_irrefl, if_false, hAch]
    rw [hsum]
    exact hT (Parm s) (hPV hs) (hband hs)
  have hmult : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ (Fs : Finset (Fin d → ℤ)) (y : Space d),
      (∑ z ∈ Fs, (cbox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ)).indicator
        (fun _ => (1 : ℝ≥0∞)) y) ≤ (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ≥0∞) := by
    intro ℓ _ Fs y
    have := cornerCube_mult_le (rscale ℓ) (rscale_pos ℓ) (2 * Rin) Fs y
    have hc : ((2 * Rin : ℕ) : ℝ) * rscale ℓ = 2 * Rin * rscale ℓ := by push_cast; ring
    rwa [hc] at this
  have hmain := hrel D V₂O {y : V₂O | (y : Space d) ∈ T} Parm hcurve hlen hcont hPV i hσ
    hab hγ hst' hen' (m + 1) N (fun ℓ z => latPt (rscale ℓ) z) (fun ℓ => Rin * rscale ℓ)
    (fun ℓ => 2 * Rin * rscale ℓ)
    (fun ℓ _ z x hx => by
      have hxz := (mem_armDyadicCell_iff ℓ x z).mp hx
      have hc := mem_cbox_cellCorner ℓ x
      rw [hxz] at hc
      intro j
      have h1 := rscale_pos ℓ
      exact (hc j).trans (by nlinarith))
    (fun ℓ _ => by
      have h1 := rscale_pos ℓ
      have h2 : (0 : ℝ) < Rin := by exact_mod_cast hRin
      nlinarith [mul_pos h2 h1])
    (fun ℓ hℓ => by
      have hsℓ := (hsm ℓ (by have := (Finset.mem_Icc.mp hℓ).1; omega)).2
      have := s08_shell_small hRρ (hsℓ.trans (le_of_eq (by rw [hτ]; ring))) hτ0
      linarith)
    U l Kc (recordRatio Am Cn N) CJ (fun _ => (2 * (2 * Rin) + 3) ^ d) hKc0.le
    (recordRatio_pos _ _ _).le hCJ0
    (fun ℓ hℓ z s t h0 h1 h2 hs ht _ => hlower ℓ hℓ z Parm s t h0 h1 h2 hs ht) hmult
    (fun ℓ _ => by simp [hCJ]) hupper hattach
  refine hmain.trans ?_
  have hw : (r₁ - τ) - (r₀ + τ) = 2 * τ := by rw [hτ]; ring
  rw [hw]
  have h2τ : 0 < 2 * τ := by linarith
  have hR0 := (recordRatio_pos Am Cn N).le
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos h2τ, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hexp : Real.exp (-(c * Real.log 2) * ((m + 1 : ℕ) : ℝ)) ≤
      Real.exp (-(c * Real.log 2) * (m : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ c * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    push_cast
    nlinarith
  have hinv : 0 < (2 * τ)⁻¹ := inv_pos.mpr h2τ
  calc C₀ * Kc * CJ * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * ((m + 1 : ℕ) : ℝ)) *
        (2 * τ)⁻¹
      ≤ C₀ * Kc * (CJ + 1) * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * (m : ℝ)) *
        (2 * τ)⁻¹ := by
        gcongr
        linarith
    _ = C₀ * Kc * (CJ + 1) / (2 * τ) * recordRatio Am Cn N *
        Real.exp (-(c * Real.log 2) * (m : ℝ)) := by
        field_simp


/-- **The SV-08.12 validity test in a clipped orthant.** -/
def s08OrthValid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ q Rρ r₀ r₁ η : ℝ) (clipped : Finset (Fin d))
    (sg : Fin d → ℤ) (N m : ℕ) (ω : Ω) (A : PolygonalTrace (Space d)) : Prop :=
  IsConnected A.trace ∧ A.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
  A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
    ENNReal.ofReal ((2 * d * (2 * orthCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
      (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
      Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)))) ∧
  (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ A.trace, y ∈ cbox x (η / 4)) ∧
  ∀ y ∈ range HigherDimLFPP.ratPt, y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08OrthantInt clipped sg →
    ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧ latPt (rscale m) k ∈ s08OrthantInt clipped sg ∧
      weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η) ∩ s08OrthantInt clipped sg) y
        (latPt (rscale m) k) ≤
        ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
          (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y)

theorem measurableSet_s08OrthValid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (hHm : ∀ t, Measurable (H t)) (hX : ∀ t, Measurable (X t))
    (ξ q Rρ r₀ r₁ η : ℝ) (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (N m : ℕ)
    (A : PolygonalTrace (Space d)) :
    MeasurableSet {ω | s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A} := by
  have hXe : ∀ x, Measurable fun ω => X N ω x := fun x =>
    ContinuousMap.measurable_iff_eval.1 (hX _) x
  have hHe : ∀ x, Measurable fun ω => H m ω x := fun x =>
    ContinuousMap.measurable_iff_eval.1 (hHm _) x
  have h3 : MeasurableSet {ω | A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
      ENNReal.ofReal ((2 * d * (2 * orthCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
        (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
        Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ))))} :=
    measurableSet_le (measurable_mass_field A ξ hXe)
      (((measurable_sSup_image (isCompact_cbox _ _) hHe).const_mul ξ).exp.const_mul _).ennreal_ofReal
  have h5 : MeasurableSet {ω | ∀ y ∈ range HigherDimLFPP.ratPt,
      y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08OrthantInt clipped sg →
      ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧ latPt (rscale m) k ∈ s08OrthantInt clipped sg ∧
        weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η) ∩ s08OrthantInt clipped sg) y (latPt (rscale m) k) ≤
          ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
            (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y)} := by
    have : {ω | ∀ y ∈ range HigherDimLFPP.ratPt,
        y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08OrthantInt clipped sg →
        ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧ latPt (rscale m) k ∈ s08OrthantInt clipped sg ∧
          weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η) ∩ s08OrthantInt clipped sg) y (latPt (rscale m) k) ≤
            ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
              (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y)} =
        ⋂ y ∈ range HigherDimLFPP.ratPt, ({_ω | y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08OrthantInt clipped sg}ᶜ ∪
          ⋃ k : Zd d, {ω' | latPt (rscale m) k ∈ A.trace ∧ latPt (rscale m) k ∈ s08OrthantInt clipped sg ∧
          weightedDistanceIn ξ (X N ω') (s08Band (r₀ - η) (r₁ + η) ∩ s08OrthantInt clipped sg) y (latPt (rscale m) k) ≤
            ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω') (X N ω')
              (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y)}) := by
      ext ω
      constructor
      · intro h
        refine mem_iInter₂.mpr fun y hy => ?_
        by_cases hn : y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08OrthantInt clipped sg
        · obtain ⟨k, hk⟩ := h y hy hn
          exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
        · exact Or.inl hn
      · intro h y hy hn
        rcases mem_iInter₂.mp h y hy with h' | h'
        · exact absurd hn h'
        · obtain ⟨k, hk⟩ := mem_iUnion.mp h'
          exact ⟨k, hk⟩
    rw [this]
    refine MeasurableSet.biInter (countable_range _) fun y _ =>
      (MeasurableSet.const _).compl.union (MeasurableSet.iUnion fun k => ?_)
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_le
      ((S01.measurable_weightedDistanceIn_contField ξ
        ((isOpen_s08Band _ _).inter (isOpen_s08OrthantInt _ _)) _ _).comp (hX _))
      (measurable_s08CellBudget H X hHm hX ξ _ _ _ m N y).ennreal_ofReal))
  have : {ω | s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A} =
      {_ω | IsConnected A.trace} ∩ ({_ω | A.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg} ∩
        ({ω | A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal ((2 * d * (2 * orthCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
            (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
            Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ))))} ∩
        ({_ω | ∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ A.trace, y ∈ cbox x (η / 4)} ∩
        {ω | ∀ y ∈ range HigherDimLFPP.ratPt, y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08OrthantInt clipped sg →
          ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧ latPt (rscale m) k ∈ s08OrthantInt clipped sg ∧
            weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η) ∩ s08OrthantInt clipped sg) y (latPt (rscale m) k) ≤
              ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
                (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y)}))) := by
    ext ω; exact Iff.rfl
  rw [this]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (h3.inter ((MeasurableSet.const _).inter h5)))


set_option maxHeartbeats 1600000 in
/-- **SV-08.7 + SV-08.12 in a clipped orthant: a valid coded core exists on the record outcome.** -/
theorem s08_orth_valid_exists (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) (Rin : ℕ)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg)
    {N m : ℕ} {ω : Ω} (hm2 : 2 ≤ m) (hmN : m < N)
    (hsmall : s08Lambda (Rρ + 29) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤
      min (η / 4) ((r₁ - r₀) / 64))
    (hsrc : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) (m + 1) N) :
    ∃ A : PolygonalTrace (Space d), A.VertsIn (s08RatPts d) ∧
      s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A := by
  classical
  set Rρ' : ℝ := Rρ + 29 with hRρ'def
  have hRρ' : 0 ≤ Rρ' := by rw [hRρ'def]; linarith
  have hΛ : 27 ≤ s08Lambda Rρ' Rin := by
    unfold s08Lambda chainTubeConstant
    have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
    rw [hRρ'def]; linarith
  have hΛ' : 56 ≤ s08Lambda Rρ' Rin := by
    unfold s08Lambda chainTubeConstant
    have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
    rw [hRρ'def]; linarith
  have hsm : ∀ ℓ, m ≤ ℓ → s08Lambda Rρ' Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ η / 4 ∧
      s08Lambda Rρ' Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ (r₁ - r₀) / 64 := by
    intro ℓ hℓ
    have hanti := poly_rscale_anti hm2 hℓ
    have hΛ0 : 0 ≤ s08Lambda Rρ' Rin := by linarith
    have h1 : s08Lambda Rρ' Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤
        s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 * rscale m := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hanti hΛ0
    exact ⟨h1.trans (hsmall.trans (min_le_left _ _)), h1.trans (hsmall.trans (min_le_right _ _))⟩
  have hpoly1 : ∀ ℓ : ℕ, (1 : ℝ) ≤ (1 + (ℓ : ℝ)) ^ 2 := fun ℓ => by
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  set V₂ : Set (Space d) := s08Band (r₀ - η) (r₁ + η) with hV₂
  set V₁ : Set (Space d) := s08Band (r₀ - η / 2) (r₁ + η / 2) with hV₁
  have hV₂o : IsOpen V₂ := isOpen_s08Band _ _
  have hV₂W : V₂ ⊆ cbox 0 (r₁ + η + 1) := by
    intro x hx i
    have := s08Band_subset_cbox (d := d) (r₀ - η) (r₁ + η) hx i
    linarith
  have hbq0 : ∀ k, 0 ≤ pointQuantile P (fun k => X k) ξ q k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  set V₂O : Set (Space d) := V₂ ∩ s08Orthant clipped sg with hV₂O
  obtain ⟨rep, hrep, hchain⟩ := orthant_chain_bound hd P ρ H X F hX ξ q hξ hq0 hq1 hRρ hρ hsg
    (convex_s08OrthantInt clipped sg) (s08OrthantInt_subset clipped sg)
    (fun h hh a ha => inward_mem_orthantInt hsg hh ha)
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (r := m) (by omega) hmN
  have hs_m := hsm m le_rfl
  have hnearW : ∀ y ∈ s08NearBandO r₀ r₁ η clipped sg, ∀ i, |y i| ≤ r₁ + η := by
    rintro y ⟨x, hx, hyx⟩ i
    have a1 := hx.1.1 i
    have a2 := hyx i
    have := abs_sub_abs_le_abs_sub (y i) (x i)
    linarith
  let Cm : Finset (Zd d) := (s08Cells (r₁ + η) m).filter
    (fun z => ∃ x ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08Orthant clipped sg, armCellIndex m x = z)
  let Elig : Finset (Zd d) := Cm.image (rep m)
  have hrepV₁ : ∀ y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08Orthant clipped sg,
      latPt (rscale m) (rep m (armCellIndex m y)) ∈ V₁ := by
    rintro y ⟨⟨x, hx, hyx⟩, hyO⟩
    have h1 := (hrep m le_rfl hmN (armCellIndex m y)).2.2 y hyO rfl
    have hr0 := rscale_pos m
    have hp1 := hpoly1 m
    have hrad : η / 8 + (4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m < η / 2 := by
      have hΛp : 56 * (1 + (m : ℝ)) ^ 2 ≤ s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hΛ' (by positivity)
      have : (4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m ≤
          s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 * rscale m :=
        mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith [hs_m.1]
    apply cbox_subset_s08Band hrad hx.1
    intro i
    have a1 := h1 i
    have a2 := hyx i
    have := abs_sub_le (latPt (rscale m) (rep m (armCellIndex m y)) i) (y i) (x i)
    linarith
  have hElig : ∀ u ∈ Elig, u ∈ infCluster ({v | ω ∈ cutoffGoodLabels P X F ξ q
      (cbox 0 (r₁ + η + 1)) N m v} ∩ inwardRegion clipped sg (orthB sg)) ∧
      latPt (rscale m) u ∈ V₁ := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.mp hz
    exact ⟨(hrep m le_rfl hmN _).1, hrepV₁ x hx⟩
  have hV₁o : IsOpen V₁ := isOpen_s08Band _ _
  have hV₁c : IsPathConnected V₁ := isPathConnected_s08Band (by omega) (by linarith) (by linarith)
  have hV₁R : V₁ ⊆ cbox 0 (r₁ + η / 2) := s08Band_subset_cbox _ _
  have hfoldU : ∀ y : Zd d, (∃ w ∈ V₁, latPt (rscale m) y ∈
      obox w ((((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2) * rscale m)) →
      obox (latPt (rscale m) (inwardFold clipped sg (orthB sg) y)) (2 * rscale m) ⊆ V₂O := by
    rintro y ⟨w, hw, hyw⟩
    refine (orth_fold_obox_subset hsg (rscale_pos m) hw hyw).trans
      (inter_subset_inter_left _ (s08Band_mono ?_ ?_))
    all_goals
      have hr0 := rscale_pos m
      have hp1 := hpoly1 m
      have hΛp : 56 * (1 + (m : ℝ)) ^ 2 ≤ s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hΛ' (by positivity)
      have hK : ((((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2) + 18) * rscale m ≤ η / 2 := by
        have : ((((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2) + 18) * rscale m ≤
            s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 * rscale m := by
          apply mul_le_mul_of_nonneg_right _ hr0.le
          push_cast; nlinarith
        linarith [hs_m.1]
      linarith
  have hV₂OW : V₂O ⊆ cbox 0 (r₁ + η + 1) := fun x hx => hV₂W hx.1
  have hT : IsCompact (cbox (0 : Space d) (r₁ + η + Rρ)) := isCompact_cbox _ _
  have hρT : edgeMollifierBuffer ρ N V₂O ⊆ cbox 0 (r₁ + η + Rρ) := by
    intro y hy
    simp only [edgeMollifierBuffer, mem_iUnion] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    have h1 := mollifierTest_tsupport_subset ρ hρ N w hyw
    have h2 := s08Band_subset_cbox _ _ hw.1
    have hsN : rscale N ≤ 1 := by unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
    intro i
    have a1 := h1 i
    have a2 := h2 i
    simp only [PiLp.zero_apply, sub_zero] at a2 ⊢
    have := abs_sub_abs_le_abs_sub (y i) (w i)
    nlinarith [mul_le_mul_of_nonneg_left hsN hRρ]
  -- a test-band point of the orthant, so that there is an eligible vertex
  let i₀ : Fin d := ⟨0, by omega⟩
  let σ₀ : ℝ := if i₀ ∈ clipped then (sg i₀ : ℝ) else 1
  have hσ₀ : |σ₀| = 1 ∧ (i₀ ∈ clipped → (sg i₀ : ℝ) * σ₀ = 1) := by
    by_cases hi : i₀ ∈ clipped
    · simp only [σ₀, hi, if_true]
      rcases hsg i₀ hi with h | h <;> rw [h] <;> norm_num
    · simp only [σ₀, hi, if_false]; norm_num
  let x₀ : Space d := EuclideanSpace.single i₀ (σ₀ * r₀)
  have hx₀ : x₀ ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg := by
    refine ⟨⟨fun i => ?_, ⟨i₀, ?_⟩⟩, fun i hi => ?_⟩
    · rw [EuclideanSpace.single_apply]
      split_ifs
      · rw [abs_mul, hσ₀.1, one_mul, abs_of_pos hr₀]; linarith
      · simp; linarith
    · rw [EuclideanSpace.single_apply, if_pos rfl, abs_mul, hσ₀.1, one_mul, abs_of_pos hr₀]
    · rw [EuclideanSpace.single_apply]
      split_ifs with h
      · subst h
        rw [← mul_assoc, hσ₀.2 hi, one_mul]; exact hr₀.le
      · simp
  have hne : Elig.Nonempty := ⟨rep m (armCellIndex m x₀), Finset.mem_image.mpr
    ⟨armCellIndex m x₀, Finset.mem_filter.mpr ⟨armCellIndex_mem_s08Cells m (hnearW x₀ ⟨x₀, hx₀, fun i => by simp only [sub_self, abs_zero]; positivity⟩), x₀,
        ⟨⟨x₀, hx₀, fun i => by simp only [sub_self, abs_zero]; positivity⟩, hx₀.2⟩, rfl⟩, rfl⟩⟩
  obtain ⟨G, hGc, hGU, hGelig, hGmass, hGvert⟩ := orthant_good_core hd P ρ H X F hX hξ hq0 hq1
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (m := m) (by omega) hmN hsg hV₁o hV₁c hV₁R
    hfoldU hV₂OW hT hρT Elig hElig hne
  have hmemG : ∀ y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08Orthant clipped sg,
      latPt (rscale m) (rep m (armCellIndex m y)) ∈ G.trace := fun y hy =>
    hGelig _ (Finset.mem_image.mpr ⟨armCellIndex m y, Finset.mem_filter.mpr
      ⟨armCellIndex_mem_s08Cells m (hnearW y hy.1), y, hy, rfl⟩, rfl⟩)
  refine ⟨G, hGvert, hGc, hGU, hGmass, fun x hx => ?_, fun y _ hy => ?_⟩
  · -- density
    refine ⟨_, hmemG x ⟨⟨x, hx, fun i => by simp only [sub_self, abs_zero]; positivity⟩, hx.2⟩, ?_⟩
    have h1 := (hrep m le_rfl hmN (armCellIndex m x)).2.2 x hx.2 rfl
    have hr0 := rscale_pos m
    have hp1 := hpoly1 m
    have hrad : (4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m ≤ η / 4 := by
      have hΛp : 56 * (1 + (m : ℝ)) ^ 2 ≤ s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hΛ' (by positivity)
      have : (4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m ≤
          s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 * rscale m :=
        mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith [hs_m.1]
    exact fun i => (h1 i).trans hrad
  · -- the chain clause at every rational point of the open orthant near the clipped band
    have hyO : y ∈ s08Orthant clipped sg := s08OrthantInt_subset _ _ hy.2
    refine ⟨rep m (armCellIndex m y), hmemG y ⟨hy.1, hyO⟩,
      (inward_mem_orthantInt hsg (rscale_pos m) (hrep m le_rfl hmN _).2.1).2, ?_⟩
    obtain ⟨x, hx, hyx⟩ := hy.1
    have hfitW : ∀ j ∈ Finset.Icc m N, tube (orthTubeConstant Rρ) j {y} ⊆ V₂ := by
      intro j hj z hz
      rw [orthTubeConstant_eq] at hz
      exact s08_tube_fit_near hRρ' ((hsm j (Finset.mem_Icc.mp hj).1).1) hη hx.1 hyx hz
    have h3 := hchain (U := V₂ ∩ s08OrthantInt clipped sg) (W := V₂) hV₂W y hy.2 hfitW
      (fun j hj z hz => ⟨hfitW j hj hz.1, hz.2⟩)
    rw [orthTubeConstant_eq] at h3
    have h4 := s08_chain_le_charges hξ.le (orthChainConstant d) (orthChainConstant_pos d).le
      (fun j => H j ω) (fun j => X j ω) (pointQuantile P (fun k => X k) ξ q) hbq0
      (A := chainTubeConstant Rρ') (by unfold chainTubeConstant; linarith) m N y
    exact h3.trans (ENNReal.ofReal_le_ofReal h4)


/-- **SV-08.12 in a clipped orthant: valid cores attach every arm.** -/
theorem s08_orth_valid_spec (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda (Rρ + 32) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d (Rρ + 32) Rin) Cn
        Rin Rw N m →
      ∀ A : PolygonalTrace (Space d), s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A →
      ∀ D : ExtMetric (Space d),
      (∀ (W : Set (Space d)), IsOpen W → ∀ (x y : Space d)
        (hx : x ∈ W ∩ s08Orthant clipped sg) (hy : y ∈ W ∩ s08Orthant clipped sg),
        D.internal (W ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hy⟩) ≤
          weightedDistanceIn ξ (X N ω) (W ∩ s08Orthant clipped sg) x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ A.trace} ≤
          ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
            D.len Parm 0 1 := by
  have hRρ32 : 0 ≤ Rρ + 32 := by linarith
  have hρ32 : tsupport ρ.1 ⊆ Metric.closedBall 0 (Rρ + 32) :=
    hρ.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hbq0 : ∀ k, 0 ≤ pointQuantile P (fun k => X k) ξ q k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  obtain ⟨Crel, c, hC, hc, h⟩ := s08_orthant_branch_target hd P ρ H X F hX hξ hq0 hq1 hRρ32 hρ32
    Am Cn hCn hp hmom74 hr₀ hr hη hηr hRw Rin hRin hε hδ hθ clipped sg
  refine ⟨Crel, c, hC, hc, fun N m ω hm2 hmN hsmall hω A hA D hDup hDlow => ?_⟩
  obtain ⟨-, hAV, -, -, hAchain⟩ := hA
  apply h N m ω hm2 hmN hsmall hω D hDlow A.trace
  intro x hx hxB
  refine orth_internalSetDist_le_of_rat hξ.le (X N ω) D hsg (isOpen_s08Band _ _) hDup A.trace
    (fun y => ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
      (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y))
    (fun y => ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
      (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 32)) m N y))
    hx (rscale_pos N) (fun y hy => ?_) (rW := η / 8) (by positivity) ?_
  · apply ENNReal.ofReal_le_ofReal
    have := s08CellBudget_le_of_near hξ.le (orthChainConstant_pos d).le (fun j => H j ω)
      (X N ω) (pointQuantile P (fun k => X k) ξ q) hbq0 (A := chainTubeConstant (Rρ + 29))
      (by unfold chainTubeConstant; linarith) (m := m) (N := N) (x := x) (y := y) hy
    rwa [show chainTubeConstant (Rρ + 29) + 3 = chainTubeConstant (Rρ + 32) by
      unfold chainTubeConstant; ring] at this
  · intro y hyQ hyVI hyc
    obtain ⟨k, hk, hkI, hb⟩ := hAchain y hyQ ⟨⟨x, hxB, hyc⟩, hyVI.2⟩
    exact ⟨_, hk, ⟨(hAV hk).1, hkI⟩, hb⟩

/-- **SV-08.12 in a clipped orthant: Borel, local good cores.** -/
theorem s08_orth_borel_good_branch (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t))
    (hHm : ∀ t, Measurable (H t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
    ∃ good : ℕ → ℕ → Ω → PolygonalTrace (Space d),
      (∀ N m, CountablyBorel (good N m)) ∧ (∀ N m ω, (good N m ω).VertsIn (s08RatPts d)) ∧
      (∀ N m ω ω', (∀ A : PolygonalTrace (Space d), A.VertsIn (s08RatPts d) →
          (s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A ↔
            s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω' A)) →
        good N m ω = good N m ω') ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda (Rρ + 32) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d (Rρ + 32) Rin) Cn
        Rin Rw N m →
      s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω (good N m ω) ∧
      ∀ D : ExtMetric (Space d),
      (∀ (W : Set (Space d)), IsOpen W → ∀ (x y : Space d)
        (hx : x ∈ W ∩ s08Orthant clipped sg) (hy : y ∈ W ∩ s08Orthant clipped sg),
        D.internal (W ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hy⟩) ≤
          weightedDistanceIn ξ (X N ω) (W ∩ s08Orthant clipped sg) x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ (good N m ω).trace} ≤
          ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
            D.len Parm 0 1 := by
  obtain ⟨Crel, c, hC, hc, hspec⟩ := s08_orth_valid_spec hd P ρ H X F hX hξ hq0 hq1 hRρ hρ Am Cn
    hCn hp hmom74 hr₀ hr hη hηr hRw Rin hRin hε hδ hθ hsg
  obtain ⟨good, hB, hQ, hV, hL⟩ := s08_borel_good_cores (countable_s08RatPts d)
    (fun N m ω A => s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A)
    (fun N m A _ => measurableSet_s08OrthValid P H X hHm hX ξ q Rρ r₀ r₁ η clipped sg N m A)
    (fun N m => {ω | 2 ≤ m ∧ m < N ∧
      s08Lambda (Rρ + 32) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) ∧
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d (Rρ + 32) Rin) Cn
        Rin Rw N m})
    (fun N m ω hω => by
      obtain ⟨hm2, hmN, hsm, hS⟩ := hω
      have hΛle : s08Lambda (Rρ + 29) Rin ≤ s08Lambda (Rρ + 32) Rin := by
        unfold s08Lambda chainTubeConstant; linarith
      have hsm' : s08Lambda (Rρ + 29) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤
          min (η / 4) ((r₁ - r₀) / 64) := by
        refine le_trans ?_ hsm
        have := rscale_pos m
        have : 0 ≤ (1 + (m : ℝ)) ^ 2 * rscale m := by positivity
        nlinarith
      obtain ⟨A, hA1, hA2⟩ := s08_orth_valid_exists hd P ρ H X F hX hξ hq0 hq1 hRρ hρ hr₀ hr hη
        hηr Rin hsg hm2 hmN hsm' hS.1.1
      exact ⟨A, hA1, hA2⟩)
  refine ⟨Crel, c, hC, hc, good, hB, hQ, fun N m ω ω' h => hL N m ω ω' fun A hA => h A hA, ?_⟩
  intro N m ω hm2 hmN hsm hS
  have hv := hV N m ω ⟨hm2, hmN, hsm, hS⟩
  exact ⟨hv, fun D hDup hDlow => hspec N m ω hm2 hmN hsm hS _ hv D hDup hDlow⟩

/-- **Field locality of the orthant validity test.** -/
theorem s08OrthValid_congr_on {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ q : ℝ) {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {r₀ r₁ η : ℝ}
    (hη : 0 < η) {clipped : Finset (Fin d)} {sg : Fin d → ℤ} {Rin : ℕ} {N m : ℕ} (hm2 : 2 ≤ m)
    (hmN : m < N)
    (hsmall : s08Lambda (Rρ + 29) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ η / 4) {ω ω' : Ω}
    (hXe : ∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), X N ω z = X N ω' z)
    (hHe : ∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), H t ω z = H t ω' z)
    (A : PolygonalTrace (Space d)) :
    s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A ↔ s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω' A := by
  have hV₂K : s08Band (d := d) (r₀ - η) (r₁ + η) ⊆ cbox (0 : Space d) (r₁ + η + (Rρ + 29)) :=
    fun z hz i => ((s08Band_subset_cbox _ _ hz) i).trans (by linarith)
  have hwd : ∀ y v, weightedDistanceIn ξ (X N ω)
      (s08Band (r₀ - η) (r₁ + η) ∩ s08OrthantInt clipped sg) y v =
      weightedDistanceIn ξ (X N ω') (s08Band (r₀ - η) (r₁ + η) ∩ s08OrthantInt clipped sg) y v :=
    fun y v => s08_weightedDistanceIn_congr_on ξ (fun z hz => hXe z (hV₂K hz.1)) y v
  have hsupH : sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)) = sSup ((H m ω') '' cbox 0 (r₁ + η + Rρ)) :=
    (sSup_image_congr fun z hz => hHe _ z fun i => (hz i).trans (by linarith)).1
  have hsmj : ∀ j, m ≤ j → s08Lambda (Rρ + 29) Rin * (1 + (j : ℝ)) ^ 2 * rscale j ≤ η / 4 := by
    intro j hj
    have hanti := poly_rscale_anti hm2 hj
    have hΛ0 : 0 ≤ s08Lambda (Rρ + 29) Rin := by
      unfold s08Lambda chainTubeConstant; have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _; linarith
    calc s08Lambda (Rρ + 29) Rin * (1 + (j : ℝ)) ^ 2 * rscale j
        = s08Lambda (Rρ + 29) Rin * ((1 + (j : ℝ)) ^ 2 * rscale j) := by ring
      _ ≤ s08Lambda (Rρ + 29) Rin * ((1 + (m : ℝ)) ^ 2 * rscale m) :=
          mul_le_mul_of_nonneg_left hanti hΛ0
      _ = s08Lambda (Rρ + 29) Rin * (1 + (m : ℝ)) ^ 2 * rscale m := by ring
      _ ≤ η / 4 := hsmall
  have hbud : ∀ y ∈ s08NearBand (d := d) r₀ r₁ η,
      s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
        (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y =
      s08CellBudget ξ (orthChainConstant d) (fun j => H j ω') (X N ω')
        (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y := by
    intro y hy
    unfold s08CellBudget s08U
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      rw [(sSup_image_congr fun z hz =>
        hHe _ z (s08_chargeCube_subset (by linarith) hη (hsmj j (by omega)) hy hz)).1]
    · rw [(sSup_image_congr fun z hz =>
        hXe z (s08_chargeCube_subset (by linarith) hη (hsmj N hmN.le) hy hz)).1]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, fun y hyQ hy => ?_⟩
    · have hm : A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) =
          A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω' z))) :=
        A.mass_congr_on fun z hz => by rw [hXe z (hV₂K (h2 hz).1)]
      rw [← hm, ← hsupH]
      exact h3
    · obtain ⟨k, hk, hkI, hb⟩ := h5 y hyQ hy
      exact ⟨k, hk, hkI, by rw [← hwd, ← hbud y (s08NearBandO_subset _ _ _ _ _ hy.1)]; exact hb⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, fun y hyQ hy => ?_⟩
    · have hm : A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) =
          A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω' z))) :=
        A.mass_congr_on fun z hz => by rw [hXe z (hV₂K (h2 hz).1)]
      rw [hm, hsupH]
      exact h3
    · obtain ⟨k, hk, hkI, hb⟩ := h5 y hyQ hy
      exact ⟨k, hk, hkI, by rw [hwd, hbud y (s08NearBandO_subset _ _ _ _ _ hy.1)]; exact hb⟩

set_option maxHeartbeats 1600000 in
/-- **SV-08.5–SV-08.6, point form, clipped orthant.** On the record outcome, every crossing arm has a point whose
cell budget is at most `C_rel R_N 2^{-cm} len_{D_N}(P)`. -/
theorem s08_orth_branch_point (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2) (clipped : Finset (Fin d)) (sg : Fin d → ℤ) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d Rρ Rin) Cn Rin Rw
        N m →
      ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        ∃ s ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d)
            (fun j => H j ω) (X N ω) (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ)
            m N (Parm s)) ≤
          ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
            D.len Parm 0 1 := by
  classical
  -- constants fixed before `N, m, ω`
  obtain ⟨Kq0, hKq0, hquant⟩ := pointQuantile_le_envelope hd P (fun k => X k) (fun k => hX k) hp
    (fun n => combinedEnvelope_pos hCn n) hmom74
  set Kq : ℝ := Kq0 ^ (1 / p) * (1 - q) ^ (-1 / p) with hKqdef
  have hKq : 0 < Kq := mul_pos (Real.rpow_pos_of_pos hKq0 _)
    (Real.rpow_pos_of_pos (by linarith) _)
  have hbq : ∀ n, pointQuantile P (fun k => X k) ξ q n ≤ Kq * combinedEnvelope Am Cn n :=
    fun n => hquant q hq0 hq1 n
  set θ := ε + ξ * δ with hθdef
  obtain ⟨C₀, c, hC₀, hc, hrel⟩ := relative_attachment_point (2 * d) 0 hθ
  set Cch := orthChainConstant d with hCch
  have hCch0 : 0 < Cch := orthChainConstant_pos d
  set Kc := Cch * (Kq + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  set CJ : ℝ := (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ) with hCJ
  have hCJ0 : 0 ≤ CJ := Nat.cast_nonneg _
  set τ := (r₁ - r₀) / 4 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  refine ⟨C₀ * Kc * (CJ + 1) / (2 * τ), c, by positivity, hc, ?_⟩
  intro N m ω hm2 hmN hsmall hω D hDlow
  -- the records
  obtain ⟨⟨hsrc, hrec⟩, hoscX⟩ := hω
  have hrecℓ : ∀ ℓ ∈ Finset.Ico (m + 1) N,
      ω ∈ s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ ∧
        ω ∈ s08OscRec (H ℓ) Rw (s08OscConst d Rρ Rin) δ ℓ := by
    intro ℓ hℓ
    have := mem_iInter₂.mp hrec ℓ hℓ
    exact ⟨this.1, this.2⟩
  -- geometric smallness at every level `ℓ ≥ m`
  have hΛ : 27 ≤ s08Lambda Rρ Rin := by
    unfold s08Lambda chainTubeConstant
    have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
    linarith
  have hsm : ∀ ℓ, m ≤ ℓ → s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ η / 4 ∧
      s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ (r₁ - r₀) / 64 := by
    intro ℓ hℓ
    have hanti := poly_rscale_anti hm2 hℓ
    have hΛ0 : 0 ≤ s08Lambda Rρ Rin := by linarith
    have h1 : s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤
        s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hanti hΛ0
    exact ⟨h1.trans (hsmall.trans (min_le_left _ _)), h1.trans (hsmall.trans (min_le_right _ _))⟩
  have hpoly1 : ∀ ℓ : ℕ, (1 : ℝ) ≤ (1 + (ℓ : ℝ)) ^ 2 := fun ℓ => by
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  set V₂ : Set (Space d) := s08Band (r₀ - η) (r₁ + η) with hV₂
  set V₁ : Set (Space d) := s08Band (r₀ - η / 2) (r₁ + η / 2) with hV₁
  have hV₂o : IsOpen V₂ := isOpen_s08Band _ _
  have hV₂W : V₂ ⊆ cbox 0 (r₁ + η + 1) := by
    intro x hx i
    have := s08Band_subset_cbox (d := d) (r₀ - η) (r₁ + η) hx i
    linarith
  -- the cell charges
  set Ach := chainTubeConstant Rρ with hAch
  let bq : ℕ → ℝ := pointQuantile P (fun k => X k) ξ q
  have hbq0 : ∀ k, 0 ≤ bq k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  let thr : ℕ → ℝ := fun ℓ => if ℓ < N then rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ)))
    else Rin * rscale N
  let Gf : ℕ → C(Space d, ℝ) := fun ℓ => if ℓ < N then H ℓ ω else X N ω
  let bℓ : ℕ → ℝ := fun ℓ => if ℓ < N then bq (N - ℓ) else 1
  let Uf : ℕ → Zd d → ℝ := fun ℓ z => s08U ξ Cch (Gf ℓ) (bℓ ℓ) Ach ℓ z
  let Lf : ℕ → Zd d → ℝ := fun ℓ z => s08L ξ (Gf ℓ) (thr ℓ) Rin Rρ ℓ z
  let U : ℕ → Zd d → ℝ≥0∞ := fun ℓ z =>
    if z ∈ s08Cells (d := d) r₁ ℓ then ENNReal.ofReal (Uf ℓ z) else 0
  let l : ℕ → Zd d → ℝ≥0∞ := fun ℓ z =>
    if z ∈ s08Cells (d := d) r₁ ℓ then ENNReal.ofReal (Lf ℓ z) else 0
  have hRN : 1 ≤ recordRatio Am Cn N := one_le_recordRatio Am Cn N
  have hRin1 : (1 : ℝ) ≤ Rin := by exact_mod_cast hRin
  have hr₁0 : 0 ≤ r₁ := by linarith
  -- (U ≤ A l) on every level and cell
  have hupper : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ z, U ℓ z ≤
      ENNReal.ofReal (Kc * recordRatio Am Cn N * (1 + (ℓ : ℝ)) ^ (2 * d) * Real.exp (θ * ℓ)) *
        l ℓ z := by
    intro ℓ hℓ z
    have hℓ' := Finset.mem_Icc.mp hℓ
    by_cases hz : z ∈ s08Cells (d := d) r₁ ℓ
    · simp only [U, l, hz, if_true]
      have hs := rscale_pos ℓ
      by_cases hℓN : ℓ < N
      · have hosc := s08_osc_cube hRρ hr₁0 hRw ((hsm ℓ (by omega)).1) (H ℓ ω)
          (hrecℓ ℓ (Finset.mem_Ico.mpr ⟨hℓ'.1, hℓN⟩)).2 z hz
        have hthr : 0 < rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ))) :=
          mul_pos hs (mul_pos (hCn _) (Real.exp_pos _))
        have hratio := s08_charge_ratio hξ.le hCch0.le (hbq0 (N - ℓ))
          (by unfold chainTubeConstant; linarith) hthr (Nat.cast_nonneg Rin) hRρ
          (H ℓ ω) ℓ z hosc
        have hcoef := s08_coef_nonterminal (d := d) ℓ hCch0.le hKq.le hs (hCn (N - ℓ))
          (ε := ε) (ξ := ξ) (δ := δ) (hbq (N - ℓ)) (recordRatio_monotone Am Cn (Nat.sub_le N ℓ))
          (recordRatio_pos Am Cn _).le
        have hLf0 : 0 ≤ Lf ℓ z := by
          simp only [Lf, s08L, thr, Gf, hℓN, if_true]; positivity
        refine s08_upper_le (coef := Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * bq (N - ℓ) /
          (rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ)))) * Real.exp (ξ * (δ * ℓ)))
          (by positivity) hLf0 ?_ ?_
        · simpa only [Uf, Lf, Gf, bℓ, thr, hℓN, if_true] using hratio
        · rw [hKc]
          convert hcoef using 1
      · have hℓeq : ℓ = N := by omega
        subst hℓeq
        have hosc := s08_osc_cube hRρ hr₁0 hRw ((hsm ℓ (by omega)).1) (X ℓ ω) hoscX z hz
        have hthr : 0 < (Rin : ℝ) * rscale ℓ := by positivity
        have hratio := s08_charge_ratio hξ.le hCch0.le zero_le_one
          (by unfold chainTubeConstant; linarith) hthr (Nat.cast_nonneg Rin) hRρ
          (X ℓ ω) ℓ z hosc
        have hcoef := s08_coef_terminal (d := d) ℓ (ξ := ξ) (δ := δ) hCch0.le hKq.le hs hRin1 hRN
          hε.le
        have hLf0 : 0 ≤ Lf ℓ z := by
          simp only [Lf, s08L, thr, Gf, lt_irrefl, if_false]; positivity
        refine s08_upper_le (coef := Cch * (1 + (ℓ : ℝ)) ^ (2 * d) * rscale ℓ * 1 /
          ((Rin : ℝ) * rscale ℓ) * Real.exp (ξ * (δ * ℓ))) (by positivity) hLf0 ?_ ?_
        · simpa only [Uf, Lf, Gf, bℓ, thr, lt_irrefl, if_false] using hratio
        · rw [hKc]
          convert hcoef using 1
    · simp only [U, hz, if_false]
      exact bot_le
  -- completed shell crossings are charged at least `l`
  have hlower : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ z (Parm : ℝ → Space d) s t, 0 ≤ s → s < t → t ≤ 1 →
      Parm s ∈ cbox (latPt (rscale ℓ) z) (Rin * rscale ℓ) \
        obox (latPt (rscale ℓ) z) (Rin * rscale ℓ) →
      Parm t ∈ cbox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ) \
        obox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ) →
      l ℓ z ≤ D.len Parm s t := by
    intro ℓ hℓ z Parm s t _ hst _ hs ht
    have hℓ' := Finset.mem_Icc.mp hℓ
    by_cases hz : z ∈ s08Cells (d := d) r₁ ℓ
    · simp only [l, hz, if_true]
      by_cases hℓN : ℓ < N
      · have hrec1 := (hrecℓ ℓ (Finset.mem_Ico.mpr ⟨hℓ'.1, hℓN⟩)).1
        have hzW : z ∈ s08Cells (d := d) Rw ℓ := s08Cells_mono (by linarith) ℓ hz
        have hthr := (mem_iInter.mp hrec1 hℓN.le) z hzW
        have hsplit : ∀ w, X N ω w = mollify ρ (dyadicScale N)
            (HigherDimLQGMetric.ofCont (H ℓ ω)) w + F (natCutoffs ℓ N hℓN.le) ω w :=
          regularSplitEvent_split hsrc.1 ℓ N hℓN.le
        have := s08_lower_nonterminal ρ hRρ hρ D hξ.le hℓN.le (X N ω)
          (F (natCutoffs ℓ N hℓN.le) ω) (H ℓ ω) hsplit hDlow hRin z hthr hst.le hs.1 ht.2
        simpa only [Lf, Gf, thr, hℓN, if_true] using this
      · have hℓeq : ℓ = N := by omega
        subst hℓeq
        have := s08_lower_terminal (by omega) hRρ D hξ.le (X ℓ ω) hDlow hRin ℓ z hst.le hs.1 ht.2
        simpa only [Lf, Gf, thr, lt_irrefl, if_false] using this
    · simp only [l, hz, if_false]
      exact bot_le
  -- every arm
  intro Parm hcurve hlen hcont hband hstart hend
  set V₂O : Set (Space d) := V₂ ∩ s08Orthant clipped sg with hV₂O
  have hPV : MapsTo Parm (Icc 0 1) V₂O := fun t ht =>
    ⟨cbox_subset_s08Band hη (hband ht).1 (fun i => by simp), (hband ht).2⟩
  obtain ⟨i, hi⟩ := hend
  set σ : ℝ := if 0 ≤ Parm 1 i then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 ≤ Parm 1 i
    · left; simp [hσdef, h]
    · right; simp [hσdef, h]
  have hσ1 : σ * Parm 1 i = |Parm 1 i| := by
    by_cases h : 0 ≤ Parm 1 i
    · simp [hσdef, h, abs_of_nonneg h]
    · simp [hσdef, h, abs_of_neg (not_le.mp h)]
  have hσ0 : σ * Parm 0 i ≤ r₀ := by
    have h0 := hstart i
    by_cases h : 0 ≤ Parm 1 i
    · simp only [hσdef, h, if_true, one_mul]; exact (le_abs_self _).trans h0
    · simp only [hσdef, h, if_false, neg_one_mul]; exact (neg_le_abs _).trans h0
  have hab : r₀ + τ < r₁ - τ := by rw [hτ]; linarith
  have hγ : 0 < τ / 2 := by linarith
  have hst' : σ * (Parm 0).ofLp i < r₀ + τ - τ / 2 := by
    change σ * Parm 0 i < _; linarith
  have hen' : r₁ - τ + τ / 2 < σ * (Parm 1).ofLp i := by
    change _ < σ * Parm 1 i; rw [hσ1]; linarith
  -- the cell budget of an arm point is the sum of its cell charges
  have hsumpt : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      ENNReal.ofReal (s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
        (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N (Parm s)) =
        ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) := by
    intro s hs
    have hxB : Parm s ∈ s08TestBand (d := d) r₀ r₁ := (hband hs).1
    have hcells : ∀ ℓ, armCellIndex ℓ (Parm s) ∈ s08Cells (d := d) r₁ ℓ :=
      fun ℓ => armCellIndex_mem_s08Cells ℓ hxB.1
    have hnn : ∀ j ∈ Finset.Ico (m + 1) N, 0 ≤ s08U ξ Cch (H j ω) (bq (N - j))
        (chainTubeConstant Rρ) j (armCellIndex j (Parm s)) := by
      intro j _; unfold s08U; have := rscale_pos j; have := hbq0 (N - j); positivity
    have hT0 : 0 ≤ s08U ξ Cch (X N ω) 1 (chainTubeConstant Rρ) N (armCellIndex N (Parm s)) := by
      unfold s08U; have := rscale_pos N; positivity
    rw [sum_Icc_eq_Ico_add _ (by omega : m + 1 ≤ N)]
    unfold s08CellBudget
    rw [ENNReal.ofReal_add (Finset.sum_nonneg hnn) hT0, ENNReal.ofReal_sum_of_nonneg hnn]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hjN : j < N := (Finset.mem_Ico.mp hj).2
      simp only [U, hcells j, if_true, Uf, Gf, bℓ, hjN, if_true, hAch]
    · simp only [U, hcells N, if_true, Uf, Gf, bℓ, lt_irrefl, if_false, hAch]
  have hmult : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ (Fs : Finset (Fin d → ℤ)) (y : Space d),
      (∑ z ∈ Fs, (cbox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ)).indicator
        (fun _ => (1 : ℝ≥0∞)) y) ≤ (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ≥0∞) := by
    intro ℓ _ Fs y
    have := cornerCube_mult_le (rscale ℓ) (rscale_pos ℓ) (2 * Rin) Fs y
    have hc : ((2 * Rin : ℕ) : ℝ) * rscale ℓ = 2 * Rin * rscale ℓ := by push_cast; ring
    rwa [hc] at this
  obtain ⟨s, hs, -, hmain⟩ := hrel D V₂O Parm hcurve hlen hcont hPV i hσ
    hab hγ hst' hen' (m + 1) N (fun ℓ z => latPt (rscale ℓ) z) (fun ℓ => Rin * rscale ℓ)
    (fun ℓ => 2 * Rin * rscale ℓ)
    (fun ℓ _ z x hx => by
      have hxz := (mem_armDyadicCell_iff ℓ x z).mp hx
      have hc := mem_cbox_cellCorner ℓ x
      rw [hxz] at hc
      intro j
      have h1 := rscale_pos ℓ
      exact (hc j).trans (by nlinarith))
    (fun ℓ _ => by
      have h1 := rscale_pos ℓ
      have h2 : (0 : ℝ) < Rin := by exact_mod_cast hRin
      nlinarith [mul_pos h2 h1])
    (fun ℓ hℓ => by
      have hsℓ := (hsm ℓ (by have := (Finset.mem_Icc.mp hℓ).1; omega)).2
      have := s08_shell_small hRρ (hsℓ.trans (le_of_eq (by rw [hτ]; ring))) hτ0
      linarith)
    U l Kc (recordRatio Am Cn N) CJ (fun _ => (2 * (2 * Rin) + 3) ^ d) hKc0.le
    (recordRatio_pos _ _ _).le hCJ0
    (fun ℓ hℓ z s t h0 h1 h2 hs ht _ => hlower ℓ hℓ z Parm s t h0 h1 h2 hs ht) hmult
    (fun ℓ _ => by simp [hCJ]) hupper
  refine ⟨s, hs, ?_⟩
  rw [hsumpt s hs]
  refine hmain.trans ?_
  have hw : (r₁ - τ) - (r₀ + τ) = 2 * τ := by rw [hτ]; ring
  rw [hw]
  have h2τ : 0 < 2 * τ := by linarith
  have hR0 := (recordRatio_pos Am Cn N).le
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos h2τ, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hexp : Real.exp (-(c * Real.log 2) * ((m + 1 : ℕ) : ℝ)) ≤
      Real.exp (-(c * Real.log 2) * (m : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ c * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    push_cast
    nlinarith
  have hinv : 0 < (2 * τ)⁻¹ := inv_pos.mpr h2τ
  calc C₀ * Kc * CJ * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * ((m + 1 : ℕ) : ℝ)) *
        (2 * τ)⁻¹
      ≤ C₀ * Kc * (CJ + 1) * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * (m : ℝ)) *
        (2 * τ)⁻¹ := by
        gcongr
        linarith
    _ = C₀ * Kc * (CJ + 1) / (2 * τ) * recordRatio Am Cn N *
        Real.exp (-(c * Real.log 2) * (m : ℝ)) := by
        field_simp


/-- A rational point of the open orthant within `s₀` (coordinatewise) of any orthant point. -/
theorem exists_rat_near_orth {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) {x : Space d} (hx : x ∈ s08Orthant clipped sg) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : ∃ y ∈ range HigherDimLFPP.ratPt, y ∈ s08OrthantInt clipped sg ∧
      ∀ i, |y i - x i| < s₀ := by
  let e : Space d := WithLp.toLp 2 (fun i => if i ∈ clipped then (sg i : ℝ) else 0)
  have he1 : ∀ i, |e i| ≤ 1 := by
    intro i
    simp only [e, PiLp.toLp_apply]
    split_ifs with hi
    · rcases hsg i hi with h | h <;> rw [h] <;> norm_num
    · simp
  set O : Set (Space d) := {y | ∀ i, |y i - x i| < s₀} ∩ s08OrthantInt clipped sg with hOdef
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_s08OrthantInt clipped sg)
    have : {y : Space d | ∀ i, |y i - x i| < s₀} =
        ⋂ i, (fun y : Space d => y i) ⁻¹' {t | |t - x i| < s₀} := by ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt (by fun_prop) continuous_const).preimage
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  have hOne : O.Nonempty := by
    refine ⟨x + (s₀ / 2) • e, fun i => ?_, fun i hi => ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos (by linarith)]
      have := he1 i
      nlinarith
    · have hxi := hx i hi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.toLp_apply, hi, if_true]
      have hsq1 : (sg i : ℝ) * (sg i : ℝ) = 1 := by
        rcases hsg i hi with h | h <;> rw [h] <;> norm_num
      nlinarith
  obtain ⟨y, hyQ, hyO⟩ := HigherDimLFPP.dense_range_ratPt.exists_mem_open hO hOne
  exact ⟨y, hyQ, hyO.2, hyO.1⟩

set_option maxHeartbeats 1600000 in
/-- **SV-08.13 in a clipped orthant: polygonal attachment of a valid good core.** Every crossing arm
has a point `P s` and an exact polygonal attachment from it to the valid core `A`, inside
`band ∩ orthant`, of mass at most `3 C_rel R_N 2^{-cm} len_{D_N}(P)`: a short straight segment into
the open orthant, then a polygonal near-minimizer of the validity test's chain. -/
theorem s08_orth_poly_attach (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda (Rρ + 32) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d (Rρ + 32) Rin) Cn
        Rin Rw N m →
      ∀ A : PolygonalTrace (Space d), s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A →
      ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        ∃ Q : PolygonalTrace (Space d), ∃ s ∈ Icc (0 : ℝ) 1,
          Q.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧ S08Attaches A Q (Parm s) ∧
          Q.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
            ENNReal.ofReal (3 * Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
              D.len Parm 0 1 := by
  have hRρ32 : 0 ≤ Rρ + 32 := by linarith
  have hρ32 : tsupport ρ.1 ⊆ Metric.closedBall 0 (Rρ + 32) :=
    hρ.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hbq0 : ∀ k, 0 ≤ pointQuantile P (fun k => X k) ξ q k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  obtain ⟨Crel, c, hC, hc, h⟩ := s08_orth_branch_point hd P ρ H X F hX hξ hq0 hq1 hRρ32 hρ32
    Am Cn hCn hp hmom74 hr₀ hr hη hηr hRw Rin hRin hε hδ hθ clipped sg
  refine ⟨Crel, c, hC, hc, fun N m ω hm2 hmN hsmall hω A hA D hDlow Parm hcurve hlen hcont
    hband hstart hend => ?_⟩
  obtain ⟨s, hs, hbud⟩ := h N m ω hm2 hmN hsmall hω D hDlow Parm hcurve hlen hcont hband
    hstart hend
  obtain ⟨-, hAV, -, -, hAchain⟩ := hA
  set x := Parm s with hxdef
  have hxB : x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg := hband hs
  set V₂ : Set (Space d) := s08Band (r₀ - η) (r₁ + η) with hV₂
  set bx := s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
    (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 32)) m N x with hbx
  have hbpos : 0 < bx := by
    rw [hbx]
    unfold s08CellBudget
    have h1 : 0 ≤ ∑ j ∈ Finset.Ico (m + 1) N, s08U ξ (orthChainConstant d) (H j ω)
        (pointQuantile P (fun k => X k) ξ q (N - j)) (chainTubeConstant (Rρ + 32)) j
        (armCellIndex j x) :=
      Finset.sum_nonneg fun j _ => by
        unfold s08U; have := rscale_pos j; have := hbq0 (N - j)
        have := orthChainConstant_pos d; positivity
    have h2 : 0 < s08U ξ (orthChainConstant d) (X N ω) 1 (chainTubeConstant (Rρ + 32)) N
        (armCellIndex N x) := by
      unfold s08U; have := rscale_pos N; have := orthChainConstant_pos d; positivity
    linarith
  have hK0 : 0 ≤ Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m) := by
    have := (recordRatio_pos Am Cn N).le; positivity
  by_cases hxA : x ∈ A.trace
  · refine ⟨PolygonalTrace.s08Empty, s, hs, by simp, Or.inl ⟨by simp, hxA⟩, ?_⟩
    rw [PolygonalTrace.mass, PolygonalTrace.s08_trace_empty, Measure.restrict_empty,
      lintegral_zero_measure]
    exact bot_le
  -- the step into the open orthant
  set M : ℝ := sSup ((X N ω) '' cbox x 1) with hM
  have hfM : ∀ z ∈ cbox x 1, X N ω z ≤ M := fun z hz =>
    le_csSup ((isCompact_cbox x 1).image (X N ω).continuous).bddAbove (mem_image_of_mem _ hz)
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set s₀ : ℝ := min (min (1 / 2) (η / 8)) (min (rscale N)
    (bx / (Real.exp (ξ * M) * (Real.sqrt d + 1)))) with hs₀def
  have hs₀ : 0 < s₀ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (rscale_pos N) (by positivity))
  have hs₀1 : s₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hs₀η : s₀ ≤ η / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₀N : s₀ ≤ rscale N := (min_le_right _ _).trans (min_le_left _ _)
  have hs₀b : s₀ ≤ bx / (Real.exp (ξ * M) * (Real.sqrt d + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨y, hyQ, hyI, hyx⟩ := exists_rat_near_orth hsg hxB.2 hs₀
  have hyc : y ∈ cbox x s₀ := fun i => (hyx i).le
  have hyO : y ∈ s08Orthant clipped sg := s08OrthantInt_subset _ _ hyI
  have hcV : cbox x s₀ ⊆ V₂ := cbox_subset_s08Band (by linarith) hxB.1
  have hyV : y ∈ V₂ := hcV hyc
  obtain ⟨k, hk, hkI, hkb⟩ := hAchain y hyQ ⟨⟨x, hxB, fun i => (hyc i).trans hs₀η⟩, hyI⟩
  have hby : s08CellBudget ξ (orthChainConstant d) (fun j => H j ω) (X N ω)
      (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant (Rρ + 29)) m N y ≤ bx := by
    have := s08CellBudget_le_of_near hξ.le (orthChainConstant_pos d).le (fun j => H j ω)
      (X N ω) (pointQuantile P (fun k => X k) ξ q) hbq0 (A := chainTubeConstant (Rρ + 29))
      (by unfold chainTubeConstant; linarith) (m := m) (N := N) (x := x) (y := y)
      (fun i => (hyc i).trans hs₀N)
    rwa [show chainTubeConstant (Rρ + 29) + 3 = chainTubeConstant (Rρ + 32) by
      unfold chainTubeConstant; ring] at this
  set v := latPt (rscale m) k with hv
  have hvV : v ∈ V₂ := (hAV hk).1
  have hvI : v ∈ s08OrthantInt clipped sg := hkI
  -- the straight segment `x → y`
  have hsegO : segment ℝ x y ⊆ cbox x s₀ ∩ s08Orthant clipped sg :=
    ((cmp_convex_cbox x s₀).inter (convex_s08Orthant clipped sg)).segment_subset
      ⟨fun i => by simp only [sub_self, abs_zero]; exact hs₀.le, hxB.2⟩ ⟨hyc, hyO⟩
  have hQ₀V : (segmentTrace x y).trace ⊆ V₂ ∩ s08Orthant clipped sg := fun z hz =>
    ⟨hcV (hsegO (segmentTrace_trace_subset x y hz)).1, (hsegO (segmentTrace_trace_subset x y hz)).2⟩
  have hQ₀m : (segmentTrace x y).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
      ENNReal.ofReal bx := by
    refine (segmentTrace_mass_le_exp (X N ω) x y (M := ξ * M) fun z hz =>
      mul_le_mul_of_nonneg_left (hfM z fun i => ((hsegO hz).1 i).trans (by linarith)) hξ.le).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hn := norm_sub_le_of_forall_abs_le (x := y) (y := x) (s := s₀) fun i => hyc i
    have he := Real.exp_pos (ξ * M)
    have : Real.exp (ξ * M) * (Real.sqrt d * s₀) ≤ bx := by
      have := mul_le_mul_of_nonneg_left hs₀b (by positivity :
        (0 : ℝ) ≤ Real.exp (ξ * M) * (Real.sqrt d + 1))
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    calc Real.exp (ξ * M) * ‖y - x‖ ≤ Real.exp (ξ * M) * (Real.sqrt d * s₀) :=
          mul_le_mul_of_nonneg_left hn he.le
      _ ≤ bx := this
  have hsegtr : x ≠ y → (segmentTrace x y).trace = segment ℝ x y := fun hne => by
    unfold segmentTrace; rw [dif_neg hne, PolygonalTrace.trace_single]
  -- the polygonal near-minimizer `y → v` in the open set `band ∩ open orthant`
  have hVIo : IsOpen (V₂ ∩ s08OrthantInt clipped sg) :=
    (isOpen_s08Band _ _).inter (isOpen_s08OrthantInt _ _)
  obtain ⟨Q₁, hQ₁V, hQ₁m, hQ₁c⟩ : ∃ Q₁ : PolygonalTrace (Space d),
      Q₁.trace ⊆ V₂ ∩ s08OrthantInt clipped sg ∧
      Q₁.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤ ENNReal.ofReal (2 * bx) ∧
      ((y = v ∧ Q₁.trace = ∅) ∨ (IsConnected Q₁.trace ∧ y ∈ Q₁.trace ∧ v ∈ Q₁.trace)) := by
    by_cases hyv : y = v
    · refine ⟨PolygonalTrace.s08Empty, by simp, ?_, Or.inl ⟨hyv, by simp⟩⟩
      rw [PolygonalTrace.mass, PolygonalTrace.s08_trace_empty, Measure.restrict_empty,
        lintegral_zero_measure]
      exact bot_le
    · have hw : weightedDistanceIn ξ (X N ω) (V₂ ∩ s08OrthantInt clipped sg) y v ≤
          ENNReal.ofReal bx := hkb.trans (ENNReal.ofReal_le_ofReal hby)
      have hj : HigherDimLFPP.PcwJoined (V₂ ∩ s08OrthantInt clipped sg) y v := by
        by_contra hnj
        rw [weightedDistanceIn_eq_top ξ _ hnj] at hw
        exact ENNReal.ofReal_ne_top (top_le_iff.mp hw)
      rw [weightedDistanceIn_eq_ofReal ξ (X N ω).continuous hj] at hw
      have hlt : lfppDistOn ξ (X N ω) (V₂ ∩ s08OrthantInt clipped sg) y v < 2 * bx := by
        have := (ENNReal.ofReal_le_ofReal_iff hbpos.le).mp hw
        linarith
      obtain ⟨Q₁, hQV, hQc, hyQ, hvQ, hQm⟩ := exists_polygonal_realization hVIo hyv hj hlt
      exact ⟨Q₁, hQV, hQm, Or.inr ⟨hQc, hyQ, hvQ⟩⟩
  -- the attachment
  refine ⟨(segmentTrace x y).append Q₁, s, hs, ?_, ?_, ?_⟩
  · rw [PolygonalTrace.trace_append]
    exact union_subset hQ₀V fun z hz => ⟨(hQ₁V hz).1, s08OrthantInt_subset _ _ (hQ₁V hz).2⟩
  · right
    rw [PolygonalTrace.trace_append]
    by_cases hxy : x = y
    · -- then `y ≠ v` and the polygon carries everything
      rcases hQ₁c with ⟨hyv, -⟩ | ⟨hc, hyQ, hvQ⟩
      · exact absurd (show x ∈ A.trace by rw [hxy, hyv]; exact hk) hxA
      · have h0 : (segmentTrace x y).trace = ∅ := by
          unfold segmentTrace; rw [dif_pos hxy]; simp
        rw [h0, empty_union]
        exact ⟨hc, show x ∈ Q₁.trace by rw [hxy]; exact hyQ, v, hvQ, hk⟩
    · rw [hsegtr hxy]
      rcases hQ₁c with ⟨hyv, h0⟩ | ⟨hc, hyQ, hvQ⟩
      · rw [h0, union_empty]
        exact ⟨(convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩,
          left_mem_segment ℝ _ _, y, right_mem_segment ℝ _ _, hyv ▸ hk⟩
      · exact ⟨IsConnected.union ⟨y, right_mem_segment ℝ _ _, hyQ⟩
          ((convex_segment x y).isConnected ⟨_, left_mem_segment ℝ _ _⟩) hc,
          Or.inl (left_mem_segment ℝ _ _), v, Or.inr hvQ, hk⟩
  · calc ((segmentTrace x y).append Q₁).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z)))
        ≤ (segmentTrace x y).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) +
            Q₁.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) :=
          PolygonalTrace.mass_append_le _ _ _
      _ ≤ ENNReal.ofReal bx + ENNReal.ofReal (2 * bx) := add_le_add hQ₀m hQ₁m
      _ = 3 * ENNReal.ofReal bx := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]; ring
      _ ≤ 3 * (ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
            D.len Parm 0 1) := mul_le_mul' le_rfl hbud
      _ = _ := by
          rw [show 3 * Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m) =
            3 * (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) by ring,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
          ring


/-- **SV-08.13 in a clipped orthant: segment attachment to the clipped fallback lattice.** -/
theorem s08_orth_fallback_poly_attach (hd : 3 ≤ d) {clipped : Finset (Fin d)} {sg : Fin d → ℤ}
    (hsg : IsSignVec clipped sg) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (N L : ℕ) (φ : C(Space d, ℝ)) :
    ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        ∃ Q : PolygonalTrace (Space d),
          Q.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
          S08Attaches (orthFbLattice clipped sg r₀ r₁ η (armFallbackDepth N L J₀ b ξ
            (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η))))) Q (Parm 0) ∧
          Q.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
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
  intro D hDlow Parm hcurve hband hstart hend
  have hp : Parm 0 ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg :=
    hband ⟨le_rfl, zero_le_one⟩
  obtain ⟨v, hvG, hseg⟩ := hnear (Parm 0) hp
  have hvC : v ∈ cbox (Parm 0) ((1 + 1 / 2) * h) := hseg (right_mem_segment ℝ _ _)
  have hsegO : segment ℝ (Parm 0) v ⊆ s08Orthant clipped sg :=
    (convex_s08Orthant clipped sg).segment_subset hp.2 (hsub hvG).2
  have hCV : cbox (Parm 0) ((1 + 1 / 2) * h) ⊆ s08Band (r₀ - η) (r₁ + η) :=
    cbox_subset_s08Band (by linarith [hhJ₀.trans hJ₀η]) hp.1
  have hCΩ : cbox (Parm 0) ((1 + 1 / 2) * h) ⊆ Ω₀ := fun y hy i => by
    have h1 := hy i
    have h2 := hp.1.1 i
    simp only [PiLp.zero_apply, sub_zero]
    have := abs_sub_abs_le_abs_sub (y i) (Parm 0 i)
    linarith [hhJ₀.trans hJ₀η]
  have hQV : (segmentTrace (Parm 0) v).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg :=
    fun z hz => ⟨hCV (hseg (segmentTrace_trace_subset _ _ hz)), hsegO (segmentTrace_trace_subset _ _ hz)⟩
  have hatt : S08Attaches (fbLattice (0 : Space d) hh (orthLower clipped sg (fbOuterIdx r₁ η h : ℤ))
      (orthUpper clipped sg (fbOuterIdx r₁ η h : ℤ)) (fbInnerIdx r₀ η h))
      (segmentTrace (Parm 0) v) (Parm 0) := by
    by_cases hpv : Parm 0 = v
    · left
      refine ⟨?_, hpv ▸ hvG⟩
      unfold segmentTrace
      rw [dif_pos hpv]
      simp
    · right
      have htr : (segmentTrace (Parm 0) v).trace = segment ℝ (Parm 0) v := by
        unfold segmentTrace
        rw [dif_neg hpv, PolygonalTrace.trace_single]
      rw [htr]
      exact ⟨(convex_segment _ _).isConnected ⟨_, left_mem_segment ℝ _ _⟩,
        left_mem_segment ℝ _ _, v, right_mem_segment ℝ _ _, hvG⟩
  refine ⟨segmentTrace (Parm 0) v, hQV, hatt, ?_⟩
  have hcost : (segmentTrace (Parm 0) v).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
      ENNReal.ofReal (Real.sqrt d * (3 / 2) * h * Real.exp (ξ * S)) := by
    refine (segmentTrace_mass_le_exp φ (Parm 0) v (M := ξ * S)
      (fun z hz => mul_le_mul_of_nonneg_left (hle_S z (hCΩ (hseg hz))) hξ.le)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h5 : ‖v - Parm 0‖ ≤ Real.sqrt d * ((1 + 1 / 2) * h) :=
      HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hvC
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

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.2 in a clipped orthant with the SV-08.12 clauses.** As `proposition_8_2_orthant`,
and the core is a countably Borel graph-valued random variable which, with the budget, reads the
outcome only through the record indicators and the fields on a fixed box (or, on the regular-split
event, only through the fields). -/
theorem proposition_8_2_orthant_borel (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)} {F : CutoffPair → Ω → C(Space d, ℝ)}
    (h210 : ConvolutionDecompositionInput P ρ H X F) (hsym : ConvolutionSymmetryInput P X)
    (hX : ∀ t, Measurable (X t)) (hHm : ∀ t, Measurable (H t)) (hFm : ∀ p, Measurable (F p))
    {R_K Rρ : ℝ} (hloc : FineRestrictionInput P W F R_K Rρ) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {χ η₇ : ℝ}
    (h73 : S08EnvelopeRatiosInput (combinedEnvelope Am Cn) Cn χ η₇)
    {p : ℝ} (hp : 0 < p)
    (h74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    (h55 : S08InverseCrossingTailInput P (fun n => X n) ξ Cn)
    (h214H : E21PolynomialOscillationInput P (fun m x ω => H m ω x))
    (h214X : E21PolynomialOscillationInput P (fun m x ω => X m ω x))
    (h25H : S08AbsoluteSupMomentInput P (fun m => H m))
    (h25X : S08AbsoluteSupMomentInput P (fun m => X m))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg)
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ (N : ℕ) (ω : Ω) (W : Set (Space d)), IsOpen W → ∀ (x y : Space d)
      (hx : x ∈ W ∩ s08Orthant clipped sg) (hy : y ∈ W ∩ s08Orthant clipped sg),
      (D N ω).internal (W ∩ s08Orthant clipped sg) (⟨x, hx⟩, ⟨y, hy⟩) ≤
        weightedDistanceIn ξ (X N ω) (W ∩ s08Orthant clipped sg) x y)
    (hDlow : ∀ (N : ℕ) (ω : Ω) (x y : Space d),
      ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D N ω (x, y)) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (E : ℕ → ℕ → Set Ω) (core : ℕ → ℕ → Ω → PolygonalTrace (Space d))
      (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N j, MeasurableSet (E N j)) ∧ (∀ N L, CountablyBorel (core N L)) ∧
      (∀ N L ω ω', L₀ ≤ L → (∀ j, ω ∈ E N j ↔ ω' ∈ E N j) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), X N ω z = X N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), H t ω z = H t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ (N L : ℕ) (ω ω' : Ω), L₀ ≤ L → ω ∈ regularSplitEvent P ρ H X F →
        ω' ∈ regularSplitEvent P ρ H X F →
        (∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 33), F p ω z = F p ω' z) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 33), X N ω z = X N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 33), H t ω z = H t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧
        (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope Am Cn N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ (core N L ω).trace,
          y ∈ cbox x (η / 2)) ∧
        (∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, (D N ω).IsCurve (Parms j) 0 1 ∧
            (D N ω).len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) ∧
            (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ (core N L ω).trace ⊆ net.trace ∧
            net.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
            (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
            net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
              ENNReal.ofReal (3 * C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, (D N ω).len (Parms j) 0 1 + ENNReal.ofReal (combinedEnvelope Am Cn N) * Y N L ω) ∧
        (∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) →
          MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
              (D N ω).len Parm 0 1) ∧
        ∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, (D N ω).IsCurve (Parms j) 0 1 ∧
            0 < (D N ω).len (Parms j) 0 1 ∧ (D N ω).len (Parms j) 0 1 ≠ ⊤ ∧
            ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) ∧
            (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ (Q : Fin k → ℝ → Space d) (a b : Fin k → ℝ),
            (∀ j, (D N ω).IsCurve (Q j) (a j) (b j) ∧
              MapsTo (Q j) (Icc (a j) (b j)) (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg) ∧
              (∃ s ∈ Icc (0 : ℝ) 1, Q j (a j) = Parms j s) ∧ Q j (b j) ∈ (core N L ω).trace) ∧
            ∑ j, (D N ω).len (Q j) (a j) (b j) ≤
              2 * ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, (D N ω).len (Parms j) 0 1 := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- fixed parameters
  set ε : ℝ := min 1 (Real.log 2 / 4) with hεdef
  set δ : ℝ := Real.log 2 / (4 * ξ) with hδdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hδ0 : 0 < δ := by positivity
  have hθ : ε + ξ * δ < Real.log 2 := by
    have h1 : ε ≤ Real.log 2 / 4 := min_le_right _ _
    have h2 : ξ * δ = Real.log 2 / 4 := by rw [hδdef]; field_simp
    linarith
  set Aosc := s08OscConst d (Rρ + 32) 1 with hAosc
  have hAosc0 : 0 < Aosc := by
    rw [hAosc]; unfold s08OscConst chainTubeConstant
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    push_cast
    have : (0 : ℝ) ≤ Rρ := hRρ
    positivity
  have hRw0 : (0 : ℝ) < r₁ + 2 * η := by linarith
  -- the records' tail and measurability, at a quantile level `q`
  obtain ⟨q₀, hq₀, hq₀1, htailq⟩ := s08Success_tail hd P hW h210 hsym hX hloc 0 (r₁ + η + 1) ξ Cn
    hCn h55 h214H h214X 1 one_pos hRw0 hε0 hε1 hδ0 hAosc0 hFm
  set q := (q₀ + 1) / 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hqq : q₀ < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  obtain ⟨Ct, ct, Lt, hCt, hct, htail⟩ := htailq q hqq hq1
  -- the record-outcome theorem
  obtain ⟨Crel, cg, hCrel, hcg, good, hgB, -, hgL, hgood⟩ := s08_orth_borel_good_branch hd P ρ H
    X F hX hHm hξ hq0 hq1 hRρ hρ Am Cn hCn hp h74 hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos
    hε0 hδ0 hθ hsg
  obtain ⟨Crel₂, c₂, hCrel₂, hc₂, hgpoly⟩ := s08_orth_poly_attach hd P ρ H X F hX hξ hq0 hq1 hRρ
    hρ Am Cn hCn hp h74 hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos hε0 hδ0 hθ hsg
  -- smallness of the good depths and the fallback mesh
  have hΛ0 : 0 ≤ s08Lambda (Rρ + 32) 1 := by
    unfold s08Lambda chainTubeConstant; push_cast; linarith
  have hΛmono : ∀ m : ℕ, s08Lambda (Rρ + 29) 1 * (1 + (m : ℝ)) ^ 2 * rscale m ≤
      s08Lambda (Rρ + 32) 1 * (1 + (m : ℝ)) ^ 2 * rscale m := by
    intro m
    have : s08Lambda (Rρ + 29) 1 ≤ s08Lambda (Rρ + 32) 1 := by
      unfold s08Lambda chainTubeConstant; linarith
    have := rscale_pos m
    have : 0 ≤ (1 + (m : ℝ)) ^ 2 * rscale m := by positivity
    nlinarith
  obtain ⟨Ls, hLs2, hLs⟩ := exists_small_depth hΛ0
    (lt_min (by positivity : (0 : ℝ) < η / 4) (by linarith : (0 : ℝ) < (r₁ - r₀) / 64))
  obtain ⟨J₀, hJ₀⟩ := exists_rscale_le (lt_min (by positivity : (0 : ℝ) < η / 4)
    (by positivity : (0 : ℝ) < r₀ / 4))
  have hJ₀η : rscale J₀ ≤ η / 4 := hJ₀.trans (min_le_left _ _)
  have hJ₀r : rscale J₀ ≤ r₀ / 4 := hJ₀.trans (min_le_right _ _)
  -- envelopes
  set B := combinedEnvelope Am Cn with hBdef
  have hB : ∀ n, 0 < B n := fun n => combinedEnvelope_pos hCn n
  obtain ⟨K73, hK73, h73'⟩ := h73 1 one_pos
  obtain ⟨Kq0, hKq0, hquant⟩ := pointQuantile_le_envelope hd P (fun k => X k) (fun k => hX k) hp
    hB h74
  set Kq : ℝ := Kq0 ^ (1 / p) * (1 - q) ^ (-1 / p) with hKqdef
  have hKq : 0 < Kq := mul_pos (Real.rpow_pos_of_pos hKq0 _) (Real.rpow_pos_of_pos (by linarith) _)
  have hbq0 : ∀ n, 0 ≤ pointQuantile P (fun k => X k) ξ q n := fun n =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 n).le
  obtain ⟨Ag, hAg, hgm⟩ := orth_mass_normalize d B hB hK73 (fun N m hmN => (h73' N m hmN).2.2)
    hKq.le (pointQuantile P (fun k => X k) ξ q) (fun n => hquant q hq0 hq1 n) hbq0
    (R := r₁ + η / 2) (by linarith) hξ.le
  obtain ⟨Kb, κb, hKb, hκb, hBinv⟩ := envelope_inv_le_exp h73 hB
  have hTfb : IsCompact (cbox (0 : Space d) (r₁ + η)) := isCompact_cbox _ _
  have hTfbne : (cbox (0 : Space d) (r₁ + η)).Nonempty := ⟨0, fun i => by simp; linarith⟩
  have hTfbfit : cbox (0 : Space d) (r₁ + η) ⊆ HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η) :=
    fun x hx => hx
  obtain ⟨A₀, hA₀, hfbenv⟩ := fallback_budget_le_envelope (by omega : 1 ≤ d)
    (Cf := s08FallbackCf d r₁ η) (b := 1)
    (by unfold s08FallbackCf; have : 0 ≤ 2 * r₁ + η + 3 := by linarith
        positivity) zero_le_one
    hξ.le hB hKb hκb hBinv J₀ hTfb hTfbne hTfbfit
  let Gfb : ℕ → ℕ → Ω → ℝ≥0∞ := fun N L ω => ENNReal.ofReal (Real.exp (A₀ * ((N : ℝ) + L + 1) +
    ξ * (2 * (d : ℝ) - 1) * ConformalDimension.Field.supAbs
      (HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η)) (X N ω)))
  have hGfbm : ∀ N L, Measurable (Gfb N L) := fun N L => by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.exp
    apply measurable_const.add
    apply Measurable.const_mul
    exact (ConformalDimension.Field.measurable_supAbs
      (HigherDimLFPP.Osc.isCompact_box (0 : Space d) (r₁ + η))).comp (hX N)
  have hTg : IsCompact (cbox (0 : Space d) (r₁ + η + Rρ)) := isCompact_cbox _ _
  have hTgne : (cbox (0 : Space d) (r₁ + η + Rρ)).Nonempty := ⟨0, fun i => by simp; linarith⟩
  let Z : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    armGoodDepthEnvelope Ag ξ (cbox (0 : Space d) (r₁ + η + Rρ)) (fun m => H m) m ω
  have hZm : ∀ m, Measurable (Z m) := fun m =>
    measurable_armGoodDepthEnvelope Ag ξ hTg (fun m => H m) (fun m => hHm m) m
  -- the first successful depth
  set L₀ := max (max Lt Ls) 1 with hL₀
  let E : ℕ → ℕ → Set Ω := fun N j => if L₀ ≤ j ∧ j < N then
    s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1 (r₁ + 2 * η) N j else ∅
  have hEm : ∀ N j, MeasurableSet (E N j) := by
    intro N j
    by_cases h : L₀ ≤ j ∧ j < N
    · simp only [E, h, and_self, if_true]
      exact (htail N j ((le_max_left _ _).trans ((le_max_left _ _).trans h.1)) h.2).1
    · simp only [E, h, if_false]; exact MeasurableSet.empty
  let M : ℕ → ℕ → Ω → ℕ := fun N L => firstGoodDepth L (N - 1) (E N)
  have hMm : ∀ N L, Measurable (M N L) := fun N L => measurable_firstGoodDepth L (N - 1) (hEm N)
  let Y : ℕ → ℕ → Ω → ℝ≥0∞ := fun N L => commonCoreBudget (N - 1) L (M N L) Z (Gfb N L)
  have hYm : ∀ N L, Measurable (Y N L) := by
    intro N L
    by_cases hNL : N - 1 < L
    · have : Y N L = Gfb N L := funext fun ω => by simp [Y, commonCoreBudget, hNL]
      rw [this]; exact hGfbm N L
    · have : Y N L = fun ω => if M N L ω ≤ N - 1 then Z (M N L ω) ω else Gfb N L ω :=
        funext fun ω => by simp [Y, commonCoreBudget, hNL]
      rw [this]
      exact Measurable.ite (measurableSet_le (hMm N L) measurable_const)
        (measurable_eval_index hZm (hMm N L)) (hGfbm N L)
  -- the canonical fallback core and the assembled core
  let Jf : ℕ → ℕ → Ω → ℕ := fun N L ω => armFallbackDepth N L J₀ 1 ξ
    (sSup ((X N ω) '' cbox 0 (r₁ + η))) (sInf ((X N ω) '' cbox 0 (r₁ + η)))
  have hJf : ∀ N L, Measurable (Jf N L) := by
    intro N L
    have hXe : ∀ x, Measurable fun ω => X N ω x := fun x =>
      ContinuousMap.measurable_iff_eval.1 (hX _) x
    have hS := measurable_sSup_image (isCompact_cbox (0 : Space d) (r₁ + η)) hXe
    have hI := measurable_sInf_image (isCompact_cbox (0 : Space d) (r₁ + η)) hXe
    show Measurable fun ω => N + ⌈1 * (L : ℝ) + ξ * (sSup ((X N ω) '' cbox 0 (r₁ + η)) -
      sInf ((X N ω) '' cbox 0 (r₁ + η))) / Real.log 2⌉₊ + J₀
    exact (measurable_const.add
      (measurable_const.add ((measurable_const.mul (hS.sub hI)).div_const _)).nat_ceil).add_const _
  let fbC : ℕ → ℕ → Ω → PolygonalTrace (Space d) := fun N L ω =>
    orthFbLattice clipped sg r₀ r₁ η (Jf N L ω)
  have hfbB : ∀ N L, CountablyBorel (fbC N L) := fun N L =>
    CountablyBorel.comp_nat (orthFbLattice clipped sg r₀ r₁ η) (hJf N L)
  let coreE : ℕ → ℕ → Ω → PolygonalTrace (Space d) := fun N L =>
    s08CommonCore (N - 1) L (M N L) (good N) (fbC N L)
  -- the constants
  set C := max (max Crel Crel₂) (Real.sqrt d * (3 / 2) / (r₁ - r₀)) + 1 with hCdef
  set c := min (min cg c₂) 1 with hcdef
  have hCC : Crel ≤ C := by
    have := le_max_left (max Crel Crel₂) (Real.sqrt d * (3 / 2) / (r₁ - r₀))
    have := le_max_left Crel Crel₂; linarith
  have hCC₂ : Crel₂ ≤ C := by
    have := le_max_left (max Crel Crel₂) (Real.sqrt d * (3 / 2) / (r₁ - r₀))
    have := le_max_right Crel Crel₂; linarith
  have hCCf : Real.sqrt d * (3 / 2) / (r₁ - r₀) ≤ C := by
    have := le_max_right (max Crel Crel₂) (Real.sqrt d * (3 / 2) / (r₁ - r₀)); linarith
  have hC : 0 < C := lt_of_lt_of_le hCrel hCC
  have hcc : c ≤ cg := (min_le_left _ _).trans (min_le_left _ _)
  have hcc₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := min_le_right _ _
  have hc : 0 < c := lt_min (lt_min hcg hc₂) one_pos
  have hR0 : ∀ N, 0 ≤ recordRatio Am Cn N := fun N => (recordRatio_pos Am Cn N).le
  -- the relative coefficients of the branches are at most the common one
  have hcoefR : ∀ (N L m : ℕ) (Cx cx : ℝ), L ≤ m → Cx ≤ C → c ≤ cx → 0 < cx →
      Cx * recordRatio Am Cn N * Real.exp (-(cx * Real.log 2) * m) ≤
        C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
    intro N L m Cx cx hLm hCx hcx hcx0
    have hexp : Real.exp (-(cx * Real.log 2) * m) ≤ Real.exp (-(c * Real.log 2) * L) := by
      apply Real.exp_le_exp.mpr
      have hLm' : (L : ℝ) ≤ m := by exact_mod_cast hLm
      have : c * L ≤ cx * m := mul_le_mul hcx hLm' (Nat.cast_nonneg L) hcx0.le
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCx (hR0 N)) hexp (Real.exp_pos _).le
      (mul_nonneg hC.le (hR0 N))
  have hfbcoef : ∀ (N L : ℕ), Real.sqrt d * (3 / 2) / (r₁ - r₀) * Real.exp (-(1 * L) * Real.log 2) ≤
      C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
    intro N L
    have hexp : Real.exp (-(1 * L) * Real.log 2) ≤ Real.exp (-(c * Real.log 2) * L) := by
      apply Real.exp_le_exp.mpr
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith [mul_le_mul_of_nonneg_right hc1 (mul_nonneg hL0 hlog2.le)]
    calc Real.sqrt d * (3 / 2) / (r₁ - r₀) * Real.exp (-(1 * L) * Real.log 2)
        ≤ C * 1 * Real.exp (-(c * Real.log 2) * L) := by
          rw [mul_one]; exact mul_le_mul hCCf hexp (Real.exp_pos _).le hC.le
      _ ≤ C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
          gcongr; exact one_le_recordRatio Am Cn N
  -- one core per outcome, on the good branch or the fallback branch
  have hcore : ∀ (N L : ℕ) (ω : Ω), L₀ ≤ L → ∃ G : PolygonalTrace (Space d), G = coreE N L ω ∧
      IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
        ENNReal.ofReal (B N) * Y N L ω ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg, ∃ y ∈ G.trace,
        y ∈ cbox x (η / 2)) ∧
      (∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, (D N ω).IsCurve (Parms j) 0 1 ∧
          (D N ω).len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
          MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) ∧
          (∀ i, |Parms j 0 i| ≤ r₀) ∧ (∃ i, r₁ ≤ |Parms j 1 i|)) →
        ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ G.trace ⊆ net.trace ∧
          net.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∧
          (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
          net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
            ENNReal.ofReal (3 * C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
              ∑ j, (D N ω).len (Parms j) 0 1 + ENNReal.ofReal (B N) * Y N L ω) ∧
      ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) →
        MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ G.trace} ≤
          ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
            (D N ω).len Parm 0 1 := by
    intro N L ω hL
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hRN : 1 ≤ recordRatio Am Cn N := one_le_recordRatio Am Cn N
    by_cases hgb : L ≤ N - 1 ∧ M N L ω ≤ N - 1
    · -- the good-depth branch at the first successful depth
      have hgood' := firstGoodDepth_good (j₀ := L) (n := N - 1) (E := E N) (ω := ω) hgb.2
      generalize hmdef : firstGoodDepth L (N - 1) (E N) ω = m at hgood'
      obtain ⟨hLm, hEω⟩ := hgood'
      have hmle : m ≤ N - 1 := by rw [← hmdef]; exact hgb.2
      have hmN : m < N := by omega
      have hL₀m : L₀ ≤ m := hL.trans hLm
      have hcond : L₀ ≤ m ∧ m < N := ⟨hL₀m, hmN⟩
      have hω : ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1
          (r₁ + 2 * η) N m := by
        have h' := hEω
        simp only [E] at h'
        rwa [if_pos hcond] at h'
      have hLsm : Ls ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hL₀m)
      obtain ⟨hGv, hGarmD⟩ := hgood N m ω (hLs2.trans hLsm) hmN (hLs m hLsm) hω
      obtain ⟨hGc, hGU, hGmass, hGdense, -⟩ := id hGv
      have hGarm := hGarmD (D N ω) (hDup N ω) (hDlow N ω)
      have hceq : good N m ω = coreE N L ω := by
        show _ = (if N - 1 < L then fbC N L ω else
          if firstGoodDepth L (N - 1) (E N) ω ≤ N - 1 then
            good N (firstGoodDepth L (N - 1) (E N) ω) ω else fbC N L ω)
        rw [hmdef, if_neg (not_lt.mpr hgb.1), if_pos hmle]
      have hmassY : (good N m ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal (B N) * Y N L ω := by
        have hY : Y N L ω = Z m ω := by
          show (if N - 1 < L then Gfb N L ω else
            if firstGoodDepth L (N - 1) (E N) ω ≤ N - 1 then
              Z (firstGoodDepth L (N - 1) (E N) ω) ω else Gfb N L ω) = Z m ω
          rw [hmdef, if_neg (not_lt.mpr hgb.1), if_pos hmle]
        rw [hY]
        refine hGmass.trans ?_
        have h1 := hgm N m (sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ))) hmN.le
        have h2 := sSup_image_le_supAbs hTg hTgne (H m ω)
        simp only [Z, armGoodDepthEnvelope]
        rw [← ENNReal.ofReal_mul (hB N).le]
        apply ENNReal.ofReal_le_ofReal
        refine h1.trans ?_
        apply mul_le_mul_of_nonneg_left _ (hB N).le
        apply Real.exp_le_exp.mpr
        nlinarith
      refine ⟨good N m ω, hceq, hGc, hGU, hmassY, fun x hx => ?_, ?_, ?_⟩
      · obtain ⟨y, hy, hyx⟩ := hGdense x hx
        exact ⟨y, hy, fun i => (hyx i).trans (by linarith)⟩
      · -- the finite-family network
        intro k Parms hP
        have hatt := fun j => hgpoly N m ω (hLs2.trans hLsm) hmN (hLs m hLsm) hω (good N m ω) hGv
          (D N ω) (hDlow N ω) (Parms j) (hP j).1 (hP j).2.1 (hP j).2.2.1 (hP j).2.2.2.1
          (hP j).2.2.2.2.1 (hP j).2.2.2.2.2
        choose Q sj hsj hQV hQatt hQm using hatt
        obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := s08_network (good N m ω) Q (fun j => Parms j (sj j))
          hGc hQatt (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z)))
        refine ⟨_, hn1, hn2, ?_, fun j => ⟨sj j, hsj j, hn3 j⟩, hn5.trans ?_⟩
        · rw [hn4]; exact union_subset hGU (iUnion_subset hQV)
        · rw [add_comm]
          refine add_le_add ?_ hmassY
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => (hQm j).trans (mul_le_mul' ?_ le_rfl)
          apply ENNReal.ofReal_le_ofReal
          have := hcoefR N L m Crel₂ c₂ hLm hCC₂ hcc₂ hc₂
          linarith
      · intro Parm hcurve hlen hcont hband hstart hend
        exact (hGarm Parm hcurve hlen hcont hband hstart hend).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (hcoefR N L m Crel cg hLm hCC hcc hcg)) le_rfl)
    · -- the smooth fallback branch
      obtain ⟨hGc, hGU, hGmass, hGdense, hGarm⟩ := s08_orthant_fallback_branch hd hsg hr₀ hr hη
        hηr hξ zero_le_one J₀ hJ₀η hJ₀r B hB N L (X N ω)
      have hceq : fbC N L ω = coreE N L ω := by
        show _ = (if N - 1 < L then fbC N L ω else
          if M N L ω ≤ N - 1 then good N (M N L ω) ω else fbC N L ω)
        by_cases hNL : N - 1 < L
        · rw [if_pos hNL]
        · rw [if_neg hNL, if_neg (fun h => hgb ⟨not_lt.mp hNL, h⟩)]
      have hmassY : (fbC N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal (B N) * Y N L ω := by
        have hY : Y N L ω = Gfb N L ω := by
          by_cases hNL : N - 1 < L
          · simp only [Y, commonCoreBudget, hNL, if_true]
          · have hM : ¬ M N L ω ≤ N - 1 := fun h => hgb ⟨not_lt.mp hNL, h⟩
            simp only [Y, commonCoreBudget, hNL, if_false, hM]
        rw [hY]
        refine hGmass.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
        exact (hfbenv N L (X N ω)).2
      refine ⟨fbC N L ω, hceq, hGc, hGU, hmassY, hGdense, ?_, ?_⟩
      · -- the finite-family network
        intro k Parms hP
        have hatt := fun j => s08_orth_fallback_poly_attach hd hsg hr₀ hr hη hηr hξ zero_le_one J₀
          hJ₀η hJ₀r N L (X N ω) (D N ω) (hDlow N ω) (Parms j) (hP j).1 (hP j).2.2.2.1
          (hP j).2.2.2.2.1 (hP j).2.2.2.2.2
        choose Q hQV hQatt hQm using hatt
        obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := s08_network (fbC N L ω) Q (fun j => Parms j 0) hGc
          hQatt (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z)))
        refine ⟨_, hn1, hn2, ?_, fun j => ⟨0, ⟨le_rfl, zero_le_one⟩, hn3 j⟩, hn5.trans ?_⟩
        · rw [hn4]; exact union_subset hGU (iUnion_subset hQV)
        · rw [add_comm]
          refine add_le_add ?_ hmassY
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => (hQm j).trans (mul_le_mul' ?_ le_rfl)
          apply ENNReal.ofReal_le_ofReal
          have := hfbcoef N L
          have hpos : 0 ≤ C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
            have := hR0 N; positivity
          linarith
      intro Parm hcurve _ _ hband hstart hend
      exact (hGarm (D N ω) (hDup N ω) (hDlow N ω) Parm hcurve hband hstart hend).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (hfbcoef N L)) le_rfl)
  -- locality: the records and the fields on the fixed box determine the core and the budget
  have hloc : ∀ N L ω ω', L₀ ≤ L → (∀ j, ω ∈ E N j ↔ ω' ∈ E N j) →
      (∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), X N ω z = X N ω' z) →
      (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + (Rρ + 29)), H t ω z = H t ω' z) →
      coreE N L ω = coreE N L ω' ∧ Y N L ω = Y N L ω' := by
    intro N L ω ω' hL hrec hXeq hHeq
    have hM : M N L ω = M N L ω' := firstGoodDepth_congr_of_mem (fun j => hrec j)
    have hgoodeq : ∀ m, L ≤ m → m ≤ N - 1 → good N m ω = good N m ω' := by
      intro m hLm hmN
      have hLsm : Ls ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans (hL.trans hLm))
      have hm2 : 2 ≤ m := hLs2.trans hLsm
      have hmN' : m < N := by omega
      exact hgL N m ω ω' fun A _ => s08OrthValid_congr_on P H X ξ q hRρ hη hm2 hmN'
        (((hΛmono m).trans (hLs m hLsm)).trans (min_le_left _ _)) hXeq hHeq A
    have hXbox : ∀ z ∈ cbox (0 : Space d) (r₁ + η), X N ω z = X N ω' z :=
      fun z hz => hXeq z fun i => (hz i).trans (by linarith)
    have hfb : fbC N L ω = fbC N L ω' := by
      show orthFbLattice clipped sg r₀ r₁ η (Jf N L ω) =
      orthFbLattice clipped sg r₀ r₁ η (Jf N L ω')
      have h1 := sSup_image_congr hXbox
      simp only [Jf, h1.1, h1.2]
    have hGfb : Gfb N L ω = Gfb N L ω' := by
      simp only [Gfb]
      rw [supAbs_congr_on (K := HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η))
        fun z hz => hXbox z hz]
    have hZ : ∀ m, Z m ω = Z m ω' := fun m => by
      simp only [Z, armGoodDepthEnvelope]
      rw [supAbs_congr_on fun z hz => hHeq _ z fun i => (hz i).trans (by linarith)]
    constructor
    · show s08CommonCore (N - 1) L (M N L) (good N) (fbC N L) ω =
        s08CommonCore (N - 1) L (M N L) (good N) (fbC N L) ω'
      unfold s08CommonCore
      rw [← hM]
      by_cases hNL : N - 1 < L
      · rw [if_pos hNL, if_pos hNL, hfb]
      · rw [if_neg hNL, if_neg hNL]
        by_cases hMle : M N L ω ≤ N - 1
        · rw [if_pos hMle, if_pos hMle]
          exact hgoodeq _ (firstGoodDepth_good (j₀ := L) (n := N - 1) (E := E N) (ω := ω)
            hMle).1 hMle
        · rw [if_neg hMle, if_neg hMle, hfb]
    · show commonCoreBudget (N - 1) L (M N L) Z (Gfb N L) ω =
        commonCoreBudget (N - 1) L (M N L) Z (Gfb N L) ω'
      unfold commonCoreBudget
      rw [← hM, hZ, hGfb]
  refine ⟨L₀, C, c, le_max_right _ _, hC, hc, E, coreE, Y, hEm,
    fun N L => s08_commonCore_countablyBorel (hMm N L) (fun m _ => hgB N m) (hfbB N L), hloc,
    ?_, hYm, ?_, fun N L ω hL => ?_⟩
  · -- field-only locality on the regular-split event
    intro N L ω ω' hL hω hω' hF hXl hHl
    have hK : ∀ R, R ≤ r₁ + 2 * η + Rρ + 33 → cbox (0 : Space d) R ⊆
        cbox (0 : Space d) (r₁ + 2 * η + Rρ + 33) := fun R hR z hz i => (hz i).trans hR
    refine hloc N L ω ω' hL (fun j => ?_) (fun z hz => hXl z (hK _ (by linarith) hz))
      (fun t z hz => hHl t z (hK _ (by linarith) hz))
    by_cases h : L₀ ≤ j ∧ j < N
    · simp only [E, h, and_self, if_true]
      exact s08Success_congr P ρ H X F ξ q ε δ Aosc Cn one_pos (by linarith)
        (subset_refl (cbox (0 : Space d) (r₁ + η + 1))) N j hω hω'
        (fun p z hz => hF p z (hK _ (by linarith) hz))
        (fun p z hz => hF p z (hK _ (by push_cast; linarith) hz))
        (fun t z hz => hHl t z (hK _ (by linarith) hz)) (fun z hz => hXl z (hK _ (by linarith) hz))
    · simp only [E, h, if_false, mem_empty_iff_false]
  swap
  · -- every outcome: the core's clauses and the finite-family attachments
    obtain ⟨G, hG, h1, h2, h3, h4, hnet, h5⟩ := hcore N L ω hL
    rw [hG] at h1 h2 h3 h4 hnet h5
    refine ⟨h1, h2, h3, h4, hnet, h5, fun k Parms hP => ?_⟩
    have hK : 0 < C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
      have := recordRatio_pos Am Cn N; positivity
    obtain ⟨Q, a, b, hQ, hsum⟩ := attach_finite_family (D N ω)
      (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg)
      {y | (y : Space d) ∈ (coreE N L ω).trace}
      (fun j => {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parms j s})
      (fun j => (D N ω).len (Parms j) 0 1) hK (fun j => (hP j).2.1) (fun j => (hP j).2.2.1)
      (fun j => h5 (Parms j) (hP j).1 (hP j).2.2.1 (hP j).2.2.2.1 (hP j).2.2.2.2.1
        (hP j).2.2.2.2.2.1 (hP j).2.2.2.2.2.2)
    refine ⟨Q, a, b, fun j => ?_, hsum⟩
    obtain ⟨hc1, hc2, ⟨x, ⟨s, hs, hxs⟩, hx⟩, ⟨y, hy, hyb⟩⟩ := hQ j
    exact ⟨hc1, hc2, ⟨s, hs, hx.trans hxs⟩, hyb ▸ hy⟩
  -- the moments of the budget, branch by branch
  intro q' hq'
  obtain ⟨CZ, hCZ, hZmom⟩ := goodDepth_envelope_moment P (fun m => H m) h25H Ag ξ hξ
    (buffer := cbox (0 : Space d) (r₁ + η + Rρ)) (R := r₁ + η + Rρ) (by linarith)
    (fun x hx => hx) (2 * q') (by positivity)
  obtain ⟨AF, hAF, hFmom⟩ := fallback_envelope_moment (by omega : 1 ≤ d) P (fun m => X m) h25X hξ
    (R := r₁ + η) (by linarith) hA₀ (2 * q') (by positivity)
  obtain ⟨Cq, hCq, hbm⟩ := commonCore_budget_moment P (A := CZ) (AF := 2 * AF)
    (D := Real.log Ct) (c := ct) hCZ.le (by positivity) hct hq'
  refine ⟨Cq, hCq, fun N L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  refine hbm (N - 1) L hL1 (M N L) Z (Gfb N L) (hMm N L) (fun m => (hZm m).aemeasurable)
    (hGfbm N L).aemeasurable ?_ ?_ ?_ ?_ ?_
  · intro ω hLN
    by_cases h : M N L ω ≤ N - 1
    · exact (firstGoodDepth_good h).1
    · omega
  · intro ω; exact firstGoodDepth_le_succ _ _ _ _
  · intro m _; exact hZmom m
  · intro m hLm
    by_cases hmN : m < N
    · refine (measure_mono (fun ω hω => firstGoodDepth_tail_subset (E := E N) hLm
        (by omega : m ≤ N - 1) hω)).trans ?_
      have hL₀m : L₀ ≤ m := hL.trans hLm
      have hcond : L₀ ≤ m ∧ m < N := ⟨hL₀m, hmN⟩
      have hEeq : E N m = s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ Aosc Cn 1
          (r₁ + 2 * η) N m := by simp only [E, hcond, and_self, if_true]
      rw [hEeq]
      refine (htail N m ((le_max_left _ _).trans ((le_max_left _ _).trans hL₀m)) hmN).2.trans
        (le_of_eq ?_)
      congr 1
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hCt, neg_mul]
    · have hempty : {ω | m < M N L ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        show firstGoodDepth L (N - 1) (E N) ω ≤ m
        have h1 := firstGoodDepth_le_succ L (N - 1) (E N) ω
        have h2 : L ≤ m := hLm
        omega
      rw [hempty, measure_empty]; exact bot_le
  · refine (hFmom N L).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hNc : (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + 1 := by
      have : N ≤ (N - 1) + 1 := by omega
      exact_mod_cast this
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hN0 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s08CellBudget_le_of_near
#print axioms PositiveQMetric.orth_internalSetDist_le_of_rat
#print axioms PositiveQMetric.s08_orthant_branch_target
#print axioms PositiveQMetric.measurableSet_s08OrthValid
#print axioms PositiveQMetric.s08_orth_valid_exists
#print axioms PositiveQMetric.s08_orth_valid_spec
#print axioms PositiveQMetric.s08_orth_borel_good_branch
#print axioms PositiveQMetric.s08OrthValid_congr_on
#print axioms PositiveQMetric.proposition_8_2_orthant_borel
#print axioms PositiveQMetric.s08_orth_branch_point
#print axioms PositiveQMetric.s08_orth_poly_attach
#print axioms PositiveQMetric.s08_orth_fallback_poly_attach
