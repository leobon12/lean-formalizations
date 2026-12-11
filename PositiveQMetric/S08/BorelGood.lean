import PositiveQMetric.S08.GoodBranchMain
import PositiveQMetric.S08.B_Borel
import PositiveQMetric.S01.StationarySplit

/-!
# SV-08.12 for the good-depth cores: a Borel, local first-valid choice

Blueprint SV-08.12 (Borel construction and unchanged-noise locality), applied to the good-depth core
of SV-08.5–SV-08.7, Proposition 8.2, paper text lines 1711–1719 and the SV-08.12 proof ("For each
deterministic pair of lattice endpoints … use a fixed countable polygonal family … select the first
path …; select each eligible vertex by the first satisfactory vertex …").

The core is selected, among finite polygonal graphs whose vertices are rational or dyadic lattice
points (`s08RatPts`, countable), as the first one passing a *validity test* `s08GoodValid`. The test
reads only:
* deterministic geometry (inclusion in the band, connectivity, the density clause);
* the core mass for the weight `e^{ξ X_N}` against the SV-08.7 mass budget;
* for every rational point `y` near the test band, an eligible lattice vertex on the core within
  constrained LFPP distance (in the band) of the cell-indexed upper budget `s08CellBudget` of `y`.

Each clause is a Borel event of the outcome (`measurableSet_s08GoodValid`). On the record outcome a
valid graph with coded vertices exists (`s08_good_valid_exists`, from `s08_good_core_rat` and the
chain bound `s08_chain_bound`), and every valid graph attaches every crossing arm at relative cost
`C_rel R_N 2^{-cm}` (`s08_good_valid_spec`): the rational test extends to every point of the test
band by `internalSetDist_le_of_rat`, because the budget is constant on the finest cell and the
prelimit metric is dominated by the LFPP distance on short segments; the arm bound then follows from
`s08_good_branch_target`, the cell-charge form of `s08_good_branch`.

`s08_borel_good_branch` combines this with the backward prover's first-valid selection
(`s08_borel_good_cores`, `B_Borel.lean`): the good cores are countably Borel and are the same on two
outcomes whose validity tests agree — in particular on two outcomes with the same terminal field on
the band, the same coarse fields on the fixed charge cubes and the same mass budget
(`s08GoodValid_congr`).
-/

noncomputable section
open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The cell-indexed upper budget of SV-08.5 at a point: the nonterminal charges of its cells at
levels `m+1, …, N-1` and the terminal charge of its level-`N` cell. -/
def s08CellBudget (ξ Cch : ℝ) (Hs : ℕ → C(Space d, ℝ)) (XN : C(Space d, ℝ)) (bq : ℕ → ℝ)
    (A : ℝ) (m N : ℕ) (x : Space d) : ℝ :=
  (∑ j ∈ Finset.Ico (m + 1) N, s08U ξ Cch (Hs j) (bq (N - j)) A j (armCellIndex j x)) +
    s08U ξ Cch XN 1 A N (armCellIndex N x)

/-- The budget reads the point only through its cells. -/
theorem s08CellBudget_congr (ξ Cch : ℝ) (Hs : ℕ → C(Space d, ℝ)) (XN : C(Space d, ℝ))
    (bq : ℕ → ℝ) (A : ℝ) {m N : ℕ} (hmN : m < N) {x y : Space d}
    (h : ∀ j ∈ Finset.Icc (m + 1) N, armCellIndex j y = armCellIndex j x) :
    s08CellBudget ξ Cch Hs XN bq A m N y = s08CellBudget ξ Cch Hs XN bq A m N x := by
  unfold s08CellBudget
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    rw [h j (Finset.mem_Icc.mpr ⟨hj'.1, hj'.2.le⟩)]
  · rw [h N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]

/-- **Rational reduction (SV-08.12).** Let a budget `b` read a point only through its cells at the
levels of a finite set. If every rational point `y` near `x` is joined inside the open set `U`, at
constrained LFPP cost at most `b y`, to a point of `T`, then `x` is within internal distance `b x`
of `T` for every metric dominated by the LFPP distance. -/
theorem internalSetDist_le_of_rat {ξ : ℝ} (hξ : 0 ≤ ξ) (f : C(Space d, ℝ))
    (D : ExtMetric (Space d)) {U : Set (Space d)} (hU : IsOpen U)
    (hDup : ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      D.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ f U x y)
    (T : Set (Space d)) (Sl : Finset ℕ) (b : Space d → ℝ≥0∞) {x : Space d} (hx : x ∈ U)
    (hb : ∀ y, (∀ j ∈ Sl, armCellIndex j y = armCellIndex j x) → b y = b x)
    {rW : ℝ} (hrW : 0 < rW)
    (hrat : ∀ y ∈ range HigherDimLFPP.ratPt, y ∈ U → y ∈ cbox x rW →
      ∃ v ∈ T, ∃ _ : v ∈ U, weightedDistanceIn ξ f U y v ≤ b y) :
    D.internalSetDist U {(⟨x, hx⟩ : U)} {y : U | (y : Space d) ∈ T} ≤ b x := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  set M : ℝ := sSup (f '' cbox x 1) with hM
  have hfM : ∀ z ∈ cbox x 1, f z ≤ M := fun z hz =>
    le_csSup ((isCompact_cbox x 1).image f.continuous).bddAbove (mem_image_of_mem f hz)
  have hslack : ∀ j (i : Fin d), 0 < rscale j * ((⌊x i / rscale j⌋ : ℝ) + 1) - x i := by
    intro j i
    have h := Int.lt_floor_add_one (x i / rscale j)
    have hr := rscale_pos j
    rw [div_lt_iff₀ hr] at h
    linarith [mul_comm (rscale j) ((⌊x i / rscale j⌋ : ℝ) + 1)]
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hε' : (0 : ℝ) < ε := hε
  have he : 0 < Real.exp (ξ * M) := Real.exp_pos _
  have hle : ∀ c : ℝ, 0 < c → ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ c := fun c hc =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hc) fun s hs => hs.2
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 1 ∧ s ≤ rW ∧ s ≤ r / (2 * (Real.sqrt d + 1)) ∧
      s ≤ ε / (Real.exp (ξ * M) * (Real.sqrt d + 1)) ∧
      ∀ j ∈ Sl, ∀ i : Fin d, s ≤ rscale j * ((⌊x i / rscale j⌋ : ℝ) + 1) - x i := by
    refine (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and ((hle 1 one_pos).and ((hle rW hrW).and
      ((hle _ (by positivity)).and ((hle _ (by positivity)).and ?_))))
    exact (Filter.eventually_all_finset Sl).2 fun j _ =>
      Filter.eventually_all.2 fun i => hle _ (hslack j i)
  obtain ⟨s, hs0, hs1, hsW, hsr, hsε, hscell⟩ := hev.exists
  have hs0' : (0 : ℝ) < s := hs0
  -- a rational point just above `x` in all its cells
  set O : Set (Space d) := {y | ∀ i, x i < y i ∧ y i < x i + s} with hOdef
  have hO : IsOpen O := by
    have : O = ⋂ i, (fun y : Space d => y i) ⁻¹' Ioo (x i) (x i + s) := by
      ext y; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  have hOne : O.Nonempty := ⟨WithLp.toLp 2 (fun i => x i + s / 2), fun i => by
    simp only; constructor <;> linarith⟩
  obtain ⟨y, hyQ, hyO⟩ := HigherDimLFPP.dense_range_ratPt.exists_mem_open hO hOne
  have hyc : y ∈ cbox x s := fun i => by
    have := hyO i; rw [abs_le]; constructor <;> linarith
  have hcU : cbox x s ⊆ U := by
    intro z hz
    apply hrU
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := norm_sub_le_of_forall_abs_le (x := z) (y := x) (s := s) fun i => hz i
    have h2 : Real.sqrt d * s ≤ Real.sqrt d * (r / (2 * (Real.sqrt d + 1))) :=
      mul_le_mul_of_nonneg_left hsr hsq
    have h3 : Real.sqrt d * (r / (2 * (Real.sqrt d + 1))) < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hxc : x ∈ cbox x s := fun i => by simp only [sub_self, abs_zero]; exact hs0'.le
  have hyU : y ∈ U := hcU hyc
  have hycell : ∀ j ∈ Sl, armCellIndex j y = armCellIndex j x := by
    intro j hj
    funext i
    unfold armCellIndex
    have hr := rscale_pos j
    rw [Int.floor_eq_iff]
    have h1 := Int.floor_le (x i / rscale j)
    have hy1 := (hyO i).1
    have hy2 := (hyO i).2
    have hc := hscell j hj i
    constructor
    · exact h1.trans (div_le_div_of_nonneg_right hy1.le hr.le)
    · rw [div_lt_iff₀ hr]; linarith [mul_comm (rscale j) ((⌊x i / rscale j⌋ : ℝ) + 1)]
  obtain ⟨v, hvT, hvU, hbound⟩ := hrat y hyQ hyU (fun i => (hyc i).trans hsW)
  rw [hb y hycell] at hbound
  -- the short segment from `x` to `y`
  have hseg : weightedDistanceIn ξ f U x y ≤ (ε : ℝ≥0∞) := by
    calc weightedDistanceIn ξ f U x y ≤ weightedDistanceIn ξ f (cbox x s) x y :=
          weightedDistanceIn_anti ξ f hcU x y
      _ = ENNReal.ofReal (lfppDistOn ξ f (cbox x s) x y) :=
          weightedDistanceIn_eq_ofReal ξ f.continuous
            (PcwJoined.of_convex (cmp_convex_cbox x s) hxc hyc)
      _ ≤ ENNReal.ofReal (Real.exp (ξ * M) * ‖y - x‖) :=
          ENNReal.ofReal_le_ofReal (lfppDistOn_le_exp_mul_norm_of_convex f.continuous
            (cmp_convex_cbox x s) hxc hyc fun z hz =>
              mul_le_mul_of_nonneg_left (hfM z fun i => (hz i).trans hs1) hξ)
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          have h1 := norm_sub_le_of_forall_abs_le (x := y) (y := x) (s := s) fun i => hyc i
          have h2 : Real.exp (ξ * M) * (Real.sqrt d * s) ≤ ε := by
            have := mul_le_mul_of_nonneg_left hsε (by positivity :
              (0 : ℝ) ≤ Real.exp (ξ * M) * (Real.sqrt d + 1))
            rw [mul_div_cancel₀ _ (by positivity)] at this
            nlinarith
          calc Real.exp (ξ * M) * ‖y - x‖ ≤ Real.exp (ξ * M) * (Real.sqrt d * s) :=
                mul_le_mul_of_nonneg_left h1 he.le
            _ ≤ ε := h2
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  calc D.internalSetDist U {(⟨x, hx⟩ : U)} {y : U | (y : Space d) ∈ T}
      ≤ D.internal U (⟨x, hx⟩, ⟨v, hvU⟩) := D.internalSetDist_le U rfl hvT
    _ ≤ D.internal U (⟨x, hx⟩, ⟨y, hyU⟩) + D.internal U (⟨y, hyU⟩, ⟨v, hvU⟩) :=
        D.internal_triangle U _ _ _
    _ ≤ (ε : ℝ≥0∞) + b x :=
        add_le_add ((hDup x y hx hyU).trans hseg) ((hDup y v hyU hvU).trans hbound)
    _ = b x + ε := add_comm _ _

set_option maxHeartbeats 1600000 in
/-- **SV-08.5–SV-08.6 for any target set.** On the record outcome, if every test-band point is
within internal distance (in the band) of a set `T` bounded by its cell-indexed upper budget, then
every crossing arm is within `C_rel R_N 2^{-cm} len(P)` of `T`. The constants are fixed before
`N, m, ω`, the metric and `T`. -/
theorem s08_good_branch_target (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d Rρ Rin) Cn Rin Rw
        N m →
      ∀ D : ExtMetric (Space d),
      (∀ (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
        D.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ T : Set (Space d),
      (∀ x (hx : x ∈ s08Band (r₀ - η) (r₁ + η)), x ∈ s08TestBand (d := d) r₀ r₁ →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η)) {(⟨x, hx⟩ : s08Band (r₀ - η) (r₁ + η))}
          {y | (y : Space d) ∈ T} ≤
          ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
            (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N x)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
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
  set Cch := s08ChainConstant d with hCch
  have hCch0 : 0 < Cch := s08ChainConstant_pos d
  set Kc := Cch * (Kq + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  set CJ : ℝ := (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ) with hCJ
  have hCJ0 : 0 ≤ CJ := Nat.cast_nonneg _
  set τ := (r₁ - r₀) / 4 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  refine ⟨C₀ * Kc * (CJ + 1) / (2 * τ), c, by positivity, hc, ?_⟩
  intro N m ω hm2 hmN hsmall hω D hDup hDlow T hT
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
  have hPV : MapsTo Parm (Icc 0 1) V₂ := fun t ht =>
    cbox_subset_s08Band hη (hband ht) (fun i => by simp)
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
      D.internalSetDist V₂ {(⟨Parm s, hPV hs⟩ : V₂)} {y : V₂ | (y : Space d) ∈ T} ≤
        ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) := by
    intro s hs _
    have hxB : Parm s ∈ s08TestBand (d := d) r₀ r₁ := hband hs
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
    exact hT (Parm s) (hPV hs) hxB
  have hmult : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ (Fs : Finset (Fin d → ℤ)) (y : Space d),
      (∑ z ∈ Fs, (cbox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ)).indicator
        (fun _ => (1 : ℝ≥0∞)) y) ≤ (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ≥0∞) := by
    intro ℓ _ Fs y
    have := cornerCube_mult_le (rscale ℓ) (rscale_pos ℓ) (2 * Rin) Fs y
    have hc : ((2 * Rin : ℕ) : ℝ) * rscale ℓ = 2 * Rin * rscale ℓ := by push_cast; ring
    rwa [hc] at this
  have hmain := hrel D V₂ {y : V₂ | (y : Space d) ∈ T} Parm hcurve hlen hcont hPV i hσ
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


/-- Points within sup-distance `η/8` of the test band: the test points of the validity test. -/
def s08NearBand (r₀ r₁ η : ℝ) : Set (Space d) :=
  {y | ∃ x ∈ s08TestBand (d := d) r₀ r₁, y ∈ cbox x (η / 8)}

theorem s08_testBand_subset_near {r₀ r₁ η : ℝ} (hη : 0 < η) {x : Space d}
    (hx : x ∈ s08TestBand (d := d) r₀ r₁) : x ∈ s08NearBand (d := d) r₀ r₁ η :=
  ⟨x, hx, fun i => by simp only [sub_self, abs_zero]; positivity⟩

/-- The chain tube of a point near the test band stays in the band. -/
theorem s08_tube_fit_near {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {Rin : ℕ} {r₀ r₁ η : ℝ} {ℓ : ℕ}
    (hsmallℓ : s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤ η / 4) (hη : 0 < η)
    {x y : Space d} (hx : x ∈ s08TestBand r₀ r₁) (hy : y ∈ cbox x (η / 8)) :
    tube (chainTubeConstant Rρ) ℓ {y} ⊆ s08Band (r₀ - η) (r₁ + η) := by
  have hs := rscale_pos ℓ
  have hp : 0 ≤ (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ := by positivity
  have hRin0 : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
  have hA : chainTubeConstant Rρ * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ ≤
      s08Lambda Rρ Rin * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ := by
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    unfold s08Lambda; linarith
  refine (s08_tube_singleton_subset_cbox _ ℓ y).trans (Subset.trans ?_
    (cbox_subset_s08Band (r := η / 8 + chainTubeConstant Rρ * (1 + (ℓ : ℝ)) ^ 2 * rscale ℓ)
      (by linarith) hx))
  intro z hz i
  have a := hz i
  have b := hy i
  have := abs_sub_le (z i) (y i) (x i)
  linarith

/-- **The SV-08.12 validity test** of a candidate good core `A` at `(N, m, ω)`: the SV-08.7 core
clauses, and for every rational point near the test band an eligible lattice vertex of `A` within
constrained LFPP distance of the point's cell budget. -/
def s08GoodValid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ q Rρ r₀ r₁ η : ℝ) (N m : ℕ) (ω : Ω)
    (A : PolygonalTrace (Space d)) : Prop :=
  IsConnected A.trace ∧ A.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
  A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
    ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
      (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
      Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)))) ∧
  (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ A.trace, y ∈ cbox x (η / 4)) ∧
  ∀ y ∈ range HigherDimLFPP.ratPt, y ∈ s08NearBand (d := d) r₀ r₁ η →
    ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧
      weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η)) y (latPt (rscale m) k) ≤
        ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
          (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y)

theorem measurable_s08CellBudget {Ω : Type*} [MeasurableSpace Ω]
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (hHm : ∀ t, Measurable (H t)) (hX : ∀ t, Measurable (X t))
    (ξ Cch : ℝ) (bq : ℕ → ℝ) (A : ℝ) (m N : ℕ) (y : Space d) :
    Measurable fun ω => s08CellBudget ξ Cch (fun j => H j ω) (X N ω) bq A m N y := by
  have hU : ∀ G : Ω → C(Space d, ℝ), Measurable G → ∀ (b : ℝ) (ℓ : ℕ) (z : Zd d),
      Measurable fun ω => s08U ξ Cch (G ω) b A ℓ z := by
    intro G hG b ℓ z
    unfold s08U
    exact (((measurable_sSup_image (isCompact_cbox _ _)
      fun x => ContinuousMap.measurable_iff_eval.1 hG x).const_mul ξ).exp).const_mul _
  unfold s08CellBudget
  exact (Finset.measurable_sum _ fun j _ => hU _ (hHm _) _ _ _).add (hU _ (hX _) _ _ _)

/-- **SV-08.12: the validity test is a Borel event** for every fixed candidate graph. -/
theorem measurableSet_s08GoodValid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (hHm : ∀ t, Measurable (H t)) (hX : ∀ t, Measurable (X t))
    (ξ q Rρ r₀ r₁ η : ℝ) (N m : ℕ) (A : PolygonalTrace (Space d)) :
    MeasurableSet {ω | s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω A} := by
  have hXe : ∀ x, Measurable fun ω => X N ω x := fun x =>
    ContinuousMap.measurable_iff_eval.1 (hX _) x
  have hHe : ∀ x, Measurable fun ω => H m ω x := fun x =>
    ContinuousMap.measurable_iff_eval.1 (hHm _) x
  have h3 : MeasurableSet {ω | A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
      ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
        (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
        Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ))))} :=
    measurableSet_le (measurable_mass_field A ξ hXe)
      (((measurable_sSup_image (isCompact_cbox _ _) hHe).const_mul ξ).exp.const_mul _).ennreal_ofReal
  have h5 : MeasurableSet {ω | ∀ y ∈ range HigherDimLFPP.ratPt,
      y ∈ s08NearBand (d := d) r₀ r₁ η →
      ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧
        weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η)) y (latPt (rscale m) k) ≤
          ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
            (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y)} := by
    have : {ω | ∀ y ∈ range HigherDimLFPP.ratPt,
        y ∈ s08NearBand (d := d) r₀ r₁ η →
        ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧
          weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η)) y (latPt (rscale m) k) ≤
            ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
              (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y)} =
        ⋂ y ∈ range HigherDimLFPP.ratPt, ({_ω | y ∈ s08NearBand (d := d) r₀ r₁ η}ᶜ ∪
          ⋃ k : Zd d, {ω' | latPt (rscale m) k ∈ A.trace ∧
          weightedDistanceIn ξ (X N ω') (s08Band (r₀ - η) (r₁ + η)) y (latPt (rscale m) k) ≤
            ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω') (X N ω')
              (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y)}) := by
      ext ω
      constructor
      · intro h
        refine mem_iInter₂.mpr fun y hy => ?_
        by_cases hn : y ∈ s08NearBand (d := d) r₀ r₁ η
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
    exact (MeasurableSet.const _).inter (measurableSet_le
      ((S01.measurable_weightedDistanceIn_contField ξ (isOpen_s08Band _ _) _ _).comp (hX _))
      (measurable_s08CellBudget H X hHm hX ξ _ _ _ m N y).ennreal_ofReal)
  have : {ω | s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω A} =
      {_ω | IsConnected A.trace} ∩ ({_ω | A.trace ⊆ s08Band (r₀ - η) (r₁ + η)} ∩
        ({ω | A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
            (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
            Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ))))} ∩
        ({_ω | ∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ A.trace, y ∈ cbox x (η / 4)} ∩
        {ω | ∀ y ∈ range HigherDimLFPP.ratPt, y ∈ s08NearBand (d := d) r₀ r₁ η →
          ∃ k : Zd d, latPt (rscale m) k ∈ A.trace ∧
            weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η)) y (latPt (rscale m) k) ≤
              ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
                (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y)}))) := by
    ext ω; exact Iff.rfl
  rw [this]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (h3.inter ((MeasurableSet.const _).inter h5)))

set_option maxHeartbeats 1600000 in
/-- **SV-08.7 + SV-08.12: a valid coded core exists on the record outcome.** The core of
`s08_good_core_rat` (rational near-minimizers, every eligible vertex of the cells meeting the
`η/8`-neighbourhood of the test band) passes the validity test; the chain clause is the one-sided
chain bound `s08_chain_bound` in its cell-charge form. -/
theorem s08_good_valid_exists (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀) (Rin : ℕ)
    {N m : ℕ} {ω : Ω} (hm2 : 2 ≤ m) (hmN : m < N)
    (hsmall : s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64))
    (hsrc : ω ∈ sourceGoodMeshEvent P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) (m + 1) N) :
    ∃ A : PolygonalTrace (Space d), A.VertsIn (s08RatPts d) ∧
      s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω A := by
  classical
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
  obtain ⟨rep, hrep, hchain⟩ := s08_chain_bound hd P ρ H X F hX ξ q hξ hq0 hq1 hRρ hρ
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (r := m) (by omega) hmN
  have hs_m := hsm m le_rfl
  have hs_m := hsm m le_rfl
  have hbq0 : ∀ k, 0 ≤ pointQuantile P (fun k => X k) ξ q k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  -- eligible vertices: the representatives of the level-`m` cells meeting the near band
  let Cm : Finset (Zd d) := (s08Cells (r₁ + η) m).filter
    (fun z => ∃ x ∈ s08NearBand (d := d) r₀ r₁ η, armCellIndex m x = z)
  let Elig : Finset (Zd d) := Cm.image (rep m)
  have hrepV₁ : ∀ y ∈ s08NearBand (d := d) r₀ r₁ η,
      latPt (rscale m) (rep m (armCellIndex m y)) ∈ V₁ := by
    rintro y ⟨x, hx, hyx⟩
    have h1 := (hrep m le_rfl hmN (armCellIndex m y)).2
    have h2 := mem_cbox_cellCorner m y
    have hr0 := rscale_pos m
    have hp1 := hpoly1 m
    have hrad : η / 8 + (4 * (1 + (m : ℝ)) ^ 2 + 1) * rscale m < η / 2 := by
      have hΛp : 27 * (1 + (m : ℝ)) ^ 2 ≤ s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hΛ (by positivity)
      have : (4 * (1 + (m : ℝ)) ^ 2 + 1) * rscale m ≤
          s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m :=
        mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith [hs_m.1]
    apply cbox_subset_s08Band hrad hx
    intro i
    have a1 := h1 i
    have a2 := h2 i
    have a3 := hyx i
    have t1 := abs_sub_le (latPt (rscale m) (rep m (armCellIndex m y)) i)
      (latPt (rscale m) (armCellIndex m y) i) (y i)
    have t2 := abs_sub_le (latPt (rscale m) (rep m (armCellIndex m y)) i) (y i) (x i)
    rw [abs_sub_comm (latPt (rscale m) (armCellIndex m y) i) (y i)] at t1
    nlinarith
  have hElig : ∀ u ∈ Elig, u ∈ infCluster {v | ω ∈ cutoffGoodLabels P X F ξ q
      (cbox 0 (r₁ + η + 1)) N m v} ∧ latPt (rscale m) u ∈ V₁ := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.mp hz
    exact ⟨nice_infCluster_coarse _ _ (hrep m le_rfl hmN _).1, hrepV₁ x hx⟩
  have hnearW : ∀ y ∈ s08NearBand (d := d) r₀ r₁ η, ∀ i, |y i| ≤ r₁ + η := by
    rintro y ⟨x, hx, hyx⟩ i
    have a1 := hx.1 i
    have a2 := hyx i
    have := abs_sub_abs_le_abs_sub (y i) (x i)
    linarith
  have hV₁o : IsOpen V₁ := isOpen_s08Band _ _
  have hV₁c : IsPathConnected V₁ := isPathConnected_s08Band (by omega) (by linarith) (by linarith)
  have hV₁R : V₁ ⊆ cbox 0 (r₁ + η / 2) := s08Band_subset_cbox _ _
  have hbuf₁ : ∀ w ∈ V₁, obox w ((((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 4) * rscale m) ⊆ V₂ := by
    intro w hw
    have hr0 := rscale_pos m
    have hp1 := hpoly1 m
    have hrad : (((2 * (1 + m) ^ 2 : ℕ) : ℝ) + 4) * rscale m ≤ η / 2 := by
      push_cast
      have hΛp : 27 * (1 + (m : ℝ)) ^ 2 ≤ s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hΛ (by positivity)
      have : (2 * (1 + (m : ℝ)) ^ 2 + 4) * rscale m ≤
          s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m :=
        mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith [hs_m.1]
    exact (obox_subset_s08Band hw).trans (s08Band_mono (by linarith) (by linarith))
  have hT : IsCompact (cbox (0 : Space d) (r₁ + η + Rρ)) := isCompact_cbox _ _
  have hρT : edgeMollifierBuffer ρ N V₂ ⊆ cbox 0 (r₁ + η + Rρ) := by
    intro y hy
    simp only [edgeMollifierBuffer, mem_iUnion] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    have h1 := mollifierTest_tsupport_subset ρ hρ N w hyw
    have h2 := s08Band_subset_cbox _ _ hw
    have hsN : rscale N ≤ 1 := by unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
    intro i
    have a1 := h1 i
    have a2 := h2 i
    simp only [PiLp.zero_apply, sub_zero] at a2 ⊢
    have := abs_sub_abs_le_abs_sub (y i) (w i)
    nlinarith [mul_le_mul_of_nonneg_left hsN hRρ]
  let i₀ : Fin d := ⟨0, by omega⟩
  let x₀ : Space d := EuclideanSpace.single i₀ r₀
  have hx₀ : x₀ ∈ s08TestBand (d := d) r₀ r₁ := by
    refine ⟨fun i => ?_, ⟨i₀, ?_⟩⟩
    · rw [EuclideanSpace.single_apply]
      split_ifs
      · rw [abs_of_pos hr₀]; linarith
      · simp; linarith
    · rw [EuclideanSpace.single_apply, if_pos rfl, abs_of_pos hr₀]
  have hne : Elig.Nonempty := ⟨rep m (armCellIndex m x₀), Finset.mem_image.mpr
    ⟨armCellIndex m x₀, Finset.mem_filter.mpr ⟨armCellIndex_mem_s08Cells m
      (hnearW x₀ (s08_testBand_subset_near hη hx₀)), x₀, s08_testBand_subset_near hη hx₀, rfl⟩,
      rfl⟩⟩
  obtain ⟨G, hGc, hGU, hGelig, hGmass, hGvert⟩ := s08_good_core_rat hd P ρ H X F hX hξ hq0 hq1
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (m := m) (by omega) hmN hV₁o hV₁c hV₁R
    hbuf₁ hV₂W hT hρT Elig hElig hne
  have hdense : ∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G.trace, y ∈ cbox x (η / 4) := by
    intro x hx
    refine ⟨_, hGelig _ (Finset.mem_image.mpr ⟨armCellIndex m x, Finset.mem_filter.mpr
      ⟨armCellIndex_mem_s08Cells m (fun i => by have := hx.1 i; linarith), x, s08_testBand_subset_near hη hx, rfl⟩, rfl⟩), ?_⟩
    have h1 := (hrep m le_rfl hmN (armCellIndex m x)).2
    have h2 := mem_cbox_cellCorner m x
    have hr0 := rscale_pos m
    have hp1 := hpoly1 m
    have hΛp : 27 * (1 + (m : ℝ)) ^ 2 ≤ s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hΛ (by positivity)
    have hrad : (4 * (1 + (m : ℝ)) ^ 2 + 1) * rscale m ≤ η / 4 := by
      have : (4 * (1 + (m : ℝ)) ^ 2 + 1) * rscale m ≤
          s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m :=
        mul_le_mul_of_nonneg_right (by linarith) hr0.le
      linarith [hs_m.1]
    intro i
    have a1 := h1 i
    have a2 := h2 i
    have := abs_sub_le (latPt (rscale m) (rep m (armCellIndex m x)) i)
      (latPt (rscale m) (armCellIndex m x) i) (x i)
    rw [abs_sub_comm (latPt (rscale m) (armCellIndex m x) i) (x i)] at this
    nlinarith
  refine ⟨G, hGvert, hGc, hGU, hGmass, hdense, ?_⟩
  -- the chain clause at every rational point near the test band
  intro y _ hy
  refine ⟨rep m (armCellIndex m y), hGelig _ (Finset.mem_image.mpr ⟨armCellIndex m y,
    Finset.mem_filter.mpr ⟨armCellIndex_mem_s08Cells m (hnearW y hy), y, hy, rfl⟩, rfl⟩), ?_⟩
  obtain ⟨x, hx, hyx⟩ := hy
  have hfit : ∀ j ∈ Finset.Icc m N, tube (chainTubeConstant Rρ) j {y} ⊆ V₂ ∩ V₂ := by
    intro j hj z hz
    have := s08_tube_fit_near hRρ ((hsm j (Finset.mem_Icc.mp hj).1).1) hη hx hyx hz
    exact ⟨this, this⟩
  have h3 := hchain (U := V₂) (W := V₂) hV₂W y hfit
  have h4 := s08_chain_le_charges hξ.le (s08ChainConstant d) (s08ChainConstant_pos d).le
    (fun j => H j ω) (fun j => X j ω) (pointQuantile P (fun k => X k) ξ q) hbq0
    (A := chainTubeConstant Rρ) (by unfold chainTubeConstant; linarith) m N y
  exact h3.trans (ENNReal.ofReal_le_ofReal h4)

theorem s08_good_valid_spec (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d Rρ Rin) Cn Rin Rw
        N m →
      ∀ A : PolygonalTrace (Space d), s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω A →
      ∀ D : ExtMetric (Space d),
      (∀ (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
        D.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ A.trace} ≤
          ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
            D.len Parm 0 1 := by
  obtain ⟨Crel, c, hC, hc, h⟩ := s08_good_branch_target hd P ρ H X F hX hξ hq0 hq1 hRρ hρ Am Cn hCn hp hmom74 hr₀ hr hη hηr hRw Rin hRin hε hδ hθ
  refine ⟨Crel, c, hC, hc, fun N m ω hm2 hmN hsmall hω A hA D hDup hDlow => ?_⟩
  obtain ⟨-, hAV, -, -, hAchain⟩ := hA
  apply h N m ω hm2 hmN hsmall hω D hDup hDlow A.trace
  intro x hx hxB
  refine internalSetDist_le_of_rat hξ.le (X N ω) D (isOpen_s08Band _ _)
    (hDup _ (isOpen_s08Band _ _)) A.trace (Finset.Icc (m + 1) N)
    (fun y => ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
      (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y)) hx
    (fun y hy => by rw [s08CellBudget_congr _ _ _ _ _ _ hmN hy])
    (rW := η / 8) (by positivity) ?_
  intro y hyQ _ hyc
  obtain ⟨k, hk, hbd⟩ := hAchain y hyQ ⟨x, hxB, hyc⟩
  exact ⟨_, hk, hAV hk, hbd⟩

/-- **SV-08.12 for the good-depth cores (Borel and local first-valid choice).** There are constants
`C_rel, c > 0` and good cores `good N m : Ω → PolygonalTrace`, chosen once per `(N, m)` before any
arm, such that:
* each `good N m` is countably Borel (countable range, measurable fibres), with coded vertices;
* `good N m ω = good N m ω'` whenever the validity tests at `ω` and `ω'` agree on the coded graphs;
* on the record outcome at depth `m` the core is connected, lies in the band, has mass at most the
  SV-08.7 budget, comes within `η/4` of every test-band point, and attaches every crossing arm of
  every metric dominated by the LFPP distances at relative cost `C_rel R_N 2^{-cm}`. -/
theorem s08_borel_good_branch (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) (hHm : ∀ t, Measurable (H t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
    ∃ good : ℕ → ℕ → Ω → PolygonalTrace (Space d),
      (∀ N m, CountablyBorel (good N m)) ∧ (∀ N m ω, (good N m ω).VertsIn (s08RatPts d)) ∧
      (∀ N m ω ω', (∀ A : PolygonalTrace (Space d), A.VertsIn (s08RatPts d) →
          (s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω A ↔
            s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω' A)) → good N m ω = good N m ω') ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d Rρ Rin) Cn Rin Rw
        N m →
      s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω (good N m ω) ∧
      IsConnected (good N m ω).trace ∧ (good N m ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      (good N m ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
        ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
          (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
          Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)))) ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ (good N m ω).trace, y ∈ cbox x (η / 4)) ∧
      ∀ D : ExtMetric (Space d),
      (∀ (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
        D.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        D.internalSetDist (s08Band (r₀ - η) (r₁ + η))
            {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
            {y | (y : Space d) ∈ (good N m ω).trace} ≤
          ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
            D.len Parm 0 1 := by
  obtain ⟨Crel, c, hC, hc, hspec⟩ := s08_good_valid_spec hd P ρ H X F hX hξ hq0 hq1 hRρ hρ Am Cn hCn hp hmom74 hr₀ hr hη hηr hRw Rin hRin hε hδ hθ
  obtain ⟨good, hB, hQ, hV, hL⟩ := s08_borel_good_cores (countable_s08RatPts d)
    (fun N m ω A => s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω A)
    (fun N m A _ => measurableSet_s08GoodValid P H X hHm hX ξ q Rρ r₀ r₁ η N m A)
    (fun N m => {ω | 2 ≤ m ∧ m < N ∧
      s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) ∧
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d Rρ Rin) Cn Rin Rw
        N m})
    (fun N m ω hω => by
      obtain ⟨hm2, hmN, hsm, hS⟩ := hω
      obtain ⟨A, hA1, hA2⟩ := s08_good_valid_exists hd P ρ H X F hX hξ hq0 hq1 hRρ hρ hr₀ hr hη
        hηr Rin hm2 hmN hsm hS.1.1
      exact ⟨A, hA1, hA2⟩)
  refine ⟨Crel, c, hC, hc, good, hB, hQ, fun N m ω ω' h => hL N m ω ω' fun A hA => h A hA, ?_⟩
  intro N m ω hm2 hmN hsm hS
  have hv := hV N m ω ⟨hm2, hmN, hsm, hS⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := id hv
  exact ⟨hv, h1, h2, h3, h4, fun D hDup hDlow => hspec N m ω hm2 hmN hsm hS _ hv D hDup hDlow⟩

end PositiveQMetric

#print axioms PositiveQMetric.internalSetDist_le_of_rat
#print axioms PositiveQMetric.s08_good_branch_target
#print axioms PositiveQMetric.measurableSet_s08GoodValid
#print axioms PositiveQMetric.s08_good_valid_exists
#print axioms PositiveQMetric.s08_good_valid_spec
#print axioms PositiveQMetric.s08_borel_good_branch
