import PositiveQMetric.S08.GoodBranch

/-!
# T08-VX: the vertex form of §8's good branch

`s08v_good_branch_vertex` is `s08_good_branch_dense` (`S08/GoodBranchMain.lean`) with the vertex
witness kept. The paper (text lines 1703–1714) attaches every arm to an eligible lattice vertex
of the good depth `m`; the landed statement weakened this to the core trace. Here:

* the eligible vertices `E` are the lattice points `latPt (rscale m) z` of the good-cluster
  representatives of the level-`m` cells meeting the test band, with `z ∈ s08Cells (r₁ + η) m`
  (a deterministic finite index set for fixed `m`), all on the connected core trace;
* every arm has a point `Parm s` and a vertex `u ∈ E` with
  `weightedDistanceIn ξ (X N ω) V₂ (Parm s) u ≤ C_rel R_N 2^{-cm} len_D(P)`, where
  `V₂ = s08Band (r₀-η) (r₁+η)`. The point is the one selected by the coordinate averaging
  (`relative_attachment_point`), and the bound is the chain bound `s08_chain_bound` at that point.

The upper comparison `hDup` of the trace form is not needed (the chain bound is already a
constrained LFPP distance). The proof is the landed one with these edits only.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- A lattice point of mesh `rscale m` in `cbox 0 R` has its index in `s08Cells R m`. -/
theorem s08v_index_mem_s08Cells {R : ℝ} (m : ℕ) {z : Zd d}
    (hz : ∀ i, |latPt (rscale m) z i| ≤ R) : z ∈ s08Cells R m := by
  unfold s08Cells
  apply mem_boxF.mpr
  intro i
  have hs := rscale_pos m
  have h1 : |rscale m * ((z i : ℤ) : ℝ)| ≤ R := hz i
  rw [abs_mul, abs_of_pos hs] at h1
  have h2 : |((z i : ℤ) : ℝ)| ≤ R / rscale m := by
    rw [le_div_iff₀ hs]; linarith
  have h3 : R / rscale m ≤ (⌈R / rscale m⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : |((z i : ℤ) : ℝ)| ≤ ((⌈R / rscale m⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h5 : |z i| ≤ ((⌈R / rscale m⌉₊ + 1 : ℕ) : ℤ) := by
    have : ((|z i| : ℤ) : ℝ) ≤ (((⌈R / rscale m⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast at h4 ⊢; exact h4
    exact_mod_cast this
  simpa using h5
set_option maxHeartbeats 1600000 in
/-- **SV-08.5–SV-08.7 on the record outcome, vertex form** (T08-VX). `s08_good_branch_dense` with
the eligible lattice vertices `E` kept: on the core trace, indexed in `s08Cells (r₁ + η) m`, and
every arm attached to one of them in the constrained LFPP distance of `X_N` in `V₂`. The input
(7.4) is replaced by the only consequence the branch uses, the point-quantile bound
`b_n(q) ≤ K_q B_n` (`pointQuantile_le_envelope` derives it from (7.4)). -/
theorem s08v_good_branch_vertex (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (hquant : ∃ Kq : ℝ, 0 < Kq ∧
      ∀ n, pointQuantile P (fun k => X k) ξ q n ≤ Kq * combinedEnvelope Am Cn n)
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d Rρ Rin) Cn Rin Rw
        N m →
      ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∃ (G : PolygonalTrace (Space d)) (E : Finset (Space d)), IsConnected G.trace ∧
        G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal ((2 * d * (2 * goodCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
            (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
            Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)))) ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G.trace, y ∈ cbox x (η / 4)) ∧
        E.Nonempty ∧ (∀ u ∈ E, u ∈ G.trace) ∧
        (∀ u ∈ E, ∃ z ∈ s08Cells (d := d) (r₁ + η) m, u = latPt (rscale m) z) ∧
        ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ E,
            weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η)) (Parm s) u ≤
            ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
              D.len Parm 0 1 := by
  classical
  -- constants fixed before `N, m, ω`
  obtain ⟨Kq, hKq, hbq⟩ := hquant
  set θ := ε + ξ * δ with hθdef
  obtain ⟨C₀, c, hC₀, hc, hrel⟩ := relative_attachment_point (2 * d) 0 hθ
  set Cch := s08ChainConstant d with hCch
  have hCch0 : 0 < Cch := s08ChainConstant_pos d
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
  -- one-sided chains and their eligible vertices
  obtain ⟨rep, hrep, hchain⟩ := s08_chain_bound hd P ρ H X F hX ξ q hξ hq0 hq1 hRρ hρ
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (r := m) (by omega) hmN
  have hs_m := hsm m le_rfl
  -- eligible vertices: the representatives of the level-`m` cells meeting the test band
  let Cm : Finset (Zd d) := (s08Cells r₁ m).filter
    (fun z => ∃ x ∈ s08TestBand (d := d) r₀ r₁, armCellIndex m x = z)
  let Elig : Finset (Zd d) := Cm.image (rep m)
  have hrepV₁ : ∀ x ∈ s08TestBand (d := d) r₀ r₁,
      latPt (rscale m) (rep m (armCellIndex m x)) ∈ V₁ := by
    intro x hx
    have h1 := (hrep m le_rfl hmN (armCellIndex m x)).2
    have h2 := mem_cbox_cellCorner m x
    have hr0 := rscale_pos m
    have hp1 := hpoly1 m
    have hrad : (4 * (1 + (m : ℝ)) ^ 2 + 1) * rscale m < η / 2 := by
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
    have := abs_sub_le (latPt (rscale m) (rep m (armCellIndex m x)) i)
      (latPt (rscale m) (armCellIndex m x) i) (x i)
    rw [abs_sub_comm (latPt (rscale m) (armCellIndex m x) i) (x i)] at this
    nlinarith
  have hElig : ∀ u ∈ Elig, u ∈ infCluster {v | ω ∈ cutoffGoodLabels P X F ξ q
      (cbox 0 (r₁ + η + 1)) N m v} ∧ latPt (rscale m) u ∈ V₁ := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.mp hz
    exact ⟨nice_infCluster_coarse _ _ (hrep m le_rfl hmN _).1, hrepV₁ x hx⟩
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
  -- a test-band point, so that there is an eligible vertex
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
    ⟨armCellIndex m x₀, Finset.mem_filter.mpr ⟨armCellIndex_mem_s08Cells m hx₀.1, x₀, hx₀, rfl⟩,
      rfl⟩⟩
  obtain ⟨G, hGc, hGU, hGelig, hGmass⟩ := s08_good_core hd P ρ H X F hX hξ hq0 hq1
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (m := m) (by omega) hmN hV₁o hV₁c hV₁R
    hbuf₁ hV₂W hT hρT Elig hElig hne
  have hdense : ∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G.trace, y ∈ cbox x (η / 4) := by
    intro x hx
    refine ⟨_, hGelig _ (Finset.mem_image.mpr ⟨armCellIndex m x, Finset.mem_filter.mpr
      ⟨armCellIndex_mem_s08Cells m hx.1, x, hx, rfl⟩, rfl⟩), ?_⟩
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
  have hEtr : ∀ u ∈ Elig.image (latPt (rscale m)), u ∈ G.trace := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    exact hGelig z hz
  have hEidx : ∀ u ∈ Elig.image (latPt (rscale m)),
      ∃ z ∈ s08Cells (d := d) (r₁ + η) m, u = latPt (rscale m) z := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨z, s08v_index_mem_s08Cells m (fun i => ?_), rfl⟩
    have h1 := hV₁R (hElig z hz).2 i
    simp only [PiLp.zero_apply, sub_zero] at h1
    linarith
  refine ⟨G, Elig.image (latPt (rscale m)), hGc, hGU, hGmass, hdense, hne.image _, hEtr, hEidx,
    ?_⟩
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
  have hattach : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      weightedDistanceIn ξ (X N ω) V₂ (Parm s)
          (latPt (rscale m) (rep m (armCellIndex m (Parm s)))) ≤
        ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) := by
    intro s hs
    have hxB : Parm s ∈ s08TestBand (d := d) r₀ r₁ := hband hs
    have hfit : ∀ j ∈ Finset.Icc m N, tube (chainTubeConstant Rρ) j {Parm s} ⊆ V₂ ∩ V₂ := by
      intro j hj z hz
      have := s08_tube_fit hRρ ((hsm j (Finset.mem_Icc.mp hj).1).1) hη hxB hz
      exact ⟨this, this⟩
    have h3 := hchain (U := V₂) (W := V₂) hV₂W (Parm s) hfit
    have h4 := s08_chain_le_charges hξ.le Cch hCch0.le (fun j => H j ω) (fun j => X j ω) bq hbq0
      (A := chainTubeConstant Rρ) (by unfold chainTubeConstant; linarith) m N (Parm s)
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
    exact h3.trans (ENNReal.ofReal_le_ofReal h4)
  have hmult : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ (Fs : Finset (Fin d → ℤ)) (y : Space d),
      (∑ z ∈ Fs, (cbox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ)).indicator
        (fun _ => (1 : ℝ≥0∞)) y) ≤ (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ≥0∞) := by
    intro ℓ _ Fs y
    have := cornerCube_mult_le (rscale ℓ) (rscale_pos ℓ) (2 * Rin) Fs y
    have hc : ((2 * Rin : ℕ) : ℝ) * rscale ℓ = 2 * Rin * rscale ℓ := by push_cast; ring
    rwa [hc] at this
  obtain ⟨s, hs, -, hpt⟩ := hrel D V₂ Parm hcurve hlen hcont hPV i hσ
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
  refine ⟨s, hs, latPt (rscale m) (rep m (armCellIndex m (Parm s))),
    Finset.mem_image.mpr ⟨rep m (armCellIndex m (Parm s)), Finset.mem_image.mpr
      ⟨armCellIndex m (Parm s), Finset.mem_filter.mpr ⟨armCellIndex_mem_s08Cells m (hband hs).1,
        Parm s, hband hs, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  refine (hattach s hs).trans (hpt.trans ?_)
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

end PositiveQMetric

#print axioms PositiveQMetric.s08v_good_branch_vertex
