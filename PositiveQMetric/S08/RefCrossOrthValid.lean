import PositiveQMetric.S08.OrthantBorel
import PositiveQMetric.S08.RefCrossProp

/-!
# The orthant core with a prescribed coordinate crossing: valid cores (PR-SV-08, round 4)

The orthant analogue of round 3's `RefCrossGood`. The orthant good core of round 1 is selected as the
first coded graph passing the validity test `s08OrthValid`, which asks for `η/4`-density only in
`s08TestBand r₀ r₁ ∩ orthant`. Here:

* `s08OrthValidW`: the validity test together with `η/4`-density in the widened band
  `s08TestBand r₀ (r₁ + η/4) ∩ orthant`. The extra clause reads no field, so the test stays Borel
  (`measurableSet_s08OrthValidW`) and local;
* `s08_orth_valid_exists_window`: round 1's `s08_orth_valid_exists` with the eligible cells taken from
  `(s08NearBandO ∪ s08TestBand r₀ (r₁ + η/4)) ∩ orthant`. The representatives of the new cells are
  within `< η/4` of their points, so they stay in the inner band `s08Band (r₀ - η/2) (r₁ + η/2)`; all
  other clauses are proved as before;
* `s08_orth_borel_good_branch_window`: round 1's `s08_orth_borel_good_branch` for `s08OrthValidW`.
-/

noncomputable section
open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **The orthant validity test with the widened density.** -/
def s08OrthValidW {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ q Rρ r₀ r₁ η : ℝ) (clipped : Finset (Fin d))
    (sg : Fin d → ℤ) (N m : ℕ) (ω : Ω) (A : PolygonalTrace (Space d)) : Prop :=
  s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A ∧
    ∀ x ∈ s08TestBand (d := d) r₀ (r₁ + η / 4) ∩ s08Orthant clipped sg, ∃ y ∈ A.trace,
      y ∈ cbox x (η / 4)

theorem measurableSet_s08OrthValidW {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (hHm : ∀ t, Measurable (H t)) (hX : ∀ t, Measurable (X t))
    (ξ q Rρ r₀ r₁ η : ℝ) (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (N m : ℕ)
    (A : PolygonalTrace (Space d)) :
    MeasurableSet {ω | s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A} :=
  (measurableSet_s08OrthValid P H X hHm hX ξ q Rρ r₀ r₁ η clipped sg N m A).inter
    (MeasurableSet.const _)

theorem s08OrthValidW_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ q Rρ r₀ r₁ η : ℝ) (clipped : Finset (Fin d))
    (sg : Fin d → ℤ) (N m : ℕ) {ω ω' : Ω} (A : PolygonalTrace (Space d))
    (h : s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A ↔
      s08OrthValid P H X ξ q Rρ r₀ r₁ η clipped sg N m ω' A) :
    s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A ↔
      s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω' A :=
  and_congr h Iff.rfl

set_option maxHeartbeats 1600000 in
/-- **`s08_orth_valid_exists` with the widened density**: a coded core exists on the record outcome that
passes the validity test and is `η/4`-dense in the widened band `s08TestBand r₀ (r₁ + η/4) ∩ orthant`
(its eligible cells also cover the widened band). -/
theorem s08_orth_valid_exists_window (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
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
      s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A := by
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
  have hnearW' : ∀ y ∈ s08NearBandO r₀ r₁ η clipped sg ∪ s08TestBand (d := d) r₀ (r₁ + η / 4),
      ∀ i, |y i| ≤ r₁ + η := by
    rintro y (hy | hy) i
    · exact hnearW y hy i
    · have := hy.1 i; linarith
  let Cm : Finset (Zd d) := (s08Cells (r₁ + η) m).filter
    (fun z => ∃ x ∈ (s08NearBandO r₀ r₁ η clipped sg ∪ s08TestBand (d := d) r₀ (r₁ + η / 4)) ∩
      s08Orthant clipped sg, armCellIndex m x = z)
  let Elig : Finset (Zd d) := Cm.image (rep m)
  have hrepV₁ : ∀ y ∈ (s08NearBandO r₀ r₁ η clipped sg ∪ s08TestBand (d := d) r₀ (r₁ + η / 4)) ∩
      s08Orthant clipped sg, latPt (rscale m) (rep m (armCellIndex m y)) ∈ V₁ := by
    rintro y ⟨hyU, hyO⟩
    rcases hyU with ⟨x, hx, hyx⟩ | hyW
    swap
    · have h1 := (hrep m le_rfl hmN (armCellIndex m y)).2.2 y hyO rfl
      have hr0 := rscale_pos m
      have hp1 := hpoly1 m
      have hrad : (4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m < η / 4 := by
        have hΛp : 56 * (1 + (m : ℝ)) ^ 2 ≤ s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hΛ' (by positivity)
        have : (4 * (1 + (m : ℝ)) ^ 2 + 19) * rscale m <
            s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 * rscale m :=
          mul_lt_mul_of_pos_right (by linarith) hr0
        linarith [hs_m.1]
      have hsub : s08Band (d := d) (r₀ - η / 4) (r₁ + η / 4 + η / 4) ⊆ V₁ :=
        s08Band_mono (by linarith) (by linarith)
      exact hsub (cbox_subset_s08Band hrad hyW h1)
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
        ⟨Or.inl ⟨x₀, hx₀, fun i => by simp only [sub_self, abs_zero]; positivity⟩, hx₀.2⟩, rfl⟩, rfl⟩⟩
  obtain ⟨G, hGc, hGU, hGelig, hGmass, hGvert⟩ := orthant_good_core hd P ρ H X F hX hξ hq0 hq1
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (m := m) (by omega) hmN hsg hV₁o hV₁c hV₁R
    hfoldU hV₂OW hT hρT Elig hElig hne
  have hmemG : ∀ y ∈ s08NearBandO r₀ r₁ η clipped sg ∩ s08Orthant clipped sg,
      latPt (rscale m) (rep m (armCellIndex m y)) ∈ G.trace := fun y hy =>
    hGelig _ (Finset.mem_image.mpr ⟨armCellIndex m y, Finset.mem_filter.mpr
      ⟨armCellIndex_mem_s08Cells m (hnearW y hy.1), y, ⟨Or.inl hy.1, hy.2⟩, rfl⟩, rfl⟩)
  have hmemW : ∀ y ∈ s08TestBand (d := d) r₀ (r₁ + η / 4) ∩ s08Orthant clipped sg,
      latPt (rscale m) (rep m (armCellIndex m y)) ∈ G.trace := fun y hy =>
    hGelig _ (Finset.mem_image.mpr ⟨armCellIndex m y, Finset.mem_filter.mpr
      ⟨armCellIndex_mem_s08Cells m (hnearW' y (Or.inr hy.1)), y, ⟨Or.inr hy.1, hy.2⟩, rfl⟩, rfl⟩)
  refine ⟨G, hGvert, ⟨hGc, hGU, hGmass, fun x hx => ?_, fun y _ hy => ?_⟩, fun x hx => ?_⟩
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
  · -- widened density
    refine ⟨_, hmemW x hx, ?_⟩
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

/-- **`s08_orth_borel_good_branch` for the strengthened test `s08OrthValidW`** (validity and the widened
density): Borel, local good cores that are `η/4`-dense in the widened band. -/
theorem s08_orth_borel_good_branch_window (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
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
          (s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A ↔
            s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω' A)) →
        good N m ω = good N m ω') ∧
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda (Rρ + 32) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d (Rρ + 32) Rin) Cn
        Rin Rw N m →
      s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω (good N m ω) ∧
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
    (fun N m ω A => s08OrthValidW P H X ξ q Rρ r₀ r₁ η clipped sg N m ω A)
    (fun N m A _ => measurableSet_s08OrthValidW P H X hHm hX ξ q Rρ r₀ r₁ η clipped sg N m A)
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
      obtain ⟨A, hA1, hA2⟩ := s08_orth_valid_exists_window hd P ρ H X F hX hξ hq0 hq1 hRρ hρ hr₀ hr hη
        hηr Rin hsg hm2 hmN hsm' hS.1.1
      exact ⟨A, hA1, hA2⟩)
  refine ⟨Crel, c, hC, hc, good, hB, hQ, fun N m ω ω' h => hL N m ω ω' fun A hA => h A hA, ?_⟩
  intro N m ω hm2 hmN hsm hS
  have hv := hV N m ω ⟨hm2, hmN, hsm, hS⟩
  exact ⟨hv, fun D hDup hDlow => hspec N m ω hm2 hmN hsm hS _ hv.1 D hDup hDlow⟩

end PositiveQMetric

#print axioms PositiveQMetric.s08_orth_valid_exists_window
#print axioms PositiveQMetric.s08_orth_borel_good_branch_window
