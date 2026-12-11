import PositiveQMetric.S08.BorelGood
import PositiveQMetric.S08.FallbackBranchFull
import PositiveQMetric.S08.FallbackBranch

/-!
# SV-08.13: the finite-family network as an exact §6 polygonal graph

Blueprint SV-08.13 ("For any finite family select the individual attaching paths, all ending in the
already fixed connected core. Union them with that core. The union is connected and meets every
arm. SV-08.1's mass subadditivity bounds its mass by the sum of the attachment costs plus the
**one** core mass. … Subdivide their finitely many intersections and overlaps to realize the union
as a finite polygonal graph in the exact §6 sense."), Proposition 8.2, paper lines 1674–1690.

* `s08_good_branch_point`: the point form of SV-08.5–SV-08.6. Some arm point has cell budget at most
  `C_rel R_N 2^{-cm} len_{D_N}(P)` (`relative_attachment_point`, `coordinate_averaging_point`).
* `exists_near_of_rat`: the rational reduction in LFPP form (a core point within LFPP cost
  `budget + ε`).
* `s08_good_poly_attach`: on the record outcome, a valid good core is reached from that arm point
  by a polygonal near-minimizer of mass at most `3 C_rel R_N 2^{-cm} len_{D_N}(P)`.
* `s08_fallback_poly_attach`: the straight segment from the arm's start to the nearby fallback
  lattice vertex, of mass at most `(√d/2)/(r₁-r₀) 2^{-bL} len_{D_N}(P)`.
* `s08_network`: core plus attachments is one connected exact polygonal network containing the core
  and the attached points, with mass at most the core mass plus the attachment masses.
-/

noncomputable section
open Set MeasureTheory Filter Topology HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

set_option maxHeartbeats 1600000 in
/-- **SV-08.5–SV-08.6, point form.** On the record outcome, every crossing arm has a point whose
cell budget is at most `C_rel R_N 2^{-cm} len_{D_N}(P)`. -/
theorem s08_good_branch_point (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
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
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        ∃ s ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d)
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
  set Cch := s08ChainConstant d with hCch
  have hCch0 : 0 < Cch := s08ChainConstant_pos d
  set Kc := Cch * (Kq + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  set CJ : ℝ := (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ) with hCJ
  have hCJ0 : 0 ≤ CJ := Nat.cast_nonneg _
  set τ := (r₁ - r₀) / 4 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  refine ⟨C₀ * Kc * (CJ + 1) / (2 * τ), c, by positivity, hc, ?_⟩
  intro N m ω hm2 hmN hsmall hω D hDup hDlow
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
  -- the cell budget of an arm point is the sum of its cell charges
  have hsumpt : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
        (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N (Parm s)) =
        ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) := by
    intro s hs
    have hxB : Parm s ∈ s08TestBand (d := d) r₀ r₁ := hband hs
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
  obtain ⟨s, hs, -, hmain⟩ := hrel D V₂ Parm hcurve hlen hcont hPV i hσ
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


/-- **Rational reduction, LFPP form.** Under the hypotheses of `internalSetDist_le_of_rat`, for
every `ε > 0` the point `x` is joined inside `U` to a point of `T` at constrained LFPP cost at most
`b x + ε`. -/
theorem exists_near_of_rat {ξ : ℝ} (hξ : 0 ≤ ξ) (f : C(Space d, ℝ)) {U : Set (Space d)}
    (hU : IsOpen U) (T : Set (Space d)) (Sl : Finset ℕ) (b : Space d → ℝ≥0∞) {x : Space d}
    (hx : x ∈ U) (hb : ∀ y, (∀ j ∈ Sl, armCellIndex j y = armCellIndex j x) → b y = b x)
    {rW : ℝ} (hrW : 0 < rW)
    (hrat : ∀ y ∈ range HigherDimLFPP.ratPt, y ∈ U → y ∈ cbox x rW →
      ∃ v ∈ T, ∃ _ : v ∈ U, weightedDistanceIn ξ f U y v ≤ b y)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ v ∈ T, v ∈ U ∧ weightedDistanceIn ξ f U x v ≤ b x + ε := by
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
  refine ⟨v, hvT, hvU, ?_⟩
  calc weightedDistanceIn ξ f U x v
      ≤ weightedDistanceIn ξ f U x y + weightedDistanceIn ξ f U y v :=
        weightedDistanceIn_triangle ξ f.continuous U x y v
    _ ≤ (ε : ℝ≥0∞) + b x := add_le_add hseg hbound
    _ = b x + ε := add_comm _ _

/-- The weighted mass of a straight attaching segment is at most its length times the maximal
weight on it. -/
theorem segmentTrace_mass_le_exp {ξ : ℝ} (φ : C(Space d, ℝ)) (p v : Space d) {M : ℝ}
    (hM : ∀ z ∈ segment ℝ p v, ξ * φ z ≤ M) :
    (segmentTrace p v).mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
      ENNReal.ofReal (Real.exp M * ‖v - p‖) := by
  refine (segmentTrace_mass_le p v _).trans ?_
  rw [← lfppLen_segPath_eq_hausdorff ξ φ.continuous.measurable p v]
  refine (le_of_eq (HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous
    (isPcwC1Path_segPath p v))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply lfppLength_segPath_le φ.continuous p v
  intro u hu
  apply Real.exp_le_exp.mpr
  apply hM
  rw [segPath_eq_lineMap, segment_eq_image_lineMap]
  exact ⟨u, hu, rfl⟩

/-- `Q` attaches the point `p` to the core `G`: either `p` already lies on the core and `Q` is empty,
or `Q` is connected, passes through `p` and meets the core. -/
def S08Attaches (G Q : PolygonalTrace (Space d)) (p : Space d) : Prop :=
  (Q.trace = ∅ ∧ p ∈ G.trace) ∨ (IsConnected Q.trace ∧ p ∈ Q.trace ∧ (Q.trace ∩ G.trace).Nonempty)

/-- **SV-08.13, one-core network.** Adjoining attachments to one connected core gives a connected
exact polygonal network containing the core and every attached point, whose mass is at most the
core mass plus the attachment masses (the core counted once). -/
theorem s08_network {k : ℕ} (G : PolygonalTrace (Space d)) (Q : Fin k → PolygonalTrace (Space d))
    (p : Fin k → Space d) (hG : IsConnected G.trace) (hQ : ∀ j, S08Attaches G (Q j) (p j))
    (w : Space d → ℝ≥0∞) :
    IsConnected (G.append (PolygonalTrace.unionFinset Finset.univ Q)).trace ∧
      G.trace ⊆ (G.append (PolygonalTrace.unionFinset Finset.univ Q)).trace ∧
      (∀ j, p j ∈ (G.append (PolygonalTrace.unionFinset Finset.univ Q)).trace) ∧
      (G.append (PolygonalTrace.unionFinset Finset.univ Q)).trace = G.trace ∪ ⋃ j, (Q j).trace ∧
      (G.append (PolygonalTrace.unionFinset Finset.univ Q)).mass w ≤
        G.mass w + ∑ j, (Q j).mass w := by
  have htr : (G.append (PolygonalTrace.unionFinset Finset.univ Q)).trace =
      G.trace ∪ ⋃ j, (Q j).trace := by
    simp only [PolygonalTrace.trace_append, PolygonalTrace.trace_unionFinset, Finset.mem_univ,
      iUnion_true]
  refine ⟨?_, ?_, fun j => ?_, htr, ?_⟩
  · rw [htr]
    obtain ⟨g, hg⟩ := hG.nonempty
    refine ⟨⟨g, Or.inl hg⟩, ?_⟩
    apply isPreconnected_of_forall g
    intro y hy
    rcases hy with hy | hy
    · exact ⟨G.trace, subset_union_left, hg, hy, hG.isPreconnected⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      rcases hQ j with ⟨h0, -⟩ | ⟨hc, -, ⟨z, hzQ, hzG⟩⟩
      · rw [h0] at hj; simp at hj
      · refine ⟨G.trace ∪ (Q j).trace,
          union_subset_union_right _ (subset_iUnion (fun j => (Q j).trace) j), Or.inl hg,
          Or.inr hj, ?_⟩
        exact hG.isPreconnected.union z hzG hzQ hc.isPreconnected
  · rw [htr]; exact subset_union_left
  · rw [htr]
    rcases hQ j with ⟨-, hp⟩ | ⟨-, hp, -⟩
    · exact Or.inl hp
    · exact Or.inr (mem_iUnion.mpr ⟨j, hp⟩)
  · calc (G.append (PolygonalTrace.unionFinset Finset.univ Q)).mass w
        ≤ G.mass w + (PolygonalTrace.unionFinset Finset.univ Q).mass w :=
          PolygonalTrace.mass_append_le _ _ w
      _ ≤ G.mass w + ∑ j, (Q j).mass w :=
          add_le_add le_rfl (PolygonalTrace.mass_unionFinset_le _ _ w)


/-- **SV-08.6/SV-08.13, polygonal attachment on the record outcome.** For a valid good core `A`,
every crossing arm has a point `P s` and an exact polygonal attachment `Q` from it to `A`, inside the
band, of mass at most `3 C_rel R_N 2^{-cm} len_{D_N}(P)`. -/
theorem s08_good_poly_attach (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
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
        ∃ Q : PolygonalTrace (Space d), ∃ s ∈ Icc (0 : ℝ) 1,
          Q.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧ S08Attaches A Q (Parm s) ∧
          Q.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
            ENNReal.ofReal (3 * Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
              D.len Parm 0 1 := by
  obtain ⟨Crel, c, hC, hc, h⟩ := s08_good_branch_point hd P ρ H X F hX hξ hq0 hq1 hRρ hρ Am Cn hCn hp hmom74 hr₀ hr hη hηr hRw Rin hRin hε hδ hθ
  refine ⟨Crel, c, hC, hc, fun N m ω hm2 hmN hsmall hω A hA D hDup hDlow Parm hcurve hlen hcont
    hband hstart hend => ?_⟩
  obtain ⟨s, hs, hbud⟩ := h N m ω hm2 hmN hsmall hω D hDup hDlow Parm hcurve hlen hcont hband
    hstart hend
  set x := Parm s with hxdef
  set V₂ : Set (Space d) := s08Band (r₀ - η) (r₁ + η) with hV₂
  have hxB : x ∈ s08TestBand (d := d) r₀ r₁ := hband hs
  have hxV : x ∈ V₂ := cbox_subset_s08Band hη hxB (fun i => by simp)
  set bx := s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
    (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N x with hbx
  have hbq0 : ∀ k, 0 ≤ pointQuantile P (fun k => X k) ξ q k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  have hbpos : 0 < bx := by
    rw [hbx]
    unfold s08CellBudget
    have h1 : 0 ≤ ∑ j ∈ Finset.Ico (m + 1) N, s08U ξ (s08ChainConstant d) (H j ω)
        (pointQuantile P (fun k => X k) ξ q (N - j)) (chainTubeConstant Rρ) j (armCellIndex j x) :=
      Finset.sum_nonneg fun j _ => by
        unfold s08U; have := rscale_pos j; have := hbq0 (N - j)
        have := s08ChainConstant_pos d; positivity
    have h2 : 0 < s08U ξ (s08ChainConstant d) (X N ω) 1 (chainTubeConstant Rρ) N
        (armCellIndex N x) := by
      unfold s08U; have := rscale_pos N; have := s08ChainConstant_pos d; positivity
    linarith
  have hK0 : 0 ≤ Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m) := by
    have := (recordRatio_pos Am Cn N).le; positivity
  by_cases hxA : x ∈ A.trace
  · refine ⟨PolygonalTrace.s08Empty, s, hs, by simp, Or.inl ⟨by simp, hxA⟩, ?_⟩
    rw [PolygonalTrace.mass, PolygonalTrace.s08_trace_empty, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  obtain ⟨-, hAV, -, -, hAchain⟩ := hA
  obtain ⟨v, hvA, hvV, hv⟩ := exists_near_of_rat hξ.le (X N ω) (isOpen_s08Band _ _) A.trace
    (Finset.Icc (m + 1) N)
    (fun y => ENNReal.ofReal (s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
      (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y)) hxV
    (fun y hy => by rw [s08CellBudget_congr _ _ _ _ _ _ hmN hy]) (rW := η / 8) (by positivity)
    (fun y hyQ _ hyc => by
      obtain ⟨k, hk, hb⟩ := hAchain y hyQ ⟨x, hxB, hyc⟩
      exact ⟨_, hk, hAV hk, hb⟩) (Real.toNNReal bx) (by simpa using hbpos)
  have hv' : weightedDistanceIn ξ (X N ω) V₂ x v ≤ ENNReal.ofReal (2 * bx) := by
    refine hv.trans (le_of_eq ?_)
    rw [show (2 : ℝ) * bx = bx + bx by ring, ENNReal.ofReal_add hbpos.le hbpos.le]
    simp only [hbx, ENNReal.ofReal]
  have hj : PcwJoined V₂ x v := by
    by_contra hnj
    rw [weightedDistanceIn_eq_top ξ _ hnj] at hv'
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hv')
  have hlt : lfppDistOn ξ (X N ω) V₂ x v < 3 * bx := by
    rw [weightedDistanceIn_eq_ofReal ξ (X N ω).continuous hj] at hv'
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv'
    linarith
  have hxv : x ≠ v := fun h => hxA (h ▸ hvA)
  obtain ⟨Q, hQV, hQc, hxQ, hvQ, hQm⟩ := exists_polygonal_realization (isOpen_s08Band _ _) hxv hj
    hlt
  refine ⟨Q, s, hs, hQV, Or.inr ⟨hQc, hxQ, v, hvQ, hvA⟩, hQm.trans ?_⟩
  rw [show (3 : ℝ) * bx = 3 * bx by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    show 3 * Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m) =
      3 * (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
  exact mul_le_mul' le_rfl hbud


/-- **SV-08.9/SV-08.13, polygonal attachment on the fallback branch.** Every crossing arm is joined
from its initial point to the canonical fallback lattice by a straight segment inside the band, of
mass at most `(√d/2)/(r₁-r₀) · 2^{-bL} len_{D_N}(P)`. -/
theorem s08_fallback_poly_attach (hd : 3 ≤ d) {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hη : 0 < η) (hηr : η ≤ r₀) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (J₀ : ℕ)
    (hJ₀η : rscale J₀ ≤ η / 4) (hJ₀r : rscale J₀ ≤ r₀ / 4) (N L : ℕ) (φ : C(Space d, ℝ)) :
    ∀ D : ExtMetric (Space d),
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ φ x y) ≤ D (x, y)) →
      ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        ∃ Q : PolygonalTrace (Space d), Q.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
          S08Attaches (s08FbLattice r₀ r₁ η (armFallbackDepth N L J₀ b ξ
            (sSup (φ '' cbox 0 (r₁ + η))) (sInf (φ '' cbox 0 (r₁ + η))))) Q (Parm 0) ∧
          Q.mass (fun z => ENNReal.ofReal (Real.exp (ξ * φ z))) ≤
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
  intro D hDlow Parm hcurve hband hstart hend
  have hp : Parm 0 ∈ s08TestBand (d := d) r₀ r₁ := hband ⟨le_rfl, zero_le_one⟩
  obtain ⟨v, hvG, hvp⟩ := hnear (Parm 0) hp
  have hP0c : Parm 0 ∈ cbox (Parm 0) (h / 2) := fun i => by
    simp only [sub_self, abs_zero]; positivity
  have hsegC : segment ℝ (Parm 0) v ⊆ cbox (Parm 0) (h / 2) :=
    (HigherDimLQGMetric.DGZ.cmp_convex_cbox _ _).segment_subset hP0c hvp
  have hCV : cbox (Parm 0) (h / 2) ⊆ s08Band (r₀ - η) (r₁ + η) :=
    cbox_subset_s08Band (by linarith [hhJ₀.trans hJ₀η]) hp
  have hCΩ : cbox (Parm 0) (h / 2) ⊆ Ω₀ := fun y hy i => by
    have h1 := hy i
    have h2 := hp.1 i
    simp only [PiLp.zero_apply, sub_zero]
    have := abs_sub_abs_le_abs_sub (y i) (Parm 0 i)
    linarith [hhJ₀.trans hJ₀η]
  have hQV : (segmentTrace (Parm 0) v).trace ⊆ s08Band (r₀ - η) (r₁ + η) :=
    (segmentTrace_trace_subset _ _).trans (hsegC.trans hCV)
  have hatt : S08Attaches (fbLattice (0 : Space d) hh (fun _ => -(fbOuterIdx r₁ η h : ℤ))
      (fun _ => (fbOuterIdx r₁ η h : ℤ)) (fbInnerIdx r₀ η h)) (segmentTrace (Parm 0) v)
      (Parm 0) := by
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
      ENNReal.ofReal (Real.sqrt d / 2 * h * Real.exp (ξ * S)) := by
    refine (segmentTrace_mass_le_exp φ (Parm 0) v (M := ξ * S)
      (fun z hz => mul_le_mul_of_nonneg_left (hle_S z (hCΩ (hsegC hz))) hξ.le)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h5 : ‖v - Parm 0‖ ≤ Real.sqrt d * (h / 2) :=
      HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hvp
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

end PositiveQMetric

#print axioms PositiveQMetric.s08_good_branch_point
#print axioms PositiveQMetric.exists_near_of_rat
#print axioms PositiveQMetric.s08_network
#print axioms PositiveQMetric.s08_good_poly_attach
#print axioms PositiveQMetric.s08_fallback_poly_attach
