import PositiveQMetric.S08.Proposition82
import PositiveQMetric.S08.BorelGood
import PositiveQMetric.S08.Network

/-!
# Proposition 8.2 with Borel cores (SV-08.12, SV-08.13)

`proposition_8_2_borel` is `proposition_8_2` (interior cubical template) with the SV-08.12 clauses
that this packet proves:
* the core `𝒦_{N,L}` is a countably Borel graph-valued random variable (countable range, measurable
  fibres): the good cores are the first valid coded graphs (`s08_borel_good_branch`), the fallback is
  the deterministic lattice `s08FbLattice` at the Borel integer fallback depth, and the assembly is the
  three-branch case split at the Borel first good depth (`s08_commonCore_countablyBorel`);
* the core and the budget `Y_{N,L}` read the outcome only through the record indicators and the
  fields `X_N`, `H_t` restricted to the fixed box `cbox 0 (r₁+η+Rρ)` (`s08GoodValid_congr_on`).
  On the regular-split event the records themselves are local (`s08Success_congr`), so core and
  budget read only the fields `F_p`, `X_N`, `H_t` on `cbox 0 (r₁+2η+Rρ+4)`;
* **the finite-family network** (SV-08.13): for every finite family of crossing arms there is one
  connected exact §6 polygonal network containing the core, inside the band, meeting every arm,
  with mass at most `3C R_N 2^{-cL} ∑_j len_{D_N}(P_j) + B_N Y_{N,L}` (the core counted once). The
  attachments are polygonal near-minimizers from the averaged arm point (`s08_good_poly_attach`)
  or straight segments to the fallback lattice (`s08_fallback_poly_attach`), joined by
  `s08_network`.

Noise locality of the record indicators themselves is not proved here: the §3 records contain the
global regular-split event (see the packet report).
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The first good depth reads the outcome only through the record indicators. -/
theorem firstGoodDepth_congr_of_mem {Ω : Type*} {j₀ n : ℕ} {E : ℕ → Set Ω} {ω ω' : Ω}
    (h : ∀ j, ω ∈ E j ↔ ω' ∈ E j) : firstGoodDepth j₀ n E ω = firstGoodDepth j₀ n E ω' := by
  classical
  unfold firstGoodDepth
  have hex : (∃ j, j₀ ≤ j ∧ j ≤ n ∧ ω ∈ E j) ↔ (∃ j, j₀ ≤ j ∧ j ≤ n ∧ ω' ∈ E j) := by
    simp only [h]
  by_cases h1 : ∃ j, j₀ ≤ j ∧ j ≤ n ∧ ω ∈ E j
  · rw [dif_pos h1, dif_pos (hex.mp h1)]
    exact Nat.find_congr' fun {j} => by simp only [h]
  · rw [dif_neg h1, dif_neg fun h2 => h1 (hex.mpr h2)]

/-! ### Field locality of the validity test and of the budgets -/

/-- Constrained LFPP distances read the field only inside the constraint. -/
theorem s08_weightedDistanceIn_congr_on (ξ : ℝ) {φ ψ : Space d → ℝ} {V : Set (Space d)}
    (h : EqOn φ ψ V) (x y : Space d) :
    weightedDistanceIn ξ φ V x y = weightedDistanceIn ξ ψ V x y := by
  unfold weightedDistanceIn HigherDimLQGMetric.fieldDistIn
  apply iInf_congr
  intro P
  unfold HigherDimLQGMetric.lfppLen
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [h (P.2.2 ht)]

theorem supAbs_congr_on {K : Set (Space d)} {f g : C(Space d, ℝ)} (h : ∀ x ∈ K, f x = g x) :
    ConformalDimension.Field.supAbs K f = ConformalDimension.Field.supAbs K g := by
  unfold ConformalDimension.Field.supAbs
  exact iSup_congr fun x => by rw [h x x.2]

theorem PolygonalTrace.mass_congr_on (A : PolygonalTrace (Space d)) {w w' : Space d → ℝ≥0∞}
    (h : ∀ x ∈ A.trace, w x = w' x) : A.mass w = A.mass w' := by
  unfold PolygonalTrace.mass
  exact setLIntegral_congr_fun A.measurableSet_trace h

/-- The charge cubes of points near the test band lie in the fixed box `cbox 0 (r₁+η+Rρ)`. -/
theorem s08_chargeCube_subset {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {Rin : ℕ} {r₀ r₁ η : ℝ} (hη : 0 < η)
    {j : ℕ} (hsm : s08Lambda Rρ Rin * (1 + (j : ℝ)) ^ 2 * rscale j ≤ η / 4) {y : Space d}
    (hy : y ∈ s08NearBand (d := d) r₀ r₁ η) :
    cbox (latPt (rscale j) (armCellIndex j y)) (upCubeR (chainTubeConstant Rρ) j) ⊆
      cbox (0 : Space d) (r₁ + η + Rρ) := by
  obtain ⟨x, hx, hyx⟩ := hy
  have hs := rscale_pos j
  have hp : 1 ≤ (1 + (j : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hRin0 : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
  have hA0 : 0 ≤ chainTubeConstant Rρ := by unfold chainTubeConstant; linarith
  have hΛ : chainTubeConstant Rρ + 2 ≤ s08Lambda Rρ Rin := by unfold s08Lambda; linarith
  have e1 : chainTubeConstant Rρ * (1 + (j : ℝ)) ^ 2 + 2 ≤
      (chainTubeConstant Rρ + 2) * (1 + (j : ℝ)) ^ 2 := by nlinarith
  have e2 : (chainTubeConstant Rρ + 2) * (1 + (j : ℝ)) ^ 2 ≤
      s08Lambda Rρ Rin * (1 + (j : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hΛ (by positivity)
  have hkey : upCubeR (chainTubeConstant Rρ) j + rscale j ≤ η / 4 := by
    unfold upCubeR
    have : (chainTubeConstant Rρ * (1 + (j : ℝ)) ^ 2 + 2) * rscale j ≤
        s08Lambda Rρ Rin * (1 + (j : ℝ)) ^ 2 * rscale j :=
      mul_le_mul_of_nonneg_right (e1.trans e2) hs.le
    nlinarith
  intro z hz i
  have h1 := hz i
  have h2 := mem_cbox_cellCorner j y i
  have h3 := hyx i
  have h4 := hx.1 i
  have t1 := abs_sub_le (z i) (latPt (rscale j) (armCellIndex j y) i) (y i)
  have t2 := abs_sub_le (z i) (y i) (x i)
  have t3 := abs_sub_abs_le_abs_sub (z i) (x i)
  rw [abs_sub_comm (latPt (rscale j) (armCellIndex j y) i) (y i)] at t1
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-- **SV-08.12, field locality of the validity test.** At a depth `m < N` with the smallness
condition, the validity test reads `X_N` and the coarse fields `H_t` only on the fixed box
`cbox 0 (r₁+η+Rρ)`. -/
theorem s08GoodValid_congr_on {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ q : ℝ) {Rρ : ℝ} (hRρ : 0 ≤ Rρ) {r₀ r₁ η : ℝ}
    (hη : 0 < η) {Rin : ℕ} {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m < N)
    (hsmall : s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ η / 4) {ω ω' : Ω}
    (hXe : ∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), X N ω z = X N ω' z)
    (hHe : ∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), H t ω z = H t ω' z)
    (A : PolygonalTrace (Space d)) :
    s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω A ↔ s08GoodValid P H X ξ q Rρ r₀ r₁ η N m ω' A := by
  have hV₂K : s08Band (d := d) (r₀ - η) (r₁ + η) ⊆ cbox (0 : Space d) (r₁ + η + Rρ) :=
    fun z hz i => ((s08Band_subset_cbox _ _ hz) i).trans (by linarith)
  have hwd : ∀ y v, weightedDistanceIn ξ (X N ω) (s08Band (r₀ - η) (r₁ + η)) y v =
      weightedDistanceIn ξ (X N ω') (s08Band (r₀ - η) (r₁ + η)) y v :=
    fun y v => s08_weightedDistanceIn_congr_on ξ (fun z hz => hXe z (hV₂K hz)) y v
  have hsupH : sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)) = sSup ((H m ω') '' cbox 0 (r₁ + η + Rρ)) :=
    (sSup_image_congr fun z hz => hHe _ z hz).1
  have hsmj : ∀ j, m ≤ j → s08Lambda Rρ Rin * (1 + (j : ℝ)) ^ 2 * rscale j ≤ η / 4 := by
    intro j hj
    have hanti := poly_rscale_anti hm2 hj
    have hΛ0 : 0 ≤ s08Lambda Rρ Rin := by
      unfold s08Lambda chainTubeConstant; have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _; linarith
    calc s08Lambda Rρ Rin * (1 + (j : ℝ)) ^ 2 * rscale j
        = s08Lambda Rρ Rin * ((1 + (j : ℝ)) ^ 2 * rscale j) := by ring
      _ ≤ s08Lambda Rρ Rin * ((1 + (m : ℝ)) ^ 2 * rscale m) :=
          mul_le_mul_of_nonneg_left hanti hΛ0
      _ = s08Lambda Rρ Rin * (1 + (m : ℝ)) ^ 2 * rscale m := by ring
      _ ≤ η / 4 := hsmall
  have hbud : ∀ y ∈ s08NearBand (d := d) r₀ r₁ η,
      s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω) (X N ω)
        (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y =
      s08CellBudget ξ (s08ChainConstant d) (fun j => H j ω') (X N ω')
        (pointQuantile P (fun k => X k) ξ q) (chainTubeConstant Rρ) m N y := by
    intro y hy
    unfold s08CellBudget s08U
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      rw [(sSup_image_congr fun z hz =>
        hHe _ z (s08_chargeCube_subset hRρ hη (hsmj j (by omega)) hy hz)).1]
    · rw [(sSup_image_congr fun z hz =>
        hXe z (s08_chargeCube_subset hRρ hη (hsmj N hmN.le) hy hz)).1]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, fun y hyQ hy => ?_⟩
    · have hm : A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) =
          A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω' z))) :=
        A.mass_congr_on fun z hz => by rw [hXe z (hV₂K (h2 hz))]
      rw [← hm, ← hsupH]
      exact h3
    · obtain ⟨k, hk, hb⟩ := h5 y hyQ hy
      exact ⟨k, hk, by rw [← hwd, ← hbud y hy]; exact hb⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, fun y hyQ hy => ?_⟩
    · have hm : A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) =
          A.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω' z))) :=
        A.mass_congr_on fun z hz => by rw [hXe z (hV₂K (h2 hz))]
      rw [hm, hsupH]
      exact h3
    · obtain ⟨k, hk, hb⟩ := h5 y hyQ hy
      exact ⟨k, hk, by rw [hwd, hbud y hy]; exact hb⟩

/-! ### Field locality of the records (on the regular-split event) -/

theorem s08_lfppDistOn_congr {ζ : ℝ} {φ ψ : Space d → ℝ} {V : Set (Space d)}
    (h : ∀ z ∈ V, φ z = ψ z) (x y : Space d) : lfppDistOn ζ φ V x y = lfppDistOn ζ ψ V x y := by
  unfold lfppDistOn
  congr 1
  funext γ
  unfold lfppLength
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [h _ (γ.2.2 ht)]

theorem rscale_le_one (m : ℕ) : rscale m ≤ 1 := by
  unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The §3 good labels read the fine fields only on `cbox 0 (R+2)` when the inspection set lies in
`cbox 0 R`. -/
theorem cutoffGoodLabels_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ)
    {Wplus : Set (Space d)} {R : ℝ} (hW : Wplus ⊆ cbox 0 R) (n m : ℕ) (v : Zd d) {ω ω' : Ω}
    (hF : ∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (R + 2), F p ω z = F p ω' z) :
    ω ∈ cutoffGoodLabels P X F ξ q Wplus n m v ↔ ω' ∈ cutoffGoodLabels P X F ξ q Wplus n m v := by
  simp only [cutoffGoodLabels, mem_iInter]
  refine forall_congr' fun hmn => ?_
  simp only [fineGoodLabel, meshGood, mem_setOf_eq]
  by_cases hv : latPt (rscale m) v ∈ Wplus
  · have hbox : ∀ z ∈ obox (latPt (rscale m) v) (2 * rscale m),
        F (natCutoffs m n hmn) ω z = F (natCutoffs m n hmn) ω' z := by
      intro z hz
      apply hF
      intro i
      have h1 := hz i
      have h2 := hW hv i
      have h3 := rscale_le_one m
      simp only [PiLp.zero_apply, sub_zero] at h2 ⊢
      have := abs_sub_abs_le_abs_sub (z i) (latPt (rscale m) v i)
      linarith
    simp only [hv, not_true_eq_false, false_or]
    exact forall_congr' fun v' => imp_congr_right fun _ => by
      rw [s08_lfppDistOn_congr hbox]
  · simp only [hv, not_false_eq_true, true_or]

/-- On the regular-split event, the §3 good-mesh event reads the fine fields only on
`cbox 0 (R+2)`. -/
theorem sourceGoodMeshEvent_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ))
    (ξ q : ℝ) {Wplus : Set (Space d)} {R : ℝ} (hW : Wplus ⊆ cbox 0 R) (M n : ℕ) {ω ω' : Ω}
    (hω : ω ∈ regularSplitEvent P ρ H X F) (hω' : ω' ∈ regularSplitEvent P ρ H X F)
    (hF : ∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (R + 2), F p ω z = F p ω' z) :
    ω ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n ↔
      ω' ∈ sourceGoodMeshEvent P ρ H X F ξ q Wplus M n := by
  have hG : ∀ k, {v | ω ∈ cutoffGoodLabels P X F ξ q Wplus n k v} =
      {v | ω' ∈ cutoffGoodLabels P X F ξ q Wplus n k v} := fun k =>
    Set.ext fun v => cutoffGoodLabels_congr P X F ξ q hW n k v hF
  have hN : ∀ k, {v | ω ∈ cutoffNiceLabels P X F ξ q Wplus n k v} =
      {v | ω' ∈ cutoffNiceLabels P X F ξ q Wplus n k v} := by
    intro k
    rw [cutoffNiceLabels, meshNice_sites, meshNice_sites, hG k, hG (k + 1)]
  simp only [sourceGoodMeshEvent, goodMeshEvent, mem_inter_iff, mem_setOf_eq, hG, hN]
  exact ⟨fun h => ⟨hω', h.2⟩, fun h => ⟨hω, h.2⟩⟩

theorem s08LowerRec_congr {Ω : Type*} (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ ε : ℝ)
    (Cn : ℕ → ℝ) {Rin : ℕ} (hRin : 0 < Rin) {Rw : ℝ} (hRw : 0 ≤ Rw) (N ℓ : ℕ) {ω ω' : Ω}
    (hF : ∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (Rw + 2 + 2 * Rin), F p ω z = F p ω' z) :
    ω ∈ s08LowerRec F ξ ε Cn Rin Rw N ℓ ↔ ω' ∈ s08LowerRec F ξ ε Cn Rin Rw N ℓ := by
  simp only [s08LowerRec, mem_iInter, mem_setOf_eq]
  refine forall_congr' fun h => forall₂_congr fun z hz => ?_
  have hs := rscale_pos ℓ
  have hs1 := rscale_le_one ℓ
  have hRin1 : (1 : ℝ) ≤ Rin := by exact_mod_cast hRin
  rw [acrossDist_congr (F _ ω).continuous (F _ ω').continuous
    (by nlinarith : (Rin : ℝ) * rscale ℓ < 2 * Rin * rscale ℓ) fun y hy => hF _ y fun i => ?_]
  have h1 := hy.1 i
  have h2 := s08Cells_corner_le hRw hz i
  simp only [PiLp.zero_apply, sub_zero]
  have := abs_sub_abs_le_abs_sub (y i) (latPt (rscale ℓ) z i)
  nlinarith

theorem s08OscRec_congr {Ω : Type*} (G : Ω → C(Space d, ℝ)) (Rw A δ : ℝ) (ℓ : ℕ) {ω ω' : Ω}
    (hG : ∀ z ∈ cbox (0 : Space d) Rw, G ω z = G ω' z) :
    ω ∈ s08OscRec G Rw A δ ℓ ↔ ω' ∈ s08OscRec G Rw A δ ℓ := by
  simp only [s08OscRec, mem_setOf_eq]
  exact forall₂_congr fun x hx => forall₂_congr fun y hy => imp_congr_right fun _ => by
    rw [hG x hx, hG y hy]

/-- **Locality of the SV-08.4 records.** On the regular-split event, membership in the success
event reads only the fine fields on `cbox 0 (R+2)` (with `Wplus ⊆ cbox 0 R`) and on
`cbox 0 (Rw+2+2Rin)`, and the fields `H_ℓ`, `X_N` on the working cube `cbox 0 Rw`. -/
theorem s08Success_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ρ : Mollifier d)
    (H X : ℝ≥0 → Ω → C(Space d, ℝ)) (F : CutoffPair → Ω → C(Space d, ℝ)) (ξ q : ℝ)
    {Wplus : Set (Space d)} (ε δ A : ℝ) (Cn : ℕ → ℝ) {Rin : ℕ} (hRin : 0 < Rin) {Rw R : ℝ}
    (hRw : 0 ≤ Rw) (hW : Wplus ⊆ cbox 0 R) (N m : ℕ) {ω ω' : Ω}
    (hω : ω ∈ regularSplitEvent P ρ H X F) (hω' : ω' ∈ regularSplitEvent P ρ H X F)
    (hF₁ : ∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (R + 2), F p ω z = F p ω' z)
    (hF : ∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (Rw + 2 + 2 * Rin), F p ω z = F p ω' z)
    (hH : ∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) Rw, H t ω z = H t ω' z)
    (hX : ∀ z ∈ cbox (0 : Space d) Rw, X N ω z = X N ω' z) :
    ω ∈ s08Success P ρ H X F ξ q Wplus ε δ A Cn Rin Rw N m ↔
      ω' ∈ s08Success P ρ H X F ξ q Wplus ε δ A Cn Rin Rw N m := by
  have hRin0 : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
  have hsrc := sourceGoodMeshEvent_congr P ρ H X F ξ q hW (m + 1) N hω hω' hF₁
  simp only [s08Success, mem_inter_iff, mem_iInter]
  rw [hsrc, s08OscRec_congr (X N) Rw A δ N hX]
  refine and_congr (and_congr Iff.rfl (forall₂_congr fun ℓ _ => and_congr
    (s08LowerRec_congr F ξ ε Cn hRin hRw N ℓ hF) (s08OscRec_congr (H ℓ) Rw A δ ℓ (hH ℓ)))) Iff.rfl

set_option maxHeartbeats 1600000 in
/-- **Proposition 8.2 with the SV-08.12 clauses** (interior cubical template): as
`proposition_8_2`, and moreover the core is a countably Borel graph-valued random variable, and the
core and the budget read the outcome only through the record indicators `E N j` and the fields
`X_N`, `H_t` on the fixed box `cbox 0 (r₁+η+Rρ)` (two outcomes with the same records and the same
fields on that box have the same core and budget). -/
theorem proposition_8_2_borel (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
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
    (D : ℕ → Ω → ExtMetric (Space d))
    (hDup : ∀ (N : ℕ) (ω : Ω) (U : Set (Space d)), IsOpen U → ∀ (x y : Space d) (hx : x ∈ U) (hy : y ∈ U),
      (D N ω).internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) U x y)
    (hDlow : ∀ (N : ℕ) (ω : Ω) (x y : Space d),
      ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D N ω (x, y)) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (E : ℕ → ℕ → Set Ω) (core : ℕ → ℕ → Ω → PolygonalTrace (Space d))
      (Y : ℕ → ℕ → Ω → ℝ≥0∞),
      (∀ N j, MeasurableSet (E N j)) ∧ (∀ N L, CountablyBorel (core N L)) ∧
      (∀ N L ω ω', L₀ ≤ L → (∀ j, ω ∈ E N j ↔ ω' ∈ E N j) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), X N ω z = X N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), H t ω z = H t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ (N L : ℕ) (ω ω' : Ω), L₀ ≤ L → ω ∈ regularSplitEvent P ρ H X F →
        ω' ∈ regularSplitEvent P ρ H X F →
        (∀ (p : CutoffPair), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 4), F p ω z = F p ω' z) →
        (∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 4), X N ω z = X N ω' z) →
        (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + 2 * η + Rρ + 4), H t ω z = H t ω' z) →
        core N L ω = core N L ω' ∧ Y N L ω = Y N L ω') ∧
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ ω, Y N L ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ N L ω, L₀ ≤ L →
        IsConnected (core N L ω).trace ∧ (core N L ω).trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
        (core N L ω).mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal (combinedEnvelope Am Cn N) * Y N L ω ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ (core N L ω).trace, y ∈ cbox x (η / 4)) ∧
        (∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, (D N ω).IsCurve (Parms j) 0 1 ∧
            (D N ω).len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁) ∧ (∀ i, |Parms j 0 i| ≤ r₀) ∧
            (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ (core N L ω).trace ⊆ net.trace ∧
            net.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
            (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
            net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
              ENNReal.ofReal (3 * C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, (D N ω).len (Parms j) 0 1 + ENNReal.ofReal (combinedEnvelope Am Cn N) * Y N L ω) ∧
        ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η))
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ (core N L ω).trace} ≤
            ENNReal.ofReal (C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
              (D N ω).len Parm 0 1 := by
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
  set Aosc := s08OscConst d Rρ 1 with hAosc
  have hAosc0 : 0 < Aosc := by
    rw [hAosc]; unfold s08OscConst chainTubeConstant
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    push_cast; positivity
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
  obtain ⟨Crel, cg, hCrel, hcg, good, hgB, -, hgL, hgood⟩ := s08_borel_good_branch hd P ρ H X F hX
    hHm hξ hq0 hq1 hRρ hρ Am Cn hCn hp h74 hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos hε0
    hδ0 hθ
  obtain ⟨Crel₂, c₂, hCrel₂, hc₂, hgpoly⟩ := s08_good_poly_attach hd P ρ H X F hX hξ hq0 hq1 hRρ hρ
    Am Cn hCn hp h74 hr₀ hr hη hηr (Rw := r₁ + 2 * η) le_rfl 1 one_pos hε0 hδ0 hθ
  -- smallness of the good depths and the fallback mesh
  have hΛ0 : 0 ≤ s08Lambda Rρ 1 := by unfold s08Lambda chainTubeConstant; push_cast; linarith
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
  obtain ⟨Ag, hAg, hgm⟩ := good_mass_normalize d B hB hK73 (fun N m hmN => (h73' N m hmN).2.2)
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
  let fbC : ℕ → ℕ → Ω → PolygonalTrace (Space d) := fun N L ω => s08FbLattice r₀ r₁ η (Jf N L ω)
  have hfbB : ∀ N L, CountablyBorel (fbC N L) := fun N L =>
    CountablyBorel.comp_nat (s08FbLattice r₀ r₁ η) (hJf N L)
  let coreE : ℕ → ℕ → Ω → PolygonalTrace (Space d) := fun N L =>
    s08CommonCore (N - 1) L (M N L) (good N) (fbC N L)
  -- the constants
  set C := max (max Crel Crel₂) (Real.sqrt d / 2 / (r₁ - r₀)) + 1 with hCdef
  set c := min (min cg c₂) 1 with hcdef
  have hCC : Crel ≤ C := by
    have := le_max_left (max Crel Crel₂) (Real.sqrt d / 2 / (r₁ - r₀))
    have := le_max_left Crel Crel₂; linarith
  have hCC₂ : Crel₂ ≤ C := by
    have := le_max_left (max Crel Crel₂) (Real.sqrt d / 2 / (r₁ - r₀))
    have := le_max_right Crel Crel₂; linarith
  have hCCf : Real.sqrt d / 2 / (r₁ - r₀) ≤ C := by
    have := le_max_right (max Crel Crel₂) (Real.sqrt d / 2 / (r₁ - r₀)); linarith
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
  have hfbcoef : ∀ (N L : ℕ), Real.sqrt d / 2 / (r₁ - r₀) * Real.exp (-(1 * L) * Real.log 2) ≤
      C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
    intro N L
    have hexp : Real.exp (-(1 * L) * Real.log 2) ≤ Real.exp (-(c * Real.log 2) * L) := by
      apply Real.exp_le_exp.mpr
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith [mul_le_mul_of_nonneg_right hc1 (mul_nonneg hL0 hlog2.le)]
    calc Real.sqrt d / 2 / (r₁ - r₀) * Real.exp (-(1 * L) * Real.log 2)
        ≤ C * 1 * Real.exp (-(c * Real.log 2) * L) := by
          rw [mul_one]; exact mul_le_mul hCCf hexp (Real.exp_pos _).le hC.le
      _ ≤ C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L) := by
          gcongr; exact one_le_recordRatio Am Cn N
  -- one core per outcome, on the good branch or the fallback branch
  have hcore : ∀ (N L : ℕ) (ω : Ω), L₀ ≤ L → ∃ G : PolygonalTrace (Space d), G = coreE N L ω ∧
      IsConnected G.trace ∧ G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
      G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
        ENNReal.ofReal (B N) * Y N L ω ∧
      (∀ x ∈ s08TestBand (d := d) r₀ r₁, ∃ y ∈ G.trace, y ∈ cbox x (η / 4)) ∧
      (∀ (k : ℕ) (Parms : Fin k → ℝ → Space d), (∀ j, (D N ω).IsCurve (Parms j) 0 1 ∧
            (D N ω).len (Parms j) 0 1 ≠ ⊤ ∧ ContinuousOn (Parms j) (Icc 0 1) ∧
            MapsTo (Parms j) (Icc 0 1) (s08TestBand r₀ r₁) ∧ (∀ i, |Parms j 0 i| ≤ r₀) ∧
            (∃ i, r₁ ≤ |Parms j 1 i|)) →
          ∃ net : PolygonalTrace (Space d), IsConnected net.trace ∧ G.trace ⊆ net.trace ∧
            net.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∧
            (∀ j, ∃ s ∈ Icc (0 : ℝ) 1, Parms j s ∈ net.trace) ∧
            net.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
              ENNReal.ofReal (3 * C * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * L)) *
                ∑ j, (D N ω).len (Parms j) 0 1 + ENNReal.ofReal (B N) * Y N L ω) ∧
      ∀ Parm : ℝ → Space d, (D N ω).IsCurve Parm 0 1 → (D N ω).len Parm 0 1 ≠ ⊤ →
        ContinuousOn Parm (Icc 0 1) → MapsTo Parm (Icc 0 1) (s08TestBand r₀ r₁) →
        (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
        (D N ω).internalSetDist (s08Band (r₀ - η) (r₁ + η))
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
      obtain ⟨hGv, hGc, hGU, hGmass, hGdense, hGarmD⟩ := hgood N m ω (hLs2.trans hLsm) hmN
        (hLs m hLsm) hω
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
      refine ⟨good N m ω, hceq, hGc, hGU, hmassY, hGdense, ?_, ?_⟩
      · -- the finite-family network
        intro k Parms hP
        have hatt := fun j => hgpoly N m ω (hLs2.trans hLsm) hmN (hLs m hLsm) hω (good N m ω) hGv
          (D N ω) (hDup N ω) (hDlow N ω) (Parms j) (hP j).1 (hP j).2.1 (hP j).2.2.1 (hP j).2.2.2.1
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
      obtain ⟨G, hGc, hGU, hGmass, hGdense, hGeq, hGarm⟩ := s08_fallback_branch_canon hd hr₀ hr hη
        hηr hξ zero_le_one J₀ hJ₀η hJ₀r B hB N L (X N ω)
      have hceq : G = coreE N L ω := by
        rw [hGeq]
        show _ = (if N - 1 < L then fbC N L ω else
          if M N L ω ≤ N - 1 then good N (M N L ω) ω else fbC N L ω)
        by_cases hNL : N - 1 < L
        · rw [if_pos hNL]
        · rw [if_neg hNL, if_neg (fun h => hgb ⟨not_lt.mp hNL, h⟩)]
      have hmassY : G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal (B N) * Y N L ω := by
        have hY : Y N L ω = Gfb N L ω := by
          by_cases hNL : N - 1 < L
          · simp only [Y, commonCoreBudget, hNL, if_true]
          · have hM : ¬ M N L ω ≤ N - 1 := fun h => hgb ⟨not_lt.mp hNL, h⟩
            simp only [Y, commonCoreBudget, hNL, if_false, hM]
        rw [hY]
        refine hGmass.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
        exact (hfbenv N L (X N ω)).2
      refine ⟨G, hceq, hGc, hGU, hmassY, hGdense, ?_, ?_⟩
      · -- the finite-family network
        intro k Parms hP
        have hatt := fun j => s08_fallback_poly_attach hd hr₀ hr hη hηr hξ zero_le_one J₀ hJ₀η hJ₀r
          N L (X N ω) (D N ω) (hDlow N ω) (Parms j) (hP j).1 (hP j).2.2.2.1 (hP j).2.2.2.2.1
          (hP j).2.2.2.2.2
        choose Q hQV hQatt hQm using hatt
        have hQatt' : ∀ j, S08Attaches G (Q j) (Parms j 0) := by rw [hGeq]; exact hQatt
        obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := s08_network G Q (fun j => Parms j 0) hGc hQatt'
          (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z)))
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
      · intro Parm hcurve _ _ hband hstart hend
        exact (hGarm (D N ω) (hDup N ω) (hDlow N ω) Parm hcurve hband hstart hend).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (hfbcoef N L)) le_rfl)
  -- locality: the records and the fields on the fixed box determine the core and the budget
  have hloc : ∀ N L ω ω', L₀ ≤ L → (∀ j, ω ∈ E N j ↔ ω' ∈ E N j) →
      (∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), X N ω z = X N ω' z) →
      (∀ (t : ℝ≥0), ∀ z ∈ cbox (0 : Space d) (r₁ + η + Rρ), H t ω z = H t ω' z) →
      coreE N L ω = coreE N L ω' ∧ Y N L ω = Y N L ω' := by
    intro N L ω ω' hL hrec hXeq hHeq
    have hM : M N L ω = M N L ω' := firstGoodDepth_congr_of_mem (fun j => hrec j)
    have hgoodeq : ∀ m, L ≤ m → m ≤ N - 1 → good N m ω = good N m ω' := by
      intro m hLm hmN
      have hLsm : Ls ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans (hL.trans hLm))
      have hm2 : 2 ≤ m := hLs2.trans hLsm
      have hmN' : m < N := by omega
      exact hgL N m ω ω' fun A _ => s08GoodValid_congr_on P H X ξ q hRρ hη hm2 hmN'
        ((hLs m hLsm).trans (min_le_left _ _)) hXeq hHeq A
    have hXbox : ∀ z ∈ cbox (0 : Space d) (r₁ + η), X N ω z = X N ω' z :=
      fun z hz => hXeq z fun i => (hz i).trans (by linarith)
    have hfb : fbC N L ω = fbC N L ω' := by
      show s08FbLattice r₀ r₁ η (Jf N L ω) = s08FbLattice r₀ r₁ η (Jf N L ω')
      have h1 := sSup_image_congr hXbox
      simp only [Jf, h1.1, h1.2]
    have hGfb : Gfb N L ω = Gfb N L ω' := by
      simp only [Gfb]
      rw [supAbs_congr_on (K := HigherDimLFPP.Osc.box (0 : Space d) (r₁ + η))
        fun z hz => hXbox z hz]
    have hZ : ∀ m, Z m ω = Z m ω' := fun m => by
      simp only [Z, armGoodDepthEnvelope]
      rw [supAbs_congr_on fun z hz => hHeq _ z hz]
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
    ?_, hYm, ?_, fun N L ω hL => by obtain ⟨G, hG, h⟩ := hcore N L ω hL; rw [← hG]; exact h⟩
  · -- field-only locality on the regular-split event
    intro N L ω ω' hL hω hω' hF hXl hHl
    have hK : ∀ R, R ≤ r₁ + 2 * η + Rρ + 4 → cbox (0 : Space d) R ⊆
        cbox (0 : Space d) (r₁ + 2 * η + Rρ + 4) := fun R hR z hz i => (hz i).trans hR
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

#print axioms PositiveQMetric.firstGoodDepth_congr_of_mem
#print axioms PositiveQMetric.s08GoodValid_congr_on
#print axioms PositiveQMetric.s08Success_congr
#print axioms PositiveQMetric.proposition_8_2_borel
