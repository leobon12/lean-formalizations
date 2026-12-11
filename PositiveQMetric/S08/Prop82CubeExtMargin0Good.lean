import PositiveQMetric.S08.Prop82CubeExtMargin0Chain

/-!
# P2b0-Margin0: SV-08.5–SV-08.7 on the record outcome in the exterior of a cube, test region at margin 0

`s08_cubeExtM0_good_branch` is `s08_cubeExt_good_branch` (P2b-Corner) with the test region
`testBand ∩ s08CubeExterior z' ρ'` at **margin 0** and no clipped coordinate (`clipped = ∅`, the template
field 2 uses). An arm may now run along a face of the cube, so (QAUDIT-9 §F1.2(1)):

* chains: every arm point `x` of the exterior lies in one of the `2d` closed half-spaces
  `H = {σ y_i ≥ σ z'_i + ρ'}` beyond the faces (`exists_halfSpace_of_mem_ext`), each convex and inside the
  exterior; the arm is attached by the half-space chain `half_chain_bound` of that half-space (its routes and
  tubes clipped to `H`), so the attachment never enters the cube;
* the core (`orthant_good_core` with the identity fold): the eligible sites are the representatives of all `2d`
  half-space chains, at depth `4(1+m)² + 10` mesh steps in their half-space; they lie in the open region
  `Vc = band' ∩ (cbox z' (ρ' + (4(1+m)²+4) 2^{-m}))ᶜ`, path-connected (`S08CubeExtPathConnected d`), and
  the core's routes (which wander `4(1+m)² + 2` mesh steps from `Vc`) stay in the exterior
  (`obox_subset_ext_of_near`); so the core joins the half-spaces in their overlaps;
* the mollifier radius of the records is enlarged by `129` (the half-space chain tubes have constant
  `150 + Rρ = chainTubeConstant (Rρ + 129)`), and the chain constant is `halfChainConstant d`.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

set_option maxHeartbeats 1600000 in
/-- **SV-08.5–SV-08.7 in the exterior of a cube, test region at margin 0 (P2b0-Margin0).** As
`s08_cubeExt_good_branch` with `clipped = ∅`, the test region `testBand ∩ orthant ∩ exterior(ρ')` (margin 0)
and the record events / smallness taken with the mollifier radius enlarged by `129`. -/
theorem s08_cubeExtM0_good_branch (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ : Mollifier d) (H X : ℝ≥0 → Ω → C(Space d, ℝ))
    (F : CutoffPair → Ω → C(Space d, ℝ)) (hX : ∀ t, Measurable (X t)) {ξ q : ℝ} (hξ : 0 < ξ)
    (hq0 : 0 < q) (hq1 : q < 1) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (Am Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n) {p : ℝ} (hp : 0 < p)
    (hmom74 : S08ReferenceUpperMomentInput P (fun k => X k) ξ p (combinedEnvelope Am Cn))
    {r₀ r₁ η : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) (hη : 0 < η) (hηr : η ≤ r₀)
    {Rw : ℝ} (hRw : r₁ + 2 * η ≤ Rw) (Rin : ℕ) (hRin : 0 < Rin) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : ε + ξ * δ < Real.log 2)
    {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) (hS : clipped = ∅)
    (hPC : S08CubeExtPathConnected d) :
    ∃ Crel c : ℝ, 0 < Crel ∧ 0 < c ∧
      ∀ (z' : Space d) (ρ' : ℝ), S08CubeFaceConfig (r₁ + η) z' ρ' →
      (s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ').Nonempty →
      ∀ (N m : ℕ) (ω : Ω), 2 ≤ m → m < N →
      s08Lambda (Rρ + 129) Rin * (1 + (m : ℝ)) ^ 2 * rscale m ≤ min (η / 4) ((r₁ - r₀) / 64) →
      ω ∈ s08Success P ρ H X F ξ q (cbox 0 (r₁ + η + 1)) ε δ (s08OscConst d (Rρ + 129) Rin) Cn
        Rin Rw N m →
      ∀ D : ExtMetric (Space d),
      (∀ (W : Set (Space d)) (x y : Space d) (hx : x ∈ W) (hy : y ∈ W),
        D.internal W (⟨x, hx⟩, ⟨y, hy⟩) ≤ weightedDistanceIn ξ (X N ω) W x y) →
      (∀ x y, ENNReal.ofReal (HigherDimLQGMetric.DGZ.lfppMetric ξ (X N ω) x y) ≤ D (x, y)) →
      ∃ G : PolygonalTrace (Space d), IsConnected G.trace ∧
        G.trace ⊆ s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ' ∧
        G.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X N ω z))) ≤
          ENNReal.ofReal ((2 * d * (2 * orthCoreBox (r₁ + η / 2) m + 1) ^ d : ℕ) *
            (2 * rscale m * pointQuantile P (fun k => X k) ξ q (N - m)) *
            Real.exp (ξ * sSup ((H m ω) '' cbox 0 (r₁ + η + Rρ)))) ∧
        (∀ x ∈ s08TestBand (d := d) r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ',
          ∃ y ∈ G.trace, y ∈ cbox x (η / 4)) ∧
        ∀ Parm : ℝ → Space d, D.IsCurve Parm 0 1 → D.len Parm 0 1 ≠ ⊤ →
          ContinuousOn Parm (Icc 0 1) →
          MapsTo Parm (Icc 0 1)
            (s08TestBand r₀ r₁ ∩ s08Orthant clipped sg ∩ s08CubeExterior z' ρ') →
          (∀ i, |Parm 0 i| ≤ r₀) → (∃ i, r₁ ≤ |Parm 1 i|) →
          D.internalSetDist (s08Band (r₀ - η) (r₁ + η) ∩ s08Orthant clipped sg ∩
              s08CubeExterior z' ρ')
              {y | ∃ s ∈ Icc (0 : ℝ) 1, (y : Space d) = Parm s}
              {y | (y : Space d) ∈ G.trace} ≤
            ENNReal.ofReal (Crel * recordRatio Am Cn N * Real.exp (-(c * Real.log 2) * m)) *
              D.len Parm 0 1 := by
  classical
  subst hS
  set Rρ' : ℝ := Rρ + 129 with hRρ'def
  have hRρ' : 0 ≤ Rρ' := by rw [hRρ'def]; linarith
  have hρ' : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ' :=
    hρ.trans (Metric.closedBall_subset_closedBall (by rw [hRρ'def]; linarith))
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
  set Cch := halfChainConstant d with hCch
  have hCch0 : 0 < Cch := halfChainConstant_pos d
  set Kc := Cch * (Kq + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  set CJ : ℝ := (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ) with hCJ
  have hCJ0 : 0 ≤ CJ := Nat.cast_nonneg _
  set τ := (r₁ - r₀) / 4 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  refine ⟨C₀ * Kc * (CJ + 1) / (2 * τ), c, by positivity, hc, ?_⟩
  intro z' ρ' hcfg hne0 N m ω hm2 hmN hsmall hω D hDup hDlow
  -- the records
  obtain ⟨⟨hsrc, hrec⟩, hoscX⟩ := hω
  have hrecℓ : ∀ ℓ ∈ Finset.Ico (m + 1) N,
      ω ∈ s08LowerRec (d := d) F ξ ε Cn Rin Rw N ℓ ∧
        ω ∈ s08OscRec (H ℓ) Rw (s08OscConst d Rρ' Rin) δ ℓ := by
    intro ℓ hℓ
    have := mem_iInter₂.mp hrec ℓ hℓ
    exact ⟨this.1, this.2⟩
  -- geometric smallness at every level `ℓ ≥ m`
  have hΛ : 27 ≤ s08Lambda Rρ' Rin := by
    unfold s08Lambda chainTubeConstant
    have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
    linarith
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
  -- one-sided orthant chains and their eligible vertices
  set V₂O : Set (Space d) := V₂ ∩ s08Orthant ∅ sg with hV₂O
  set V₂OE : Set (Space d) := V₂O ∩ s08CubeExterior z' ρ' with hV₂OE
  set TR : Set (Space d) := s08TestBand (d := d) r₀ r₁ ∩ s08Orthant ∅ sg ∩
    s08CubeExterior z' ρ' with hTR
  have hΛ' : 156 ≤ s08Lambda Rρ' Rin := by
    unfold s08Lambda chainTubeConstant
    have : (0 : ℝ) ≤ Rin := Nat.cast_nonneg _
    rw [hRρ'def]; linarith
  -- one-sided chains ∅ to each of the `2d` half-spaces beyond the faces of the cube
  let HS : Fin d → ℤ → Set (Space d) := fun i σ => s08HalfSpace i σ ((σ : ℝ) * z' i + ρ')
  have hall : ∀ (i : Fin d) (σ : ℤ), ∃ rep : ℕ → Zd d → Zd d, (σ = 1 ∨ σ = -1) →
      (∀ m', m ≤ m' → m' < N → ∀ z : Zd d,
        rep m' z ∈ infCluster ({v | ω ∈ cutoffGoodLabels P X F ξ q (cbox 0 (r₁ + η + 1)) N m' v} ∩
          inwardRegion {i} (fun _ => σ) (s08HalfBase σ ((σ : ℝ) * z' i + ρ') m')) ∧
        rep m' z ∈ inwardRegion {i} (fun _ => σ) (s08HalfBase σ ((σ : ℝ) * z' i + ρ') m') ∧
        ∀ x ∈ HS i σ, armCellIndex m' x = z →
          latPt (rscale m') (rep m' z) ∈ cbox x ((12 * (1 + (m' : ℝ)) ^ 2 + 25) * rscale m')) ∧
      ∀ {U W : Set (Space d)}, W ⊆ cbox 0 (r₁ + η + 1) → ∀ x ∈ HS i σ,
        (∀ j ∈ Finset.Icc m N, tube (halfTubeConstant Rρ) j {x} ⊆ W) →
        (∀ j ∈ Finset.Icc m N, tube (halfTubeConstant Rρ) j {x} ∩ HS i σ ⊆ U) →
        weightedDistanceIn ξ (X N ω) U x (latPt (rscale m) (rep m (armCellIndex m x))) ≤
          ENNReal.ofReal (halfChainConstant d * s08ChainBudget ξ (fun j => H j ω)
            (fun j => X j ω) (pointQuantile P (fun k => X k) ξ q)
            (halfTubeConstant Rρ) {x} m N) := by
    intro i σ
    by_cases hσ : σ = 1 ∨ σ = -1
    · obtain ⟨rep, h1, h2⟩ := half_chain_bound hd P ρ H X F hX ξ q hξ hq0 hq1 hRρ hρ i hσ
        ((σ : ℝ) * z' i + ρ') (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (r := m)
        (by omega) (by omega) hmN
      exact ⟨rep, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ z => z, fun h => absurd h hσ⟩
  choose rep hrep using hall
  have hs_m := hsm m le_rfl
  have hr0 := rscale_pos m
  have hp1 := hpoly1 m
  set u : ℝ := (1 + (m : ℝ)) ^ 2 * rscale m with hu
  have hu0 : rscale m ≤ u := by rw [hu]; nlinarith
  have hΛu : 156 * u ≤ η / 4 := by
    have h1 : s08Lambda Rρ' Rin * (1 + (m : ℝ)) ^ 2 * rscale m = s08Lambda Rρ' Rin * u := by
      rw [hu]; ring
    have h2 : 156 * u ≤ s08Lambda Rρ' Rin * u := mul_le_mul_of_nonneg_right hΛ' (by positivity)
    linarith [hs_m.1]
  have hrad4 : (12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m ≤ η / 4 := by
    have e : (12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m = 12 * u + 25 * rscale m := by rw [hu]; ring
    linarith
  have hrad2 : (12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m < η / 2 := by linarith
  set am : ℝ := (4 * (1 + (m : ℝ)) ^ 2 + 4) * rscale m with ham
  have ham0 : 0 ≤ am := by rw [ham]; positivity
  let sgs : Finset ℤ := {1, -1}
  have hsgs : ∀ σ ∈ sgs, σ = 1 ∨ σ = -1 := by
    intro σ hσ; simpa [sgs] using hσ
  let Cm : Finset ((Fin d × ℤ) × Zd d) := ((Finset.univ ×ˢ sgs) ×ˢ s08Cells r₁ m).filter
    (fun p => ∃ x ∈ TR, x ∈ HS p.1.1 p.1.2 ∧ armCellIndex m x = p.2)
  let Elig : Finset (Zd d) := Cm.image (fun p => rep p.1.1 p.1.2 m p.2)
  have hmemElig : ∀ x ∈ TR, ∀ (i : Fin d) (σ : ℤ), (σ = 1 ∨ σ = -1) → x ∈ HS i σ →
      rep i σ m (armCellIndex m x) ∈ Elig := by
    intro x hx i σ hσ hxH
    refine Finset.mem_image.mpr ⟨((i, σ), armCellIndex m x), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩,
        armCellIndex_mem_s08Cells m hx.1.1.1⟩, x, hx, hxH, rfl⟩, rfl⟩
    rcases hσ with rfl | rfl <;> simp [sgs]
  set Vc : Set (Space d) := V₁ ∩ s08OrthantOpen ∅ sg (η / 16) ∩
    (cbox z' (ρ' + am))ᶜ with hVc
  have hrepV : ∀ x ∈ TR, ∀ (i : Fin d) (σ : ℤ), (σ = 1 ∨ σ = -1) → x ∈ HS i σ →
      latPt (rscale m) (rep i σ m (armCellIndex m x)) ∈
        cbox x ((12 * (1 + (m : ℝ)) ^ 2 + 25) * rscale m) ∧
      latPt (rscale m) (rep i σ m (armCellIndex m x)) ∈ Vc := by
    intro x hx i σ hσ hxH
    have hR := (hrep i σ hσ).1 m le_rfl hmN (armCellIndex m x)
    have h1 := hR.2.2 x hxH rfl
    have hdeep := (half_inward_obox i hσ ((σ : ℝ) * z' i + ρ') m hR.2.1).2
    rw [s08HalfK_cast] at hdeep
    refine ⟨h1, ⟨cbox_subset_s08Band hrad2 hx.1.1 h1, mem_s08OrthantOpen_empty sg _ _⟩, ?_⟩
    refine not_mem_cbox_of_half i hσ (b := (4 * (1 + (m : ℝ)) ^ 2 + 10) * rscale m)
      (by linarith) ?_
    rw [ham]; nlinarith
  have hElig : ∀ v ∈ Elig, v ∈ infCluster ({w | ω ∈ cutoffGoodLabels P X F ξ q
      (cbox 0 (r₁ + η + 1)) N m w} ∩ inwardRegion ∅ sg (orthB sg)) ∧
      latPt (rscale m) v ∈ Vc := by
    intro v hv
    obtain ⟨⟨⟨i, σ⟩, z⟩, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp1, x, hx, hxH, rfl⟩ := Finset.mem_filter.mp hp
    have hσ : σ = 1 ∨ σ = -1 := hsgs _ (Finset.mem_product.mp (Finset.mem_product.mp hp1).1).2
    refine ⟨infCluster_mono ?_ ((hrep i σ hσ).1 m le_rfl hmN _).1, (hrepV x hx i σ hσ hxH).2⟩
    exact fun w hw => ⟨hw.1, mem_inwardRegion_empty _ _ _⟩
  have hV₁o : IsOpen Vc := ((isOpen_s08Band _ _).inter (isOpen_s08OrthantOpen _ _ _)).inter
    (HigherDimLFPP.DGZ.isClosed_cbox _ _).isOpen_compl
  obtain ⟨x₀, hx₀⟩ := hne0
  obtain ⟨i₀, σ₀, hσ₀, hx₀H⟩ := exists_halfSpace_of_mem_ext hx₀.2
  have hV₁c : IsPathConnected Vc := hPC (r₀ - η / 2) (r₁ + η / 2) (η / 16) ∅ sg z'
    (ρ' + am) (by linarith) (by linarith) (by positivity) hsg
    (hcfg.mono (by linarith) (by linarith)) ⟨_, (hrepV x₀ hx₀ i₀ σ₀ hσ₀ hx₀H).2⟩
  have hV₁R : Vc ⊆ cbox 0 (r₁ + η / 2) := fun x hx => s08Band_subset_cbox _ _ hx.1.1
  have hfoldU : ∀ y : Zd d, (∃ w ∈ Vc, latPt (rscale m) y ∈
      obox w ((((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2) * rscale m)) →
      obox (latPt (rscale m) (inwardFold ∅ sg (orthB sg) y)) (2 * rscale m) ⊆ V₂OE := by
    rintro y ⟨w, hw, hyw⟩
    refine subset_inter ?_ ?_
    · refine (orth_fold_obox_subset hsg (rscale_pos m) hw.1.1 hyw).trans
        (inter_subset_inter_left _ (s08Band_mono ?_ ?_))
      all_goals
        have hK : ((((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2) + 18) * rscale m ≤ η / 2 := by
          have e : ((((2 * (2 * (1 + m) ^ 2) : ℕ) : ℝ) + 2) + 18) * rscale m =
              4 * u + 20 * rscale m := by
            rw [hu]; push_cast; ring
          linarith
        linarith
    · rw [inwardFold_empty]
      refine obox_subset_ext_of_near hw.2 hyw (le_of_eq ?_)
      rw [ham]; push_cast; ring
  have hV₂OW : V₂OE ⊆ cbox 0 (r₁ + η + 1) := fun x hx => hV₂W hx.1.1
  have hT : IsCompact (cbox (0 : Space d) (r₁ + η + Rρ)) := isCompact_cbox _ _
  have hρT : edgeMollifierBuffer ρ N V₂OE ⊆ cbox 0 (r₁ + η + Rρ) := by
    intro y hy
    simp only [edgeMollifierBuffer, mem_iUnion] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    have h1 := mollifierTest_tsupport_subset ρ hρ N w hyw
    have h2 := s08Band_subset_cbox _ _ hw.1.1
    have hsN : rscale N ≤ 1 := by unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
    intro i
    have a1 := h1 i
    have a2 := h2 i
    simp only [PiLp.zero_apply, sub_zero] at a2 ⊢
    have := abs_sub_abs_le_abs_sub (y i) (w i)
    nlinarith [mul_le_mul_of_nonneg_left hsN hRρ]
  have hne : Elig.Nonempty := ⟨_, hmemElig x₀ hx₀ i₀ σ₀ hσ₀ hx₀H⟩
  obtain ⟨G, hGc, hGU, hGelig, hGmass, -⟩ := orthant_good_core hd P ρ H X F hX hξ hq0 hq1
    (zplus := 0) (Rplus := r₁ + η + 1) le_rfl hsrc (m := m) (by omega) hmN hsg hV₁o hV₁c hV₁R
    hfoldU hV₂OW hT hρT Elig hElig hne
  have hdense : ∀ x ∈ TR, ∃ y ∈ G.trace, y ∈ cbox x (η / 4) := by
    intro x hx
    obtain ⟨i, σ, hσ, hxH⟩ := exists_halfSpace_of_mem_ext hx.2
    refine ⟨_, hGelig _ (hmemElig x hx i σ hσ hxH), ?_⟩
    have h1 := (hrepV x hx i σ hσ hxH).1
    exact fun j => (h1 j).trans hrad4
  refine ⟨G, hGc, hGU, hGmass, hdense, ?_⟩
  -- the cell charges
  set Ach := chainTubeConstant Rρ' with hAch
  let bq : ℕ → ℝ := pointQuantile P (fun k => X k) ξ q
  have hbq0 : ∀ k, 0 ≤ bq k := fun k =>
    (point_quantile_pos hd P (fun k => X k) (fun k => hX k) ξ q hq0 hq1 k).le
  let thr : ℕ → ℝ := fun ℓ => if ℓ < N then rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ)))
    else Rin * rscale N
  let Gf : ℕ → C(Space d, ℝ) := fun ℓ => if ℓ < N then H ℓ ω else X N ω
  let bℓ : ℕ → ℝ := fun ℓ => if ℓ < N then bq (N - ℓ) else 1
  let Uf : ℕ → Zd d → ℝ := fun ℓ z => s08U ξ Cch (Gf ℓ) (bℓ ℓ) Ach ℓ z
  let Lf : ℕ → Zd d → ℝ := fun ℓ z => s08L ξ (Gf ℓ) (thr ℓ) Rin Rρ' ℓ z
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
      · have hosc := s08_osc_cube hRρ' hr₁0 hRw ((hsm ℓ (by omega)).1) (H ℓ ω)
          (hrecℓ ℓ (Finset.mem_Ico.mpr ⟨hℓ'.1, hℓN⟩)).2 z hz
        have hthr : 0 < rscale ℓ * (Cn (N - ℓ) * Real.exp (-(ε * ℓ))) :=
          mul_pos hs (mul_pos (hCn _) (Real.exp_pos _))
        have hratio := s08_charge_ratio hξ.le hCch0.le (hbq0 (N - ℓ))
          (by unfold chainTubeConstant; linarith) hthr (Nat.cast_nonneg Rin) hRρ'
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
        have hosc := s08_osc_cube hRρ' hr₁0 hRw ((hsm ℓ (by omega)).1) (X ℓ ω) hoscX z hz
        have hthr : 0 < (Rin : ℝ) * rscale ℓ := by positivity
        have hratio := s08_charge_ratio hξ.le hCch0.le zero_le_one
          (by unfold chainTubeConstant; linarith) hthr (Nat.cast_nonneg Rin) hRρ'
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
        have := s08_lower_nonterminal ρ hRρ' hρ' D hξ.le hℓN.le (X N ω)
          (F (natCutoffs ℓ N hℓN.le) ω) (H ℓ ω) hsplit hDlow hRin z hthr hst.le hs.1 ht.2
        simpa only [Lf, Gf, thr, hℓN, if_true] using this
      · have hℓeq : ℓ = N := by omega
        subst hℓeq
        have := s08_lower_terminal (by omega) hRρ' D hξ.le (X ℓ ω) hDlow hRin ℓ z hst.le hs.1 ht.2
        simpa only [Lf, Gf, thr, lt_irrefl, if_false] using this
    · simp only [l, hz, if_false]
      exact bot_le
  -- every arm
  intro Parm hcurve hlen hcont hband hstart hend
  have hPV : MapsTo Parm (Icc 0 1) V₂OE := fun t ht =>
    ⟨⟨cbox_subset_s08Band hη (hband ht).1.1 (fun i => by simp), (hband ht).1.2⟩, (hband ht).2⟩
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
      D.internalSetDist V₂OE {(⟨Parm s, hPV hs⟩ : V₂OE)} {y : V₂OE | (y : Space d) ∈ G.trace} ≤
        ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) := by
    intro s hs _
    have hxB : Parm s ∈ s08TestBand (d := d) r₀ r₁ := (hband hs).1.1
    have hxE : Parm s ∈ s08CubeExterior z' ρ' := (hband hs).2
    obtain ⟨i', σ', hσ', hxH⟩ := exists_halfSpace_of_mem_ext hxE
    have hqG : latPt (rscale m) (rep i' σ' m (armCellIndex m (Parm s))) ∈ G.trace :=
      hGelig _ (hmemElig _ (hband hs) i' σ' hσ' hxH)
    have hqV := hGU hqG
    have h1 : D.internalSetDist V₂OE {(⟨Parm s, hPV hs⟩ : V₂OE)}
        {y : V₂OE | (y : Space d) ∈ G.trace} ≤ D.internal V₂OE (⟨Parm s, hPV hs⟩, ⟨_, hqV⟩) :=
      D.internalSetDist_le V₂OE rfl hqG
    have h2 := hDup V₂OE (Parm s) _ (hPV hs) hqV
    have hfitW : ∀ j ∈ Finset.Icc m N, tube (halfTubeConstant Rρ) j {Parm s} ⊆ V₂ := by
      intro j hj z hz
      rw [halfTubeConstant_eq] at hz
      exact s08_tube_fit hRρ' ((hsm j (Finset.mem_Icc.mp hj).1).1) hη hxB hz
    have h3 := (hrep i' σ' hσ').2 (U := V₂OE) (W := V₂) hV₂W (Parm s) hxH hfitW
      (fun j hj z hz => ⟨⟨hfitW j hj hz.1, mem_s08Orthant_empty sg z⟩,
        halfSpace_subset_ext i' hσ' z' ρ' hz.2⟩)
    rw [halfTubeConstant_eq] at h3
    have h4 := s08_chain_le_charges hξ.le Cch hCch0.le (fun j => H j ω) (fun j => X j ω) bq hbq0
      (A := chainTubeConstant Rρ') (by unfold chainTubeConstant; linarith) m N (Parm s)
    have hcells : ∀ ℓ, armCellIndex ℓ (Parm s) ∈ s08Cells (d := d) r₁ ℓ :=
      fun ℓ => armCellIndex_mem_s08Cells ℓ hxB.1
    have hnn : ∀ j ∈ Finset.Ico (m + 1) N, 0 ≤ s08U ξ Cch (H j ω) (bq (N - j))
        (chainTubeConstant Rρ') j (armCellIndex j (Parm s)) := by
      intro j _; unfold s08U; have := rscale_pos j; have := hbq0 (N - j); positivity
    have hT0 : 0 ≤ s08U ξ Cch (X N ω) 1 (chainTubeConstant Rρ') N (armCellIndex N (Parm s)) := by
      unfold s08U; have := rscale_pos N; positivity
    have hsum : ∑ ℓ ∈ Finset.Icc (m + 1) N, U ℓ (armCellIndex ℓ (Parm s)) =
        ENNReal.ofReal ((∑ j ∈ Finset.Ico (m + 1) N, s08U ξ Cch (H j ω) (bq (N - j))
          (chainTubeConstant Rρ') j (armCellIndex j (Parm s))) +
          s08U ξ Cch (X N ω) 1 (chainTubeConstant Rρ') N (armCellIndex N (Parm s))) := by
      rw [sum_Icc_eq_Ico_add _ (by omega : m + 1 ≤ N), ENNReal.ofReal_add
        (Finset.sum_nonneg hnn) hT0, ENNReal.ofReal_sum_of_nonneg hnn]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hjN : j < N := (Finset.mem_Ico.mp hj).2
        simp only [U, hcells j, if_true, Uf, Gf, bℓ, hjN, if_true, hAch]
      · simp only [U, hcells N, if_true, Uf, Gf, bℓ, lt_irrefl, if_false, hAch]
    rw [hsum]
    exact h1.trans (h2.trans (h3.trans (ENNReal.ofReal_le_ofReal h4)))
  have hmult : ∀ ℓ ∈ Finset.Icc (m + 1) N, ∀ (Fs : Finset (Fin d → ℤ)) (y : Space d),
      (∑ z ∈ Fs, (cbox (latPt (rscale ℓ) z) (2 * Rin * rscale ℓ)).indicator
        (fun _ => (1 : ℝ≥0∞)) y) ≤ (((2 * (2 * Rin) + 3) ^ d : ℕ) : ℝ≥0∞) := by
    intro ℓ _ Fs y
    have := cornerCube_mult_le (rscale ℓ) (rscale_pos ℓ) (2 * Rin) Fs y
    have hc : ((2 * Rin : ℕ) : ℝ) * rscale ℓ = 2 * Rin * rscale ℓ := by push_cast; ring
    rwa [hc] at this
  have hmain := hrel D V₂OE {y : V₂OE | (y : Space d) ∈ G.trace} Parm hcurve hlen hcont hPV i hσ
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
      have := s08_shell_small hRρ' (hsℓ.trans (le_of_eq (by rw [hτ]; ring))) hτ0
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

end PositiveQMetric

#print axioms PositiveQMetric.s08_cubeExtM0_good_branch
