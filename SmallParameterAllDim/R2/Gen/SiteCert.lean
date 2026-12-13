import HigherDimLQGContinuity.LabelEvents.LabelExists
import HigherDimLQGContinuity.SiteCert.Holds
import SmallParameterAllDim.R2.Gen.Inputs

/-!
# Part B fork, every `d ≥ 2`: the site certificate from the two-leads input

Packet RB-GEN (route R2, `blueprint/RB.md` §6). Verbatim copies of HDLC's `q5_exists_leads_of_arc`
(`LabelEvents/LabelSource.lean`), `exists_edgeLabel_of_arc`, `exists_labelSource_of_seedFav`,
`exists_label_of_seedFav` (`LabelEvents/LabelExists.lean`), `q7b_siteCert_of_net` (`SiteCert/OfNet.lean`) and
`siteCert_holds` (`SiteCert/Holds.lean`), with `hd : 3 ≤ d` replaced by `hd : 2 ≤ d` and one new hypothesis
`hlead : LeadsInput d` threaded through.

The only essential use of `d ≥ 3` in the site-certificate chain is the call `Routing.exists_leads hd` in
`q5_exists_leads_of_arc` (RS-B finding F-5); it is replaced by `hlead`. Everything above passes `hd` through.

* `siteCert_of_inputs`: `2 ≤ d → LeadsInput d → SiteCertOfLabel d`.
* `siteCert_of_three`: for `d ≥ 3` the fork with `leadsInput_of_three` (HDLC's `exists_leads`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.R2.Gen

open HigherDimLQGContinuity

/-! ### Fork of `HigherDimLQGContinuity/LabelEvents/LabelSource.lean` -/

section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
variable {d : ℕ}

/-- **The two leads of a seed arc** (Q2's `exists_leads`, `b:lem-leads`, for the arc of a favorable seed of the edge
`e` and the constants `(t₀, ν)` satisfying its hypotheses). -/
theorem q5_exists_leads_of_arc (S : SiteData d) (hd : 2 ≤ d) (hlead : LeadsInput d) (e : S.Edge) (j : Fin S.Ntr)
    {γ : C(unitInterval, Rd d)}
    (hγ : γ ∈ ArcSpace (srcSeedK (S.edgeCenter e) (S.seedRadius j)) S.seed.A S.seed.α S.seed.β)
    {t₀ ν : ℝ} (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1 / 6) (hν : 0 < ν)
    (hp₀ : Routing.OnGrid ν 0 (S.port e 0)) (hp₁ : Routing.OnGrid ν 0 (S.port e 1))
    (hνN : ν ≤ Routing.gpC0 d * (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀ / (4 * √(d : ℝ))) /
      (2 * (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) : ℝ) + 5) ^ 3)
    (hνr : √(d : ℝ) * ν ≤ Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) :
    ∃ (n₀ n₁ : ℕ) (y₀ y₁ : ℕ → Rd d),
      Routing.IsLead (S.edgeCenter e) S.boxHalfSide (S.port e 0) (witExt γ 0) (Icc t₀ 1) (witExt γ)
        (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) ν 0
        (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀)) n₀ y₀ ∧
      Routing.IsLead (S.edgeCenter e) S.boxHalfSide (S.port e 1) (witExt γ 1) (Icc 0 (1 - t₀)) (witExt γ)
        (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) ν 0
        (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀)) n₁ y₁ ∧
      (∀ j ≤ n₀, ∀ j' ≤ n₁, y₀ j ≠ y₁ j') ∧
      (∀ j < n₀, ∀ j' < n₁, ∀ x ∈ segment ℝ (y₀ j) (y₀ (j + 1)),
        ∀ x' ∈ segment ℝ (y₁ j') (y₁ (j' + 1)), Routing.gpC1 4 * ν ^ 3 ≤ dist x x') := by
  have hd2 : 2 ≤ d := by omega
  rw [q5_port_zero] at hp₀ ⊢
  rw [q5_port_one] at hp₁ ⊢
  exact hlead S.seed.A_ge S.seed.α_pos S.seed.α_le S.seed.β_pos S.seed.β_le
    (S.boxHalfSide_pos hd2) (S.boxHalfSide_le_one hd2) (q5_resBox_subset S hd2 e) (S.edgeUnit_norm e) hν hp₀ hp₁
    (mem_arcSpace_iff_arcModuli.1 hγ).2 (fun t _ => q5_witExt_mem_closedBall S hd2 e j hγ t) ht₀ ht₀' hνN hνr

end

/-! ### Fork of `HigherDimLQGContinuity/LabelEvents/LabelExists.lean` -/

section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
variable {d : ℕ}

/-- **Every favorable arc has a label** (NA2 R8; `b:lem-label-exists`, label part): for an arc of the arc space of
a seed shell of the edge `e` (constants of the site data), the cells met by the arc (chamber and the two gate
pieces) and the two leads of `exists_leads` form an edge label of the catalogue whose trial is the seed's and whose
geometric predicate the arc satisfies. -/
theorem exists_edgeLabel_of_arc (S : SiteData d) (hd : 2 ≤ d) (hlead : LeadsInput d) (e : S.Edge) (j : Fin S.Ntr)
    {γ : C(unitInterval, Rd d)}
    (hγ : γ ∈ ArcSpace (srcSeedK (S.edgeCenter e) (S.seedRadius j)) S.seed.A S.seed.α S.seed.β)
    {t₀ μ ν : ℝ} (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1 / 6) (hμ : 0 < μ)
    (hμL : S.boxHalfSide / 32 + μ ≤ S.boxHalfSide) (hν : 0 < ν)
    (hp₀ : Routing.OnGrid ν 0 (S.port e 0)) (hp₁ : Routing.OnGrid ν 0 (S.port e 1))
    (hνN : ν ≤ Routing.gpC0 d * (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀ / (4 * √(d : ℝ))) /
      (2 * (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) : ℝ) + 5) ^ 3)
    (hνr : √(d : ℝ) * ν ≤ Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) :
    ∃ E : EdgeLabel S e (labelCellCutoff S μ) (labelLeadCutoff ν)
        (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀)) μ ν
        (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) (Routing.gpC1 4),
      E.1.trial = j ∧ labelGeo S e E t₀ γ := by
  classical
  have hd2 : 2 ≤ d := by omega
  set rL := Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀ with hrL
  set NL := Routing.leadN d rL with hNL
  set m := S.edgeCenter e with hm
  set L := S.boxHalfSide with hLdef
  set Kc := labelCellCutoff S μ with hKc
  have hL : 0 < L := S.boxHalfSide_pos hd2
  have hrL0 : 0 < rL := Routing.leadR_pos S.seed.A_ge ht₀ hL
  -- the arc stays in the closed `L/32`-ball about the box centre
  have hball : ∀ t, witExt γ t ∈ closedBall m (L / 32) := fun t => q5_witExt_mem_closedBall S hd2 e j hγ t
  -- cells met by the arc lie in the box; their indices fit the cutoff
  have hcellbox : ∀ (T : Set (Rd d)), T ⊆ closedBall m (L / 32) → ∀ k : Fin d → ℤ,
      (T ∩ cell μ m k).Nonempty → cell μ m k ⊆ S.box e := by
    intro T hT k hk
    obtain ⟨x, hxT, hxc⟩ := hk
    exact q5_cell_subset_box ⟨x, hT hxT, hxc⟩ hμL
  have hfloor : ∀ (T : Set (Rd d)), T ⊆ closedBall m (L / 32) →
      ∀ x ∈ T, q5FloorIndex μ m x ∈ labelIndexFinset d Kc := by
    intro T hT x hx
    exact cell_index_mem_labelCutoff S hμ e _
      (hcellbox T hT _ ⟨x, hx, mem_cell_q5FloorIndex hμ m x⟩)
  have himg : ∀ a b : ℝ, witExt γ '' Icc a b ⊆ closedBall m (L / 32) := by
    rintro a b _ ⟨t, _, rfl⟩
    exact hball t
  set Qch := q5MetCells μ m Kc (witExt γ '' Icc 0 1) with hQch
  set Q0 := q5MetCells μ m Kc (witExt γ '' Icc 0 (2 * t₀)) with hQ0
  set Q1 := q5MetCells μ m Kc (witExt γ '' Icc (1 - 2 * t₀) 1) with hQ1
  have hmet : ∀ (T : Set (Rd d)), T ⊆ closedBall m (L / 32) → ∀ k ∈ q5MetCells μ m Kc T,
      cell μ m k ⊆ S.box e := by
    intro T hT k hk
    rw [q5MetCells, Finset.mem_filter] at hk
    exact hcellbox T hT k hk.2
  -- the two leads
  obtain ⟨n₀, n₁, y₀, y₁, h0, h1, -, hcross⟩ :=
    q5_exists_leads_of_arc S hd hlead e j hγ ht₀ ht₀' hν hp₀ hp₁ hνN hνr
  -- the label
  let P0 := leadCodeOfIsLead S hd2 hν e (S.port e 0) (witExt γ 0) (Icc t₀ 1) (witExt γ) NL n₀ y₀ h0
  let P1 := leadCodeOfIsLead S hd2 hν e (S.port e 1) (witExt γ 1) (Icc 0 (1 - t₀)) (witExt γ) NL n₁ y₁ h1
  have hchK : ∀ k ∈ Qch, k ∈ labelIndexFinset d Kc := fun k hk =>
    cell_index_mem_labelCutoff S hμ e k (hmet _ (himg 0 1) k hk)
  have h0K : ∀ k ∈ Q0, k ∈ labelIndexFinset d Kc := fun k hk =>
    cell_index_mem_labelCutoff S hμ e k (hmet _ (himg 0 (2 * t₀)) k hk)
  have h1K : ∀ k ∈ Q1, k ∈ labelIndexFinset d Kc := fun k hk =>
    cell_index_mem_labelCutoff S hμ e k (hmet _ (himg (1 - 2 * t₀) 1) k hk)
  let C : EdgeLabelCode S Kc (labelLeadCutoff ν) NL :=
    ⟨j, encodeLabelIndices Qch hchK, encodeLabelIndices Q0 h0K, encodeLabelIndices Q1 h1K, P0, P1⟩
  have hgeom : C.Geometry S e μ ν rL (Routing.gpC1 4) := by
    refine ⟨?_, ?_, ?_, leadCodeOfIsLead_geometry S hd2 hν e _ _ _ _ NL n₀ y₀ h0,
      leadCodeOfIsLead_geometry S hd2 hν e _ _ _ _ NL n₁ y₁ h1, ?_⟩
    · intro k hk
      rw [labelCellIndices_encode] at hk
      exact hmet _ (himg 0 1) k hk
    · intro k hk
      rw [labelCellIndices_encode] at hk
      exact hmet _ (himg 0 (2 * t₀)) k hk
    · intro k hk
      rw [labelCellIndices_encode] at hk
      exact hmet _ (himg (1 - 2 * t₀) 1) k hk
    · intro a a' ha ha' x hx x' hx'
      have ha0 : (a : ℕ) < n₀ := ha
      have ha1 : (a' : ℕ) < n₁ := ha'
      rw [leadCodeOfIsLead_point S hd2 hν e _ _ _ _ NL n₀ y₀ h0 a.castSucc (by simp; omega),
        leadCodeOfIsLead_point S hd2 hν e _ _ _ _ NL n₀ y₀ h0 a.succ (by simp; omega)] at hx
      rw [leadCodeOfIsLead_point S hd2 hν e _ _ _ _ NL n₁ y₁ h1 a'.castSucc (by simp; omega),
        leadCodeOfIsLead_point S hd2 hν e _ _ _ _ NL n₁ y₁ h1 a'.succ (by simp; omega)] at hx'
      exact hcross a ha0 a' ha1 x (by simpa using hx) x' (by simpa using hx')
  refine ⟨⟨C, hgeom⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change CoveredHit μ m (labelCellIndices (encodeLabelIndices Qch hchK)) (witExt γ '' Icc 0 1)
    rw [labelCellIndices_encode]
    exact coveredHit_q5MetCells hμ m Kc (hfloor _ (himg 0 1))
  · change CoveredHit μ m (labelCellIndices (encodeLabelIndices Q0 h0K)) (witExt γ '' Icc 0 (2 * t₀))
    rw [labelCellIndices_encode]
    exact coveredHit_q5MetCells hμ m Kc (hfloor _ (himg 0 (2 * t₀)))
  · change CoveredHit μ m (labelCellIndices (encodeLabelIndices Q1 h1K)) (witExt γ '' Icc (1 - 2 * t₀) 1)
    rw [labelCellIndices_encode]
    exact coveredHit_q5MetCells hμ m Kc (hfloor _ (himg (1 - 2 * t₀) 1))
  · intro x hx t ht
    obtain ⟨a, ha, hxa⟩ := q5_mem_trace_leadCode S hd2 hν e _ _ _ _ NL n₀ y₀ h0 hx
    have := h0.clear a ha x hxa t ht
    linarith
  · intro x hx t ht
    obtain ⟨a, ha, hxa⟩ := q5_mem_trace_leadCode S hd2 hν e _ _ _ _ NL n₁ y₁ h1 hx
    have := h1.clear a ha x hxa t ht
    linarith
  · change dist (P0.point ν P0.last) (γ 0) ≤ d * ν
    rw [leadCodeOfIsLead_point S hd2 hν e _ _ _ _ NL n₀ y₀ h0 P0.last le_rfl, dist_eq_norm, ← witExt_zero]
    refine h0.attach.trans ?_
    have hsq : √(d : ℝ) ≤ d := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      nlinarith
    nlinarith
  · change dist (P1.point ν P1.last) (γ 1) ≤ d * ν
    rw [leadCodeOfIsLead_point S hd2 hν e _ _ _ _ NL n₁ y₁ h1 P1.last le_rfl, dist_eq_norm, ← witExt_one]
    refine h1.attach.trans ?_
    have hsq : √(d : ℝ) ≤ d := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      nlinarith
    nlinarith

/-- **Every favorable seed gives a valid label** (Part B `b:lem-label-exists`; part (iii) of `SiteCertOfLabel`), for
the (F6) seed constants and constants `(t₀, μ, ν)` satisfying the hypotheses of the leads (`b:lem-order`(a)) and the
cell size: if `D, E` are continuous length metrics with `SiteRefs(D)` and a favorable seed on every edge, then some
label of the catalogue is source-valid. -/
theorem exists_labelSource_of_seedFav (S : SiteData d) (hd : 2 ≤ d) (hlead : LeadsInput d)
    (hHE : S.seed.HE = seedConstHE S.seed.Hsd S.seed.σsd S.seed.Λ S.seedMin) (hsE : S.seed.sE = S.seed.σsd)
    (hA : S.seed.A = seedConstA S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M S.seedMin)
    (hα : S.seed.α = 1 / S.seed.β₀) (hβ : S.seed.β = S.seed.σ₀)
    (hℓ₀ : S.seed.ℓ₀ = seedConstEll0 S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M S.seed.Λ)
    (hℓ₁ : S.seed.ℓ₁ = seedConstEll1 S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.M S.seed.Λ)
    (hd₀ : S.seed.d₀ = seedConstD0 S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M S.seed.Λ)
    {t₀ μ ν v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1 / 2) (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1 / 6) (hμ : 0 < μ)
    (hμL : S.boxHalfSide / 32 + μ ≤ S.boxHalfSide) (hν : 0 < ν)
    (hgrid : ∀ e i, Routing.OnGrid ν 0 (S.port e i))
    (hνN : ν ≤ Routing.gpC0 d * (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀ / (4 * √(d : ℝ))) /
      (2 * (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) : ℝ) + 5) ^ 3)
    (hνr : √(d : ℝ) * ν ≤ Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀)
    {D E : ContMetric d} (hD : D.IsLength) (hE : E.IsLength) (hR : SiteRefs S.Hup S.s S.Hlo S.b S.mc S.A0 D)
    (hfav : ∀ e : S.Edge, ∃ j : Fin S.Ntr, SeedFav S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M
      S.seed.Hsd S.seed.σsd S.seed.Λ v D E (S.edgeCenter e) (S.seedRadius j)) :
    ∃ ℓ : SiteLabel S (labelCellCutoff S μ) (labelLeadCutoff ν)
        (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀)) μ ν
        (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) (Routing.gpC1 4),
      labelSource S t₀ v ℓ D E := by
  have hd2 : 2 ≤ d := by omega
  have hsmin : 0 < S.seedMin := by
    unfold SiteData.seedMin
    exact mul_pos (div_pos (S.boxHalfSide_pos hd2) (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)
  have key : ∀ e : S.Edge, ∃ Ee : EdgeLabel S e (labelCellCutoff S μ) (labelLeadCutoff ν)
      (Routing.leadN d (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀)) μ ν
      (Routing.leadR S.seed.A S.seed.α S.seed.β S.boxHalfSide t₀) (Routing.gpC1 4),
      EdgeSource S.seed.HE S.seed.sE S.seed.A S.seed.α S.seed.β S.seed.ℓ₀ S.seed.ℓ₁ S.seed.d₀ v
        (S.edgeCenter e) (S.seedRadius Ee.1.trial) (fun γ => labelGeo S e Ee t₀ γ) D E := by
    intro e
    obtain ⟨j, hj⟩ := hfav e
    have hsr : S.seedMin ≤ S.seedRadius j := q5_seedMin_le_seedRadius S j hd2
    have hr1 : S.seedRadius j ≤ 1 :=
      (q5_seedRadius_le S hd2 j).trans (by linarith [S.boxHalfSide_le_one hd2])
    obtain ⟨hup, γ, hγ, lam, hlam, ha, hb, hc, hfe⟩ :=
      exists_seedArc_of_seedFav hD hE (by linarith [S.seed.H₀_ge]) S.seed.σ₀_pos
        (by linarith [S.seed.β₀_gt]) S.seed.m_pos (by linarith [S.seed.Hsd_ge]) S.seed.σsd_pos.le hv hv1
        hsmin hsr hr1 hj
    rw [← hA, ← hα, ← hβ] at hγ
    obtain ⟨Ee, hEj, hgeo⟩ :=
      exists_edgeLabel_of_arc S hd hlead e j hγ ht₀ ht₀' hμ hμL hν (hgrid e 0) (hgrid e 1) hνN hνr
    refine ⟨Ee, ?_⟩
    rw [hEj]
    refine ⟨by rwa [hHE, hsE], γ, hγ, lam, by rwa [hℓ₀, hℓ₁], ha, by rwa [hd₀], hc, hfe, hgeo⟩
  choose ℓ hℓ using key
  exact ⟨ℓ, hR, hℓ⟩

/-- **Every favorable seed gives a valid label** (Part B `b:lem-label-exists`; part (iii) of `SiteCertOfLabel`) with
the explicit constants (O1)–(O10) of `siteConsts` at a tolerance `v ∈ (0, 1/2]` and the (F6) seed constants: if
`D, E` are continuous length metrics with `SiteRefs(D)` and a favorable seed on every edge, some label of the
catalogue is source-valid. -/
theorem exists_label_of_seedFav (S : SiteData d) (hd : 2 ≤ d) (hlead : LeadsInput d)
    (hHE : S.seed.HE = seedConstHE S.seed.Hsd S.seed.σsd S.seed.Λ S.seedMin) (hsE : S.seed.sE = S.seed.σsd)
    (hA : S.seed.A = seedConstA S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M S.seedMin)
    (hα : S.seed.α = 1 / S.seed.β₀) (hβ : S.seed.β = S.seed.σ₀)
    (hℓ₀ : S.seed.ℓ₀ = seedConstEll0 S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M S.seed.Λ)
    (hℓ₁ : S.seed.ℓ₁ = seedConstEll1 S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.M S.seed.Λ)
    (hd₀ : S.seed.d₀ = seedConstD0 S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M S.seed.Λ)
    (Cnet : ℝ) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1 / 2)
    {D E : ContMetric d} (hD : D.IsLength) (hE : E.IsLength) (hR : SiteRefs S.Hup S.s S.Hlo S.b S.mc S.A0 D)
    (hfav : ∀ e : S.Edge, ∃ j : Fin S.Ntr, SeedFav S.seed.H₀ S.seed.σ₀ S.seed.β₀ S.seed.m S.seed.M
      S.seed.Hsd S.seed.σsd S.seed.Λ v D E (S.edgeCenter e) (S.seedRadius j)) :
    ∃ ℓ : SiteLabel S (labelCellCutoff S (siteConsts S Cnet v).μ) (labelLeadCutoff (siteConsts S Cnet v).ν)
        (siteConsts S Cnet v).N (siteConsts S Cnet v).μ (siteConsts S Cnet v).ν (siteConsts S Cnet v).r
        (Routing.gpC1 4),
      labelSource S (siteConsts S Cnet v).t₀ v ℓ D E := by
  have hd2 : 2 ≤ d := by omega
  have hr1 := siteConsts_r_le_one S hd2 Cnet v hv
  exact exists_labelSource_of_seedFav S hd hlead hHE hsE hA hα hβ hℓ₀ hℓ₁ hd₀ hv.le hv1
    (siteConsts_t₀_pos S Cnet v hv) (siteConsts_t₀_le_sixth S Cnet v hv (by linarith))
    (q5_siteConsts_μ_pos S hd2 Cnet v) (q5_siteConsts_μ_le S hd2 Cnet hv)
    (siteConsts_ν_pos S hd2 Cnet v) (fun e i => siteConsts_port_onGrid S hd2 Cnet v e i)
    (siteConsts_lead_grid_constraint S hd2 Cnet v hv hr1) (siteConsts_lead_short S hd2 Cnet v hv hr1).1
    hD hE hR hfav

end

/-! ### Fork of `HigherDimLQGContinuity/SiteCert/OfNet.lean` -/

section

open Set Metric
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
variable {d : ℕ}

/-- **The site certificate from the label networks** (Part B `b:thm-sitecert`; see the module docstring for the two
inputs `hcount`, `hnet`, which are statements about Part B's concrete label objects). -/
theorem q7b_siteCert_of_net (hd : 2 ≤ d) (hlead : LeadsInput d)
    (hcount : ∀ (S : SiteData d) (Kc Kl N : ℕ) (μ ν r c₁ : ℝ),
      Nat.card (SiteLabel S Kc Kl N μ ν r c₁) ≤
        (S.Ntr * (2 ^ ((2 * Kc + 1) ^ d)) ^ 3 * ((N + 1) * ((2 * Kl + 1) ^ d) ^ (N + 1)) ^ 2) ^
          Nat.card S.Edge)
    (hnet : ∀ S : SiteData d, ∃ Cnet : ℝ, 1 ≤ Cnet ∧ ∀ v : ℝ, Q7bConstOK S (siteConsts S Cnet v) v →
      ∀ ℓ : q7bLabel S Cnet v, IsRealizable S ℓ S.seed.A S.seed.α S.seed.β (siteConsts S Cnet v).t₀ →
        Nonempty (Q7bNet S (siteConsts S Cnet v) ℓ)) :
    SiteCertOfLabel d := by
  intro Hup s Hlo b mc A0 hHup hs hs1 hHlo hb hmc hA0
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  obtain ⟨mesh⟩ := exists_siteMeshData hd2 Hup s (siteEps0 mc Hlo) hs (q7b_siteEps0_pos hmc hHlo)
  -- the fixed geometry depends on the mesh only; it is read off a site data with this mesh
  let seed₀ : SiteSeedData := q7bSeed 1 (1 / 2) 2 1 2 1 1 1 (q7bSeedMin mesh 0) le_rfl (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num) le_rfl one_pos le_rfl le_rfl
    (q7bSeedMin_pos hd1 mesh 0) (q7bSeedMin_le_one hd1 mesh 0)
  let S₀ : SiteData d := q7bSiteData Hup s Hlo b mc A0 hHup hs hs1 hHlo hb hmc hA0 mesh 0 seed₀
  have := q7b_finite_edge S₀
  refine ⟨S₀.Edge, Fintype.ofFinite _, fun e => S₀.edgeCenter e, S₀.boxHalfSide, S₀.boxHalfSide_pos hd2,
    fun e => S₀.center_ball_interior_C hd2 e, ?_⟩
  intro Ntr H₀ σ₀ β₀ m M Hsd σsd Λ hH₀ hσ₀ hσ₀1 hβ₀ hm hmM hHsd hσsd hσsd1 hΛ
  -- the site data with the seed constants (F6)
  let seed : SiteSeedData := q7bSeed H₀ σ₀ β₀ m M Hsd σsd Λ (q7bSeedMin mesh Ntr) hH₀ hσ₀ hσ₀1 hβ₀ hm hmM
    hHsd hσsd hσsd1 hΛ (q7bSeedMin_pos hd1 mesh Ntr) (q7bSeedMin_le_one hd1 mesh Ntr)
  let S : SiteData d := q7bSiteData Hup s Hlo b mc A0 hHup hs hs1 hHlo hb hmc hA0 mesh Ntr seed
  obtain ⟨Cnet, hCnet, hnetS⟩ := hnet S
  obtain ⟨vsite, c, Cmax, K, hvsite, hvsite1, hc, hCmax, hK, -, -, -, -, hspec⟩ :=
    siteConsts_spec S hd2 Cnet (by linarith)
  obtain ⟨Cb, hCb, hprof⟩ := labelBump_spec (d := d) hd1
  -- the polynomial constants (fixed before `v`)
  set kd : ℝ := 2 * ((d / 2 : ℕ) + 1 : ℝ) with hkd
  have hkd0 : 0 ≤ kd := by positivity
  set E : ℕ := Nat.card S.Edge with hE
  set A1 : ℝ := |Real.log c| + K with hA1
  set A2 : ℝ := Cb * c ^ (-kd) with hA2
  set A3 : ℝ := E * (Ntr + 3 * (2 * (S.boxHalfSide / c + 3) + 1) ^ d + 2 * (Cmax + 1) +
    2 * (Cmax + 1) * (2 * (5 / 2 / c + 3) + 1) ^ d) with hA3
  have hA1_0 : 0 ≤ A1 := by positivity
  have hA2_0 : 0 ≤ A2 := mul_nonneg hCb.le (Real.rpow_nonneg hc.le _)
  have hA3_0 : 0 ≤ A3 := by
    have hL := S.boxHalfSide_pos hd2
    positivity
  set Ap : ℝ := max A1 (max A2 A3) with hAp
  set kp : ℝ := max 1 (max (K * kd) (K * (d + 1))) with hkp
  refine ⟨S.seed.d₀, vsite, Ap, kp, S.seed.d₀_pos, hvsite, hvsite1, ?_⟩
  rintro v ⟨hv0, hv⟩
  obtain ⟨hA, hB, hC, hpoly⟩ := hspec v hv0 hv
  have hok := q7bConstOK_of_spec S hd2 hCnet hv0 (hv.trans hvsite1) hA hB hC
  have hfin := q7b_finite_label S Cnet v
  have hnetv := hnetS v hok
  -- the realizable labels and their networks
  let Real' : Type := {ℓ : q7bLabel S Cnet v //
    IsRealizable S ℓ S.seed.A S.seed.α S.seed.β (siteConsts S Cnet v).t₀}
  let net : ∀ ℓ : Real', Q7bNet S (siteConsts S Cnet v) ℓ.1 := fun ℓ => (hnetv ℓ.1 ℓ.2).some
  have hς := hok.ς_pos
  have hς1 : (siteConsts S Cnet v).ς ≤ 1 := hpoly.ς.2
  let cat : SiteCatalogue d :=
    { Label := Real'
      fintypeLabel := Fintype.ofFinite _
      prof := fun ℓ => labelBump (net ℓ).U (siteConsts S Cnet v).ς hς
      Source := fun ℓ D E => labelSource S (siteConsts S Cnet v).t₀ v ℓ.1 D E }
  -- (i) the catalogue size
  have hcard : Real.log (@Fintype.card cat.Label cat.fintypeLabel) ≤ polyB Ap kp 0 v⁻¹ := by
    have hJ := hcount S (labelCellCutoff S (siteConsts S Cnet v).μ) (labelLeadCutoff (siteConsts S Cnet v).ν)
      (siteConsts S Cnet v).N (siteConsts S Cnet v).μ (siteConsts S Cnet v).ν (siteConsts S Cnet v).r
      (Routing.gpC1 4)
    rw [← @Nat.card_eq_fintype_card _ cat.fintypeLabel]
    have hJ' : Nat.card cat.Label ≤ _ := (Finite.card_subtype_le _).trans hJ
    refine (q7b_log_card_le hJ').trans ?_
    have h := q7b_count_le_polyB (d := d) (E := E) (Ntr := Ntr) (L := S.boxHalfSide)
      (S.boxHalfSide_pos hd2).le hc hCmax.le hK.le hv0 hpoly.μ.1 hpoly.ν.1 hpoly.N
    refine le_trans (le_of_eq ?_) (h.trans (q7b_polyB_mono hv0 hA3_0
      ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))))
    rfl
  refine ⟨cat, (siteConsts S Cnet v).θ, (siteConsts S Cnet v).ς, (siteConsts S Cnet v).δsep,
    (siteConsts S Cnet v).enet, (siteConsts S Cnet v).eatt, ?_, hok.θ_lt, hς, hC.2.1, hC.1, hC.2.2.2.1,
    hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the exponential lower bound for `θ`
    have h1 := q7b_exp_neg_polyB_le hc hK.le hv0 hpoly.θ.1
    refine le_trans (Real.exp_le_exp.2 ?_) h1
    exact neg_le_neg (q7b_polyB_mono hv0 hA1_0 (le_max_left _ _) (le_max_left _ _))
  · -- (i) the profiles
    intro ℓ
    obtain ⟨h1, h2, h3⟩ := hprof (net ℓ).U _ hς hς1 (net ℓ).thick_subset
    refine ⟨h1, h2, ?_⟩
    refine (labelBump_cm_polyB hς hCb.le hc hK.le hv0 hpoly.ς.1 h3).mono
      (q7b_polyB_mono hv0 hA2_0 ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
  · -- (ii) Borel validity on pairs of length metrics
    intro ℓ
    exact labelSource_borel S hd2 _ v ℓ.1
  · -- (ii) locality in `B`
    intro ℓ D E D₂ E₂ hD hE
    exact labelSource_local S hd2 _ v ℓ.1 hD hE
  · -- (ii) validity contains the primary references
    intro ℓ D E h
    exact siteRefs_of_labelSource S h
  · -- (iii) exhaustion
    intro D E hD hE hR hfav
    obtain ⟨ℓ, hℓ⟩ := exists_label_of_seedFav S hd hlead rfl rfl rfl rfl rfl rfl rfl rfl Cnet hv0 (by linarith) hD hE hR
      (by
        intro e
        obtain ⟨j, hj⟩ := hfav e
        refine ⟨j, ?_⟩
        have hr : S.seedRadius j = S.boxHalfSide / 4 * (8 : ℝ)⁻¹ ^ ((j : ℕ) + 1) := q5_seedRadius_eq S j
        rw [hr]
        exact hj)
    exact ⟨⟨ℓ, isRealizable_of_labelSource S hℓ⟩, hℓ⟩
  · -- (iv) the forcing certificate of every valid label
    intro ξ hξ ℓ D E hD hsrc
    exact q7b_forcingCert hd2 hok (net ℓ) _ (fun x => labelBump_apply _ _ _ x) hξ hD hsrc

end

/-! ### Fork of `HigherDimLQGContinuity/SiteCert/Holds.lean` -/

section



/-- **The site certificate (I27)** for every `d ≥ 2`, from the two-leads input (fork of HDLC's `siteCert_holds`). -/
theorem siteCert_of_inputs {d : ℕ} (hd : 2 ≤ d) (hlead : LeadsInput d) : SiteCertOfLabel d :=
  q7b_siteCert_of_net hd hlead q4_hcount (q4_hnet (by omega))

end

/-- At `d ≥ 3` the fork reproduces HDLC's site certificate: the two-leads input is `Routing.exists_leads`. -/
theorem siteCert_of_three {d : ℕ} (hd : 3 ≤ d) : SiteCertOfLabel d :=
  siteCert_of_inputs (by omega) (leadsInput_of_three hd)

end SmallParameterAllDim.R2.Gen
