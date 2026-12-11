import PositiveQMetric.S12.T12LSGeom
import PositiveQMetric.S12.T12LSProb
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.S11.E24SourceUnitBridge
import PositiveQMetric.S18.CappedDensity

/-!
# T12-LS (4/4): Lemma 12.9 in PR-SV-15's local form (`S15.I11LocalShellInput`)

Packet T12-LS. **`t12ls_localShell_of_std`**: `XferS11InputsA p` and Proposition 11.2 at unit scale
on the standard template (`S11StdProp112Fine p γ`, owner PR-SV-10) give `S15.I11LocalShellInput p`.
**`t12ls_localShell`**: the same from `S11StdCappedInput p` (field `stdCapped` of
`Theorem12OpenInputs6`).

Route, at a site `(z, j)` with `r = 64^j`: a dyadic level `m` with `2^{-m} = 2r` and a rational
`q` with `|q - z|_∞ < r/4`; the standard template at `(q, m)` (radii `2r < 4r < 6r < 12r`, working set
`W = band(2r, 12r)`), and the arm band `I = cube(q, 7r/2) ⊂ O = cube(q, 7r)`.
1. (`T12LSProb`) S11's events at `(q, m)` fail with probability `≤ q₀` for one constant `C` at
   all cutoffs `ε ≤ s₁ 2^{-m}`.
2. On the SV-11.2 coupling along the canonical cutoff sequence, on the good event, if the events
   hold for infinitely many `k`, Lemma 12.9's argument (`retained_success_actual_connector`, along
   that subsequence) gives the actual connector property of the limit for the band `I ⊂ O` in `W`;
   hence the code event `CodeGood` (`T12LSGeom`). So `CodeGood` fails with probability `≤ q₀`.
3. `CodeGood` is null-measurable and determined by the field on the annulus modulo constants
   (`T12LSCode`, PreStrong locality and Weyl scaling, `e24_localVersion_of_fiber`).
4. `CodeGood` gives the shell (`t12ls_allArm_of_codeGood`) with constant `2C`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.T12LS

open Assembly Interfaces S11 HigherDimLQGMetric

local instance t12lsEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance t12lsEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-! ## Monotonicity of the code event in the constant -/

theorem t12ls_codeGood_mono {d : ℕ} {f : Space d → Space d → ℝ≥0∞} {Kp W : Set (Space d)}
    {I O : RationalCube d} {C C' : ℝ≥0} (hCC : C ≤ C') (h : CodeGood f Kp W I O C) :
    CodeGood f Kp W I O C' := by
  rintro P Q ⟨hP, hQ, t, ht, htW⟩
  refine h P Q ⟨hP, hQ, t, lt_of_le_of_lt ?_ ht, htW⟩
  gcongr

/-! ## Dyadic cubes and the geometry of a shell site -/

section Geometry

variable {d : ℕ}

/-- The dyadic cube `(q, a 2^{-m})`. -/
def dcube (q : Fin d → ℚ) (m : ℕ) (a : {r : ℚ // 0 < r}) : RationalCube d :=
  s11AnnularInner a (s11DyadicAnnulus q m)

theorem dcube_rad (q : Fin d → ℚ) (m : ℕ) (a : {r : ℚ // 0 < r}) :
    (((dcube q m a).2.1 : ℚ) : ℝ) = (a.1 : ℝ) * (1 / 2 : ℝ) ^ m := by
  simp only [dcube, s11AnnularInner, s11DyadicAnnulus]
  push_cast
  rw [one_div, inv_pow]

theorem dcube_openSet (q : Fin d → ℚ) (m : ℕ) (a : {r : ℚ // 0 < r}) :
    (dcube q m a).openSet = HigherDimLFPP.DGZ.obox (ratPt q) ((a.1 : ℝ) * (1 / 2 : ℝ) ^ m) := by
  rw [← dcube_rad]
  rfl

theorem dcube_closedSet (q : Fin d → ℚ) (m : ℕ) (a : {r : ℚ // 0 < r}) :
    (dcube q m a).closedSet = HigherDimLFPP.DGZ.cbox (ratPt q) ((a.1 : ℝ) * (1 / 2 : ℝ) ^ m) := by
  rw [← dcube_rad]
  rfl

theorem dcube_closure (q : Fin d → ℚ) (m : ℕ) (a : {r : ℚ // 0 < r}) :
    closure (dcube q m a).openSet =
      HigherDimLFPP.DGZ.cbox (ratPt q) ((a.1 : ℝ) * (1 / 2 : ℝ) ^ m) := by
  rw [RationalCube.closure_openSet_eq_closedSet, dcube_closedSet]

theorem dcube_closure_subset (q : Fin d → ℚ) (m : ℕ) {a b : {r : ℚ // 0 < r}} (h : a.1 < b.1) :
    closure (dcube q m a).openSet ⊆ (dcube q m b).openSet := by
  rw [dcube_closure, dcube_openSet]
  have h' : (a.1 : ℝ) < b.1 := by exact_mod_cast h
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  intro x hx i
  exact (hx i).trans_lt (mul_lt_mul_of_pos_right h' hp)

/-- The arm band of a site. -/
def aI : {r : ℚ // 0 < r} := ⟨7 / 4, by norm_num⟩
def aO : {r : ℚ // 0 < r} := ⟨7 / 2, by norm_num⟩

/-- The working set of the standard template at `(q, m)`. -/
def stdWork (q : Fin d → ℚ) (m : ℕ) : Set (Space d) :=
  B_band (dcube q m stdA1) (dcube q m stdB1)

theorem stdWork_compact (q : Fin d → ℚ) (m : ℕ) : IsCompact (stdWork q m) :=
  isCompact_B_band _ _

theorem stdWork_eq (q : Fin d → ℚ) (m : ℕ) : stdWork q m =
    HigherDimLFPP.DGZ.cbox (ratPt q) (6 * (1 / 2 : ℝ) ^ m) \
      HigherDimLFPP.DGZ.obox (ratPt q) (1 * (1 / 2 : ℝ) ^ m) := by
  rw [stdWork, B_band, dcube_closedSet, dcube_openSet]
  norm_num [stdA1, stdB1]

theorem t12ls_band_subset_work (q : Fin d → ℚ) (m : ℕ) :
    B_band (dcube q m aI) (dcube q m aO) ⊆ stdWork q m := by
  rw [stdWork_eq, B_band, dcube_closedSet, dcube_openSet]
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  rintro x ⟨hx1, hx2⟩
  refine ⟨fun i => (hx1 i).trans ?_, fun h => hx2 fun i => (h i).trans_le ?_⟩
  · norm_num [aO]
  · norm_num [aI]

variable {z : Space d} {r : ℝ} {q : Fin d → ℚ} {m : ℕ}

theorem t12ls_hole (hr : 0 < r) (hq : ∀ i, |ratPt q i - z i| < r / 4)
    (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    HigherDimLFPP.DGZ.cbox z (2 * r) ⊆ (dcube q m aI).openSet := by
  rw [dcube_openSet, hm]
  refine S15.cbox_subset_obox_of_center_buffer z (ratPt q) (δ := r / 4)
    (fun i => by rw [abs_sub_comm]; exact (hq i).le) ?_
  norm_num [aI]; linarith

theorem t12ls_outer (hr : 0 < r) (hq : ∀ i, |ratPt q i - z i| < r / 4)
    (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    (dcube q m aO).openSet ⊆ HigherDimLFPP.DGZ.obox z (32 * r) := by
  rw [dcube_openSet, hm]
  intro x hx i
  have h1 := hx i
  have h2 := hq i
  have h3 := abs_sub_le (x i) (ratPt q i) (z i)
  norm_num [aO] at h1
  linarith

/-- The working set lies in the radius-one capped constraint. -/
theorem t12ls_work_capped (hr : 0 < r) (hr1 : r ≤ 1 / 128)
    (hz1 : 3 / 4 ≤ cubicalRadius (z - 0)) (hz2 : cubicalRadius (z - 0) ≤ 3)
    (hq : ∀ i, |ratPt q i - z i| < r / 4) (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    stdWork q m ⊆ cappedConstraint (0 : Space d) 1 := by
  rw [stdWork_eq, hm]
  rintro x ⟨hx, -⟩
  have hxz : cubicalRadius (x - z) ≤ 13 * r := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 := hx i
    have h2 := hq i
    have h3 := abs_sub_le (x i) (ratPt q i) (z i)
    rw [Real.norm_eq_abs]
    simp only [PiLp.sub_apply]
    linarith
  have htri1 : cubicalRadius (x - 0) ≤ cubicalRadius (z - 0) + cubicalRadius (x - z) := by
    have e : (fun i => (x - 0) i) = (fun i => (z - 0) i) + (fun i => (x - z) i) := by
      funext i; simp
    unfold cubicalRadius
    rw [e]
    exact norm_add_le _ _
  have htri2 : cubicalRadius (z - 0) ≤ cubicalRadius (x - 0) + cubicalRadius (x - z) := by
    have e : (fun i => (z - 0) i) = (fun i => (x - 0) i) - (fun i => (x - z) i) := by
      funext i; simp
    unfold cubicalRadius
    rw [e]
    exact norm_sub_le _ _
  constructor <;> nlinarith

/-- The working set lies in the Euclidean annulus `ann(z, r, 64(√d+1) r)`. -/
theorem t12ls_work_ann (hr : 0 < r) (hq : ∀ i, |ratPt q i - z i| < r / 4)
    (hm : (1 / 2 : ℝ) ^ m = 2 * r) :
    stdWork q m ⊆ ann z (1 * r) ((64 * (Real.sqrt d + 1)) * r) := by
  rw [stdWork_eq, hm]
  rintro x ⟨hx, hx'⟩
  have hxz : cubicalRadius (x - z) ≤ 13 * r := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 := hx i
    have h2 := hq i
    have h3 := abs_sub_le (x i) (ratPt q i) (z i)
    rw [Real.norm_eq_abs]
    simp only [PiLp.sub_apply]
    linarith
  refine ⟨?_, ?_⟩
  · simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, not_forall, not_lt] at hx'
    obtain ⟨i, hi⟩ := hx'
    have h2 := hq i
    have h3 := abs_sub_le (x i) (z i) (ratPt q i)
    have h4 : |z i - ratPt q i| = |ratPt q i - z i| := abs_sub_comm _ _
    have h5 : |(x - z) i| ≤ ‖x - z‖ := by
      have := PiLp.norm_apply_le (x - z) i
      rwa [Real.norm_eq_abs] at this
    simp only [PiLp.sub_apply] at h5
    linarith
  · have h1 := norm_le_sqrt_mul_cubicalRadius (x - z)
    have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have h2 : Real.sqrt d * cubicalRadius (x - z) ≤ Real.sqrt d * (13 * r) :=
      mul_le_mul_of_nonneg_left hxz hs
    nlinarith

theorem t12ls_sphere_ann (hr : 0 < r) :
    Metric.sphere z (3 / 2 * r) ⊆ ann z (1 * r) ((64 * (Real.sqrt d + 1)) * r) := by
  intro x hx
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  refine ⟨by rw [hx]; linarith, ?_⟩
  rw [hx]
  nlinarith

/-- A dyadic level with `2^{-m} = 2 · 64^j` for `j ≤ -2`. -/
theorem t12ls_exists_level {j : ℤ} (hj : j ≤ -2) :
    ∃ m : ℕ, (1 / 2 : ℝ) ^ m = 2 * (64 : ℝ) ^ j := by
  refine ⟨(-6 * j - 1).toNat, ?_⟩
  have hk : (((-6 * j - 1).toNat : ℕ) : ℤ) = -6 * j - 1 := Int.toNat_of_nonneg (by omega)
  have h1 : (1 / 2 : ℝ) ^ (-6 * j - 1).toNat = (2 : ℝ) ^ (6 * j + 1) := by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, hk]
    congr 1
    ring
  rw [h1, zpow_add₀ two_ne_zero, zpow_one, zpow_mul]
  norm_num
  ring

theorem t12ls_j_le (j : ℤ) (hj : (64 : ℝ) ^ j ≤ 1 / 128) : j ≤ -2 := by
  by_contra h
  push Not at h
  have h1 : (64 : ℝ) ^ (-1 : ℤ) ≤ (64 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
  norm_num at h1
  linarith

/-- A rational point within `r/4` of `z` in every coordinate. -/
theorem t12ls_exists_rat (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ q : Fin d → ℚ, ∀ i, |ratPt q i - z i| < r / 4 := by
  have h : ∀ i : Fin d, ∃ a : ℚ, z i < a ∧ (a : ℝ) < z i + r / 4 := fun i =>
    exists_rat_btwn (by linarith)
  choose q hq1 hq2 using h
  refine ⟨q, fun i => ?_⟩
  have e : ratPt q i = (q i : ℝ) := rfl
  rw [e, abs_lt]
  constructor <;> linarith [hq1 i, hq2 i]

end Geometry

/-! ## Locality of the code event -/

/-- **The code event is measurable for the field on `J` modulo constants**, for every PreStrong
rule, compact `W ⊆ J` and sphere `∂B(z, ρ) ⊆ J`. -/
theorem t12ls_local (p : Parameters) (E : Rule p) (hE : PreStrong p E)
    (J : TopologicalSpace.Opens (Space p.d)) (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : Metric.sphere z ρ ⊆ J) {W : Set (Space p.d)} (hW : IsCompact W)
    (hWJ : W ⊆ J) (I O : RationalCube p.d) (C : ℝ≥0) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F ∧
      {h | CodeGood (fun x y => (E h).toExtMetric (x, y)) W W I O C} =ᵐ[i11Law p] F := by
  set Ev : Set (Distribution p.d) :=
    {h | CodeGood (fun x y => (E h).toExtMetric (x, y)) W W I O C} with hEv
  have hmeas : NullMeasurableSet Ev (i11Law p) :=
    t12ls_nullMeasurable_codeGood p hE.borel hW hW I O C
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    addConst ω (-sphereAvg ω ρ z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (measurable_sphereAvg_left ρ z).neg
  obtain ⟨FE, -, hFE⟩ := hE.locality (i11Law p) gf hgf.isLGFPlusCont J
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ,
      (E (addConst h κ)).toExtMetric =
        (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hE.weyl (i11Law p) id hid.isLGFPlusCont,
      hE.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (E g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (E (addConst h κ)).toExtMetric =
        (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (E (gf h)) J q.1 q.2 = FE (restrictTo J (gf h)) q)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hscale, hFE] with h h1 h2
    exact ⟨h1, h2⟩
  have hsc : ∀ h, Good h →
      (CodeGood (fun x y => (E (gf h)).toExtMetric (x, y)) W W I O C ↔
        CodeGood (fun x y => (E h).toExtMetric (x, y)) W W I O C) := by
    intro h hg
    have h2 : (E (gf h)).toExtMetric = (E h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h ρ z)) (Real.exp_pos _) := hg.1 _
    rw [h2]
    exact t12ls_codeGood_scale _ _ _ W W I O C
  refine (fun hloc => ?_) (e24_localVersion_of_fiber p (J := J) (V := J) le_rfl z hρ hS Ev hmeas
    Good hGood ?_)
  · obtain ⟨F, hFm, hFeq⟩ := hloc
    exact ⟨F, hFm, hFeq⟩
  intro h h' hg hg' hrec
  have hrec' : restrictTo J (gf h) = restrictTo J (gf h') := hrec
  have hsame : E24SameInternal (E (gf h)).toExtMetric (E (gf h')).toExtMetric
      (J : Set (Space p.d)) := by
    intro x hx y hy
    have e1 := hg.2 (⟨x, hx⟩, ⟨y, hy⟩)
    have e2 := hg'.2 (⟨x, hx⟩, ⟨y, hy⟩)
    rw [hrec'] at e1
    exact e1.trans e2.symm
  have hmid : CodeGood (fun x y => (E (gf h)).toExtMetric (x, y)) W W I O C ↔
      CodeGood (fun x y => (E (gf h')).toExtMetric (x, y)) W W I O C := by
    unfold CodeGood
    rw [t12ls_gIn_eq_of_sameInternal hWJ hsame]
  simp only [hEv, mem_ofPred_eq]
  rw [← hsc h hg, ← hsc h' hg']
  exact hmid

/-! ## The probability of the code event -/

/-- **The code event fails with small probability**, for every canonical rule: Lemma 12.9's
argument on the SV-11.2 coupling, with the events of Proposition 11.2 at the standard template. -/
theorem t12ls_prob (p : Parameters) (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E)
    (q : Fin p.d → ℚ) (m : ℕ) {C₀ : ℝ≥0} {s₁ qq : ℝ} (hs₁ : 0 < s₁) (hqq : 0 ≤ qq)
    (hsmall : ∀ ε : Scale, (divScale ε (dyScale m)).1 ≤ s₁ →
      srcP.real (srcField p.d ⁻¹' (stdEv p ε q m C₀)ᶜ) ≤ qq)
    (I O : RationalCube p.d) (h10 : closure I.openSet ⊆ (dcube q m stdA0).openSet)
    (h01 : closure (dcube q m stdB0).openSet ⊆ O.openSet) {C : ℝ≥0} (hC : C₀ ≤ C) :
    i11Law p {h | ¬ CodeGood (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
      I O C} ≤ ENNReal.ofReal qq := by
  obtain ⟨hDB, ε, Cp, hCp, hDC⟩ := hcan
  obtain ⟨I2⟩ := H.I2 ε hCp.1
  obtain ⟨I8⟩ := H.I8 ε hCp.1
  obtain ⟨S, -⟩ := xfer_exists_lfppCoupling_sbA I2 I8
  obtain ⟨k₀, hgood⟩ := S.ae_good H.hQ hCp.1 H.I1 H.I2c (pointMoment_of_internal H.I3)
  -- the enhanced limit metric is `E` of the enhanced limiting field
  have hSG : ∀ᵐ ω ∂S.P, S.epiLim ω = epi (E (S.hlim ω)) := by
    let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
      {x | x.2 = epi (E x.1)}
    have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hDB.comp measurable_fst)
    have hCG : ∀ᵐ ω ∂Cp.P, (Cp.field ω, epi (Cp.metric ω)) ∈ G := by
      filter_upwards [hDC] with ω hω
      change epi (Cp.metric ω) = epi (E (Cp.field ω))
      rw [hω]
    have hmS : Measurable fun ω => (S.hlim ω, S.epiLim ω) :=
      S.measurable_hlim.prodMk S.measurable_epiLim
    have hm : Measurable fun ω => (Cp.field ω, epi (Cp.metric ω)) :=
      hCp.2.2.2.1.prodMk hCp.2.2.2.2.2.1
    have h1 : ∀ᵐ x ∂Cp.P.map (fun ω => (Cp.field ω, epi (Cp.metric ω))), x ∈ G :=
      (ae_map_iff hm.aemeasurable hG).mpr hCG
    rw [← xfer_projection_lawA S hCp] at h1
    exact (ae_map_iff hmS.aemeasurable hG).mp h1
  -- dyadic cubes of the template
  have h00 : closure (dcube q m stdA0).openSet ⊆ (dcube q m stdB0).openSet :=
    dcube_closure_subset q m (by norm_num [stdA0, stdB0])
  -- on a good outcome, infinitely many successes give the code event
  have hkey : ∀ ω, S.Good k₀ ω → S.epiLim ω = epi (E (S.hlim ω)) →
      (∃ᶠ k in atTop, S.hk k ω ∈ stdEv p (ε (S.φ k)) q m C₀) →
      CodeGood (fun x y => (E (S.hlim ω)).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
        I O C := by
    intro ω hω hepi hfreq
    obtain ⟨ψ, hψ, hψev⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hd := xfer_dim_pos p
    set ρ := S.realizationAt k₀ ω hω with hρ
    have hD : SupercriticalLQGUniqueness.LSCTendsto
        (fun n x => (ρ.Dext (ψ n) x : EReal)) (fun x => (ρ.metric hd x : EReal)) :=
      (ρ.lscTendsto hd).comp_strictMono hψ
    have hrec := finite_path_recovery (ρ.metric hd) (fun n => ρ.Dext (ψ n)) hD
      (fun n => contExtMetric_isLength _ (ρ.isLength (ψ n))) (fun n => contExtMetric_lt_top _)
      (fun n => continuous_contExtMetric_val _) (fun n => ρ.continuous_pt (ψ n))
      (ρ.bounded_unit hd) (ρ.rational_near hd)
      (fun a b => ((ρ.prop_12_3 hd).2.2.2.2 a b).1.comp hψ.tendsto_atTop)
    have hconn := retained_success_actual_connector (A := Unit) (ρ.metric hd)
      (fun n => ρ.Dext (ψ n)) hD (fun n => continuous_contExtMetric_val _) (ρ.bounded_unit hd)
      hrec (fun _ => dcube q m stdA0) (fun _ => dcube q m stdB0) (fun _ => I) (fun _ => O)
      (fun _ => stdWork q m) (fun _ => True) C₀ (fun _ => stdWork_compact q m) (fun _ => h10)
      (fun _ => h00) (fun _ => h01) (fun _ _ => Eventually.of_forall fun n => (hψev n).2)
    have hcg := t12ls_codeGood_mono hC
      (t12ls_codeGood_of_connector (Kp := stdWork q m) _ hconn)
    have hfun : (fun x y => (ρ.metric hd).toExtMetric (x, y)) =
        fun x y => (E (S.hlim ω)).toExtMetric (x, y) := by
      funext x y
      have := S.realizationAt_metric k₀ ω hω hd (x, y)
      rw [hepi] at this
      exact this
    rw [← hfun]
    exact hcg
  -- all late cutoffs are allowed
  have hε0 : Tendsto (fun k => (ε (S.φ k)).1 / (dyScale m).1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := by
      have := hCp.1
      unfold smallScales at this
      exact tendsto_comap_iff.1 this
    have h2 := (h1.comp S.mono.tendsto_atTop).div_const (dyScale m).1
    simpa using h2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hε0.eventually (ge_mem_nhds hs₁))
  have hbound : ∀ k, K₀ ≤ k → S.P (S.hk k ⁻¹' (stdEv p (ε (S.φ k)) q m C₀)ᶜ) ≤
      ENNReal.ofReal qq := fun k hk =>
    t12ls_law_small p S.P (S.measurable_hk k) (S.hk_law k) _ q m C₀ hqq
      (hsmall _ (hK₀ k hk))
  have hev : S.P {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} ≤
      ENNReal.ofReal qq := by
    have hset : {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} =
        ⋃ N, {ω | ∀ k ≥ N, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, eventually_atTop]
    rw [hset]
    have hmono : Monotone fun N => {ω | ∀ k ≥ N, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} :=
      fun N N' hNN' ω hω k hk => hω k (hNN'.trans hk)
    refine le_of_tendsto' (tendsto_measure_iUnion_atTop hmono) fun N => ?_
    calc S.P {ω | ∀ k ≥ N, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀}
        ≤ S.P (S.hk (max N K₀) ⁻¹' (stdEv p (ε (S.φ (max N K₀))) q m C₀)ᶜ) :=
          measure_mono fun ω hω => hω _ (le_max_left _ _)
      _ ≤ _ := hbound _ (le_max_right _ _)
  -- transfer to the law of the limiting field
  have hnull : NullMeasurableSet
      {h | CodeGood (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m) I O C}
      (i11Law p) :=
    t12ls_nullMeasurable_codeGood p hDB (stdWork_compact q m) (stdWork_compact q m) I O C
  have hmap : i11Law p {h | ¬ CodeGood (fun x y => (E h).toExtMetric (x, y)) (stdWork q m)
      (stdWork q m) I O C} = S.P (S.hlim ⁻¹' {h | ¬ CodeGood (fun x y => (E h).toExtMetric (x, y))
        (stdWork q m) (stdWork q m) I O C}) := by
    have hlaw : S.P.map S.hlim = i11Law p := S.hlim_law
    rw [← hlaw, Measure.map_apply₀ S.measurable_hlim.aemeasurable (by rw [hlaw]; exact hnull.compl)]
  rw [hmap]
  calc S.P (S.hlim ⁻¹' _)
      ≤ S.P ({ω | ¬ (S.Good k₀ ω ∧ S.epiLim ω = epi (E (S.hlim ω)))} ∪
          {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hg : S.Good k₀ ω ∧ S.epiLim ω = epi (E (S.hlim ω))
        · exact Or.inr (Filter.not_frequently.1 fun hfr => hω (hkey ω hg.1 hg.2 hfr))
        · exact Or.inl hg
    _ ≤ S.P {ω | ¬ (S.Good k₀ ω ∧ S.epiLim ω = epi (E (S.hlim ω)))} +
          S.P {ω | ∀ᶠ k in atTop, S.hk k ω ∉ stdEv p (ε (S.φ k)) q m C₀} := measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal qq := add_le_add (le_of_eq (ae_iff.1 (hgood.and hSG))) hev
    _ = ENNReal.ofReal qq := zero_add _

/-! ## Lemma 12.9, local form -/

/-- **`S15.I11LocalShellInput` from the transfer bundle and Proposition 11.2 at unit scale on the
standard template.** -/
theorem t12ls_localShell_of_std (p : Parameters) (H : XferS11InputsA p) {γ : Scale}
    (hstd : S11StdProp112Fine p γ) : S15.I11LocalShellInput p := by
  intro qq hqq
  obtain ⟨C₀, s₁, hs₁, hsmall⟩ := t12ls_std_actual_small p hstd qq hqq
  set C : ℝ≥0 := max C₀ 1 with hCdef
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * (C : ℝ), by positivity, fun E hcan hPS z j hsite => ?_⟩
  obtain ⟨hz1, hz2, hj⟩ := hsite
  set r : ℝ := (64 : ℝ) ^ j with hrdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  obtain ⟨m, hm⟩ := t12ls_exists_level (t12ls_j_le j hj)
  obtain ⟨q, hq⟩ := t12ls_exists_rat z hr
  set J : TopologicalSpace.Opens (Space p.d) :=
    ⟨ann z ((1 : ℝ) * r) ((64 * (Real.sqrt p.d + 1)) * r), isOpen_ann _ _ _⟩ with hJ
  have hWJ : stdWork q m ⊆ (J : Set (Space p.d)) := t12ls_work_ann hr hq hm
  obtain ⟨F, hFm, hFeq⟩ := t12ls_local p E hPS J z (ρ := 3 / 2 * r) (by positivity)
    (t12ls_sphere_ann hr) (stdWork_compact q m) hWJ (dcube q m aI) (dcube q m aO) C
  refine ⟨Fᶜ, hFm.compl, ?_, ?_⟩
  · rw [← measure_congr hFeq.compl]
    exact t12ls_prob p H hcan q m hs₁ hqq.le (fun ε hε => hsmall ε m q hε) (dcube q m aI)
      (dcube q m aO) (dcube_closure_subset q m (by norm_num [aI, stdA0]))
      (dcube_closure_subset q m (by norm_num [aO, stdB0])) (le_max_left _ _)
  · filter_upwards [hFeq] with h hh hnot
    have hgood : CodeGood (fun x y => (E h).toExtMetric (x, y)) (stdWork q m) (stdWork q m)
        (dcube q m aI) (dcube q m aO) C := by
      have : h ∈ F := not_not.1 hnot
      rw [← hh] at this
      exact this
    exact t12ls_allArm_of_codeGood _ hC0
      (dcube_closure_subset q m (by norm_num [aI, aO])) (t12ls_band_subset_work q m)
      (t12ls_work_capped hr (hrdef ▸ hj) hz1 hz2 hq hm) (t12ls_hole hr hq hm)
      (t12ls_outer hr hq hm) hgood

/-- **`S15.I11LocalShellInput` from the transfer bundle and PR-SV-10's standard capped input**
(field `stdCapped` of `Theorem12OpenInputs6`). -/
theorem t12ls_localShell (p : Parameters) (H : XferS11InputsA p) (hs : S11StdCappedInput p) :
    S15.I11LocalShellInput p := by
  obtain ⟨γ, hγ⟩ := hs.stdT
  exact t12ls_localShell_of_std p H hγ.toStd

end PositiveQMetric.T12LS

#print axioms PositiveQMetric.T12LS.t12ls_local
#print axioms PositiveQMetric.T12LS.t12ls_prob
#print axioms PositiveQMetric.T12LS.t12ls_localShell_of_std
#print axioms PositiveQMetric.T12LS.t12ls_localShell
