import PositiveQMetric.S18.O1AnnLabel
import PositiveQMetric.S18.O3C7

/-!
# O1-Ann, part 6: the working predicate and its locality

The label `(z, j)` of Lemma 2.9 is placed at the rational grid point `c₀(z, j)` nearest to `z` on the grid
`δ_j ℤ^d`, `δ_j = 64^j/(8d)` (`o1annC0`), with radius `ρ_j = 2·64^j` (`o1annRho`); the working predicate is
the label event there (`o1annWork`).

* `o1ann_round`: `|z − c₀(z, j)|_∞ ≤ 64^j/(16d)`, hence `‖z − c₀‖ ≤ 64^j/16`.
* `o1ann_locality`: `T18PDbWorkingLocality p (1/2) (8(√d+1)) (o1annWork …)` for a PreStrong rule with bounded
  balls: domain `ann z (64^j/2) (8(√d+1)64^j)`, recentring on `∂B(z, 64^j)`; the clauses are moved to the
  recentring on `∂B(c₀, ρ_j)` (sphere averages are local, `t18wl_sphereAvg_congr`), and then
  (K1) `o3c7_cross_iff_rec` + `t18o3_mslc_congr`, (K2) `t12ls_codeGood_scale` +
  `t12ls_gIn_eq_of_sameInternal`, (K3) the scaling of internal distances + `e24_internal_eq_of_sameInternal`,
  all on a finite union of basic opens between `cubAnn(c₀, ρ_j/2, 3ρ_j)` and the domain (`t18wl_rule_good`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces T12LS HigherDimLQGMetric

variable {d : ℕ}

/-! ## §1. The label placement -/

/-- The grid step `δ_j = 64^j/(8d)`. -/
def o1annDelta (d : ℕ) (j : ℤ) : ℚ := (64 : ℚ) ^ j / (8 * d)

/-- The placed centre: `z` rounded to the grid `δ_j ℤ^d`. -/
def o1annC0 (z : Space d) (j : ℤ) : Fin d → ℚ :=
  fun i => o1annDelta d j * (round (z i / (o1annDelta d j : ℝ)) : ℤ)

/-- The placed radius `ρ_j = 2·64^j`. -/
def o1annRho (j : ℤ) : {r : ℚ // 0 < r} := ⟨2 * (64 : ℚ) ^ j, by positivity⟩

theorem o1ann_delta_cast (j : ℤ) : ((o1annDelta d j : ℚ) : ℝ) = (64 : ℝ) ^ j / (8 * d) := by
  rw [o1annDelta]
  push_cast
  ring

theorem o1ann_rho_cast (j : ℤ) : (((o1annRho j).1 : ℚ) : ℝ) = 2 * (64 : ℝ) ^ j := by
  rw [o1annRho]
  push_cast
  ring

theorem o1ann_round (hd : 0 < d) (z : Space d) (j : ℤ) :
    cubicalRadius (z - HigherDimLFPP.ratPt (o1annC0 z j)) ≤ (64 : ℝ) ^ j / (16 * d) := by
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set δ : ℝ := ((o1annDelta d j : ℚ) : ℝ) with hδ
  have hδ' : δ = (64 : ℝ) ^ j / (8 * d) := o1ann_delta_cast j
  have hδ0 : 0 < δ := by rw [hδ']; positivity
  refine o1ann_cr_le (by positivity) fun i => ?_
  have h1 := abs_sub_round (z i / δ)
  have e : (z - HigherDimLFPP.ratPt (o1annC0 z j)) i = δ * (z i / δ - round (z i / δ)) := by
    simp only [PiLp.sub_apply, o1ann_ratPt_apply, o1annC0]
    push_cast
    rw [← hδ]
    field_simp
  rw [e, abs_mul, abs_of_pos hδ0]
  calc δ * |z i / δ - round (z i / δ)| ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left h1 hδ0.le
    _ = (64 : ℝ) ^ j / (16 * d) := by rw [hδ']; field_simp; ring

theorem o1ann_round_norm (hd : 0 < d) (z : Space d) (j : ℤ) :
    ‖z - HigherDimLFPP.ratPt (o1annC0 z j)‖ ≤ (64 : ℝ) ^ j / 16 := by
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc _ ≤ Real.sqrt d * cubicalRadius (z - HigherDimLFPP.ratPt (o1annC0 z j)) :=
        norm_le_sqrt_mul_cubicalRadius _
    _ ≤ d * ((64 : ℝ) ^ j / (16 * d)) :=
        mul_le_mul hs (o1ann_round hd z j) (by unfold cubicalRadius; exact norm_nonneg _) (by positivity)
    _ = (64 : ℝ) ^ j / 16 := by field_simp

/-- **The working predicate** of the label `(z, j)`. -/
def o1annWork (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (E0 : Finset (Space p.d)) (a : ℝ)
    (C : ℝ≥0) (K : O1AnnPairIdx p.d E0 → Set (Space p.d)) (M : O1AnnPairIdx p.d E0 → ℝ) :
    Distribution p.d → Space p.d → ℤ → Prop :=
  fun h z j => o1annLab p E c E0 a C K M (o1annC0 z j) (o1annRho j) h

/-! ## §2. Geometry of the domain -/

/-- The locality constant `b = 8(√d + 1)`. -/
def o1annB (d : ℕ) : ℝ := 8 * (Real.sqrt d + 1)

theorem o1ann_sphere_subset (hd : 0 < d) (z : Space d) (j : ℤ) :
    Metric.sphere (HigherDimLFPP.ratPt (o1annC0 z j)) (2 * (64 : ℝ) ^ j) ⊆
      ann z (1 / 2 * (64 : ℝ) ^ j) (o1annB d * (64 : ℝ) ^ j) := by
  intro x hx
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hr := o1ann_round_norm hd z j
  have hs := Real.sqrt_nonneg (d : ℝ)
  set v := HigherDimLFPP.ratPt (o1annC0 z j)
  have t1 : ‖x - v‖ ≤ ‖x - z‖ + ‖z - v‖ := by
    have := norm_add_le (x - z) (z - v); rwa [sub_add_sub_cancel] at this
  have t2 : ‖x - z‖ ≤ ‖x - v‖ + ‖v - z‖ := by
    have := norm_add_le (x - v) (v - z); rwa [sub_add_sub_cancel] at this
  have t3 : ‖v - z‖ = ‖z - v‖ := norm_sub_rev v z
  refine ⟨by linarith, ?_⟩
  unfold o1annB
  nlinarith

theorem o1ann_cubAnn_subset (hd : 0 < d) (z : Space d) (j : ℤ) :
    t18o3_cubAnn (HigherDimLFPP.ratPt (o1annC0 z j)) ((64 : ℝ) ^ j) (6 * (64 : ℝ) ^ j) ⊆
      ann z (1 / 2 * (64 : ℝ) ^ j) (o1annB d * (64 : ℝ) ^ j) := by
  rintro x ⟨hx1, hx2⟩
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := o1ann_round hd z j
  have hrn := o1ann_round_norm hd z j
  have hs := Real.sqrt_nonneg (d : ℝ)
  set v := HigherDimLFPP.ratPt (o1annC0 z j)
  have t1 := cubicalRadius_sub_le x z v
  have t2 := cubicalRadius_le_norm (x - z)
  have t3 : ‖x - z‖ ≤ ‖x - v‖ + ‖v - z‖ := by
    have := norm_add_le (x - v) (v - z); rwa [sub_add_sub_cancel] at this
  have t4 : ‖v - z‖ = ‖z - v‖ := norm_sub_rev v z
  have t5 := norm_le_sqrt_mul_cubicalRadius (x - v)
  have h16 : (64 : ℝ) ^ j / (16 * d) ≤ (64 : ℝ) ^ j / 16 := by
    apply div_le_div_of_nonneg_left hp.le (by norm_num); nlinarith
  refine ⟨by linarith, ?_⟩
  unfold o1annB
  have : Real.sqrt d * cubicalRadius (x - v) ≤ Real.sqrt d * (6 * (64 : ℝ) ^ j) :=
    mul_le_mul_of_nonneg_left hx2 hs
  nlinarith

/-- Everything a label event looks at lies in the closed cubical annulus `[ρ/2, 3ρ]`. -/
theorem o1ann_work_subset_cubAnn {v : Space d} {r : ℝ} :
    o1Work v r ⊆ t18o3_cubAnn v (r / 2) (3 * r) := fun _ hx => ⟨hx.1.le, hx.2.le⟩

theorem o1ann_shell_subset_cubAnn {v : Space d} {r : ℝ} (hr : 0 < r) :
    e24MiddleShell v r ⊆ t18o3_cubAnn v (r / 2) (3 * r) :=
  fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Equal restrictions stay equal after adding the same constant (as `o17loc_restrictTo_addConst_congr`). -/
theorem o1ann_restrictTo_addConst_congr {U : TopologicalSpace.Opens (Space d)}
    {g g' : Distribution d} (hg : restrictTo U g = restrictTo U g') (κ : ℝ) :
    restrictTo U (addConst g κ) = restrictTo U (addConst g' κ) := by
  ext φ
  rw [restrictTo_addConst_apply, restrictTo_addConst_apply, hg]

/-! ## §3. Scaling of internal distances -/

theorem o1ann_pi_scale (D : ExtMetric (Space d)) {l : ℝ} (hl : 0 < l) (K : Set (Space d))
    (x y : Space d) :
    S19.pairInternal (D.scale l hl) K x y = ENNReal.ofReal l * S19.pairInternal D K x y := by
  unfold S19.pairInternal
  split_ifs with h
  · show LQGMetric.MetricGeometry.internalEDist ((D.scale l hl).pt '' K) _ _ =
      ENNReal.ofReal l * LQGMetric.MetricGeometry.internalEDist (D.pt '' K) _ _
    rw [← t12ls_gIn_eq, ← t12ls_gIn_eq, t12ls_gIn_scale]
  · rw [ENNReal.mul_top (by simpa using hl)]

/-! ## §4. Locality -/

/-- **The working predicate is local** (`T18PDbWorkingLocality` with `a = 1/2`, `b = 8(√d+1)`). -/
theorem o1ann_locality (p : Parameters) {E : Rule p} (hEpre : PreStrong p E)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    (E0 : Finset (Space p.d)) (a : ℝ) (C : ℝ≥0) (K : O1AnnPairIdx p.d E0 → Set (Space p.d))
    (M : O1AnnPairIdx p.d E0 → ℝ) (hKc : ∀ l, IsCompact (K l)) (hKV : ∀ l, K l ⊆ o1Work 0 1) :
    T18PDbWorkingLocality p (1 / 2) (o1annB p.d) (o1annWork p E c E0 a C K M) := by
  have hd2 : 2 ≤ p.d := i11_two_le_dim p
  have hd0 : 0 < p.d := by omega
  have hd1 : 1 ≤ p.d := by omega
  obtain ⟨GE, hGE, hvE, hfE⟩ := t18wl_rule_good p E hEpre hBE
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (E (addConst h κ)).toExtMetric =
      (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hEpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hEpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (E g).toExtMetric) h (fun f x y => hW f x y) hL κ
  obtain ⟨Y, -, -, hY⟩ := hid.exists_ae_tendsto_sphereAvgSeq hd2
  let Good : Distribution p.d → Prop := fun h => GE h ∧
    (∀ κ : ℝ, (E (addConst h κ)).toExtMetric =
      (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (E h).toExtMetric.IsLength ∧
    (∀ r : ℝ, 0 < r → ∀ z, ∃ a, Tendsto (sphereAvgSeq h r z) atTop (𝓝 a))
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hGE, hscale, hEpre.length (i11Law p) id hid.isLGFPlusCont, hY]
      with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, fun r hr z => ⟨_, h4 r hr z⟩⟩
  have hLrec : ∀ h, Good h → ∀ r z, (E (t18wlRec r z h)).toExtMetric.IsLength := by
    intro h hg r z
    have e : (E (t18wlRec r z h)).toExtMetric = (E h).toExtMetric.scale
        (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _) := hg.2.1 (-sphereAvg h r z)
    rw [e]
    exact t18o3_isLength_scale _ _ _ hg.2.2.1
  have hp : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  have hb : (8 : ℝ) ≤ o1annB p.d := by
    unfold o1annB; have := Real.sqrt_nonneg (p.d : ℝ); linarith
  refine ⟨fun z j => ⟨ann z (1 / 2 * (64 : ℝ) ^ j) (o1annB p.d * (64 : ℝ) ^ j), isOpen_ann z _ _⟩,
    fun _ j => (64 : ℝ) ^ j, Good, hGood, fun z j => subset_rfl, fun _ j => hp j, ?_, ?_, ?_⟩
  · -- the recentring sphere
    intro z j x hx
    rw [Metric.mem_sphere, dist_eq_norm] at hx
    have := hp j
    exact ⟨by rw [hx]; linarith, by rw [hx]; nlinarith⟩
  · -- null-measurability
    intro z j
    show NullMeasurableSet {h | o1annLab p E c E0 a C K M (o1annC0 z j) (o1annRho j) h} (i11Law p)
    set c₀ := o1annC0 z j with hc₀
    set ρ := o1annRho j with hρdef
    set v : Space p.d := HigherDimLFPP.ratPt c₀ with hv
    set r : ℝ := (ρ.1 : ℝ) with hrdef
    have hunit : Measurable fun h : Distribution p.d => i11RawUnit p c r v h :=
      measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left r v)))
    have hset : {h | o1annLab p E c E0 a C K M c₀ ρ h} =
        {h | MiddleShellLowerCrossing (E h).toExtMetric v r (a * i11RawUnit p c r v h)} ∩
          (⋂ k ∈ ((o1annSites p.d : Finset (Fin p.d → ℤ)) : Set (Fin p.d → ℤ)),
            {h | CodeGood (fun x y => (E h).toExtMetric (x, y))
              (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5) (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5)
              (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aI))
              (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aO)) C}) ∩
          ⋂ l, o1famIntEvent p E c (K l) (M l) r v (o1annPairPt l) (o1annHub p.d) := by
      ext h
      simp only [o1annLab, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_coe, and_assoc]
      exact Iff.rfl
    rw [hset]
    refine ((o3c7_measurableSet_cross p hEpre.borel c v r r a).nullMeasurableSet.inter ?_).inter ?_
    · refine NullMeasurableSet.biInter (Finset.countable_toSet _) fun k _ => ?_
      have hc : IsCompact (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5) :=
        (stdWork_compact _ 5).image (o1annPsi c₀ ρ).continuous
      exact t12ls_nullMeasurable_codeGood p hEpre.borel hc hc _ _ C
    · refine NullMeasurableSet.iInter fun l => ?_
      have hc : IsCompact ((fun x => v + r • x) '' K l) :=
        (hKc l).image (continuous_const.add (continuous_id.const_smul r))
      exact (measurableSet_le (s19sv133_measurable_pairInternal hEpre.borel hc _ _)
        (ENNReal.measurable_ofReal.comp (measurable_const.mul hunit))).nullMeasurableSet
  · -- fibre-constancy
    rintro z j h h' hg hg' hrec
    show o1annLab p E c E0 a C K M (o1annC0 z j) (o1annRho j) h ↔
      o1annLab p E c E0 a C K M (o1annC0 z j) (o1annRho j) h'
    set c₀ := o1annC0 z j with hc₀
    set ρ := o1annRho j with hρdef
    set v : Space p.d := HigherDimLFPP.ratPt c₀ with hv
    have hrr : ((ρ.1 : ℚ) : ℝ) = 2 * (64 : ℝ) ^ j := o1ann_rho_cast j
    set r : ℝ := (ρ.1 : ℝ) with hrdef
    have hr : 0 < r := by rw [hrr]; have := hp j; positivity
    set V : TopologicalSpace.Opens (Space p.d) :=
      ⟨ann z (1 / 2 * (64 : ℝ) ^ j) (o1annB p.d * (64 : ℝ) ^ j), isOpen_ann z _ _⟩ with hVdef
    -- move the recentring to `∂B(v, r)`
    set g := addConst h (-sphereAvg h ((64 : ℝ) ^ j) z) with hgdef
    set g' := addConst h' (-sphereAvg h' ((64 : ℝ) ^ j) z) with hg'def
    have hrecV0 : restrictTo V g = restrictTo V g' := hrec
    have hSV : Metric.sphere v |r| ⊆ (V : Set (Space p.d)) := by
      rw [abs_of_pos hr, hrr]
      exact o1ann_sphere_subset hd0 z j
    have havg : sphereAvg g r v = sphereAvg g' r v := t18wl_sphereAvg_congr hrecV0 hSV
    have hshift : ∀ k : Distribution p.d,
        (∀ r : ℝ, 0 < r → ∀ z, ∃ a, Tendsto (sphereAvgSeq k r z) atTop (𝓝 a)) →
        addConst k (-sphereAvg k r v) =
          addConst (addConst k (-sphereAvg k ((64 : ℝ) ^ j) z))
            (-sphereAvg (addConst k (-sphereAvg k ((64 : ℝ) ^ j) z)) r v) := by
      intro k hk
      obtain ⟨cc, hcc⟩ := hk r hr v
      rw [sphereAvg_addConst_of_tendsto hd1 hcc, addConst_addConst]
      congr 1
      ring
    have hrecV : restrictTo V (t18wlRec r v h) = restrictTo V (t18wlRec r v h') := by
      show restrictTo V (addConst h (-sphereAvg h r v)) = restrictTo V (addConst h' (-sphereAvg h' r v))
      rw [hshift h hg.2.2.2, hshift h' hg'.2.2.2, ← hgdef, ← hg'def, havg]
      exact o1ann_restrictTo_addConst_congr hrecV0 _
    -- a finite union of basic opens carrying equal internal metrics
    have hKA : t18o3_cubAnn v (r / 2) (3 * r) ⊆ (V : Set (Space p.d)) := by
      have e1 : r / 2 = (64 : ℝ) ^ j := by rw [hrr]; ring
      have e2 : 3 * r = 6 * (64 : ℝ) ^ j := by rw [hrr]; ring
      rw [e1, e2]
      exact o1ann_cubAnn_subset hd0 z j
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU (t18o3_isCompact_cubAnn v (r / 2) (3 * r)) V.isOpen hKA
    have hsame := hfE h h' hg.1 hg'.1 V r v hrecV F hFV
    have hvh := hvE h hg.1 r v
    have hvh' := hvE h' hg'.1 r v
    have hWF : o1Work v r ⊆ t18wlFU F := fun x hx => hKF (o1ann_work_subset_cubAnn hx)
    have hShF : e24MiddleShell v r ⊆ t18wlFU F := fun x hx => hKF (o1ann_shell_subset_cubAnn hr hx)
    unfold o1annLab
    refine and_congr ?_ (and_congr ?_ ?_)
    · -- (K1)
      rw [o3c7_cross_iff_rec p E c v r r a h hg.2.1, o3c7_cross_iff_rec p E c v r r a h' hg'.2.1]
      exact t18o3_mslc_congr (hLrec h hg r v) (hLrec h' hg' r v) hvh hvh' v hr hShF hsame _
    · -- (K2)
      refine forall₂_congr fun k hk => ?_
      have hK' : o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5 ⊆ t18wlFU F := by
        rintro _ ⟨x, hx, rfl⟩
        exact hWF (o1ann_psi_work c₀ ρ (o1ann_site_work hk hx))
      have e1 : ∀ k' : Distribution p.d, Good k' →
          (CodeGood (fun x y => (E k').toExtMetric (x, y))
            (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5) (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5)
            (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aI))
            (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aO)) C ↔
          CodeGood (fun x y => (E (t18wlRec r v k')).toExtMetric (x, y))
            (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5) (o1annPsi c₀ ρ '' stdWork (o1annSiteQ k) 5)
            (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aI))
            (o1annCube c₀ ρ.1 ρ.2 (dcube (o1annSiteQ k) 5 aO)) C) := by
        intro k' hk'
        have e : (E (t18wlRec r v k')).toExtMetric = (E k').toExtMetric.scale
            (Real.exp (p.ξ.1 * -sphereAvg k' r v)) (Real.exp_pos _) := hk'.2.1 _
        rw [e, t12ls_codeGood_scale]
      rw [e1 h hg, e1 h' hg']
      unfold CodeGood
      rw [t12ls_gIn_eq_of_sameInternal hK' hsame]
    · -- (K3)
      refine forall_congr' fun l => ?_
      set Kp := (fun x => v + r • x) '' K l with hKpdef
      have hKp : Kp ⊆ t18wlFU F := by
        rintro _ ⟨x, hx, rfl⟩
        exact hWF (o1ann_psi_work c₀ ρ (hKV l hx))
      have key : ∀ k' : Distribution p.d, Good k' →
          (k' ∈ o1famIntEvent p E c (K l) (M l) r v (o1annPairPt l) (o1annHub p.d) ↔
            S19.pairInternal (E (t18wlRec r v k')).toExtMetric Kp (v + r • o1annPairPt l)
              (v + r • o1annHub p.d) ≤ ENNReal.ofReal (M l * c r)) := by
        intro k' hk'
        have e : (E (t18wlRec r v k')).toExtMetric = (E k').toExtMetric.scale
            (Real.exp (p.ξ.1 * -sphereAvg k' r v)) (Real.exp_pos _) := hk'.2.1 _
        show S19.pairInternal (E k').toExtMetric Kp _ _ ≤
            ENNReal.ofReal (M l * i11RawUnit p c r v k') ↔ _
        rw [e, o1ann_pi_scale]
        set lam := Real.exp (p.ξ.1 * -sphereAvg k' r v) with hlam
        have hlam0 : 0 < lam := Real.exp_pos _
        have hlam0' : ENNReal.ofReal lam ≠ 0 := by simpa using hlam0
        have he : M l * c r = lam * (M l * i11RawUnit p c r v k') := by
          have hx : Real.exp (p.ξ.1 * -sphereAvg k' r v) * Real.exp (p.ξ.1 * sphereAvg k' r v) = 1 := by
            rw [← Real.exp_add]; simp
          simp only [i11RawUnit, hlam]
          calc M l * c r = M l * c r * (Real.exp (p.ξ.1 * -sphereAvg k' r v) *
                Real.exp (p.ξ.1 * sphereAvg k' r v)) := by rw [hx, mul_one]
            _ = _ := by ring
        rw [he, ENNReal.ofReal_mul hlam0.le]
        exact (ENNReal.mul_le_mul_iff_right hlam0' ENNReal.ofReal_ne_top).symm
      rw [key h hg, key h' hg']
      have heq : S19.pairInternal (E (t18wlRec r v h)).toExtMetric Kp (v + r • o1annPairPt l)
            (v + r • o1annHub p.d) =
          S19.pairInternal (E (t18wlRec r v h')).toExtMetric Kp (v + r • o1annPairPt l)
            (v + r • o1annHub p.d) := by
        unfold S19.pairInternal
        split_ifs with hxy
        · exact (e24_internal_eq_of_sameInternal hKp hsame _ _).symm
        · rfl
      rw [heq]

end PositiveQMetric

#print axioms PositiveQMetric.o1ann_round
#print axioms PositiveQMetric.o1ann_cubAnn_subset
#print axioms PositiveQMetric.o1ann_pi_scale
#print axioms PositiveQMetric.o1ann_locality
