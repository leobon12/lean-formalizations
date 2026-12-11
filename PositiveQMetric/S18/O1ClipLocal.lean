import PositiveQMetric.S18.O1ClipTail

/-!
# O1-Clip, part 3: the clipped label event, its tail, its covariance and its locality

`o1clipEv p E c a Hc W Rc h v j` — the clipped annular event at centre `v` and level `j` (scale `s = 2·64^j`, band
`cbox v (64 s) \ obox v s`, clip `cappedConstraint W Rc`): Lemma 13.2's middle-shell crossing bound `a·s_s(v)`
(`c7r_crossD`) and the clipped core bound `Hc` in the raw unit (`o1clip_coreTail`).

* `o1clip_ev_tail`: one `a, Hc` with failure `≤ q` at every centre, level and clip;
* `o1clip_core_scale`, `o1clip_mslc_scale`, `o1clip_ev_shift`: covariance under a constant factor and under
  translation of the field (`tl_canonical_shift`, `tl_ae_sphereAvg_shift`);
* `o1clip_denseUnif`: Lemma 2.9's dense label concentration with constants independent of the working predicate
  (`e24_dense_label_concentration` through `e24_localVersion_of_fiber`);
* `o1clip_locality`: `T18PDbWorkingLocality` (`a = 1/2`, `b = 256(√d+1)`) for the labels
  `(z, j) ↦ o1clipEv … (ratPt (c₀(z + w, j)) − w) j`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15

/-! ## §1. The event and its tail -/

/-- **The clipped label event** at centre `v` and level `j` (scale `2·64^j`). -/
def o1clipEv (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ)
    (h : Distribution p.d) (v : Space p.d) (j : ℤ) : Prop :=
  MiddleShellLowerCrossing (E h).toExtMetric v (2 * (2 * (64 : ℝ) ^ j))
      (a * i11RawUnit p c (2 * (64 : ℝ) ^ j) v h) ∧
    o1clipCore (E h).toExtMetric v (2 * (64 : ℝ) ^ j) W Rc (i11RawUnit p c (2 * (64 : ℝ) ^ j) v h) ≤
      ENNReal.ofReal Hc

/-- **The clipped label tail**: one `a, Hc` for every centre, level and clip. -/
theorem o1clip_ev_tail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {q : ℝ} (hq : 0 < q) :
    ∃ a Hc : ℝ, 0 < a ∧ 0 < Hc ∧ ∀ (W : Space p.d) (Rc : ℝ), 0 < Rc → ∀ (v : Space p.d) (j : ℤ),
      i11Law p {h | ¬ o1clipEv p E c a Hc W Rc h v j} ≤ ENNReal.ofReal q := by
  obtain ⟨a, ha, hcross⟩ := c7r_crossD p hQ hE hc (ρ₁ := 2) (by norm_num) (q / 2) (by positivity)
  obtain ⟨Hc, hHc, hcore⟩ := o1clip_coreTail p hQ hE hc (β := q / 2) (by positivity)
  refine ⟨a, Hc, ha, hHc, fun W Rc hRc v j => ?_⟩
  have hs : 0 < 2 * (64 : ℝ) ^ j := by have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; positivity
  calc i11Law p {h | ¬ o1clipEv p E c a Hc W Rc h v j}
      ≤ i11Law p ({h | ¬ MiddleShellLowerCrossing (E h).toExtMetric v (2 * (2 * (64 : ℝ) ^ j))
            (a * i11RawUnit p c (2 * (64 : ℝ) ^ j) v h)} ∪
          {h | ¬ o1clipCore (E h).toExtMetric v (2 * (64 : ℝ) ^ j) W Rc
            (i11RawUnit p c (2 * (64 : ℝ) ^ j) v h) ≤ ENNReal.ofReal Hc}) := by
        refine measure_mono fun h hh => ?_
        by_contra hno
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
        exact hh ⟨hno.1, hno.2⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (q / 2) + ENNReal.ofReal (q / 2) :=
        add_le_add (hcross _ hs v) (hcore v W _ Rc hs hRc)
    _ = ENNReal.ofReal q := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-! ## §2. Covariance -/

section Cov

variable {d : ℕ}

/-- The clipped core does not see a constant factor of the metric when the unit carries it. -/
theorem o1clip_core_scale (A : ExtMetric (Space d)) {l : ℝ} (hl : 0 < l) (v : Space d) (s : ℝ)
    (W : Space d) (Rc : ℝ) {u : ℝ} (hu : 0 < u) :
    o1clipCore (A.scale l hl) v s W Rc (l * u) = o1clipCore A v s W Rc u := by
  unfold o1clipCore
  have hrho : localRho (A.scale l hl) (o1clipK v s W Rc) =
      fun x y => ENNReal.ofReal l * localRho A (o1clipK v s W Rc) x y := by
    funext x y
    exact t21r2_localRho_scale A l hl _ x y
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  rw [hrho, localCoreExcess_const_mul _ hl0 ENNReal.ofReal_ne_top, mul_comm l u,
    localCoreExcess_unit_mul _ _ _ _ _ hu hl, ← mul_assoc, ← ENNReal.ofReal_mul hl.le,
    mul_inv_cancel₀ hl.ne', ENNReal.ofReal_one, one_mul]

/-- The crossing bound scales with the metric. -/
theorem o1clip_mslc_scale (A : ExtMetric (Space d)) {l : ℝ} (hl : 0 < l) (v : Space d) (ρ m : ℝ)
    (H : MiddleShellLowerCrossing A v ρ m) : MiddleShellLowerCrossing (A.scale l hl) v ρ (l * m) := by
  intro x y hx hy
  rw [ExtMetric.scale_apply, ENNReal.ofReal_mul hl.le]
  have := H x y hx hy
  gcongr

end Cov

/-- **The clipped label event is covariant under translation of the field** (almost surely, at every rational
centre and level simultaneously): the event for the shifted field `T_w h` at `ratPt q − w` with clip centre `W`
gives the event for `h` at `ratPt q` with clip centre `W + w`. -/
theorem o1clip_ev_shift (p : Parameters) {E : Rule p} (hE : Canonical p E) (c : ℝ → ℝ)
    (hc0 : ∀ s : ℝ, 0 < s → 0 < c s) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ) (w : Space p.d) :
    ∀ᵐ h ∂i11Law p, ∀ (q : Fin p.d → ℚ) (j : ℤ),
      o1clipEv p E c a Hc W Rc (tlShift w h) (HigherDimLFPP.ratPt q - w) j →
        o1clipEv p E c a Hc (W + w) Rc h (HigherDimLFPP.ratPt q) j := by
  have havg : ∀ᵐ h ∂i11Law p, ∀ (q : Fin p.d → ℚ) (j : ℤ),
      sphereAvg h (2 * (64 : ℝ) ^ j) (HigherDimLFPP.ratPt q) =
        sphereAvg (tlShift w h) (2 * (64 : ℝ) ^ j) (HigherDimLFPP.ratPt q - w) + sphereAvg h 1 w := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun j => ?_
    exact tl_ae_sphereAvg_shift p w (HigherDimLFPP.ratPt q)
      (by have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; positivity)
  filter_upwards [tl_canonical_shift p hE w, havg] with h hsh hav q j hev
  set lam : ℝ := Real.exp (p.ξ.1 * sphereAvg h 1 w) with hlam
  have hlam0 : 0 < lam := Real.exp_pos _
  have hlam0' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam0).ne'
  set s : ℝ := 2 * (64 : ℝ) ^ j with hsdef
  have hs : 0 < s := by have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; positivity
  set v : Space p.d := HigherDimLFPP.ratPt q with hv
  set uT : ℝ := i11RawUnit p c s (v - w) (tlShift w h) with huT
  have huT0 : 0 < uT := mul_pos (hc0 s hs) (Real.exp_pos _)
  have hunit : i11RawUnit p c s v h = uT * lam := by
    simp only [huT, i11RawUnit, hlam]
    rw [hav q j, mul_add, Real.exp_add]
    ring
  have hdist : ∀ x y, (E h).toExtMetric (x + w, y + w) =
      ENNReal.ofReal lam * (E (tlShift w h)).toExtMetric (x, y) := fun x y => hsh x y
  obtain ⟨hcr, hco⟩ := hev
  refine ⟨fun x y hx hy => ?_, ?_⟩
  · -- the crossing
    have hx' : cubicalRadius ((x - w) - (v - w)) = 2 * s := by rw [sub_sub_sub_cancel_right]; exact hx
    have hy' : cubicalRadius ((y - w) - (v - w)) = 2 * (2 * s) := by
      rw [sub_sub_sub_cancel_right]; exact hy
    have h1 := hcr (x - w) (y - w) hx' hy'
    have e : (E h).toExtMetric (x, y) =
        ENNReal.ofReal lam * (E (tlShift w h)).toExtMetric (x - w, y - w) := by
      rw [← hdist, sub_add_cancel, sub_add_cancel]
    rw [e, hunit, show a * (uT * lam) = lam * (a * uT) by ring, ENNReal.ofReal_mul hlam0.le]
    gcongr
  · -- the clipped core
    refine le_of_eq_of_le ?_ hco
    set φ := t21r4Dil ⟨1, one_pos⟩ w with hφ
    set K' : Set (Space p.d) := o1clipK (v - w) s W Rc with hK'
    have hφx : ∀ x, φ x = x + w := fun x => by
      rw [hφ, t21r4Dil_apply]
      simp only [one_smul]
      exact add_comm _ _
    have he : ∀ x y, E h (φ.toEquiv x, φ.toEquiv y) =
        ENNReal.ofReal lam * E (tlShift w h) (x, y) := by
      intro x y
      have := hsh x y
      change E h (φ x, φ y) = _
      rw [hφx, hφx]
      exact this
    have hφv : φ (v - w) = v := by rw [hφx, sub_add_cancel]
    have hφW : φ W = W + w := hφx W
    have hK : o1clipK v s (W + w) Rc = φ '' K' := by
      rw [hK', o1clipK, o1clipK, image_inter φ.injective, image_sdiff φ.injective,
        t21r4_dil_image_cbox, t21r4_dil_image_obox, t21r4_dil_image_capped, hφv, hφW]
      simp only [one_mul]
    have hhole : cbox v s = φ '' cbox (v - w) s := by
      rw [t21r4_dil_image_cbox, hφv, one_mul]
    have houter : obox v (64 * s) = φ '' obox (v - w) (64 * s) := by
      rw [t21r4_dil_image_obox, hφv, one_mul]
    have hrho : (fun a b => localRho (E h).toExtMetric (φ '' K') (φ a) (φ b)) =
        fun a b => ENNReal.ofReal lam * localRho (E (tlShift w h)).toExtMetric K' a b := by
      funext a b
      exact S14.internal_image_of_dist_eq (E (tlShift w h)) (E h) φ.toEquiv hlam0'
        ENNReal.ofReal_ne_top he K' a b
    unfold o1clipCore
    rw [hK, hhole, houter, t21r4_localCoreExcess_equiv, hrho,
      localCoreExcess_const_mul _ hlam0' ENNReal.ofReal_ne_top, hunit,
      localCoreExcess_unit_mul _ _ _ _ _ huT0 hlam0, ← mul_assoc,
      ← ENNReal.ofReal_mul hlam0.le, mul_inv_cancel₀ hlam0.ne', ENNReal.ofReal_one, one_mul]

/-! ## §3. Lemma 2.9 with constants independent of the working predicate -/

/-- **Lemma 2.9's dense label concentration, one set of constants for every local working predicate**
(`t18pdb_denseWorking_of_locality` with the quantifiers reordered: the constants of
`e24_dense_label_concentration` depend only on `d, a, b`). -/
theorem o1clip_denseUnif (p : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ Cc : ℝ, 0 < q₀ ∧ ∀ Work : Distribution p.d → Space p.d → ℤ → Prop,
      T18PDbWorkingLocality p a b Work →
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
      J ⊆ scaleWin ε R →
      (1 / 4 : ℝ) * ((scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ) →
      (∀ z, ∀ j ∈ J, i11Law p {h | ¬ Work h z j} ≤ ENNReal.ofReal q₀) →
      i11Law p {h | ¬ ∀ x ∈ cappedConstraint (0 : Space p.d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space p.d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          Work h z j}.ncard} ≤ ENNReal.ofReal (Cc * Real.exp (-(J.ncard : ℝ))) := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨q₀, hq₀, -, Cc, -, hconc⟩ := e24_dense_label_concentration hd ha hab
  refine ⟨q₀, Cc, hq₀, ?_⟩
  rintro Work ⟨V, ρ, Good, hGood, hV, hρ, hS, hnull, hfib⟩ R hR ε hε hε64 J hJW hJcard hJG
  have hloc : ∀ z j, ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
      {ω | ¬ Work ω z j} =ᵐ[i11Law p] F := by
    intro z j
    have hVJ : V z j ≤ s18AnnOpen z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j) := hV z j
    obtain ⟨F, hF, hEF⟩ := e24_localVersion_of_fiber p hVJ z (hρ z j) (hS z j)
      {h | ¬ Work h z j} (hnull z j).compl Good hGood
      (fun h h' hg hg' heq => not_congr (hfib z j h h' hg hg' heq))
    exact ⟨F, hF, hEF⟩
  have hmain := hconc (i11Law p) id (i11_isNormalizedLGF_id p).1 (fun z j => {ω | ¬ Work ω z j})
    hloc R hR ε hε hε64 J hJW hJcard (fun z j hj => hJG z j hj)
  simpa only [Set.mem_ofPred_eq, not_not] using hmain

/-! ## §4. The working predicate and its locality -/

section Geom

variable {d : ℕ}

/-- The locality constant `b = 256(√d + 1)`. -/
def o1clipB (d : ℕ) : ℝ := 256 * (Real.sqrt d + 1)

/-- The placed centre of the label `(z, j)` in the frame shifted by `w`: the absolute grid point nearest to
`z + w`, shifted back. -/
def o1clipCen (w z : Space d) (j : ℤ) : Space d := HigherDimLFPP.ratPt (o1annC0 (z + w) j) - w

theorem o1clip_cen_round (hd : 0 < d) (w z : Space d) (j : ℤ) :
    cubicalRadius (z - o1clipCen w z j) ≤ (64 : ℝ) ^ j / (16 * d) := by
  have e : z - o1clipCen w z j = (z + w) - HigherDimLFPP.ratPt (o1annC0 (z + w) j) := by
    unfold o1clipCen; abel
  rw [e]
  exact o1ann_round hd (z + w) j

theorem o1clip_cen_norm (hd : 0 < d) (w z : Space d) (j : ℤ) :
    ‖z - o1clipCen w z j‖ ≤ (64 : ℝ) ^ j / 16 := by
  have e : z - o1clipCen w z j = (z + w) - HigherDimLFPP.ratPt (o1annC0 (z + w) j) := by
    unfold o1clipCen; abel
  rw [e]
  exact o1ann_round_norm hd (z + w) j

theorem o1clip_sphere_subset (hd : 0 < d) (w z : Space d) (j : ℤ) :
    Metric.sphere (o1clipCen w z j) (2 * (64 : ℝ) ^ j) ⊆
      ann z (1 / 2 * (64 : ℝ) ^ j) (o1clipB d * (64 : ℝ) ^ j) := by
  intro x hx
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hr := o1clip_cen_norm hd w z j
  have hs := Real.sqrt_nonneg (d : ℝ)
  set v := o1clipCen w z j
  have t1 : ‖x - v‖ ≤ ‖x - z‖ + ‖z - v‖ := by
    have := norm_add_le (x - z) (z - v); rwa [sub_add_sub_cancel] at this
  have t2 : ‖x - z‖ ≤ ‖x - v‖ + ‖v - z‖ := by
    have := norm_add_le (x - v) (v - z); rwa [sub_add_sub_cancel] at this
  have t3 : ‖v - z‖ = ‖z - v‖ := norm_sub_rev v z
  refine ⟨by linarith, ?_⟩
  unfold o1clipB
  nlinarith

theorem o1clip_cubAnn_subset (hd : 0 < d) (w z : Space d) (j : ℤ) :
    t18o3_cubAnn (o1clipCen w z j) ((64 : ℝ) ^ j) (128 * (64 : ℝ) ^ j) ⊆
      ann z (1 / 2 * (64 : ℝ) ^ j) (o1clipB d * (64 : ℝ) ^ j) := by
  rintro x ⟨hx1, hx2⟩
  have hp : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hrn := o1clip_cen_norm hd w z j
  have hs := Real.sqrt_nonneg (d : ℝ)
  set v := o1clipCen w z j
  have t2 := cubicalRadius_le_norm (x - v)
  have t1 : ‖x - v‖ ≤ ‖x - z‖ + ‖z - v‖ := by
    have := norm_add_le (x - z) (z - v); rwa [sub_add_sub_cancel] at this
  have t3 : ‖x - z‖ ≤ ‖x - v‖ + ‖v - z‖ := by
    have := norm_add_le (x - v) (v - z); rwa [sub_add_sub_cancel] at this
  have t4 : ‖v - z‖ = ‖z - v‖ := norm_sub_rev v z
  have t5 := norm_le_sqrt_mul_cubicalRadius (x - v)
  refine ⟨by linarith, ?_⟩
  unfold o1clipB
  have : Real.sqrt d * cubicalRadius (x - v) ≤ Real.sqrt d * (128 * (64 : ℝ) ^ j) :=
    mul_le_mul_of_nonneg_left hx2 hs
  nlinarith

/-- The clipped band lies in the closed cubical annulus `[s/2, 64 s]`. -/
theorem o1clip_K_subset_cubAnn {v W : Space d} {s Rc : ℝ} (hs : 0 < s) :
    o1clipK v s W Rc ⊆ t18o3_cubAnn v (s / 2) (64 * s) := by
  rintro x ⟨⟨hx1, hx2⟩, -⟩
  rw [o1clip_mem_cbox_iff (by positivity)] at hx1
  rw [o1clip_mem_obox_iff hs, not_lt] at hx2
  exact ⟨by linarith, hx1⟩

end Geom

/-- **The working predicate** of the label `(z, j)` in the frame shifted by `w`, clip `(W, Rc)`. -/
def o1clipWork (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ)
    (w : Space p.d) : Distribution p.d → Space p.d → ℤ → Prop :=
  fun h z j => o1clipEv p E c a Hc W Rc h (o1clipCen w z j) j

/-- **The clipped working predicate is local** (`T18PDbWorkingLocality` with `a = 1/2`, `b = 256(√d+1)`). -/
theorem o1clip_locality (p : Parameters) {E : Rule p} (hE : Canonical p E) (hEpre : PreStrong p E)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ) (w : Space p.d) :
    T18PDbWorkingLocality p (1 / 2) (o1clipB p.d) (o1clipWork p E c a Hc W Rc w) := by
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
  have hb : (256 : ℝ) ≤ o1clipB p.d := by
    unfold o1clipB; have := Real.sqrt_nonneg (p.d : ℝ); linarith
  refine ⟨fun z j => ⟨ann z (1 / 2 * (64 : ℝ) ^ j) (o1clipB p.d * (64 : ℝ) ^ j), isOpen_ann z _ _⟩,
    fun _ j => (64 : ℝ) ^ j, Good, hGood, fun z j => subset_rfl, fun _ j => hp j, ?_, ?_, ?_⟩
  · -- the recentring sphere
    intro z j x hx
    rw [Metric.mem_sphere, dist_eq_norm] at hx
    have := hp j
    exact ⟨by rw [hx]; linarith, by rw [hx]; nlinarith⟩
  · -- null-measurability
    intro z j
    show NullMeasurableSet {h | o1clipEv p E c a Hc W Rc h (o1clipCen w z j) j} (i11Law p)
    set v := o1clipCen w z j with hv
    have hs : 0 < 2 * (64 : ℝ) ^ j := by have := hp j; positivity
    have hset : {h | o1clipEv p E c a Hc W Rc h v j} =
        {h | MiddleShellLowerCrossing (E h).toExtMetric v (2 * (2 * (64 : ℝ) ^ j))
          (a * i11RawUnit p c (2 * (64 : ℝ) ^ j) v h)} ∩
        {h | o1clipCore (E h).toExtMetric v (2 * (64 : ℝ) ^ j) W Rc
          (i11RawUnit p c (2 * (64 : ℝ) ^ j) v h) ≤ ENNReal.ofReal Hc} := rfl
    rw [hset]
    exact (o3c7_measurableSet_cross p hEpre.borel c v _ _ a).nullMeasurableSet.inter
      (o1clip_core_nullMeasurable p hE hc hs v W Rc Hc)
  · -- fibre-constancy
    rintro z j h h' hg hg' hrec
    show o1clipEv p E c a Hc W Rc h (o1clipCen w z j) j ↔
      o1clipEv p E c a Hc W Rc h' (o1clipCen w z j) j
    set v := o1clipCen w z j with hv
    set r : ℝ := 2 * (64 : ℝ) ^ j with hrdef
    have hr : 0 < r := by have := hp j; positivity
    set V : TopologicalSpace.Opens (Space p.d) :=
      ⟨ann z (1 / 2 * (64 : ℝ) ^ j) (o1clipB p.d * (64 : ℝ) ^ j), isOpen_ann z _ _⟩ with hVdef
    -- move the recentring to `∂B(v, r)`
    set g := addConst h (-sphereAvg h ((64 : ℝ) ^ j) z) with hgdef
    set g' := addConst h' (-sphereAvg h' ((64 : ℝ) ^ j) z) with hg'def
    have hrecV0 : restrictTo V g = restrictTo V g' := hrec
    have hSV : Metric.sphere v |r| ⊆ (V : Set (Space p.d)) := by
      rw [abs_of_pos hr]
      exact o1clip_sphere_subset hd0 w z j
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
    have hKA : t18o3_cubAnn v ((64 : ℝ) ^ j) (128 * (64 : ℝ) ^ j) ⊆ (V : Set (Space p.d)) :=
      o1clip_cubAnn_subset hd0 w z j
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU (t18o3_isCompact_cubAnn v ((64 : ℝ) ^ j)
      (128 * (64 : ℝ) ^ j)) V.isOpen hKA
    have hsame := hfE h h' hg.1 hg'.1 V r v hrecV F hFV
    have hvh := hvE h hg.1 r v
    have hvh' := hvE h' hg'.1 r v
    have hShF : e24MiddleShell v (2 * r) ⊆ t18wlFU F := fun x hx => hKF ⟨by
      have := hx.1; have := hp j; linarith, by have := hx.2; linarith⟩
    have hKF' : o1clipK v r W Rc ⊆ t18wlFU F := fun x hx => by
      have := o1clip_K_subset_cubAnn (W := W) (Rc := Rc) hr hx
      exact hKF ⟨by have := this.1; linarith, by have := this.2; linarith⟩
    unfold o1clipEv
    refine and_congr ?_ ?_
    · -- the crossing
      rw [o3c7_cross_iff_rec p E c v (2 * r) r a h hg.2.1,
        o3c7_cross_iff_rec p E c v (2 * r) r a h' hg'.2.1]
      exact t18o3_mslc_congr (hLrec h hg r v) (hLrec h' hg' r v) hvh hvh' v (by positivity) hShF
        hsame _
    · -- the clipped core
      have key : ∀ k' : Distribution p.d, Good k' →
          o1clipCore (E k').toExtMetric v r W Rc (i11RawUnit p c r v k') =
            o1clipCore (E (t18wlRec r v k')).toExtMetric v r W Rc (c r) := by
        intro k' hk'
        have e : (E (t18wlRec r v k')).toExtMetric = (E k').toExtMetric.scale
            (Real.exp (p.ξ.1 * -sphereAvg k' r v)) (Real.exp_pos _) := hk'.2.1 _
        have hu : 0 < i11RawUnit p c r v k' := mul_pos (hc r hr).1 (Real.exp_pos _)
        have hcr : c r = Real.exp (p.ξ.1 * -sphereAvg k' r v) * i11RawUnit p c r v k' := by
          have hx : Real.exp (p.ξ.1 * -sphereAvg k' r v) * Real.exp (p.ξ.1 * sphereAvg k' r v) = 1 := by
            rw [← Real.exp_add]; simp
          simp only [i11RawUnit]
          calc c r = c r * (Real.exp (p.ξ.1 * -sphereAvg k' r v) *
                Real.exp (p.ξ.1 * sphereAvg k' r v)) := by rw [hx, mul_one]
            _ = _ := by ring
        rw [e, hcr, o1clip_core_scale _ (Real.exp_pos _) _ _ _ _ hu]
      rw [key h hg, key h' hg']
      have hrho : localRho (E (t18wlRec r v h)).toExtMetric (o1clipK v r W Rc) =
          localRho (E (t18wlRec r v h')).toExtMetric (o1clipK v r W Rc) := by
        funext x y
        exact (e24_internal_eq_of_sameInternal hKF' hsame x y).symm
      unfold o1clipCore
      rw [hrho]

end PositiveQMetric

#print axioms PositiveQMetric.o1clip_ev_tail
#print axioms PositiveQMetric.o1clip_ev_shift
#print axioms PositiveQMetric.o1clip_denseUnif
#print axioms PositiveQMetric.o1clip_locality
