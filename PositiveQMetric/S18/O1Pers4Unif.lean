import PositiveQMetric.S18.O1Pend

/-!
# O1-PersP, part 1: the port constants are uniform over canonical pairs

The landed port menu (`o1pend_ports_holds : O1PortsInputAll p`, `o1pend_clip_holds : O1PortsClipInputAll p`)
chooses its constants AFTER the pair `(D, E)`. The N4.5(a) port clause at the limit (`O1N47cRegFacts.ports`) needs a
menu bound `N` fixed BEFORE the coupling, uniformly over every canonical limit pair and every scaling `θ`. This file
checks which constants depend on the pair and proves the uniform forms.

**What depends on what (checked in the proofs).**
* Lemma 2.9's constants `q₀, Cc` (`o1clip_denseUnif`) depend only on `p`.
* The crossing constant `a` (`c7r_crossD`) is UNIFORM over canonical rules. Its proof takes `ℓ` from
  `s21sq_canonical_annulus_uniformA`, before the rule. The landed statement merely quantifies `∃ a` after `E`.
  Here: `o1pers4_annulus_unif`, `o1pers4_cross_unif`.
* The clipped core bound `Hc` (`o1clip_coreTail`) is UNIFORM. It is `M/β + 1`, with `M` from
  `o1clip_unitCore_unif`, which is chosen before the rule. Here: `o1pers4_core_unif`.
* So `C0 = 2 + Hc/a` is uniform, and so is the clipped menu size `|o1clipIdx d n|`: `n` depends only on the
  fineness `ρ`, the failure `η'` and `Cc` (`o1pers4_ev_tail_unif`, `o1pers4_clip_unif`).
* The only pair-dependent constant is Corollary 13.9's `C₁` (`E ≤ C₁·D`, `S15.t13acm_pairCor139A`). It enters
  (a) the chart fineness `ρ` through `(2 + 2C0)·C₁·Hm·ρ^βm < t/4` (`o1ports_chart_of_clip`), and (b) the
  pendants, through the nonsingularity of contacts (`o1pend_place`). Both uses are pointwise. Here `C₁` is a
  parameter and `D` is an arbitrary rule with `E ≤ C₁·D` at every field (`o1pers4_pend_place`,
  `o1pers4_chart_unif`). At the limit, `C₁` is carried from the ORIGINAL pair: the limit is comparable at the
  original constants `(c*, C)` (`o1pers2_comparable_closed`), and `o1n47cPortSet` assumes this comparability.
* The tolerance `t` enters only `ρ`. `θ` does not enter at all; see `S18/O1Pers4Ports.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S11

/-! ## §1. Uniform tails -/

/-- **The shell crossing lower tail, uniform over canonical rules and profiles** (`s21sq_canonical_annulus_of_profileA`
with `ℓ` chosen before the rule). -/
theorem o1pers4_annulus_unif (p : Parameters) (hQ : 0 < Q p) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ {E : Rule p} {c : ℝ → ℝ}, I11RescalingProfile p E c →
      ∀ R : ℝ, 0 < R →
      i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, hunif⟩ := s21sq_canonical_annulus_uniformA (s21sq_xferA_of_pos p hQ) ha hab q hq
  refine ⟨ℓ, hℓ, fun {E} {c} hc R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, -, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        intro x y hx hy
        have hx' : cubicalRadius (R⁻¹ • x) = a := by
          rw [i11_cubicalRadius_smul, hx, abs_of_pos (inv_pos.mpr hR)]
          field_simp
        have hy' : cubicalRadius (R⁻¹ • y) = b := by
          rw [i11_cubicalRadius_smul, hy, abs_of_pos (inv_pos.mpr hR)]
          field_simp
        have hg := hgood (R⁻¹ • x) (R⁻¹ • y) hx' hy'
        have hxy := hh (R⁻¹ • x) (R⁻¹ • y)
        rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at hxy
        change ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ E h (x, y)
        rw [hxy, i11RawUnit,
          show ℓ * (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) =
            c R * (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) * ℓ) by ring,
          ENNReal.ofReal_mul hcR.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact hg
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal q := hunif E' hE'c

/-- **The middle-shell crossing lower tail, uniform over canonical rules** (`c7r_crossD` with `a` before the rule). -/
theorem o1pers4_cross_unif (p : Parameters) (hQ : 0 < Q p) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∀ q : ℝ, 0 < q → ∃ a : ℝ, 0 < a ∧ ∀ {E : Rule p}, Canonical p E → ∀ {c : ℝ → ℝ},
      I11RescalingProfile p E c → ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
      i11Law p {h | ¬ MiddleShellLowerCrossing (E h).toExtMetric z (ρ₁ * r)
        (a * i11RawUnit p c r z h)} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, hq'⟩ := o1pers4_annulus_unif p hQ hρ₁ (by linarith : ρ₁ < 2 * ρ₁) q hq
  refine ⟨ℓ, hℓ, fun {E} hE {c} hc r hr z => ?_⟩
  calc i11Law p {h | ¬ MiddleShellLowerCrossing (E h).toExtMetric z (ρ₁ * r)
        (ℓ * i11RawUnit p c r z h)}
      = i11Law p (c7rCrossEvent p E c z (ρ₁ * r) r ℓ) := rfl
    _ ≤ i11Law p (c7rCrossEvent p E c 0 (ρ₁ * r) r ℓ) := c7r_crossEvent_le p hE c (zero_add z) hr ℓ
    _ ≤ i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = ρ₁ * r →
          cubicalRadius y = 2 * ρ₁ * r →
          ENNReal.ofReal (ℓ * i11RawUnit p c r 0 h) ≤ i11Metric E h (x, y)} := by
        refine measure_mono fun h hh hgood => hh ?_
        intro x y hx hy
        rw [sub_zero] at hx hy
        exact hgood x y hx (by rw [hy]; ring)
    _ ≤ ENNReal.ofReal q := hq' hc r hr

/-- **The clipped core upper tail, uniform over canonical rules** (`o1clip_coreTail` with `Hc` before the rule). -/
theorem o1pers4_core_unif (p : Parameters) (hQ : 0 < Q p) {β : ℝ} (hβ : 0 < β) :
    ∃ Hc : ℝ, 0 < Hc ∧ ∀ {E : Rule p}, Canonical p E → ∀ {c : ℝ → ℝ}, I11RescalingProfile p E c →
      ∀ (v W : Space p.d) (s Rc : ℝ), 0 < s → 0 < Rc →
      i11Law p {h | ¬ o1clipCore (E h).toExtMetric v s W Rc (i11RawUnit p c s v h) ≤
        ENNReal.ofReal Hc} ≤ ENNReal.ofReal β := by
  have hs' : S11.S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs'
  obtain ⟨M, hMtop, hM⟩ := o1clip_unitCore_unif p H
    (t131m_limitPassageInput_of_prelimitQ p (s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ)) 1 one_pos
    1 one_pos
  set Hc : ℝ := M.toReal / β + 1 with hHc
  have hHc0 : 0 < Hc := by positivity
  refine ⟨Hc, hHc0, fun {E} hE {c} hc v W s Rc hs hRc => ?_⟩
  obtain ⟨E', hE', hae⟩ := o1clip_core_ae_eq p hE hc hs v
  obtain ⟨hTm, hTmap⟩ := o1clip_map_T p hs v
  set z' := (t21r4Dil ⟨s, hs⟩ v).symm W
  set U : Set (Distribution p.d) := {g | ENNReal.ofReal Hc ≤ t21r4UnitCore p E' z' (Rc / s) 1 g}
  have hY := t131m_unitCore_aemeasurable p E' hE'.1 z' (Rc / s) 1
  have hmark : i11Law p U ≤ M / ENNReal.ofReal Hc := by
    refine (meas_ge_le_lintegral_div hY (by simpa using hHc0) ENNReal.ofReal_ne_top).trans ?_
    gcongr
    have := hM E' hE' z' (Rc / s) (div_pos hRc hs)
    simpa only [ENNReal.rpow_one] using this
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ {h | ¬ o1clipCore (E h).toExtMetric v s W Rc (i11RawUnit p c s v h) ≤
      ENNReal.ofReal Hc} → h ∈ (fun h => s19NormalizedDilation p s (tlShift v h)) ⁻¹' U := by
    filter_upwards [hae W Rc] with h hh hbad
    simp only [not_le] at hbad
    rw [hh] at hbad
    exact hbad.le
  calc _ ≤ i11Law p ((fun h => s19NormalizedDilation p s (tlShift v h)) ⁻¹' U) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (fun h => s19NormalizedDilation p s (tlShift v h)) U :=
        Measure.le_map_apply hTm.aemeasurable U
    _ = i11Law p U := by rw [hTmap]
    _ ≤ M / ENNReal.ofReal Hc := hmark
    _ ≤ ENNReal.ofReal β := by
        rw [ENNReal.div_le_iff (by simpa using hHc0) ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_toReal hMtop.ne, ← ENNReal.ofReal_mul hβ.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hHc, mul_add, mul_one, mul_div_cancel₀ _ hβ.ne']
        linarith

/-- **The clipped label event's tail, uniform over canonical rules** (`o1clip_ev_tail` with `(a, Hc)` before the
rule). -/
theorem o1pers4_ev_tail_unif (p : Parameters) (hQ : 0 < Q p) {q : ℝ} (hq : 0 < q) :
    ∃ a Hc : ℝ, 0 < a ∧ 0 < Hc ∧ ∀ {E : Rule p}, Canonical p E → ∀ {c : ℝ → ℝ}, I11RescalingProfile p E c →
      ∀ (W : Space p.d) (Rc : ℝ), 0 < Rc → ∀ (v : Space p.d) (j : ℤ),
      i11Law p {h | ¬ o1clipEv p E c a Hc W Rc h v j} ≤ ENNReal.ofReal q := by
  obtain ⟨a, ha, hcross⟩ := o1pers4_cross_unif p hQ (ρ₁ := 2) (by norm_num) (q / 2) (by positivity)
  obtain ⟨Hc, hHc, hcore⟩ := o1pers4_core_unif p hQ (β := q / 2) (by positivity)
  refine ⟨a, Hc, ha, hHc, fun {E} hE {c} hc W Rc hRc v j => ?_⟩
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
        add_le_add (hcross hE hc _ hs v) (hcore hE hc v W _ Rc hs hRc)
    _ = ENNReal.ofReal q := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-! ## §2. The pendants for an arbitrary `D` with `E ≤ C₁·D` -/

/-- **Lemma 13.16's pendants without Corollary 13.9 for the pair** (`o1pend_place` with `D` an ARBITRARY rule): the
proof uses `D` only through a pointwise upper comparison `E ≤ C₁·D` at every field, which is assumed. -/
theorem o1pers4_pend_place (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (c₁ : ℝ) (K₀ : T18C7Consts) {t : ℝ} (ht : 0 < t) (w : Space p.d)
    (L : ℤ) {C₁ : ℝ}
    (hDE : ∀ (g : Distribution p.d) (x y : Space p.d),
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C₁ * (D g).toExtMetric (x, y)) :
    ∀ᵐ h ∂i11Law p, h ∈ o1clipPendSet p D E c c₁ K₀ t w ((64 : ℝ) ^ L) := by
  have hd2 : 2 ≤ p.d := i11_two_le_dim p
  have hd0 : 0 < p.d := by omega
  have hdR : (1 : ℝ) ≤ p.d := by exact_mod_cast hd0
  have hp : ∀ j : ℤ, 0 < (64 : ℝ) ^ j := fun j => zpow_pos (by norm_num) j
  have hc0 : ∀ s : ℝ, 0 < s → 0 < c s := fun s hs => (hc s hs).1
  -- almost-sure facts about the rule
  have hs' : S11.S11StdCappedInput p := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have H := S01.s09_xferS11InputsA_holds p hQ hs'
  have hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA H E hE
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre hBE
  have hid := (i11_isNormalizedLGF_id p).1
  have hscale : ∀ᵐ h ∂i11Law p, ∀ κ : ℝ, (E (addConst h κ)).toExtMetric =
      (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    filter_upwards [hEpre.weyl (i11Law p) id hid.isLGFPlusCont,
      hEpre.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (E g).toExtMetric) h (fun f x y => hW f x y) hL κ
  have hlenE : ∀ᵐ h ∂i11Law p, (E h).toExtMetric.IsLength :=
    hEpre.length (i11Law p) id hid.isLGFPlusCont
  set r : ℝ := (64 : ℝ) ^ L with hrdef
  have hr0 : 0 < r := hp L
  have hEC : ∀ᵐ h ∂i11Law p, ∀ x y, (E (t18wlRec r w h)).toExtMetric (x, y) ≤
      ENNReal.ofReal C₁ * (D (t18wlRec r w h)).toExtMetric (x, y) :=
    Eventually.of_forall fun h x y => hDE (t18wlRec r w h) x y
  -- the constants
  have hab : (1 / 2 : ℝ) < o1clipB p.d := by
    unfold o1clipB; have := Real.sqrt_nonneg (p.d : ℝ); linarith
  obtain ⟨q₀, Cc, hq₀, hconc⟩ := o1clip_denseUnif p (by norm_num : (0 : ℝ) < 1 / 2) hab
  obtain ⟨a, Hc, M, ha, hHc, hM, K, hKc, hKV, htail⟩ := o1pend_ev_tail p hQ hE hc hq₀
  set Work := o1pendWork p E c a Hc 0 (2 * r) K M w with hWork
  have hloc := o1pend_locality p hE hEpre hBE hc a Hc 0 (2 * r) K M hKc hKV w
  -- the bad windows
  let DB : ℕ → Set (Distribution p.d) := fun n => {h | ¬ ∀ X ∈ cappedConstraint (0 : Space p.d) r,
      (scaleWin ((64 : ℝ) ^ (-(n : ℤ))) r).ncard ≤ 2 * {j ∈ scaleWin ((64 : ℝ) ^ (-(n : ℤ))) r |
        ∃ z : Space p.d, cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work h z j}.ncard}
  have hDB : ∀ n : ℕ, 2 ≤ n → i11Law p (DB n) ≤ ENNReal.ofReal (|Cc| * Real.exp (-((n : ℝ) + 1))) := by
    intro n hn
    set ε : ℝ := (64 : ℝ) ^ (-(n : ℤ)) with hε
    have hJset : scaleWin ε r = ↑(Finset.Icc (L - 2 * n) (L - n)) := o1ann_scaleWin L n
    have hcard : (scaleWin ε r).ncard = n + 1 := by rw [hJset]; exact o1ann_ncard_Icc L n
    have hε0 : 0 < ε := hp _
    have hε64 : ε < 1 / 64 := by
      calc ε ≤ (64 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 4096 := by norm_num
        _ < 1 / 64 := by norm_num
    have hb := hconc Work hloc r hr0 ε hε0 hε64 (scaleWin ε r) subset_rfl
      (by rw [hcard]; push_cast; linarith)
      (fun z j _ => htail 0 (2 * r) (by positivity) (o1clipCen w z j) j)
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hcard]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  -- Borel–Cantelli
  have hBC : ∀ᵐ h ∂i11Law p, ∀ᶠ n in atTop, h ∉ tlShift w ⁻¹' DB (n + 2) := by
    set f : ℕ → ℝ := fun n => |Cc| * Real.exp (-((n : ℝ) + 3)) with hf
    have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
    have hfs : Summable f := by
      refine (Real.summable_exp_neg_nat.mul_left (|Cc| * Real.exp (-3))).congr fun n => ?_
      simp only [hf]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have hle : ∀ n : ℕ, i11Law p (tlShift w ⁻¹' DB (n + 2)) ≤ ENNReal.ofReal (f n) := by
      intro n
      calc i11Law p (tlShift w ⁻¹' DB (n + 2))
          ≤ (i11Law p).map (tlShift w) (DB (n + 2)) :=
            Measure.le_map_apply (tl_measurable_shift w).aemeasurable _
        _ = i11Law p (DB (n + 2)) := by rw [tl_map_shift p w]
        _ ≤ ENNReal.ofReal (|Cc| * Real.exp (-(((n + 2 : ℕ) : ℝ) + 1))) := hDB (n + 2) (by omega)
        _ = ENNReal.ofReal (f n) := by
            simp only [hf]
            push_cast
            ring_nf
    have hsum : ∑' n, i11Law p (tlShift w ⁻¹' DB (n + 2)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfs]
      exact ENNReal.ofReal_ne_top
    exact ae_eventually_notMem hsum
  -- the spare's fixed points
  set e1 : Space p.d := o1pendSv (fun _ => true) with he1
  have hfin := o1pend_ae_fin p hQ hE hc w ((2 : ℝ) • e1) ((3 : ℝ) • e1) hr0
  filter_upwards [hBC, o1pend_ev_shift p hE c hc0 a Hc 0 (2 * r) K M w, hGE, hscale, hlenE, hEC, hfin]
    with h hbc hsh hGEh hsc hlenh hECh hfinh
  set lam : ℝ := Real.exp (p.ξ.1 * -sphereAvg h r w) with hlam
  have hlam0 : 0 < lam := Real.exp_pos _
  set E' : ExtMetric (Space p.d) := (E (t18wlRec r w h)).toExtMetric with hE'
  have hEsc : E' = (E h).toExtMetric.scale lam hlam0 := hsc (-sphereAvg h r w)
  have hval : Continuous E'.val := hvE h hGEh r w
  have hlen' : E'.IsLength := by rw [hEsc]; exact t18o3_isLength_scale _ _ _ hlenh
  have htol : 0 < t * c r := mul_pos ht (hc0 r hr0)
  have hKcR : ∀ σ, ∀ k ∈ K σ, cubicalRadius k ≤ 66 := fun σ k hk => (o1pend_dom_cR hd0 σ (hKV σ hk)).2
  -- successful annuli at arbitrarily small scales around every point of the collector sphere
  have hann : ∀ x : Space p.d, cubicalRadius (x - w) = 2 * r → ∀ δ : ℝ, 0 < δ →
      ∃ (q : Fin p.d → ℚ) (j : ℤ) (u : ℝ), 0 < u ∧ (64 : ℝ) ^ j ≤ δ ∧
        cubicalRadius (x - ratPt q) < (64 : ℝ) ^ j ∧
        MiddleShellLowerCrossing E' (ratPt q) (2 * (2 * (64 : ℝ) ^ j)) (a * u) ∧
        o1clipCore E' (ratPt q) (2 * (64 : ℝ) ^ j) w (2 * r) u ≤ ENNReal.ofReal Hc ∧
        ∀ σ, S19.pairInternal E' ((fun k => ratPt q + (2 * (64 : ℝ) ^ j) • k) '' K σ)
          (ratPt q + (2 * (64 : ℝ) ^ j) • o1pendU σ) (ratPt q + (2 * (64 : ℝ) ^ j) • o1pendV σ) ≤
          ENNReal.ofReal (M * u) := by
    intro x hx δ hδ
    have hev : ∀ᶠ n : ℕ in atTop, h ∉ tlShift w ⁻¹' DB (n + 2) ∧ 2 * (64 : ℝ) ^ (L - n) ≤ δ :=
      hbc.and (o1ann_eventually_small L hδ)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    have hgood : ∀ X ∈ cappedConstraint (0 : Space p.d) r,
        (scaleWin ((64 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) r).ncard ≤
          2 * {j ∈ scaleWin ((64 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) r | ∃ z : Space p.d,
            cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work (tlShift w h) z j}.ncard := by
      by_contra hcon
      exact hn1 hcon
    set X := x - w with hXdef
    have hX : X ∈ cappedConstraint (0 : Space p.d) r := by
      refine ⟨?_, ?_⟩ <;> rw [sub_zero] <;> linarith
    have hcnt := hgood X hX
    rw [o1ann_scaleWin L (n + 2), o1ann_ncard_Icc L (n + 2)] at hcnt
    have hpos : {j ∈ (↑(Finset.Icc (L - 2 * ((n + 2 : ℕ) : ℤ)) (L - ((n + 2 : ℕ) : ℤ))) : Set ℤ) |
        ∃ z : Space p.d, cubicalRadius (X - z) < (64 : ℝ) ^ j / 2 ∧ Work (tlShift w h) z j}.ncard ≠ 0 := by
      omega
    obtain ⟨j, hjW, z, hXz, hWj⟩ := Set.nonempty_of_ncard_ne_zero hpos
    rw [Finset.coe_Icc, mem_Icc] at hjW
    have hev0 := hsh (o1annC0 (z + w) j) j hWj
    rw [zero_add] at hev0
    set q := o1annC0 (z + w) j with hq
    set s : ℝ := 2 * (64 : ℝ) ^ j with hsdef
    have hs : 0 < s := by have := hp j; positivity
    have hraw : 0 < i11RawUnit p c s (ratPt q) h := mul_pos (hc0 s hs) (Real.exp_pos _)
    refine ⟨q, j, lam * i11RawUnit p c s (ratPt q) h, mul_pos hlam0 hraw, ?_, ?_, ?_, ?_, fun σ => ?_⟩
    · -- the scale is small
      have h1 : (64 : ℝ) ^ j ≤ (64 : ℝ) ^ (L - n) :=
        zpow_le_zpow_right₀ (by norm_num) (by push_cast at hjW; omega)
      have := hp (L - n)
      linarith
    · -- the point is in the hole
      have hpj := hp j
      have hround := o1clip_cen_round hd0 w z j
      have h16 : (64 : ℝ) ^ j / (16 * p.d) ≤ (64 : ℝ) ^ j / 16 := by
        apply div_le_div_of_nonneg_left hpj.le (by norm_num); nlinarith
      have e : x - ratPt q = X - o1clipCen w z j := by
        simp only [hXdef, o1clipCen, hq]; abel
      rw [e]
      have t1 := cubicalRadius_sub_le X z (o1clipCen w z j)
      linarith
    · -- the crossing
      rw [hEsc]
      have := o1clip_mslc_scale (E h).toExtMetric hlam0 (ratPt q) (2 * s) _ hev0.1.1
      rwa [show lam * (a * i11RawUnit p c s (ratPt q) h) = a * (lam * i11RawUnit p c s (ratPt q) h) by
        ring] at this
    · -- the clipped core
      rw [hEsc, o1clip_core_scale _ hlam0 _ _ _ _ hraw]
      exact hev0.1.2
    · -- the corner routes
      rw [hEsc, o1ann_pi_scale]
      have h1 := hev0.2 σ
      calc ENNReal.ofReal lam * S19.pairInternal (E h).toExtMetric
            ((fun k => ratPt q + s • k) '' K σ) (ratPt q + s • o1pendU σ) (ratPt q + s • o1pendV σ)
          ≤ ENNReal.ofReal lam * ENNReal.ofReal (M * i11RawUnit p c s (ratPt q) h) := by
            gcongr
            exact h1
        _ = ENNReal.ofReal (M * (lam * i11RawUnit p c s (ratPt q) h)) := by
            rw [← ENNReal.ofReal_mul hlam0.le]
            congr 1
            ring
  refine ⟨fun x hx G hG hxG => ?_, ⟨w + r • ((2 : ℝ) • e1), ?_⟩⟩
  · -- a contact
    obtain ⟨A, hA0, -, hspeed, -, -, hstart, hend4⟩ := o1ports_contact_arm hr0 (hc0 r hr0) hx
    have hxw : cubicalRadius (x - w) = 2 * r := hA0 ▸ hstart
    have hγ0 : IccExtend (zero_le_one : (0 : ℝ) ≤ 1) A.1 0 = x := by
      rw [IccExtend_left]
      exact hA0
    have hγ1 : IccExtend (zero_le_one : (0 : ℝ) ≤ 1) A.1 1 = A.1 1 := by
      rw [IccExtend_right]
      rfl
    have hD' : (D (t18wlRec r w h)).toExtMetric (x, A.1 1) ≠ ∞ := by
      have h1 := hspeed 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
      rw [hγ0, hγ1] at h1
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have hE'fin : E' (x, A.1 1) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD') (hECh x (A.1 1))
    have hy₁ : A.1 1 ≠ x := by
      intro he
      rw [he, hxw] at hend4
      linarith
    exact o1pend_at E' hval hlen' hd0 hr0 htol hxw hy₁ hE'fin ha hHc.le hM.le K hKcR (hann x hxw) G hG hxG
  · -- the spare
    have hcR : ∀ l : ℝ, 0 ≤ l → cubicalRadius (w + r • (l • e1) - w) = l * r := by
      intro l hl
      rw [add_sub_cancel_left, cubicalRadius_smul, abs_of_pos hr0, o1pend_cR_smul_sv _ hd0 hl]
      ring
    have hxw : cubicalRadius (w + r • ((2 : ℝ) • e1) - w) = 2 * r := hcR 2 (by norm_num)
    have hy₁ : w + r • ((3 : ℝ) • e1) ≠ w + r • ((2 : ℝ) • e1) := by
      intro he
      have h3 := hcR 3 (by norm_num)
      rw [he, hxw] at h3
      linarith
    have hE'fin : E' (w + r • ((2 : ℝ) • e1), w + r • ((3 : ℝ) • e1)) ≠ ∞ := by
      rw [hEsc, ExtMetric.scale_apply]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinh
    exact o1pend_at E' hval hlen' hd0 hr0 htol hxw hy₁ hE'fin ha hHc.le hM.le K hKcR (hann _ hxw) univ
      isOpen_univ (mem_univ _)

/-! ## §3. The clipped menu and the chart menu with constants before the pair -/

/-- **The clipped event with uniform constants**: one connector constant `C0` for every canonical pair; for every
fineness `ρ` and failure `η'` one menu size `m`, valid for every canonical PreStrong `E` with any profile, every rule
`D` with `E ≤ C₁·D` (any `C₁`), every tolerance `t > 0` and every placement `(w, 64^L)`. -/
theorem o1pers4_clip_unif (p : Parameters) (hQ : 0 < Q p) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ ρ : ℝ, 0 < ρ → ∀ η' : ℝ, 0 < η' → ∃ m : ℕ,
      ∀ {D E : Rule p}, Canonical p E → PreStrong p E → ∀ {c : ℝ → ℝ}, I11RescalingProfile p E c →
      ∀ {C₁ : ℝ}, (∀ (g : Distribution p.d) (x y : Space p.d),
        (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C₁ * (D g).toExtMetric (x, y)) →
      ∀ (c₁ : ℝ) (K₀ : T18C7Consts) (t : ℝ), 0 < t → ∀ (w : Space p.d) (L : ℤ),
        i11Law p (o1portsClipSet p D E c c₁ K₀ t C0 ρ m w ((64 : ℝ) ^ L))ᶜ ≤ ENNReal.ofReal η' := by
  have hab : (1 / 2 : ℝ) < o1clipB p.d := by
    unfold o1clipB; have := Real.sqrt_nonneg (p.d : ℝ); linarith
  obtain ⟨q₀, Cc, hq₀, hconc⟩ := o1clip_denseUnif p (by norm_num : (0 : ℝ) < 1 / 2) hab
  obtain ⟨a, Hc, ha, hHc, htail⟩ := o1pers4_ev_tail_unif p hQ hq₀
  refine ⟨2 + Hc / a, by positivity, fun ρ hρ η' hη' => ?_⟩
  have hK : 0 < 129 * Real.sqrt p.d + 1 := by positivity
  have hρK : 0 < 2 * ρ / (129 * Real.sqrt p.d + 1) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      2 * (64 : ℝ) ^ ((0 : ℤ) - n) ≤ 2 * ρ / (129 * Real.sqrt p.d + 1) ∧
      Cc * Real.exp (-1 * ((n : ℝ) + 1)) ≤ η' :=
    (eventually_ge_atTop 2).and ((o1ann_eventually_small 0 hρK).and
      (o1ann_eventually_exp (Cw := Cc) one_pos hη'))
  obtain ⟨n, h1, h2, h3⟩ := hev.exists
  have hnρ : 129 * Real.sqrt p.d * (64 : ℝ) ^ (-(n : ℤ)) ≤ ρ := by
    rw [zero_sub] at h2
    have hx : (64 : ℝ) ^ (-(n : ℤ)) ≤ ρ / (129 * Real.sqrt p.d + 1) := by
      have e : 2 * ρ / (129 * Real.sqrt p.d + 1) = 2 * (ρ / (129 * Real.sqrt p.d + 1)) := by ring
      linarith
    have hx' := (le_div_iff₀ hK).1 hx
    have hpos : 0 < (64 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
    nlinarith
  have hnη : Cc * Real.exp (-((n : ℝ) + 1)) ≤ η' := by
    rw [neg_one_mul] at h3
    exact h3
  refine ⟨(o1clipIdx p.d n).card, fun {D E} hE hEpre {c} hc {C₁} hDE c₁ K₀ t ht w L => ?_⟩
  exact o1clip_bound p hQ hE hEpre hc c₁ K₀ t ha hHc hconc (htail hE hc) h1 hnρ hnη w L
    (o1pers4_pend_place p hQ hE hEpre hc c₁ K₀ ht w L hDE)

/-- **The chart menu with constants before the pair**: for every comparison constant `C₁ ≥ 0`, every `K₀`, every
tolerance `t > 0` and failure `η' > 0`, one menu size `m` makes the chart event fail with probability `≤ η'` for every
canonical PreStrong `E` with any profile, every rule `D` with `E ≤ C₁·D` at every field, and every placement. -/
theorem o1pers4_chart_unif (p : Parameters) (hQ : 0 < Q p) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (K₀ : T18C7Consts)
    {t : ℝ} (ht : 0 < t) {η' : ℝ} (hη' : 0 < η') :
    ∃ m : ℕ, ∀ {D E : Rule p}, Canonical p E → PreStrong p E → ∀ {c : ℝ → ℝ}, I11RescalingProfile p E c →
      (∀ (g : Distribution p.d) (x y : Space p.d),
        (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C₁ * (D g).toExtMetric (x, y)) →
      ∀ (c₁ : ℝ) (w : Space p.d) (L : ℤ),
        i11Law p (o1portsChartSet p D E c c₁ K₀ t m w ((64 : ℝ) ^ L))ᶜ ≤ ENNReal.ofReal η' := by
  obtain ⟨C0, hC0, HC⟩ := o1pers4_clip_unif p hQ
  have hβ : 0 < K₀.βm := K₀.h_mod.2.2.2.1
  obtain ⟨ρ, hρ, hρ1, hρsmall⟩ := o1ports_exists_fine
    (K := (2 + C0 * 2) * C₁ * K₀.Hm) hβ (show 0 < t / 4 by positivity)
  obtain ⟨m, hm⟩ := HC ρ hρ η' hη'
  refine ⟨m, fun {D E} hE hEpre {c} hc hDE c₁ w L => ?_⟩
  set r : ℝ := (64 : ℝ) ^ L with hrdef
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hcr : 0 < c r := (hc r hr).1
  have hsub : (o1portsChartSet p D E c c₁ K₀ t m w r)ᶜ ⊆ (o1portsClipSet p D E c c₁ K₀ t C0 ρ m w r)ᶜ := by
    intro h hnot hcl
    apply hnot
    obtain ⟨ann, good, hclip⟩ := hcl
    refine ⟨ann, good, C0, C₁ * (K₀.Hm * ρ ^ K₀.βm * c r), hC0,
      mul_nonneg hC₁ (mul_nonneg (mul_nonneg K₀.h_mod.1.le (Real.rpow_nonneg hρ.le _)) hcr.le), ?_,
      o1ports_chartData_of_clip hr hcr hC₁ (fun x y => hDE _ x y) hρ hρ1 hclip⟩
    have hkey : (2 + C0 * 2) * C₁ * K₀.Hm * ρ ^ K₀.βm * c r < t / 4 * c r :=
      mul_lt_mul_of_pos_right hρsmall hcr
    have : 2 * (C₁ * (K₀.Hm * ρ ^ K₀.βm * c r)) +
        C0 * (C₁ * (K₀.Hm * ρ ^ K₀.βm * c r) + C₁ * (K₀.Hm * ρ ^ K₀.βm * c r)) =
        (2 + C0 * 2) * C₁ * K₀.Hm * ρ ^ K₀.βm * c r := by ring
    rw [this]
    calc (2 + C0 * 2) * C₁ * K₀.Hm * ρ ^ K₀.βm * c r < t / 4 * c r := hkey
      _ = t * c r / 4 := by ring
  exact (measure_mono hsub).trans (hm hE hEpre hc hDE c₁ K₀ t ht w L)

end PositiveQMetric

#print axioms PositiveQMetric.o1pers4_annulus_unif
#print axioms PositiveQMetric.o1pers4_cross_unif
#print axioms PositiveQMetric.o1pers4_core_unif
#print axioms PositiveQMetric.o1pers4_ev_tail_unif
#print axioms PositiveQMetric.o1pers4_pend_place
#print axioms PositiveQMetric.o1pers4_clip_unif
#print axioms PositiveQMetric.o1pers4_chart_unif
