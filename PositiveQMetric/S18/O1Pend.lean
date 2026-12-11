import PositiveQMetric.S18.O1PendEvent

/-!
# O1-Pend: Lemma 13.16's pendants, almost surely at every placement — `o1pend_holds`

`o1pend_holds (p) : O1PendantInputAll p`, hence `o1pend_clip_holds : O1PortsClipInputAll p` (O1-Clip's clipped
annular events with no hypothesis) and `o1pend_ports_holds : O1PortsInputAll p` (Lemma 13.23's port menu).

Route (at a fixed placement `(w, r = 64^L)`):
1. **Borel–Cantelli across windows.** The pendant label event `o1pendEv` (clipped crossing + clipped core + `2^d`
   corner routes, `O1PendEvent.lean`) has a uniform tail and is local, so Lemma 2.9 (with constants independent of the
   working predicate, `o1clip_denseUnif`) bounds the failure of "every point `X` of `capped(0, r)` sees a working label
   in the window `[L − 2n, L − n]`" by `C e^{−(n+1)}` for the field shifted by `w`. The sum over `n` is finite, so almost
   surely the windows are eventually good (`ae_eventually_notMem`), and around every point of the collector sphere there
   are successful annuli at arbitrarily small scales (the shifted labels move back to rational centres,
   `o1pend_ev_shift`).
2. **Every contact is `E'`-nonsingular** (its C7 arm has finite `D'`-length and `E' ≤ C₁ D'`, Corollary 13.9), and so is
   the fixed point `w + 2r(1, …, 1)` (its fixed-pair distance is almost surely finite, `o1fam_upperTail`).
3. **The pendant at a nonsingular point** is deterministic (`o1pend_at`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15

/-! ## §1. A fixed pair is almost surely at finite distance -/

theorem o1pend_ae_fin (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (z u v : Space p.d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ h ∂i11Law p, i11Metric E h (z + r • u, z + r • v) ≠ ∞ := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨M, -, htail⟩ := o1fam_upperTail p hQ hE hc (max ‖u‖ ‖v‖) (q := (ε : ℝ)) (by exact_mod_cast hε)
  calc i11Law p {h | i11Metric E h (z + r • u, z + r • v) = ∞}
      ≤ i11Law p (o1famUpEvent p E c M r z u v)ᶜ := by
        refine measure_mono fun h hh hup => ?_
        have hh' : i11Metric E h (z + r • u, z + r • v) = ∞ := hh
        have hup' : i11Metric E h (z + r • u, z + r • v) ≤ ENNReal.ofReal (M * i11RawUnit p c r z h) := hup
        rw [hh'] at hup'
        exact ENNReal.ofReal_ne_top (top_le_iff.1 hup')
    _ ≤ ENNReal.ofReal ε := htail r hr z u v (le_max_left _ _) (le_max_right _ _)
    _ = ε := ENNReal.ofReal_coe_nnreal

/-! ## §2. The pendants at one placement -/

/-- **Lemma 13.16's pendants and the spare, almost surely at the placement `(w, 64^L)`.** -/
theorem o1pend_place (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (c₁ : ℝ) (K₀ : T18C7Consts) {t : ℝ} (ht : 0 < t) (w : Space p.d)
    (L : ℤ) :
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
  obtain ⟨-, C₁, -, -, hup, -⟩ := S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ)
    (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  set r : ℝ := (64 : ℝ) ^ L with hrdef
  have hr0 : 0 < r := hp L
  have hEC := o1ports_ae_rec_upper hDpre hEpre hup.2 r w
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

/-! ## §3. The theorem -/

/-- **Lemma 13.16's pendants and the spare, almost surely at every placement** (`O1PendantInputAll`). -/
theorem o1pend_holds (p : Parameters) : O1PendantInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hpRev hpRev1 b₂ hb₂ c₁ hc₁ K₀ t ht v σ j hj z
  exact o1pend_place p hQ hD hDpre hE hEpre hc c₁ K₀ ht (z + v (j + σ)) (j + σ)

/-- **The clipped annular events of the port menu, with no hypothesis** (O1-Clip's `o1clip_holds` with its named
input discharged). -/
theorem o1pend_clip_holds (p : Parameters) : O1PortsClipInputAll p :=
  o1clip_holds p (o1pend_holds p)

/-- **Lemma 13.23's port menu, with no hypothesis** (`O1PortsInputAll`). -/
theorem o1pend_ports_holds (p : Parameters) : O1PortsInputAll p :=
  o1ports_holds_clip p (o1pend_clip_holds p)

end PositiveQMetric

#print axioms PositiveQMetric.o1pend_ae_fin
#print axioms PositiveQMetric.o1pend_place
#print axioms PositiveQMetric.o1pend_holds
#print axioms PositiveQMetric.o1pend_clip_holds
#print axioms PositiveQMetric.o1pend_ports_holds
