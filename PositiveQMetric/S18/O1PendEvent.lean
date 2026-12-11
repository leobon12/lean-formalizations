import PositiveQMetric.S18.O1PendDet

/-!
# O1-Pend, part 2: the pendant label event, its tail, its covariance and its locality

`o1pendEv p E c a Hc W Rc K M h v j` — the clipped label event of O1-Clip (`o1clipEv`: Lemma 13.2's middle-shell
crossing `a·s` and the clipped core `≤ Hc`) together with the `2^d` **corner routes**: for every sign vector `σ`,
the internal `E`-distance inside the placed compact `v + s K σ` from the near corner `v + s (3/4)σ` to the far
corner `v + 65 s σ` is at most `M·s_s(v)` (`o1famIntEvent`, scale `s = 2·64^j`).

* `o1pend_ev_tail`: one `a, Hc, M, K` with failure `≤ q` at every centre, level and clip (`o1clip_ev_tail`,
  `o1fam_intTail` on the compact buffers `K σ` of the thickened corner segments, `o1fam_buffer`);
* `o1pend_ev_shift`: covariance under translation of the field (almost surely, all rational centres and levels);
* `o1pend_locality`: `T18PDbWorkingLocality` (`a = 1/2`, `b = 256(√d+1)`), as `o1clip_locality` with the routes.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15

/-! ## §1. The corner domains -/

section Dom

variable {d : ℕ}

/-- The open corner domain: the `1/10`-thickening of the segment from the near to the far corner. -/
def o1pendDom (σ : Fin d → Bool) : Set (Space d) :=
  Metric.thickening (1 / 10) (segment ℝ (o1pendU σ) (o1pendV σ))

theorem o1pend_dom_open (σ : Fin d → Bool) : IsOpen (o1pendDom σ) := Metric.isOpen_thickening

theorem o1pend_dom_conn (σ : Fin d → Bool) : IsConnected (o1pendDom σ) := by
  refine ⟨⟨o1pendU σ, Metric.self_subset_thickening (by norm_num) _ (left_mem_segment ℝ _ _)⟩, ?_⟩
  exact ((convex_segment _ _).thickening _).isPreconnected

theorem o1pend_U_mem (σ : Fin d → Bool) : o1pendU σ ∈ o1pendDom σ :=
  Metric.self_subset_thickening (by norm_num) _ (left_mem_segment ℝ _ _)

theorem o1pend_V_mem (σ : Fin d → Bool) : o1pendV σ ∈ o1pendDom σ :=
  Metric.self_subset_thickening (by norm_num) _ (right_mem_segment ℝ _ _)

/-- Points of a corner domain have cubical radius in `[1/2, 66]`. -/
theorem o1pend_dom_cR (hd : 0 < d) (σ : Fin d → Bool) {k : Space d} (hk : k ∈ o1pendDom σ) :
    1 / 2 ≤ cubicalRadius k ∧ cubicalRadius k ≤ 66 := by
  obtain ⟨z, hz, hkz⟩ := Metric.mem_thickening_iff.1 hk
  rw [segment_eq_image] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  have e : (1 - θ) • o1pendU σ + θ • o1pendV σ = ((1 - θ) * (3 / 4) + θ * 65) • o1pendSv σ := by
    simp only [o1pendU, o1pendV, smul_smul, ← add_smul]
  beta_reduce at hkz
  rw [e] at hkz
  have hl : 0 ≤ (1 - θ) * (3 / 4) + θ * 65 := by nlinarith [hθ.1, hθ.2]
  have hcz := o1pend_cR_smul_sv σ hd hl
  have hn : cubicalRadius (k - ((1 - θ) * (3 / 4) + θ * 65) • o1pendSv σ) < 1 / 10 := by
    rw [dist_eq_norm] at hkz
    exact (cubicalRadius_le_norm _).trans_lt hkz
  have t1 := cubicalRadius_sub_le k (((1 - θ) * (3 / 4) + θ * 65) • o1pendSv σ) 0
  have t2 := cubicalRadius_sub_le (((1 - θ) * (3 / 4) + θ * 65) • o1pendSv σ) k 0
  rw [sub_zero, sub_zero] at t1 t2
  rw [cubicalRadius_sub_comm] at t2
  rw [hcz] at t1 t2
  constructor <;> nlinarith [hθ.1, hθ.2]

end Dom

/-! ## §2. The event and its tail -/

/-- **The pendant label event** at centre `v`, level `j` (scale `2·64^j`). -/
def o1pendEv (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ)
    (K : (Fin p.d → Bool) → Set (Space p.d)) (M : ℝ) (h : Distribution p.d) (v : Space p.d) (j : ℤ) :
    Prop :=
  o1clipEv p E c a Hc W Rc h v j ∧
    ∀ σ, h ∈ o1famIntEvent p E c (K σ) M (2 * (64 : ℝ) ^ j) v (o1pendU σ) (o1pendV σ)

/-- The internal event is monotone in its constant. -/
theorem o1pend_int_mono (p : Parameters) (E : Rule p) {c : ℝ → ℝ} {K : Set (Space p.d)} {M M' r : ℝ}
    (hcr : 0 < c r) (hMM : M ≤ M') (z u v : Space p.d) :
    o1famIntEvent p E c K M r z u v ⊆ o1famIntEvent p E c K M' r z u v := by
  intro h hh
  refine le_trans hh (ENNReal.ofReal_le_ofReal ?_)
  have : 0 < i11RawUnit p c r z h := mul_pos hcr (Real.exp_pos _)
  exact mul_le_mul_of_nonneg_right hMM this.le

/-- **The pendant label tail**: one `a, Hc, M` and one family of compact corner buffers for every centre, level and
clip. -/
theorem o1pend_ev_tail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {q : ℝ} (hq : 0 < q) :
    ∃ a Hc M : ℝ, 0 < a ∧ 0 < Hc ∧ 0 < M ∧ ∃ K : (Fin p.d → Bool) → Set (Space p.d),
      (∀ σ, IsCompact (K σ)) ∧ (∀ σ, K σ ⊆ o1pendDom σ) ∧
      ∀ (W : Space p.d) (Rc : ℝ), 0 < Rc → ∀ (v : Space p.d) (j : ℤ),
        i11Law p {h | ¬ o1pendEv p E c a Hc W Rc K M h v j} ≤ ENNReal.ofReal q := by
  obtain ⟨a, Hc, ha, hHc, hclip⟩ := o1clip_ev_tail p hQ hE hc (q := q / 2) (by positivity)
  set N : ℕ := Fintype.card (Fin p.d → Bool) with hN
  have hN0 : 0 < N := Fintype.card_pos
  set q' : ℝ := q / (2 * N) with hq'
  have hq'0 : 0 < q' := by positivity
  have key : ∀ σ : Fin p.d → Bool, ∃ (K : Set (Space p.d)) (M : ℝ), IsCompact K ∧ K ⊆ o1pendDom σ ∧
      0 < M ∧ ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p (o1famIntEvent p E c K M r z (o1pendU σ) (o1pendV σ))ᶜ ≤ ENNReal.ofReal q' := by
    intro σ
    obtain ⟨W, K, hW, hxW, hyW, hK, hWK, hKV⟩ := o1fam_buffer (o1pend_dom_open σ) (o1pend_dom_conn σ)
      (o1pend_U_mem σ) (o1pend_V_mem σ)
    obtain ⟨M, hM, htail⟩ := o1fam_intTail p hQ hE hc W hW hxW hyW hK hWK hq'0
    exact ⟨K, M, hK, hKV, hM, htail⟩
  choose K M hKc hKV hM htail using key
  set Mt : ℝ := ∑ σ, M σ with hMt
  have hMσ : ∀ σ, M σ ≤ Mt := fun σ =>
    Finset.single_le_sum (f := M) (fun σ _ => (hM σ).le) (Finset.mem_univ σ)
  have hMt0 : 0 < Mt := Finset.sum_pos (fun σ _ => hM σ) Finset.univ_nonempty
  refine ⟨a, Hc, Mt, ha, hHc, hMt0, K, hKc, hKV, fun W Rc hRc v j => ?_⟩
  have hs : 0 < 2 * (64 : ℝ) ^ j := by have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; positivity
  have hcs : 0 < c (2 * (64 : ℝ) ^ j) := (hc _ hs).1
  calc i11Law p {h | ¬ o1pendEv p E c a Hc W Rc K Mt h v j}
      ≤ i11Law p ({h | ¬ o1clipEv p E c a Hc W Rc h v j} ∪
          ⋃ σ, (o1famIntEvent p E c (K σ) (M σ) (2 * (64 : ℝ) ^ j) v (o1pendU σ) (o1pendV σ))ᶜ) := by
        refine measure_mono fun h hh => ?_
        by_contra hno
        simp only [mem_union, mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_or, not_exists,
          not_not] at hno
        exact hh ⟨hno.1, fun σ => o1pend_int_mono p E hcs (hMσ σ) _ _ _ (hno.2 σ)⟩
    _ ≤ i11Law p {h | ¬ o1clipEv p E c a Hc W Rc h v j} +
          ∑ σ, i11Law p (o1famIntEvent p E c (K σ) (M σ) (2 * (64 : ℝ) ^ j) v (o1pendU σ)
            (o1pendV σ))ᶜ :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ ≤ ENNReal.ofReal (q / 2) + ∑ _σ : Fin p.d → Bool, ENNReal.ofReal q' :=
        add_le_add (hclip W Rc hRc v j) (Finset.sum_le_sum fun σ _ => htail σ _ hs v)
    _ = ENNReal.ofReal q := by
        rw [Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hq']
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
        field_simp
        ring

/-! ## §3. Covariance under translation -/

/-- **The corner routes are covariant under translation of the field** (almost surely, all rational centres, levels
and sign vectors). -/
theorem o1pend_int_shift (p : Parameters) {E : Rule p} (hE : Canonical p E) (c : ℝ → ℝ)
    (K : (Fin p.d → Bool) → Set (Space p.d)) (M : ℝ) (w : Space p.d) :
    ∀ᵐ h ∂i11Law p, ∀ (q : Fin p.d → ℚ) (j : ℤ) (σ : Fin p.d → Bool),
      tlShift w h ∈ o1famIntEvent p E c (K σ) M (2 * (64 : ℝ) ^ j) (ratPt q - w) (o1pendU σ) (o1pendV σ) →
        h ∈ o1famIntEvent p E c (K σ) M (2 * (64 : ℝ) ^ j) (ratPt q) (o1pendU σ) (o1pendV σ) := by
  have havg : ∀ᵐ h ∂i11Law p, ∀ (q : Fin p.d → ℚ) (j : ℤ),
      sphereAvg h (2 * (64 : ℝ) ^ j) (ratPt q) =
        sphereAvg (tlShift w h) (2 * (64 : ℝ) ^ j) (ratPt q - w) + sphereAvg h 1 w := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun j => ?_
    exact tl_ae_sphereAvg_shift p w (ratPt q)
      (by have := zpow_pos (by norm_num : (0 : ℝ) < 64) j; positivity)
  filter_upwards [tl_canonical_shift p hE w, havg] with h hsh hav q j σ hev
  set lam : ℝ := Real.exp (p.ξ.1 * sphereAvg h 1 w) with hlam
  have hlam0 : 0 < lam := Real.exp_pos _
  have hlam0' : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam0).ne'
  set s : ℝ := 2 * (64 : ℝ) ^ j with hsdef
  set v : Space p.d := ratPt q with hv
  have hunit : i11RawUnit p c s v h = lam * i11RawUnit p c s (v - w) (tlShift w h) := by
    simp only [i11RawUnit, hlam]
    rw [hav q j, mul_add, Real.exp_add]
    ring
  let e : Space p.d ≃ Space p.d := Equiv.addRight w
  have hD : ∀ a b, (i11Metric E h) (e a, e b) =
      ENNReal.ofReal lam * (i11Metric E (tlShift w h)) (a, b) := fun a b => hsh a b
  have himg : e '' ((fun a => (v - w) + s • a) '' K σ) ⊆ (fun a => v + s • a) '' K σ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    show v + s • a = ((v - w) + s • a) + w
    abel
  have hle := s19sv133_pairInternal_le_of_similarity e hlam0 hD himg ((v - w) + s • o1pendU σ)
    ((v - w) + s • o1pendV σ)
  have heu : e ((v - w) + s • o1pendU σ) = v + s • o1pendU σ := by
    show ((v - w) + s • o1pendU σ) + w = v + s • o1pendU σ
    abel
  have hev' : e ((v - w) + s • o1pendV σ) = v + s • o1pendV σ := by
    show ((v - w) + s • o1pendV σ) + w = v + s • o1pendV σ
    abel
  rw [heu, hev'] at hle
  show S19.pairInternal (i11Metric E h) ((fun a => v + s • a) '' K σ) (v + s • o1pendU σ)
    (v + s • o1pendV σ) ≤ ENNReal.ofReal (M * i11RawUnit p c s v h)
  refine hle.trans ?_
  rw [hunit, show M * (lam * i11RawUnit p c s (v - w) (tlShift w h)) =
    lam * (M * i11RawUnit p c s (v - w) (tlShift w h)) by ring, ENNReal.ofReal_mul hlam0.le]
  gcongr
  exact hev

/-- **The pendant label event is covariant under translation of the field.** -/
theorem o1pend_ev_shift (p : Parameters) {E : Rule p} (hE : Canonical p E) (c : ℝ → ℝ)
    (hc0 : ∀ s : ℝ, 0 < s → 0 < c s) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ)
    (K : (Fin p.d → Bool) → Set (Space p.d)) (M : ℝ) (w : Space p.d) :
    ∀ᵐ h ∂i11Law p, ∀ (q : Fin p.d → ℚ) (j : ℤ),
      o1pendEv p E c a Hc W Rc K M (tlShift w h) (ratPt q - w) j →
        o1pendEv p E c a Hc (W + w) Rc K M h (ratPt q) j := by
  filter_upwards [o1clip_ev_shift p hE c hc0 a Hc W Rc w, o1pend_int_shift p hE c K M w]
    with h h1 h2 q j hev
  exact ⟨h1 q j hev.1, fun σ => h2 q j σ (hev.2 σ)⟩

/-! ## §4. Locality -/

section Geom

variable {d : ℕ}

theorem o1pend_cubAnn_subset (hd : 0 < d) (w z : Space d) (j : ℤ) :
    t18o3_cubAnn (o1clipCen w z j) ((64 : ℝ) ^ j) (132 * (64 : ℝ) ^ j) ⊆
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
  have : Real.sqrt d * cubicalRadius (x - v) ≤ Real.sqrt d * (132 * (64 : ℝ) ^ j) :=
    mul_le_mul_of_nonneg_left hx2 hs
  nlinarith

end Geom

/-- **The pendant working predicate** of the label `(z, j)` in the frame shifted by `w`. -/
def o1pendWork (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ)
    (K : (Fin p.d → Bool) → Set (Space p.d)) (M : ℝ) (w : Space p.d) :
    Distribution p.d → Space p.d → ℤ → Prop :=
  fun h z j => o1pendEv p E c a Hc W Rc K M h (o1clipCen w z j) j

/-- **The pendant working predicate is local** (`T18PDbWorkingLocality` with `a = 1/2`, `b = 256(√d+1)`). -/
theorem o1pend_locality (p : Parameters) {E : Rule p} (hE : Canonical p E) (hEpre : PreStrong p E)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (a Hc : ℝ) (W : Space p.d) (Rc : ℝ)
    (K : (Fin p.d → Bool) → Set (Space p.d)) (M : ℝ) (hKc : ∀ σ, IsCompact (K σ))
    (hKV : ∀ σ, K σ ⊆ o1pendDom σ) (w : Space p.d) :
    T18PDbWorkingLocality p (1 / 2) (o1clipB p.d) (o1pendWork p E c a Hc W Rc K M w) := by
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
    show NullMeasurableSet {h | o1pendEv p E c a Hc W Rc K M h (o1clipCen w z j) j} (i11Law p)
    set v := o1clipCen w z j with hv
    set s : ℝ := 2 * (64 : ℝ) ^ j with hsdef
    have hs : 0 < s := by have := hp j; positivity
    have hunit : Measurable fun h : Distribution p.d => i11RawUnit p c s v h :=
      measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left s v)))
    have hset : {h | o1pendEv p E c a Hc W Rc K M h v j} =
        ({h | MiddleShellLowerCrossing (E h).toExtMetric v (2 * s) (a * i11RawUnit p c s v h)} ∩
          {h | o1clipCore (E h).toExtMetric v s W Rc (i11RawUnit p c s v h) ≤ ENNReal.ofReal Hc}) ∩
          ⋂ σ, o1famIntEvent p E c (K σ) M s v (o1pendU σ) (o1pendV σ) := by
      ext h
      simp only [o1pendEv, o1clipEv, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact Iff.rfl
    rw [hset]
    refine ((o3c7_measurableSet_cross p hEpre.borel c v _ _ a).nullMeasurableSet.inter
      (o1clip_core_nullMeasurable p hE hc hs v W Rc Hc)).inter ?_
    refine NullMeasurableSet.iInter fun σ => ?_
    have hcK : IsCompact ((fun x => v + s • x) '' K σ) :=
      (hKc σ).image (continuous_const.add (continuous_id.const_smul s))
    exact (measurableSet_le (s19sv133_measurable_pairInternal hEpre.borel hcK _ _)
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hunit))).nullMeasurableSet
  · -- fibre-constancy
    rintro z j h h' hg hg' hrec
    show o1pendEv p E c a Hc W Rc K M h (o1clipCen w z j) j ↔
      o1pendEv p E c a Hc W Rc K M h' (o1clipCen w z j) j
    set v := o1clipCen w z j with hv
    set r : ℝ := 2 * (64 : ℝ) ^ j with hrdef
    have hr : 0 < r := by have := hp j; positivity
    set V : TopologicalSpace.Opens (Space p.d) :=
      ⟨ann z (1 / 2 * (64 : ℝ) ^ j) (o1clipB p.d * (64 : ℝ) ^ j), isOpen_ann z _ _⟩ with hVdef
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
    have hKA : t18o3_cubAnn v ((64 : ℝ) ^ j) (132 * (64 : ℝ) ^ j) ⊆ (V : Set (Space p.d)) :=
      o1pend_cubAnn_subset hd0 w z j
    obtain ⟨F, hKF, hFV⟩ := t18wl_exists_FU (t18o3_isCompact_cubAnn v ((64 : ℝ) ^ j)
      (132 * (64 : ℝ) ^ j)) V.isOpen hKA
    have hsame := hfE h h' hg.1 hg'.1 V r v hrecV F hFV
    have hvh := hvE h hg.1 r v
    have hvh' := hvE h' hg'.1 r v
    have hShF : e24MiddleShell v (2 * r) ⊆ t18wlFU F := fun x hx => hKF ⟨by
      have := hx.1; have := hp j; linarith, by have := hx.2; have := hp j; linarith⟩
    have hKF' : o1clipK v r W Rc ⊆ t18wlFU F := fun x hx => by
      have := o1clip_K_subset_cubAnn (W := W) (Rc := Rc) hr hx
      exact hKF ⟨by have := this.1; linarith, by have := this.2; have := hp j; linarith⟩
    unfold o1pendEv o1clipEv
    refine and_congr (and_congr ?_ ?_) ?_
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
    · -- the corner routes
      refine forall_congr' fun σ => ?_
      set Kp := (fun x => v + r • x) '' K σ with hKpdef
      have hKp : Kp ⊆ t18wlFU F := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' := o1pend_dom_cR hd0 σ (hKV σ hx)
        refine hKF ⟨?_, ?_⟩
        · rw [add_sub_cancel_left, cubicalRadius_smul, abs_of_pos hr]
          have := hp j
          nlinarith
        · rw [add_sub_cancel_left, cubicalRadius_smul, abs_of_pos hr]
          have := hp j
          nlinarith
      have key : ∀ k' : Distribution p.d, Good k' →
          (k' ∈ o1famIntEvent p E c (K σ) M r v (o1pendU σ) (o1pendV σ) ↔
            S19.pairInternal (E (t18wlRec r v k')).toExtMetric Kp (v + r • o1pendU σ)
              (v + r • o1pendV σ) ≤ ENNReal.ofReal (M * c r)) := by
        intro k' hk'
        have e : (E (t18wlRec r v k')).toExtMetric = (E k').toExtMetric.scale
            (Real.exp (p.ξ.1 * -sphereAvg k' r v)) (Real.exp_pos _) := hk'.2.1 _
        show S19.pairInternal (E k').toExtMetric Kp _ _ ≤
            ENNReal.ofReal (M * i11RawUnit p c r v k') ↔ _
        rw [e, o1ann_pi_scale]
        set lam := Real.exp (p.ξ.1 * -sphereAvg k' r v) with hlam
        have hlam0 : 0 < lam := Real.exp_pos _
        have hlam0' : ENNReal.ofReal lam ≠ 0 := by simpa using hlam0
        have he : M * c r = lam * (M * i11RawUnit p c r v k') := by
          have hx : Real.exp (p.ξ.1 * -sphereAvg k' r v) * Real.exp (p.ξ.1 * sphereAvg k' r v) = 1 := by
            rw [← Real.exp_add]; simp
          simp only [i11RawUnit, hlam]
          calc M * c r = M * c r * (Real.exp (p.ξ.1 * -sphereAvg k' r v) *
                Real.exp (p.ξ.1 * sphereAvg k' r v)) := by rw [hx, mul_one]
            _ = _ := by ring
        rw [he, ENNReal.ofReal_mul hlam0.le]
        exact (ENNReal.mul_le_mul_iff_right hlam0' ENNReal.ofReal_ne_top).symm
      rw [key h hg, key h' hg']
      have heq : S19.pairInternal (E (t18wlRec r v h)).toExtMetric Kp (v + r • o1pendU σ)
            (v + r • o1pendV σ) =
          S19.pairInternal (E (t18wlRec r v h')).toExtMetric Kp (v + r • o1pendU σ)
            (v + r • o1pendV σ) := by
        unfold S19.pairInternal
        split_ifs with hxy
        · exact (e24_internal_eq_of_sameInternal hKp hsame _ _).symm
        · rfl
      rw [heq]

end PositiveQMetric

#print axioms PositiveQMetric.o1pend_dom_cR
#print axioms PositiveQMetric.o1pend_ev_tail
#print axioms PositiveQMetric.o1pend_ev_shift
#print axioms PositiveQMetric.o1pend_locality
