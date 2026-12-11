import PositiveQMetric.S18.O1WitTrialBDet

/-!
# O1-TrialB (2/2): Lemma 13.30 at one trial — `O1WitMenuTrialInput` PROVED

**`o1witTrialB_holds (p) : O1WitMenuTrialInput p`.** For every input of field 4's O1 gate (canonical
`PreStrong` `D, E`, a rescaling profile `c` of `E`, reverse thresholds `b₂` with `T18PDaRange`, `1 < c₁ b₂`)
we fix Lemma 13.30's finite data

* the trial region `M₀ = {5/8 ≤ ρ ≤ 11/4}` (`o1witTrialBM₀`), `c₀ = (c₁ + 1/b₂)/2`;
* the exit threshold `β = ℓ / Cu` (`ℓ` the lower crossing quantile of four thin shells, `Cu` the upper
  comparison constant of Corollary 13.9);
* `N` pieces with `b₂ ARev / N ≤ β`, the accuracy `η`, the grid step `g` (paper 4319–4339);
* T08-GA's window `Mw` (cost `(1+C)(C/(1+C))^{Mw/2-2} ARev ≤ η`), the menu `F` = pairs of
  `s08gaMenu d Mw` in `M₀`, the thresholds `as` = the positive grid points `k g < β`;

and prove `T18TALemma1330On` with `B₂ = ∅` and `B₁` the failure of the translation identities (null)
together with the translate of the centre-`0` failure event: a failed comparison or continuity (null), a
failed lower crossing of one of the five shells (`s21sq_canonical_annulus_of_profileA`, `pRev/48` each),
or a failed T08-GA access at some window `M ≥ M_z` (`t08ga_goodR`, `pRev/48`). On the complement the
deterministic localization `o1witTrialB_det` gives the strict local test at centre `0` for the translated
field, and the test translates back (`o1witTrialB_locEv_translate`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. Translation of the local test -/

theorem o1witTrialB_csi_translate {d : ℕ} (M M' : ExtMetric (Space d)) (x : Space d) {l : ℝ}
    (hl : 0 < l) (hM : ∀ a b, M (a + x, b + x) = ENNReal.ofReal l * M' (a, b)) (S : Set (Space d))
    (u v : Space d) :
    o1wmCsi M ((Equiv.addRight x) '' S) (u + x) (v + x) = ENNReal.ofReal l * o1wmCsi M' S u v := by
  rw [o1wm_csi_eq_internalEDist, o1wm_csi_eq_internalEDist]
  exact tl_internal_equiv M M' (Equiv.addRight x) hl (fun a b => hM a b) S u v

theorem o1witTrialB_cap_eq {d : ℕ} (x : Space d) (R : ℝ) :
    cappedConstraint x R = (Equiv.addRight x) '' cappedConstraint 0 R := by
  rw [tl_addRight_image_cappedConstraint, zero_add]

theorem o1witTrialB_region_eq {d : ℕ} (x : Space d) (R : ℝ) (M₀ : Set (Space d)) :
    (fun y => x + R • y) '' M₀ = (Equiv.addRight x) '' ((fun y => (0 : Space d) + R • y) '' M₀) := by
  rw [image_image]
  congr 1
  funext y
  simp only [Equiv.coe_addRight, zero_add]
  exact add_comm _ _

theorem o1witTrialB_pt_eq {d : ℕ} (x q : Space d) (R : ℝ) :
    x + R • q = ((0 : Space d) + R • q) + x := by
  rw [zero_add, add_comm]

/-- **The local test translates**: the test at centre `0` for `h'` gives the test at centre `x` for `h`
when `D h, E h` are `D h', E h'` translated by `x` and scaled by `l`, and the unit is scaled by `l`. -/
theorem o1witTrialB_locEv_translate (p : Parameters) {D E : Rule p} (c : ℝ → ℝ)
    (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))) (as : Finset ℝ) (β : ℝ) (M₀ : Set (Space p.d))
    (c₀ : ℝ) (x : Space p.d) (R : ℝ) {h h' : Distribution p.d} {l : ℝ} (hl : 0 < l)
    (hD : ∀ a b, (D h).toExtMetric (a + x, b + x) = ENNReal.ofReal l * (D h').toExtMetric (a, b))
    (hE : ∀ a b, (E h).toExtMetric (a + x, b + x) = ENNReal.ofReal l * (E h').toExtMetric (a, b))
    (hu : i11RawUnit p c R x h = l * i11RawUnit p c R 0 h')
    (H : h' ∈ o1wmLocEv p D E c F as β M₀ c₀ 0 R 0) :
    h ∈ o1wmLocEv p D E c F as β M₀ c₀ x R 0 := by
  obtain ⟨v, hv, a, ha, h1, h2, h3⟩ := H
  refine ⟨v, hv, a, ha, ?_, ?_, ?_⟩
  · rw [o1witTrialB_cap_eq x R, o1witTrialB_pt_eq x _ R, o1witTrialB_pt_eq x (HigherDimLFPP.ratPt v.2) R,
      o1witTrialB_csi_translate _ _ x hl hD, hu]
    have e : Real.exp (-0) * (a * (l * i11RawUnit p c R 0 h')) =
        l * (Real.exp (-0) * (a * i11RawUnit p c R 0 h')) := by ring
    rw [e]
    exact o1wm_lt_ofReal_mul hl h1
  · intro y hy
    have hy' : y - x ∈ o1wExit 0 R := by
      simp only [o1wExit, mem_ofPred_eq, sub_zero] at hy ⊢
      exact hy
    have ey : y = (y - x) + x := by abel
    rw [o1witTrialB_cap_eq x R, o1witTrialB_pt_eq x _ R, ey, o1witTrialB_csi_translate _ _ x hl hD, hu]
    have e : Real.exp (-0) * (β * (l * i11RawUnit p c R 0 h')) =
        l * (Real.exp (-0) * (β * i11RawUnit p c R 0 h')) := by ring
    rw [e, ENNReal.ofReal_mul hl.le]
    gcongr
    exact h2 _ hy'
  · rw [o1witTrialB_region_eq x R M₀, o1witTrialB_pt_eq x _ R,
      o1witTrialB_pt_eq x (HigherDimLFPP.ratPt v.2) R, o1witTrialB_csi_translate _ _ x hl hE, hu]
    have e : Real.exp 0 * (c₀ * a * (l * i11RawUnit p c R 0 h')) =
        l * (Real.exp 0 * (c₀ * a * i11RawUnit p c R 0 h')) := by ring
    rw [e]
    exact o1wm_ofReal_lt_mul hl h3

/-! ## §2. Parameter choices -/

/-- T08-GA's window: the access cost is below `η` (per unit) from some window `≥ Mz` on. -/
theorem o1witTrialB_window {C X η : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X) (hη : 0 < η) (Mz : ℕ) :
    ∃ Mw : ℕ, Mz ≤ Mw ∧ (1 + C) * (C / (1 + C)) ^ (Mw / 2 - 2) * X ≤ η := by
  have h1C : 0 < 1 + C := by linarith
  set r : ℝ := C / (1 + C) with hr
  have hr0 : 0 ≤ r := div_nonneg hC h1C.le
  have hr1 : r < 1 := by rw [hr, div_lt_one h1C]; linarith
  have hε : 0 < η / ((1 + C) * (X + 1)) := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr1
  refine ⟨Mz + 2 * k + 4, by omega, ?_⟩
  have hk' : k ≤ (Mz + 2 * k + 4) / 2 - 2 := by omega
  have hpow : r ^ ((Mz + 2 * k + 4) / 2 - 2) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le hk'
  have hpow0 : 0 ≤ r ^ ((Mz + 2 * k + 4) / 2 - 2) := pow_nonneg hr0 _
  calc (1 + C) * r ^ ((Mz + 2 * k + 4) / 2 - 2) * X ≤ (1 + C) * (η / ((1 + C) * (X + 1))) * X := by
        gcongr
        exact hpow.trans hk.le
    _ = η * (X / (X + 1)) := by field_simp
    _ ≤ η * 1 := by
        gcongr
        rw [div_le_one (by linarith)]; linarith
    _ = η := mul_one η

/-- The number of pieces. -/
theorem o1witTrialB_pieces {b₂ AH β : ℝ} (hb₂ : 0 < b₂) (hβ : 0 < β) :
    ∃ N : ℕ, 0 < N ∧ b₂ * AH / N ≤ β := by
  refine ⟨⌈b₂ * max AH 0 / β⌉₊ + 1, Nat.succ_pos _, ?_⟩
  have hN : (0 : ℝ) < (⌈b₂ * max AH 0 / β⌉₊ + 1 : ℕ) := by positivity
  rw [div_le_iff₀ hN]
  have h1 : b₂ * max AH 0 / β ≤ (⌈b₂ * max AH 0 / β⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : b₂ * max AH 0 ≤ β * (⌈b₂ * max AH 0 / β⌉₊ : ℝ) := by
    rw [div_le_iff₀ hβ] at h1; linarith
  have h3 : b₂ * AH ≤ b₂ * max AH 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hb₂.le
  push_cast
  nlinarith

/-- The grid of thresholds. -/
def o1witTrialBGrid (g β : ℝ) : Finset ℝ :=
  ((Finset.range (⌈β / g⌉₊ + 1)).image fun k : ℕ => (k : ℝ) * g).filter fun a => 0 < a ∧ a < β

theorem o1witTrialB_grid_mem {g β : ℝ} (hg : 0 < g) {n : ℕ} (hn : 1 ≤ n) (hnβ : (n : ℝ) * g < β) :
    (n : ℝ) * g ∈ o1witTrialBGrid g β := by
  unfold o1witTrialBGrid
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_image.2 ⟨n, Finset.mem_range.2 ?_, rfl⟩, by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity, hnβ⟩
  have h1 : (n : ℝ) ≤ β / g := by rw [le_div_iff₀ hg]; exact hnβ.le
  have h2 : (n : ℝ) ≤ (⌈β / g⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
  have h3 : n ≤ ⌈β / g⌉₊ := by exact_mod_cast h2
  omega

/-! ## §3. Crossing quantiles in the form of the deterministic step -/

theorem o1witTrialB_cross_of_ev {d : ℕ} {A : ExtMetric (Space d)} {a b R ℓ ℓ' s r₁ r₂ : ℝ}
    (hev : ∀ x y : Space d, cubicalRadius x = a * R → cubicalRadius y = b * R →
      ENNReal.ofReal (ℓ' * s) ≤ A (x, y)) (hℓ : ℓ ≤ ℓ') (hs : 0 ≤ s) (e1 : r₁ = a * R)
    (e2 : r₂ = b * R) : O1WitTrialBCross A r₁ r₂ (ℓ * s) := by
  intro x y hx hy
  rw [e1] at hx
  rw [e2] at hy
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hℓ hs)).trans (hev x y hx hy)

/-! ## §4. The theorem -/

open Classical in
/-- **Lemma 13.30 at a single trial, in finite-menu local form, PROVED** (`O1WitMenuTrialInput`). -/
theorem o1witTrialB_holds (p : Parameters) : O1WitMenuTrialInput p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
  have H := s21sq_xferA_of_pos p hQ
  have hb₂0 : 0 < b₂ := by
    obtain ⟨-, h2, h3⟩ := hb₂
    linarith
  -- Corollary 13.9's comparison and the a.s. continuity of the values
  obtain ⟨cs, Cs, hcs, hlow, hup, -⟩ := S15.t13acm_pairCor139A p H
    (s09_uniformEstimates_holds p hQ) D E hD hDpre hE hEpre
  set Cu : ℝ := max Cs 1 with hCudef
  have hCu : 0 < Cu := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBB := t18pdbc_boundedBalls p hQ
  -- the crossing quantiles (five shells, failure `pRev/48` each)
  set q : ℝ := pRev / 48 with hqdef
  have hq : 0 < q := by positivity
  obtain ⟨am, ham, hXm⟩ := s21sq_canonical_annulus_of_profileA H hc (a := 1) (b := 2) one_pos
    one_lt_two q hq
  obtain ⟨ℓ1, hℓ1, hX1⟩ := s21sq_canonical_annulus_of_profileA H hc (a := 1 / 2) (b := 7 / 8)
    (by norm_num) (by norm_num) q hq
  obtain ⟨ℓ2, hℓ2, hX2⟩ := s21sq_canonical_annulus_of_profileA H hc (a := 17 / 8) (b := 3)
    (by norm_num) (by norm_num) q hq
  obtain ⟨ℓ3, hℓ3, hX3⟩ := s21sq_canonical_annulus_of_profileA H hc (a := 5 / 8) (b := 1)
    (by norm_num) (by norm_num) q hq
  obtain ⟨ℓ4, hℓ4, hX4⟩ := s21sq_canonical_annulus_of_profileA H hc (a := 2) (b := 11 / 4)
    (by norm_num) (by norm_num) q hq
  set ℓ : ℝ := min (min ℓ1 ℓ2) (min ℓ3 ℓ4) with hℓdef
  have hℓ : 0 < ℓ := lt_min (lt_min hℓ1 hℓ2) (lt_min hℓ3 hℓ4)
  -- T08-GA's access (failure `pRev/48`)
  obtain ⟨Cacc, hCacc, hgood⟩ := t08ga_goodR H (t08ga_localVertexShell p hQ)
  obtain ⟨Mz, -, hMz⟩ := hgood (2 * q) (by positivity)
  -- the parameters
  set c₀ : ℝ := (c₁ + 1 / b₂) / 2 with hc₀def
  have hc₁' : 1 / b₂ < c₁ := by rw [div_lt_iff₀ hb₂0]; linarith
  have hb₂inv : 0 < 1 / b₂ := by positivity
  have hc₀ : 0 < c₀ := by rw [hc₀def]; linarith
  have hc₀c₁ : c₀ < c₁ := by rw [hc₀def]; linarith
  have hcoef : 0 < b₂ - 1 / c₀ := by
    have h1 : 1 / b₂ < c₀ := by rw [hc₀def]; linarith
    have h2 : 1 / c₀ < b₂ := by
      rw [div_lt_iff₀ hc₀]
      rw [div_lt_iff₀ hb₂0] at h1
      linarith
    linarith
  set β : ℝ := ℓ / Cu with hβdef
  have hβ : 0 < β := div_pos hℓ hCu
  have hβCu : β * Cu ≤ ℓ := by rw [hβdef, div_mul_cancel₀ ℓ hCu.ne']
  obtain ⟨N, hN, hβN⟩ := o1witTrialB_pieces (AH := ARev) hb₂0 hβ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set k : ℝ := (b₂ - 1 / c₀) * am / N with hkdef
  have hk : 0 < k := by positivity
  set Z : ℝ := 4 / c₀ + 2 / cs with hZdef
  have hZ : 0 < Z := by positivity
  set η : ℝ := min (ℓ / 2) (k / (2 * Z)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη2 : 2 * η ≤ ℓ := by
    have := min_le_left (ℓ / 2) (k / (2 * Z)); linarith
  set g : ℝ := k / 2 with hgdef
  have hg : 0 < g := by positivity
  have hgap : g + η * Z ≤ k := by
    have h1 : η ≤ k / (2 * Z) := min_le_right _ _
    have h2 : η * Z ≤ k / (2 * Z) * Z := mul_le_mul_of_nonneg_right h1 hZ.le
    have h3 : k / (2 * Z) * Z = k / 2 := by field_simp
    rw [hgdef]; linarith
  obtain ⟨Mw, hMw, hcostw⟩ := o1witTrialB_window hCacc (le_max_right ARev 0) hη Mz
  set M₀ : Set (Space p.d) := o1witTrialBM₀ p.d with hM₀def
  set F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ)) :=
    ((s08gaMenu p.d Mw) ×ˢ (s08gaMenu p.d Mw)).filter
      (fun v => HigherDimLFPP.ratPt v.1 ∈ M₀ ∧ HigherDimLFPP.ratPt v.2 ∈ M₀) with hFdef
  set as : Finset ℝ := o1witTrialBGrid g β with hasdef
  have hdat : O1WMData c₁ F as β M₀ c₀ := by
    refine ⟨hc₀, hc₀c₁, fun a ha => ?_, hβ, fun a ha => ?_, o1witTrialB_isCompact_M₀,
      o1witTrialB_M₀_buf, fun v hv => (Finset.mem_filter.1 hv).2⟩
    · exact ((Finset.mem_filter.1 ha).2).1
    · exact ((Finset.mem_filter.1 ha).2).2
  -- the centre-`0` failure event at radius `R`
  set G0 : Distribution p.d → Prop := fun h =>
    (∀ x y, ENNReal.ofReal cs * i11Metric D h (x, y) ≤ i11Metric E h (x, y)) ∧
    (∀ x y, i11Metric E h (x, y) ≤ ENNReal.ofReal Cs * i11Metric D h (x, y)) ∧
    Continuous (D h).toExtMetric.val ∧ Continuous (E h).toExtMetric.val with hG0def
  have hG0 : ∀ᵐ h ∂i11Law p, G0 h := by
    filter_upwards [hlow.2, hup.2, hBB D hD, hBB E hE] with h h1 h2 h3 h4
    exact ⟨h1, h2, t08ga_continuous_val_of_mbb (D h) h3, t08ga_continuous_val_of_mbb (E h) h4⟩
  set XC : ℝ → ℝ → ℝ → ℝ → Set (Distribution p.d) := fun a b ℓ' R =>
    {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
      ENNReal.ofReal (ℓ' * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)} with hXCdef
  set XA : ℝ → Set (Distribution p.d) := fun R =>
    {h | ¬ ∀ M : ℕ, Mz ≤ M → S08GAAccess (i11Metric E h) Cacc R M} with hXAdef
  set Bad0 : ℝ → Set (Distribution p.d) := fun R =>
    {h | ¬ G0 h} ∪ XC 1 2 am R ∪ XC (1 / 2) (7 / 8) ℓ1 R ∪ XC (17 / 8) 3 ℓ2 R ∪
      XC (5 / 8) 1 ℓ3 R ∪ XC 2 (11 / 4) ℓ4 R ∪ XA R with hBad0def
  have hU : ∀ (S T : Set (Distribution p.d)) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      i11Law p S ≤ ENNReal.ofReal a → i11Law p T ≤ ENNReal.ofReal b →
      i11Law p (S ∪ T) ≤ ENNReal.ofReal (a + b) := fun S T a b ha hb h1 h2 =>
    (measure_union_le S T).trans ((add_le_add h1 h2).trans (ENNReal.ofReal_add ha hb).symm.le)
  have hBad0 : ∀ R : ℝ, 0 < R → i11Law p (Bad0 R) ≤ ENNReal.ofReal (pRev / 8) := by
    intro R hR
    have hnull : i11Law p {h | ¬ G0 h} ≤ ENNReal.ofReal 0 := by
      rw [ae_iff.1 hG0]; exact bot_le
    have hA : i11Law p (XA R) ≤ ENNReal.ofReal q := by
      have := hMz E c hc R hR
      rwa [show 2 * q / 2 = q by ring] at this
    have hq0 : 0 ≤ q := hq.le
    refine (hU _ _ _ _ (by positivity) hq0 (hU _ _ _ _ (by positivity) hq0 (hU _ _ _ _ (by positivity)
      hq0 (hU _ _ _ _ (by positivity) hq0 (hU _ _ _ _ (by positivity) hq0 (hU _ _ _ _ le_rfl hq0
        hnull (hXm R hR)) (hX1 R hR)) (hX2 R hR)) (hX3 R hR)) (hX4 R hR)) hA).trans ?_
    exact ENNReal.ofReal_le_ofReal (by rw [hqdef]; linarith)
  -- the deterministic step at centre `0`
  have hdet : ∀ (R : ℝ), 0 < R → ∀ h' : Distribution p.d, h' ∉ Bad0 R →
      CappedWitness (i11Metric E h') (i11Metric D h') 0 R b₂ (i11RawUnit p c R 0 h') ARev →
      h' ∈ o1wmLocEv p D E c F as β M₀ c₀ 0 R 0 := by
    intro R hR h' hgood hW
    simp only [hBad0def, mem_union, not_or, mem_ofPred_eq, not_not, hXCdef, hXAdef] at hgood
    obtain ⟨⟨⟨⟨⟨⟨hG, hgm⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hga⟩ := hgood
    obtain ⟨hcmp1, hcmp2, hDv, hEv⟩ := hG
    have hs : 0 < i11RawUnit p c R 0 h' := mul_pos (hc R hR).1 (Real.exp_pos _)
    set s := i11RawUnit p c R 0 h' with hsdef
    have hupC : ∀ x y, i11Metric E h' (x, y) ≤ ENNReal.ofReal Cu * i11Metric D h' (x, y) :=
      fun x y => (hcmp2 x y).trans (by gcongr; exact le_max_left _ _)
    have hcost : (1 + Cacc) * (Cacc / (1 + Cacc)) ^ (Mw / 2 - 2) * (ARev * s) ≤ η * s := by
      have h1 : (1 + Cacc) * (Cacc / (1 + Cacc)) ^ (Mw / 2 - 2) * ARev ≤
          (1 + Cacc) * (Cacc / (1 + Cacc)) ^ (Mw / 2 - 2) * max ARev 0 := by
        gcongr
        exact le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right (h1.trans hcostw) hs.le
      calc (1 + Cacc) * (Cacc / (1 + Cacc)) ^ (Mw / 2 - 2) * (ARev * s)
          = (1 + Cacc) * (Cacc / (1 + Cacc)) ^ (Mw / 2 - 2) * ARev * s := by ring
        _ ≤ η * s := h2
    obtain ⟨w₁, hw₁, w₂, hw₂, hM₁, hM₂, n, hn1, hnβ, hT1, hT2, hT3⟩ :=
      o1witTrialB_det (A := i11Metric E h') (B := i11Metric D h') hEv hDv hcs hCu hcmp1 hupC
        (R := R) (s := s) (b₂ := b₂) (AH := ARev) (am := am) (ℓ := ℓ) (η := η) (c₀ := c₀) (g := g)
        (β := β) (Cacc := Cacc) (N := N) (Mw := Mw) hR hs hb₂0 hN hη hg hc₀ ham
        (o1witTrialB_cross_of_ev hgm le_rfl hs.le (by ring) (by ring))
        (o1witTrialB_cross_of_ev hg1 ((min_le_left _ _).trans (min_le_left _ _)) hs.le (by ring)
          (by ring))
        (o1witTrialB_cross_of_ev hg2 ((min_le_left _ _).trans (min_le_right _ _)) hs.le (by ring)
          (by ring))
        (o1witTrialB_cross_of_ev hg3 ((min_le_right _ _).trans (min_le_left _ _)) hs.le (by ring)
          (by ring))
        (o1witTrialB_cross_of_ev hg4 ((min_le_right _ _).trans (min_le_right _ _)) hs.le (by ring)
          (by ring))
        (hga Mw hMw) hcost hη2 hβCu (by rw [← hkdef]; exact hgap) hβN hW
    refine ⟨(w₁, w₂), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hw₁, hw₂⟩, hM₁, hM₂⟩, (n : ℝ) * g,
      o1witTrialB_grid_mem hg hn1 hnβ, ?_, ?_, ?_⟩
    · simp only [neg_zero, Real.exp_zero, one_mul, zero_add]
      exact hT1
    · intro y hy
      simp only [neg_zero, Real.exp_zero, one_mul, zero_add]
      exact hT2 y hy
    · simp only [Real.exp_zero, one_mul]
      rw [zero_add (R • HigherDimLFPP.ratPt w₁), zero_add (R • HigherDimLFPP.ratPt w₂)]
      exact hT3
  -- the failure event at every centre
  set Ntr : Space p.d → ℝ → Set (Distribution p.d) := fun x R =>
    {h | ¬ ((∀ a b : Space p.d, D h (a + x, b + x) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 x)) * D (tlShift x h) (a, b)) ∧
      (∀ a b : Space p.d, E h (a + x, b + x) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 x)) * E (tlShift x h) (a, b)) ∧
      HigherDimLQGMetric.sphereAvg h R x =
        HigherDimLQGMetric.sphereAvg (tlShift x h) R (x - x) +
          HigherDimLQGMetric.sphereAvg h 1 x)} with hNtrdef
  have hNtr : ∀ x R, 0 < R → i11Law p (Ntr x R) = 0 := by
    intro x R hR
    have hae : ∀ᵐ h ∂i11Law p, ¬ h ∈ Ntr x R := by
      filter_upwards [tl_canonical_shift p hD x, tl_canonical_shift p hE x,
        tl_ae_sphereAvg_shift p x x hR] with h h1 h2 h3
      simp only [hNtrdef, mem_ofPred_eq, not_not]
      exact ⟨h1, h2, h3⟩
    rw [ae_iff] at hae
    simpa only [not_not, ofPred_mem_eq] using hae
  refine ⟨F, as, β, M₀, c₀, hdat, fun _ x j => Ntr x ((64 : ℝ) ^ j) ∪
    tlShift x ⁻¹' Bad0 ((64 : ℝ) ^ j), fun _ _ _ => ∅, ?_⟩
  intro b₂' hb₂' j _ x
  rw [mem_singleton_iff] at hb₂'
  subst b₂'
  have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  refine ⟨(o1wm_uMeasurable_locEv p hDpre.borel hEpre.borel c F as β o1witTrialB_isCompact_M₀ c₀ x
    _ 0).nullMeasurableSet (i11Law p), ?_, by simp, ?_⟩
  · -- the failure probability
    calc i11Law p (Ntr x ((64 : ℝ) ^ j) ∪ tlShift x ⁻¹' Bad0 ((64 : ℝ) ^ j))
        ≤ i11Law p (Ntr x ((64 : ℝ) ^ j)) + i11Law p (tlShift x ⁻¹' Bad0 ((64 : ℝ) ^ j)) :=
          measure_union_le _ _
      _ = i11Law p (tlShift x ⁻¹' Bad0 ((64 : ℝ) ^ j)) := by rw [hNtr x _ hR, zero_add]
      _ ≤ (i11Law p).map (tlShift x) (Bad0 ((64 : ℝ) ^ j)) :=
          Measure.le_map_apply (tl_measurable_shift x).aemeasurable _
      _ = i11Law p (Bad0 ((64 : ℝ) ^ j)) := by rw [tl_map_shift p x]
      _ ≤ ENNReal.ofReal (pRev / 8) := hBad0 _ hR
  · -- the covering
    intro h hcap
    by_cases hB : h ∈ Ntr x ((64 : ℝ) ^ j) ∪ tlShift x ⁻¹' Bad0 ((64 : ℝ) ^ j)
    · exact Or.inl (Or.inr hB)
    · left; left
      rw [mem_union, not_or] at hB
      obtain ⟨hB1, hB2⟩ := hB
      simp only [hNtrdef, mem_ofPred_eq, not_not] at hB1
      obtain ⟨htD, htE, htu⟩ := hB1
      set R : ℝ := (64 : ℝ) ^ j with hRdef
      set h' : Distribution p.d := tlShift x h with hh'def
      set l : ℝ := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 x) with hldef
      have hl : 0 < l := Real.exp_pos _
      have hu : i11RawUnit p c R x h = l * i11RawUnit p c R 0 h' := by
        unfold i11RawUnit
        rw [htu, sub_self, mul_add, Real.exp_add, hldef]
        ring
      have hW : CappedWitness (i11Metric E h) (i11Metric D h) ((0 : Space p.d) + x) R b₂
          (l * i11RawUnit p c R 0 h') ARev := by
        rw [zero_add, ← hu]
        exact hcap
      have hW' := s18_cappedWitness_translate (i11Metric E h) (i11Metric D h) (i11Metric E h')
        (i11Metric D h') x 0 hl (fun a b => htE a b) (fun a b => htD a b) hW
      exact o1witTrialB_locEv_translate p c F as β M₀ c₀ x R hl (fun a b => htD a b)
        (fun a b => htE a b) hu (hdet R hR h' hB2 hW')

end PositiveQMetric

#print axioms PositiveQMetric.o1witTrialB_cross_out
#print axioms PositiveQMetric.o1witTrialB_cross_in
#print axioms PositiveQMetric.o1witTrialB_region_lt
#print axioms PositiveQMetric.o1witTrialB_exit_le
#print axioms PositiveQMetric.o1witTrialB_det
#print axioms PositiveQMetric.o1witTrialB_locEv_translate
#print axioms PositiveQMetric.o1witTrialB_holds
