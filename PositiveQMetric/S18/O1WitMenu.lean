import PositiveQMetric.S18.O1WitMenuSig
import PositiveQMetric.S01.T15ConvA15
import PositiveQMetric.Bridges.F0.Gaussian
import PositiveQMetric.S18.O1WitAmp

/-!
# O1-Geo, round 9 (part 2): Lemma 13.30's witnesses in unit finite-menu form, per shift

`o1witMenu_holds : O1WitMenuAmpInput p → O1WitMenuSigAll p`. From the amplified trial witnesses in TRIAL units
(`O1WitMenuAmpInput`: Lemma 13.30's finite menu `F` of rational pairs and finite threshold list `as` relative to each
trial, amplified in disjoint trial boxes — paper 4126–4140), at every shift `σ`:

* **placement**: box `i` is centred at `w + r·u_i` (`u_i = o1wU p N i`, rational), trial `k` of box `i` at
  `w + r·u_i + R·(k g)·e₀` (`R = 64^j`, `r = 64^{j+σ}`); in unit coordinates the trial point `x + R·v` of a menu
  vertex `v` is the RATIONAL point `u_i + 64^{-σ}((k g) e₀ + v)`; the unit menu is the finite set of these
  (`o1wmQ`), fixed once `σ` is fixed;
* **regions**: the closed cubical box of radius `2θ` about `u_i` (`θ = 1/(32(N+1))`), which contains every trial
  region of box `i` once `64^{-σ}(n g + 4) ≤ 2θ`; the boxes are disjoint and lie in the unit shell (as in
  `o1wit_global_of_midLoc`);
* **magnitudes**: the trial unit `s` and the placement unit `u` differ by the ratio `s/u = (c_R/c_r)·e^{ξ(h_R(x) −
  h_r(w))}`, bounded above and below outside a small probability (`o1wm_unitRatio_tail`: the profile comparability
  `profileComparable_of_rescaling_xferA15` at ratio `64^σ`, and the Gaussian law of sphere-average increments
  `hasLaw_sphereAvg_sub` with Chebyshev); a geometric grid of ratio `ρ = (c₀ + c₁)/(2c₀)` turns `(a, s/u)` into
  finitely many unit magnitudes with ratio `c₀ρ < c₁`;
* **internal distances** pull back along the placement (`o1wm_pull_internal`, LM's `internalEDist_image_of_edist_eq`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. Pulling internal distances back along the placement -/

section Geo

variable {d : ℕ}

/-- **Internal distances of the pulled-back metric**: `d_M(φx, φy; φ S) = u · d_{pull}(x, y; S)`. -/
theorem o1wm_pull_internal (M : LSCMetric (Space d)) (φ : Space d ≃ₜ Space d) {u : ℝ} (hu : 0 < u)
    (S : Set (Space d)) (x y : Space d) :
    internalEDist (M.toExtMetric.pt '' (φ '' S)) (M.toExtMetric.pt (φ x)) (M.toExtMetric.pt (φ y)) =
      ENNReal.ofReal u * internalEDist ((o1cfgPull M φ u hu).toExtMetric.pt '' S)
        ((o1cfgPull M φ u hu).toExtMetric.pt x) ((o1cfgPull M φ u hu).toExtMetric.pt y) := by
  set B := (o1cfgPull M φ u hu).toExtMetric with hB
  let f : B.Space ≃ M.toExtMetric.Space :=
    { toFun := fun z => M.toExtMetric.pt (φ (B.val z))
      invFun := fun z => B.pt (φ.symm (M.toExtMetric.val z))
      left_inv := fun z => φ.symm_apply_apply z
      right_inv := fun z => φ.apply_symm_apply z }
  have hf : ∀ a b, edist (f a) (f b) = ENNReal.ofReal u * edist a b := fun a b =>
    o1cfgPull_rel M φ u hu (B.val a) (B.val b)
  have hU : f '' (B.pt '' S) = M.toExtMetric.pt '' (φ '' S) := by
    rw [image_image, image_image]
    rfl
  have ht := internalEDist_image_of_edist_eq f (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top hf
    (B.pt '' S) (B.pt x) (B.pt y)
  rw [hU] at ht
  exact ht

theorem o1wm_ratPt_apply (q : Fin d → ℚ) (i : Fin d) : HigherDimLFPP.ratPt q i = (q i : ℝ) := rfl

theorem o1wm_div_lt {X : ℝ≥0∞} {k Y : ℝ} (hk : 0 < k) (h : ENNReal.ofReal k * X < ENNReal.ofReal Y) :
    X < ENNReal.ofReal (Y / k) := by
  have h1 : X = ENNReal.ofReal k⁻¹ * (ENNReal.ofReal k * X) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hk).le, inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul]
  rw [h1, div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.2 hk).le, mul_comm (ENNReal.ofReal k⁻¹),
    mul_comm (ENNReal.ofReal k⁻¹)]
  exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (inv_pos.2 hk)).ne' ENNReal.ofReal_ne_top h

theorem o1wm_mul_lt {X Y : ℝ≥0∞} {k : ℝ} (hk : 0 < k) (h : X < Y) :
    ENNReal.ofReal k * X < ENNReal.ofReal k * Y := by
  rw [mul_comm (ENNReal.ofReal k), mul_comm (ENNReal.ofReal k)]
  exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top h

theorem o1wm_cr_add (a b : Space d) : cubicalRadius (a + b) ≤ cubicalRadius a + cubicalRadius b := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a + b) i) = (fun i => a i) + (fun i => b i) := by funext i; simp
  rw [this]
  exact norm_add_le _ _

/-- The closed cubical box of radius `ρ` about `u`. -/
def o1wmBox (u : Space d) (ρ : ℝ) : Set (Space d) := {y | cubicalRadius (y - u) ≤ ρ}

theorem isCompact_o1wmBox (u : Space d) (ρ : ℝ) : IsCompact (o1wmBox u ρ) := by
  have hc : Continuous fun y : Space d => cubicalRadius (y - u) :=
    continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le hc continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall u]
    refine ⟨Real.sqrt d * ρ, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans
      (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))

end Geo

/-! ## §2. The unit ratio between a trial and the placement -/

/-- **Gaussian Chebyshev**: a centred Gaussian of variance `v` exceeds `M > 0` in absolute value with probability
`≤ v / M²`. -/
theorem o1wm_gauss_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) {M : ℝ} (hM : 0 < M) :
    P {ω | M ≤ |X ω|} ≤ ENNReal.ofReal (v / M ^ 2) := by
  have hmeas : MeasurableSet {t : ℝ | M ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
  have h1 : P {ω | M ≤ |X ω|} = gaussianReal 0 v {t : ℝ | M ≤ |t|} := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]
    rfl
  rw [h1]
  have hL : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := by
    exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := v) 2
  have h2 := meas_ge_le_variance_div_sq (μ := gaussianReal 0 v) hL hM
  have hmean : (∫ t, t ∂gaussianReal 0 v) = 0 := integral_id_gaussianReal
  simp only [id, hmean, sub_zero] at h2
  rwa [variance_id_gaussianReal] at h2

/-- **The unit ratio between a trial at level `j` and the placement at level `j + σ` is tight** (uniformly in the
level and the centres): outside probability `ζ`, `s_{64^j}(x) / s_{64^{j+σ}}(w) ∈ [lo, hi]`, for
`‖x − w‖ ≤ Lc·64^{j+σ}`. The profile part is the comparability of the rescaling profile at ratio `64^σ`
(`profileComparable_of_rescaling_xferA15`), the field part the Gaussian law of the sphere-average increment
(`hasLaw_sphereAvg_sub`, variance `≤ σ log 64 + K`). -/
theorem o1wm_unitRatio_tail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (σ : ℤ) (hσ : 0 ≤ σ) {Lc : ℝ} {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ (j : ℤ) (w x : Space p.d), ‖x - w‖ ≤ Lc * (64 : ℝ) ^ (j + σ) →
      i11Law p {h | ¬ (lo ≤ i11RawUnit p c ((64 : ℝ) ^ j) x h / i11RawUnit p c ((64 : ℝ) ^ (j + σ)) w h ∧
        i11RawUnit p c ((64 : ℝ) ^ j) x h / i11RawUnit p c ((64 : ℝ) ^ (j + σ)) w h ≤ hi)} ≤
        ENNReal.ofReal ζ := by
  have hd : 2 ≤ p.d := s19_two_le_dim p
  have := s19_normLGFLaw_prob p
  have hh : IsWholeSpaceLGF (id : DistRd p.d → DistRd p.d) (i11Law p) :=
    (normLGFLaw_spec_holds p.d hd).2.1.1
  have hξ : 0 < p.ξ.1 := p.ξ.2
  obtain ⟨hcpos, hcmp⟩ := S15.profileComparable_of_rescaling_xferA15 (t18pdbc_xferA p hQ) hc
  have hlam : (1 : ℝ) ≤ (64 : ℝ) ^ σ := one_le_zpow₀ (by norm_num) hσ
  obtain ⟨K, hK, hKc⟩ := hcmp ((64 : ℝ) ^ σ) hlam
  have hK1 : 1 ≤ K := by
    have h := hKc 1 1 one_pos one_pos (by nlinarith) (by nlinarith)
    have hc1 := hcpos 1 one_pos
    nlinarith
  obtain ⟨K', hK', hK'v⟩ := Bridges.exists_abs_sphereIncrementVariance_sub_log_le hd Lc
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  set V : ℝ := (σ : ℝ) * Real.log 64 + K' with hVdef
  have hσR : (0 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hV : 0 ≤ V := by positivity
  set M : ℝ := (V + 1) / ζ + 1 with hMdef
  have hM1 : 1 ≤ M := by have : 0 ≤ (V + 1) / ζ := by positivity
                         linarith
  have hM0 : 0 < M := by linarith
  have hVM : V / M ^ 2 ≤ ζ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : M ≤ M ^ 2 := by nlinarith
    have h2 : V + 1 ≤ ζ * M := by
      rw [hMdef, mul_add, mul_div_cancel₀ _ hζ.ne']
      linarith
    nlinarith
  refine ⟨K⁻¹ * Real.exp (-(p.ξ.1 * M)), K * Real.exp (p.ξ.1 * M), by positivity, ?_, ?_⟩
  · have h1 : K⁻¹ ≤ K := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    have h2 : Real.exp (-(p.ξ.1 * M)) ≤ Real.exp (p.ξ.1 * M) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
  intro j w x hxw
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hrdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hrR : r = (64 : ℝ) ^ σ * R := by
    rw [hrdef, hRdef, zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hRr : R ≤ r := by rw [hrR]; nlinarith
  have hcR := hcpos R hR
  have hcr := hcpos r hr
  have hK1' : c R ≤ K * c r := hKc R r hR hr (by rw [hrR]; nlinarith) (by rw [hrR])
  have hK2' : c r ≤ K * c R := hKc r R hr hR (by rw [hrR]) (by rw [hrR]; nlinarith)
  -- the field part
  have hlaw := Bridges.hasLaw_sphereAvg_sub hd hh hR hr x w
  have hvar : (((Bridges.sphereIncrementVariance p.d R r x w).toNNReal : ℝ≥0) : ℝ) ≤ V := by
    have hb := hK'v hR hRr x w hxw
    have hlog : Real.log (r / R) = (σ : ℝ) * Real.log 64 := by
      rw [hrR, mul_div_assoc, div_self hR.ne', mul_one, Real.log_zpow]
    rw [Real.coe_toNNReal']
    refine max_le ?_ hV
    rw [hlog] at hb
    have := (abs_le.1 hb).2
    rw [hVdef]; linarith
  have htail := o1wm_gauss_tail hlaw hM0
  refine (measure_mono fun h hh' => ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right hvar (by positivity)).trans hVM)))
  simp only [mem_ofPred_eq] at hh' ⊢
  by_contra hlt
  push Not at hlt
  apply hh'
  set X : ℝ := sphereAvg (id h) R x - sphereAvg (id h) r w with hX
  have hXM : |X| < M := hlt
  have hratio : i11RawUnit p c R x h / i11RawUnit p c r w h = (c R / c r) * Real.exp (p.ξ.1 * X) := by
    unfold i11RawUnit
    rw [hX, mul_sub, Real.exp_sub]
    simp only [id]
    field_simp
  rw [hratio]
  have hcr1 : K⁻¹ ≤ c R / c r := by
    rw [inv_le_comm₀ hK (div_pos hcR hcr), inv_div, div_le_iff₀ hcR]; exact hK2'
  have hcr2 : c R / c r ≤ K := by rw [div_le_iff₀ hcr]; exact hK1'
  have hX1 := (abs_lt.1 hXM)
  have he1 : Real.exp (-(p.ξ.1 * M)) ≤ Real.exp (p.ξ.1 * X) := Real.exp_le_exp.2 (by nlinarith)
  have he2 : Real.exp (p.ξ.1 * X) ≤ Real.exp (p.ξ.1 * M) := Real.exp_le_exp.2 (by nlinarith)
  exact ⟨mul_le_mul hcr1 he1 (Real.exp_pos _).le (by positivity),
    mul_le_mul hcr2 he2 (Real.exp_pos _).le (by linarith)⟩

/-! ## §3. Deterministic placement -/

section Place

variable {d : ℕ}

theorem o1wm_place_eq (w U e y : Space d) {r t R a : ℝ} (h : r * t = R) :
    t18o1Pt w r (U + t • (a • e + y)) = (w + r • U + (R * a) • e) + R • y := by
  rw [t18o1Pt, ← h]
  simp only [smul_add, smul_smul]
  rw [mul_assoc]
  abel

theorem o1wm_mem_box (U e y : Space d) {t a θ : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (he : cubicalRadius e = 1)
    (hy : cubicalRadius y ≤ 4) (hsmall : t * (a + 4) ≤ 2 * θ) : U + t • (a • e + y) ∈ o1wmBox U (2 * θ) := by
  show cubicalRadius (U + t • (a • e + y) - U) ≤ 2 * θ
  rw [add_sub_cancel_left, o1w_cr_smul, abs_of_nonneg ht]
  have h1 := o1wm_cr_add (a • e) y
  rw [o1w_cr_smul, he, abs_of_nonneg ha, mul_one] at h1
  calc t * cubicalRadius (a • e + y) ≤ t * (a + 4) := mul_le_mul_of_nonneg_left (by linarith) ht
    _ ≤ 2 * θ := hsmall

end Place

/-! ## §4. The named input and the per-shift menu -/

/-- **Lemma 13.30's finite-menu witness at one trial** `(x, R)`, in the trial's unit `s = s_R(x)`: a menu pair
`v ∈ F` (trial points `x + R v±`) and a threshold `a ∈ as` with the strict global lower bound `D(x + R v₋, x + R v₊) >
a s` and a cheap `E`-path inside the trial region `x + R M₀`, internal length `< c₀ a s`. -/
def O1WMTrialWit (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ)))
    (as : Finset ℝ) (M₀ : Set (Space p.d)) (c₀ : ℝ) (x : Space p.d) (R : ℝ) (h : Distribution p.d) : Prop :=
  ∃ v ∈ F, ∃ a ∈ as,
    ENNReal.ofReal (a * i11RawUnit p c R x h) <
      D h (x + R • HigherDimLFPP.ratPt v.1, x + R • HigherDimLFPP.ratPt v.2) ∧
    internalEDist ((E h).toExtMetric.pt '' ((fun y => x + R • y) '' M₀))
        ((E h).toExtMetric.pt (x + R • HigherDimLFPP.ratPt v.1))
        ((E h).toExtMetric.pt (x + R • HigherDimLFPP.ratPt v.2)) <
      ENNReal.ofReal (c₀ * a * i11RawUnit p c R x h)

/-- **Named input: Lemma 13.30's finite-menu witnesses, amplified in trial boxes** (paper 4126–4140 with Lemma
13.30's first assertion, 4249–4266, and the polynomial menus, 4235–4242): from the constants, a finite rational menu
`F` of trial-unit pairs in a region `M₀ ⊆ {ρ ≤ 4}`, finitely many positive thresholds `as` and a ratio `c₀ < c₁`;
then for every box count `m` and failure `η`, a trial count `n` and a spacing `g` such that at every capped level `j`
and every choice of box centres, every box `i` has a trial `k` (centre `cen i + 64^j k g e₀`, radius `64^j`) carrying
a menu witness, outside probability `η`. -/
def O1WitMenuAmpInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ →
      ∃ (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))) (as : Finset ℝ) (M₀ : Set (Space p.d)) (c₀ : ℝ),
        0 < c₀ ∧ c₀ < c₁ ∧ (∀ a ∈ as, 0 < a) ∧ (∀ y ∈ M₀, cubicalRadius y ≤ 4) ∧
        (∀ v ∈ F, HigherDimLFPP.ratPt v.1 ∈ M₀ ∧ HigherDimLFPP.ratPt v.2 ∈ M₀) ∧
        ∀ (m : ℕ) (η : ℝ), 0 < η → ∃ n g : ℕ,
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ cen : Fin m → Space p.d,
            i11Law p {h | ¬ ∀ i, ∃ k : Fin n, O1WMTrialWit p D E c F as M₀ c₀
              (cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * g)) • o1wE0 p) ((64 : ℝ) ^ j) h} ≤
              ENNReal.ofReal η

/-- The rational box centres (`ratPt (o1wmUq N i) = o1wU p N i`). -/
def o1wmUq (p : Parameters) (N : ℕ) (i : Fin N) : Fin p.d → ℚ := fun k =>
  (11 / 8 : ℚ) * (if k = o1wI0 p then 1 else 0) + (((i : ℕ) : ℚ) / (4 * ((N : ℚ) + 1))) *
    (if k = o1wI1 p then 1 else 0)

/-- The rational first unit vector. -/
def o1wmE0q (p : Parameters) : Fin p.d → ℚ := fun k => if k = o1wI0 p then 1 else 0

/-- **The unit menu point** of trial `k` of box `i` for the trial vertex `v`, at shift `σ` and spacing `g`:
`u_i + 64^{-σ}((k g) e₀ + v)`. -/
def o1wmQ (p : Parameters) (N n g : ℕ) (σ : ℤ) (i : Fin N) (k : Fin n) (v : Fin p.d → ℚ) : Fin p.d → ℚ :=
  o1wmUq p N i + (64 : ℚ) ^ (-σ) • ((((k : ℕ) : ℚ) * g) • o1wmE0q p + v)

theorem o1wmQ_ratPt (p : Parameters) (N n g : ℕ) (σ : ℤ) (i : Fin N) (k : Fin n) (v : Fin p.d → ℚ) :
    HigherDimLFPP.ratPt (o1wmQ p N n g σ i k v) =
      o1wU p N i + (64 : ℝ) ^ (-σ) • ((((k : ℕ) : ℝ) * g) • o1wE0 p + HigherDimLFPP.ratPt v) := by
  ext k'
  rw [o1wm_ratPt_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, o1wU_apply,
    o1wm_ratPt_apply]
  simp only [o1wmQ, o1wmUq, o1wmE0q, o1wE0, PiLp.single_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  split_ifs <;> ring

/-- **Lemma 13.30's witnesses in unit finite-menu form, per shift, from the amplified trial witnesses.** -/
theorem o1witMenu_holds (p : Parameters) (H : O1WitMenuAmpInput p) : O1WitMenuSigAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ N ηw hηw
  obtain ⟨F, as, M₀, c₀, hc₀, hc₀₁, has, hM₀, hF, Hamp⟩ :=
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
  obtain ⟨n, g, Hn⟩ := Hamp N (ηw / 2) (half_pos hηw)
  have hd2 : 2 ≤ p.d := s19_two_le_dim p
  set θ : ℝ := 1 / (32 * ((N : ℝ) + 1)) with hθdef
  have hθ : 0 < θ := by positivity
  have hθ16 : 2 * θ ≤ 1 / 16 := by
    rw [hθdef, show 2 * (1 / (32 * ((N : ℝ) + 1))) = 1 / (16 * ((N : ℝ) + 1)) by field_simp; ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  obtain ⟨σn, hσn⟩ := pow_unbounded_of_one_lt (((n : ℝ) * g + 4) / (2 * θ)) (by norm_num : (1 : ℝ) < 64)
  refine ⟨(σn : ℤ), fun σ hσ => ?_⟩
  have hσ0 : (0 : ℤ) ≤ σ := le_trans (Int.natCast_nonneg _) hσ
  set t : ℝ := (64 : ℝ) ^ (-σ) with htdef
  have ht0 : 0 < t := zpow_pos (by norm_num) _
  have htsmall : t * ((n : ℝ) * g + 4) ≤ 2 * θ := by
    have h64 : ((n : ℝ) * g + 4) / (2 * θ) ≤ (64 : ℝ) ^ σ := by
      refine hσn.le.trans ?_
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) hσ
    have hpos : (0 : ℝ) < (64 : ℝ) ^ σ := zpow_pos (by norm_num) _
    have ht' : t * (64 : ℝ) ^ σ = 1 := by
      rw [htdef, ← zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    rw [div_le_iff₀ (by positivity)] at h64
    nlinarith
  -- the unit ratio
  set ζ : ℝ := ηw / (2 * ((N : ℝ) * n + 1)) with hζdef
  have hζ : 0 < ζ := by positivity
  obtain ⟨lo, hi, hlo, hlohi, Htail⟩ :=
    o1wm_unitRatio_tail p hQ hc σ hσ0 (Lc := 2 * Real.sqrt p.d) hζ
  -- the magnitude grid
  set ρ : ℝ := (c₀ + c₁) / (2 * c₀) with hρdef
  have hρ1 : 1 < ρ := by rw [hρdef, one_lt_div (by positivity)]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hc₀ρ : c₀ * ρ = (c₀ + c₁) / 2 := by rw [hρdef]; field_simp
  obtain ⟨G, hG⟩ := pow_unbounded_of_one_lt (hi / lo) hρ1
  -- the patterns and the datum
  let Pat := Fin N → (Fin (G + 1) × {a // a ∈ as})
  let e : Fin (Fintype.card Pat) ≃ Pat := (Fintype.equivFin Pat).symm
  let W : O1N47bWitData p.d N :=
    { K := Fintype.card Pat
      Mreg := fun _ i => o1wmBox (o1wU p N i) (2 * θ)
      a := fun s i => ((e s i).2 : ℝ) * (lo * ρ ^ ((e s i).1 : ℕ))
      L := fun s i => c₀ * ((e s i).2 : ℝ) * (lo * ρ ^ (((e s i).1 : ℕ) + 1))
      c₀ := c₀ * ρ
      menu := Finset.univ.biUnion fun ik : Fin N × Fin n =>
        F.image fun v => (o1wmQ p N n g σ ik.1 ik.2 v.1, o1wmQ p N n g σ ik.1 ik.2 v.2) }
  have hnear : ∀ i, ∀ y ∈ o1wmBox (o1wU p N i) (2 * θ), cubicalRadius (y - o1wU p N i) ≤ 2 * θ :=
    fun _ _ hy => hy
  refine ⟨W, ⟨by positivity, by show c₀ * ρ < c₁; rw [hc₀ρ]; linarith, fun _ i => isCompact_o1wmBox _ _,
    fun s i => mul_pos (has _ (e s i).2.2) (mul_pos hlo (pow_pos hρ0 _)),
    fun s i => le_of_eq (by simp only [W]; rw [pow_succ]; ring), ?_, ?_⟩, fun j hj w => ?_⟩
  · -- the boxes lie in the unit shell
    intro s i y hy
    refine ⟨y, ?_, by simp [t18o1Pt]⟩
    have h2 := o1w_abs_sub_cr y (o1wU p N i)
    rw [o1wU_cr] at h2
    have h3 := abs_le.1 (h2.trans (hnear i y hy))
    constructor <;> linarith [h3.1, h3.2]
  · -- the boxes are disjoint
    intro s i i' hii
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have h1 := hnear i y hy
    have h2 := hnear i' y hy'
    have hsep := o1wU_sep p N hii
    have htri := cubicalRadius_sub_le (o1wU p N i) y (o1wU p N i')
    rw [cubicalRadius_sub_comm (o1wU p N i) y] at htri
    have h4 : 4 * θ < 1 / (4 * ((N : ℝ) + 1)) := by
      rw [hθdef, show 4 * (1 / (32 * ((N : ℝ) + 1))) = 1 / (8 * ((N : ℝ) + 1)) by field_simp; ring]
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    linarith
  -- the scales
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hrdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hrt : r * t = R := by
    rw [hrdef, htdef, hRdef, ← zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0), add_neg_cancel_right]
  set cen : Fin N → Space p.d := fun i => w + r • o1wU p N i with hcendef
  set x : Fin N → Fin n → Space p.d :=
    fun i k => cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * g)) • o1wE0 p with hxdef
  -- the two failure events
  set A : Set (Distribution p.d) := {h | ¬ ∀ i, ∃ k : Fin n, O1WMTrialWit p D E c F as M₀ c₀
    (cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * g)) • o1wE0 p) ((64 : ℝ) ^ j) h} with hAdef
  have hA : i11Law p A ≤ ENNReal.ofReal (ηw / 2) := Hn j hj cen
  set ratio : Fin N → Fin n → Distribution p.d → ℝ := fun i k h =>
    i11RawUnit p c ((64 : ℝ) ^ j) (x i k) h / i11RawUnit p c ((64 : ℝ) ^ (j + σ)) w h with hratiodef
  set B : Set (Distribution p.d) := ⋃ i, ⋃ k, {h | ¬ (lo ≤ ratio i k h ∧ ratio i k h ≤ hi)} with hBdef
  have hxw : ∀ i k, ‖x i k - w‖ ≤ 2 * Real.sqrt p.d * (64 : ℝ) ^ (j + σ) := by
    intro i k
    have hk : ((k : ℕ) : ℝ) * g ≤ (n : ℝ) * g := by
      have : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast k.2.le
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    have heq : x i k - w = r • (o1wU p N i + t • ((((k : ℕ) : ℝ) * g) • o1wE0 p)) := by
      simp only [hxdef, hcendef]
      rw [← hRdef, ← hrt]
      simp only [smul_add, smul_smul, mul_assoc]
      abel
    have hcr : cubicalRadius (x i k - w) ≤ 2 * r := by
      rw [heq, o1w_cr_smul, abs_of_pos hr]
      have h1 := o1wm_cr_add (o1wU p N i) (t • ((((k : ℕ) : ℝ) * g) • o1wE0 p))
      rw [o1wU_cr, o1w_cr_smul, abs_of_pos ht0, o1w_cr_smul, o1w_cr_e0,
        abs_of_nonneg (by positivity), mul_one] at h1
      have h2 : t * (((k : ℕ) : ℝ) * g) ≤ 2 * θ := by
        have : t * (((k : ℕ) : ℝ) * g) ≤ t * ((n : ℝ) * g + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) ht0.le
        linarith
      nlinarith
    calc ‖x i k - w‖ ≤ Real.sqrt p.d * cubicalRadius (x i k - w) := norm_le_sqrt_mul_cubicalRadius _
      _ ≤ Real.sqrt p.d * (2 * r) := mul_le_mul_of_nonneg_left hcr (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt p.d * (64 : ℝ) ^ (j + σ) := by rw [hrdef]; ring
  have hB : i11Law p B ≤ ENNReal.ofReal (ηw / 2) := by
    calc i11Law p B ≤ ∑ i : Fin N, ∑ k : Fin n, i11Law p {h | ¬ (lo ≤ ratio i k h ∧ ratio i k h ≤ hi)} :=
          (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _i : Fin N, ∑ _k : Fin n, ENNReal.ofReal ζ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Htail j w (x i k) (hxw i k)
      _ = ENNReal.ofReal ((N : ℝ) * n * ζ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_assoc]
      _ ≤ ENNReal.ofReal (ηw / 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hζdef]
          rw [show (N : ℝ) * n * (ηw / (2 * ((N : ℝ) * n + 1))) =
            ηw / 2 * ((N : ℝ) * n / ((N : ℝ) * n + 1)) by field_simp]
          have : (N : ℝ) * n / ((N : ℝ) * n + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
  -- on the complement of both, the marks
  have hgood : ∀ h, h ∉ A → h ∉ B →
      O1N47bMarks W (o1wmA p D c ((64 : ℝ) ^ (j + σ)) w h) (o1wmA p E c ((64 : ℝ) ^ (j + σ)) w h) := by
    intro h hhA hhB
    have hall : ∀ i, ∃ k : Fin n, O1WMTrialWit p D E c F as M₀ c₀ (x i k) R h := by
      by_contra hno
      exact hhA hno
    choose k hk using hall
    choose v hv a ha hlow hpath using hk
    have hrat : ∀ i, lo ≤ ratio i (k i) h ∧ ratio i (k i) h ≤ hi := by
      intro i
      by_contra hno
      exact hhB (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k i, hno⟩⟩)
    -- the grid index
    have hgrid : ∀ i, ∃ m : ℕ, m ≤ G ∧ lo * ρ ^ m ≤ ratio i (k i) h ∧ ratio i (k i) h < lo * ρ ^ (m + 1) := by
      intro i
      have h1 : 1 ≤ ratio i (k i) h / lo := by rw [le_div_iff₀ hlo, one_mul]; exact (hrat i).1
      obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near h1 hρ1
      refine ⟨m, ?_, by rw [← le_div_iff₀' hlo]; exact hm1, by rw [← div_lt_iff₀' hlo]; exact hm2⟩
      have h2 : ρ ^ m < ρ ^ G := by
        refine lt_of_le_of_lt hm1 (lt_of_le_of_lt ?_ hG)
        exact div_le_div_of_nonneg_right (hrat i).2 hlo.le
      exact ((pow_lt_pow_iff_right₀ hρ1).1 h2).le
    choose m hmG hm1 hm2 using hgrid
    set pat : Pat := fun i => (⟨m i, Nat.lt_succ_of_le (hmG i)⟩, ⟨a i, ha i⟩) with hpatdef
    refine ⟨e.symm pat, fun i => ?_⟩
    have hes : e (e.symm pat) = pat := e.apply_symm_apply pat
    -- the unit and the placement
    set u : ℝ := i11RawUnit p c r w h with hudef
    have hu : 0 < u := by
      rw [hudef]; unfold i11RawUnit; exact mul_pos (hc r hr).1 (Real.exp_pos _)
    have hpos : o1cfgPos u = u := o1cfgPos_of_pos hu
    set s : ℝ := i11RawUnit p c R (x i (k i)) h with hsdef
    have hratio : ratio i (k i) h = s / u := rfl
    have hφ : ⇑(o1cfgAff w r) = t18o1Pt w r := o1cfgAff_coe w hr.ne'
    have hplace : ∀ y : Space p.d, t18o1Pt w r (o1wU p N i + t • ((((k i : ℕ) : ℝ) * g) • o1wE0 p + y)) =
        x i (k i) + R • y := fun y => o1wm_place_eq w _ _ y hrt
    have hbox : ∀ y ∈ M₀, o1wU p N i + t • ((((k i : ℕ) : ℝ) * g) • o1wE0 p + y) ∈
        o1wmBox (o1wU p N i) (2 * θ) := by
      intro y hy
      refine o1wm_mem_box _ _ _ ht0.le (by positivity) (o1w_cr_e0 p) (hM₀ y hy) ?_
      have : ((k i : ℕ) : ℝ) * g ≤ (n : ℝ) * g :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (k i).2.le) (Nat.cast_nonneg _)
      have h2 : t * (((k i : ℕ) : ℝ) * g + 4) ≤ t * ((n : ℝ) * g + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) ht0.le
      linarith
    set qm := o1wmQ p N n g σ i (k i) (v i).1 with hqmdef
    set qp := o1wmQ p N n g σ i (k i) (v i).2 with hqpdef
    have hqm : HigherDimLFPP.ratPt qm = o1wU p N i + t • ((((k i : ℕ) : ℝ) * g) • o1wE0 p +
        HigherDimLFPP.ratPt (v i).1) := o1wmQ_ratPt p N n g σ i (k i) (v i).1
    have hqp : HigherDimLFPP.ratPt qp = o1wU p N i + t • ((((k i : ℕ) : ℝ) * g) • o1wE0 p +
        HigherDimLFPP.ratPt (v i).2) := o1wmQ_ratPt p N n g σ i (k i) (v i).2
    have hpm : t18o1Pt w r (HigherDimLFPP.ratPt qm) = x i (k i) + R • HigherDimLFPP.ratPt (v i).1 := by
      rw [hqm, hplace]
    have hpp : t18o1Pt w r (HigherDimLFPP.ratPt qp) = x i (k i) + R • HigherDimLFPP.ratPt (v i).2 := by
      rw [hqp, hplace]
    have hWa : W.a (e.symm pat) i = a i * (lo * ρ ^ m i) := by
      show ((e (e.symm pat) i).2 : ℝ) * (lo * ρ ^ ((e (e.symm pat) i).1 : ℕ)) = _
      simp only [Equiv.apply_symm_apply, hpatdef]
    have hWL : W.L (e.symm pat) i = c₀ * a i * (lo * ρ ^ (m i + 1)) := by
      show c₀ * ((e (e.symm pat) i).2 : ℝ) * (lo * ρ ^ (((e (e.symm pat) i).1 : ℕ) + 1)) = _
      simp only [Equiv.apply_symm_apply, hpatdef]
    refine ⟨⟨qm, qp, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show HigherDimLFPP.ratPt qm ∈ o1wmBox (o1wU p N i) (2 * θ)
      rw [hqm]; exact hbox _ (hF _ (hv i)).1
    · show HigherDimLFPP.ratPt qp ∈ o1wmBox (o1wU p N i) (2 * θ)
      rw [hqp]; exact hbox _ (hF _ (hv i)).2
    · -- the cheap path, pulled back
      show internalEDist ((o1wmA p E c r w h).toExtMetric.pt '' o1wmBox (o1wU p N i) (2 * θ))
        ((o1wmA p E c r w h).toExtMetric.pt (HigherDimLFPP.ratPt qm))
        ((o1wmA p E c r w h).toExtMetric.pt (HigherDimLFPP.ratPt qp)) <
          ENNReal.ofReal (W.L (e.symm pat) i)
      rw [hWL]
      have hpull := o1wm_pull_internal (E h) (o1cfgAff w r) (o1cfgPos_pos u)
        (o1wmBox (o1wU p N i) (2 * θ)) (HigherDimLFPP.ratPt qm) (HigherDimLFPP.ratPt qp)
      rw [hφ, hpm, hpp] at hpull
      have hsub : (E h).toExtMetric.pt '' ((fun y => x i (k i) + R • y) '' M₀) ⊆
          (E h).toExtMetric.pt '' (t18o1Pt w r '' o1wmBox (o1wU p N i) (2 * θ)) := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, hbox y hy, hplace y⟩, rfl⟩
      have hle := internalEDist_anti hsub ((E h).toExtMetric.pt (x i (k i) + R • HigherDimLFPP.ratPt (v i).1))
        ((E h).toExtMetric.pt (x i (k i) + R • HigherDimLFPP.ratPt (v i).2))
      have hlt := lt_of_le_of_lt hle (hpath i)
      rw [hpull] at hlt
      have hI := o1wm_div_lt (o1cfgPos_pos u) hlt
      refine lt_of_lt_of_le hI (ENNReal.ofReal_le_ofReal ?_)
      rw [hpos]
      have hai : 0 < a i := has _ (ha i)
      have : s / u ≤ lo * ρ ^ (m i + 1) := by rw [← hratio]; exact (hm2 i).le
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · -- the lower bound
      show ENNReal.ofReal (W.a (e.symm pat) i) <
        (o1wmA p D c r w h) (HigherDimLFPP.ratPt qm, HigherDimLFPP.ratPt qp)
      rw [hWa]
      have hA' : (o1wmA p D c r w h) (HigherDimLFPP.ratPt qm, HigherDimLFPP.ratPt qp) =
          ENNReal.ofReal (o1cfgPos u)⁻¹ * D h (t18o1Pt w r (HigherDimLFPP.ratPt qm),
            t18o1Pt w r (HigherDimLFPP.ratPt qp)) := by
        rw [← hφ]; rfl
      rw [hA', hpos, hpm, hpp]
      have hai : 0 < a i := has _ (ha i)
      have h1 : a i * (lo * ρ ^ m i) ≤ u⁻¹ * (a i * s) := by
        have : lo * ρ ^ m i ≤ s / u := by rw [← hratio]; exact hm1 i
        calc a i * (lo * ρ ^ m i) ≤ a i * (s / u) := mul_le_mul_of_nonneg_left this hai.le
          _ = u⁻¹ * (a i * s) := by ring
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h1) ?_
      rw [ENNReal.ofReal_mul (inv_pos.2 hu).le]
      exact o1wm_mul_lt (inv_pos.2 hu) (hlow i)
    · -- the menu
      show (qm, qp) ∈ W.menu
      simp only [W, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨(i, k i), v i, hv i, rfl⟩
  calc i11Law p {h | ¬ O1N47bMarks W (o1wmA p D c ((64 : ℝ) ^ (j + σ)) w h)
        (o1wmA p E c ((64 : ℝ) ^ (j + σ)) w h)}
      ≤ i11Law p (A ∪ B) := by
        refine measure_mono fun h hh => ?_
        by_contra hno
        simp only [mem_union, not_or] at hno
        exact hh (hgood h hno.1 hno.2)
    _ ≤ i11Law p A + i11Law p B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ηw / 2) + ENNReal.ofReal (ηw / 2) := add_le_add hA hB
    _ = ENNReal.ofReal ηw := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.o1wm_pull_internal
#print axioms PositiveQMetric.o1wm_gauss_tail
#print axioms PositiveQMetric.o1wm_unitRatio_tail
#print axioms PositiveQMetric.o1wmQ_ratPt
#print axioms PositiveQMetric.o1witMenu_holds
