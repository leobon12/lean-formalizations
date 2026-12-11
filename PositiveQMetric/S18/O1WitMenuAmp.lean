import PositiveQMetric.S18.O1WitMenuLoc

/-!
# O1-Geo, round 9 (part 4): Lemma 13.30's local finite-menu test, amplified in trial boxes

`o1witMenu_locAmp_of_trial : O1WitMenuTrialInput p → O1WitMenuLocAmpInput p`. The remaining input is Lemma 13.30
at ONE trial in the project's existing vocabulary `T18TALemma1330On` (T18-TA): the reverse capped event at every
trial `(x, 64^j)` of a capped level is covered by the strict local finite-menu test `o1wmLocEv … 0` and two
failures of probability `≤ pRev/8` (paper 4275–4356: the quantile failure (13.23) and the menu failure). From it:

* **the local test with reserve `t`** (`o1wmLocEv … t`): endpoint and exit tests of the capped constraint's
  constrained speed infimum of `D` above `e^{-t}·(threshold)·s`, the upper `E`-path test in the trial region below
  `e^t c₀ a s` (Lemma A.2's `constrainedSpeedInf`, i.e. internal distances);
* **its transfer under Weyl scaling** (`o1wm_ev_step`, `o1wm_sandwich`): a coarse field of oscillation `≤ δ` moves
  every internal distance and the unit by factors in `[e^{-ξδ'}, e^{ξδ'}]`, costing reserve `2ξδ`;
* **universal measurability and locality** (`o1wm_uMeasurable_locEv`, `o1wm_locEv_congr`);
* **the fine transfer** (`o1wm_fineTransfer : T18TAFineTransferOn … (· 0) (· τ)`, as `o1w_mid_fineTransfer`);
* **the amplification** on explicit rational trial placements `cen i + 64^j (k g) e₀` (`o1wm_outer_trials`, as
  `o1w_mid_outer_trials`: white-noise split, independence of fine blocks, `marks_in_all_boxes`);
* **the passage to `O1WMLocWit`** with the relaxed constants `(e^{-τ} as, e^{-τ} β, e^{2τ} c₀)`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The local test with a reserve -/

/-- Lemma A.2's constrained speed infimum of an extended metric (the internal distance, `e24_csi_eq_internal`,
`csi_eq_internalEDist`). -/
abbrev o1wmCsi {d : ℕ} (M : ExtMetric (Space d)) (K : Set (Space d)) (u v : Space d) : ℝ≥0∞ :=
  Appendix.constrainedSpeedInf (fun a b => M (a, b)) K u v

/-- **Lemma 13.30's local test at the trial `(x, R)` with reserve `t`**: a menu pair `v ∈ F` and a threshold
`a ∈ as` with the endpoint test `D[K](q₋, q₊) > e^{-t} a s`, the exit test `D[K](q₋, y) ≥ e^{-t} β s` on the exit
set, and the upper path test `E[x + R M₀](q₋, q₊) < e^t c₀ a s` (`q± = x + R·v±`, `K = cappedConstraint x R`,
`s = s_R(x)`). -/
def o1wmLocEv (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ)))
    (as : Finset ℝ) (β : ℝ) (M₀ : Set (Space p.d)) (c₀ : ℝ) (x : Space p.d) (R t : ℝ) :
    Set (Distribution p.d) :=
  {φ | ∃ v ∈ F, ∃ a ∈ as,
    ENNReal.ofReal (Real.exp (-t) * (a * i11RawUnit p c R x φ)) <
      o1wmCsi (D φ).toExtMetric (cappedConstraint x R) (x + R • HigherDimLFPP.ratPt v.1)
        (x + R • HigherDimLFPP.ratPt v.2) ∧
    (∀ y ∈ o1wExit x R, ENNReal.ofReal (Real.exp (-t) * (β * i11RawUnit p c R x φ)) ≤
      o1wmCsi (D φ).toExtMetric (cappedConstraint x R) (x + R • HigherDimLFPP.ratPt v.1) y) ∧
    o1wmCsi (E φ).toExtMetric ((fun y => x + R • y) '' M₀) (x + R • HigherDimLFPP.ratPt v.1)
        (x + R • HigherDimLFPP.ratPt v.2) <
      ENNReal.ofReal (Real.exp t * (c₀ * a * i11RawUnit p c R x φ))}

/-- **The data of Lemma 13.30's finite menu**: the ratio `c₀ < c₁`, positive thresholds below the exit threshold
`β`, a compact trial region `M₀` in the unit buffer `{1/2 < |·| < 3}` containing the menu points. -/
structure O1WMData {d : ℕ} (c₁ : ℝ) (F : Finset ((Fin d → ℚ) × (Fin d → ℚ))) (as : Finset ℝ) (β : ℝ)
    (M₀ : Set (Space d)) (c₀ : ℝ) : Prop where
  c₀_pos : 0 < c₀
  c₀_lt : c₀ < c₁
  as_pos : ∀ a ∈ as, 0 < a
  β_pos : 0 < β
  as_lt : ∀ a ∈ as, a < β
  M₀_cpt : IsCompact M₀
  M₀_buf : ∀ y ∈ M₀, 1 / 2 < cubicalRadius y ∧ cubicalRadius y < 3
  F_mem : ∀ v ∈ F, HigherDimLFPP.ratPt v.1 ∈ M₀ ∧ HigherDimLFPP.ratPt v.2 ∈ M₀

section Geo

variable {d : ℕ}

/-- The placed trial region lies in the buffer of the trial. -/
theorem o1wm_region_buf {M₀ : Set (Space d)} (hM : ∀ y ∈ M₀, 1 / 2 < cubicalRadius y ∧ cubicalRadius y < 3)
    (x : Space d) {R : ℝ} (hR : 0 < R) : (fun y => x + R • y) '' M₀ ⊆ o1wBuf x R := by
  rintro _ ⟨y, hy, rfl⟩
  exact o1wm_buf_place x hR (hM y hy)

/-- The buffer lies in the capped constraint. -/
theorem o1wm_buf_cap (x : Space d) {R : ℝ} (hR : 0 < R) : o1wBuf x R ⊆ cappedConstraint x R :=
  subset_closure.trans (o1w_closure_buf x hR)

theorem o1wm_isCompact_region {M₀ : Set (Space d)} (hM : IsCompact M₀) (x : Space d) (R : ℝ) :
    IsCompact ((fun y => x + R • y) '' M₀) :=
  hM.image (continuous_const.add (continuous_const_smul R))

end Geo

/-- The exit set is closed (compactness for every radius). -/
theorem o1w_exit_compact' {d : ℕ} (x : Space d) (R : ℝ) : IsClosed (o1wExit x R) :=
  (isClosed_eq (s18_continuous_cubicalRadius_sub x) continuous_const).union
    (isClosed_eq (s18_continuous_cubicalRadius_sub x) continuous_const)

/-! ## §2. The deterministic transfer of the test -/

theorem o1wm_ofReal_lt_mul {X : ℝ≥0∞} {k Y : ℝ} (hk : 0 < k) (h : X < ENNReal.ofReal Y) :
    ENNReal.ofReal k * X < ENNReal.ofReal (k * Y) := by
  rw [ENNReal.ofReal_mul hk.le]
  have h0 : ENNReal.ofReal k ≠ 0 := by simpa using hk
  rw [mul_comm (ENNReal.ofReal k) X, mul_comm (ENNReal.ofReal k)]
  exact ENNReal.mul_lt_mul_left h0 ENNReal.ofReal_ne_top h

theorem o1wm_lt_ofReal_mul {X : ℝ≥0∞} {k Y : ℝ} (hk : 0 < k) (h : ENNReal.ofReal Y < X) :
    ENNReal.ofReal (k * Y) < ENNReal.ofReal k * X := by
  rw [ENNReal.ofReal_mul hk.le]
  have h0 : ENNReal.ofReal k ≠ 0 := by simpa using hk
  rw [mul_comm (ENNReal.ofReal k) (ENNReal.ofReal Y), mul_comm (ENNReal.ofReal k)]
  exact ENNReal.mul_lt_mul_left h0 ENNReal.ofReal_ne_top h

/-- **One step of the transfer**: if the `D`-distances grow by at least `e^α`, the `E`-distances by at most
`e^{βw}`, and the unit moves by `e^γ` with `γ - Δ ≤ α` and `βw ≤ γ + Δ`, the test with reserve `t` passes to the
test with reserve `t + Δ` (positive thresholds, positive unit). -/
theorem o1wm_test_step {d : ℕ} {A A' B B' : ℝ≥0∞} {Ex : Set (Space d)} {fA fA' : Space d → ℝ≥0∞}
    {a β c₀ s s' t Δ α βw γ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hc₀ : 0 < c₀) (hs : 0 < s)
    (hA : ENNReal.ofReal (Real.exp α) * A ≤ A') (hAy : ∀ y ∈ Ex, ENNReal.ofReal (Real.exp α) * fA y ≤ fA' y)
    (hB : B' ≤ ENNReal.ofReal (Real.exp βw) * B) (hs' : s' = s * Real.exp γ) (hlo : γ - Δ ≤ α)
    (hhi : βw ≤ γ + Δ)
    (h1 : ENNReal.ofReal (Real.exp (-t) * (a * s)) < A)
    (h2 : ∀ y ∈ Ex, ENNReal.ofReal (Real.exp (-t) * (β * s)) ≤ fA y)
    (h3 : B < ENNReal.ofReal (Real.exp t * (c₀ * a * s))) :
    ENNReal.ofReal (Real.exp (-(t + Δ)) * (a * s')) < A' ∧
    (∀ y ∈ Ex, ENNReal.ofReal (Real.exp (-(t + Δ)) * (β * s')) ≤ fA' y) ∧
    B' < ENNReal.ofReal (Real.exp (t + Δ) * (c₀ * a * s')) := by
  have hkey : Real.exp (-(t + Δ)) * Real.exp γ ≤ Real.exp α * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hkey2 : Real.exp βw * Real.exp t ≤ Real.exp (t + Δ) * Real.exp γ := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  refine ⟨?_, fun y hy => ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ ((o1wm_lt_ofReal_mul (Real.exp_pos α) h1).trans_le hA)
    rw [hs']
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 < a * s := mul_pos ha hs
    nlinarith
  · refine le_trans ?_ ((mul_le_mul_right (h2 y hy) _).trans (hAy y hy))
    rw [← ENNReal.ofReal_mul (Real.exp_pos α).le, hs']
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 < β * s := mul_pos hβ hs
    nlinarith
  · refine lt_of_le_of_lt hB (lt_of_lt_of_le (o1wm_ofReal_lt_mul (Real.exp_pos βw) h3) ?_)
    rw [hs']
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 < c₀ * a * s := by positivity
    nlinarith

/-- Weyl scaling of the constrained speed infimum at two points of `K`. -/
theorem o1wm_weyl_csi {d : ℕ} (M N : LSCMetric (Space d)) (hval : Continuous M.toExtMetric.val) (ξ : ℝ)
    (f : C(Space d, ℝ))
    (heq : ∀ x y, N (x, y) = M.toExtMetric.weightedDistOn (fun z => Real.exp (ξ * f z)) univ (x, y))
    (K : Set (Space d)) {lo hi : ℝ} (hlo : ∀ z ∈ K, lo ≤ ξ * f z) (hhi : ∀ z ∈ K, ξ * f z ≤ hi)
    {u v : Space d} (hu : u ∈ K) (hv : v ∈ K) :
    ENNReal.ofReal (Real.exp lo) * o1wmCsi M.toExtMetric K u v ≤ o1wmCsi N.toExtMetric K u v ∧
      o1wmCsi N.toExtMetric K u v ≤ ENNReal.ofReal (Real.exp hi) * o1wmCsi M.toExtMetric K u v := by
  have h := t18d1r4_weyl_internal M N hval ξ f heq K hlo hhi ⟨u, hu⟩ ⟨v, hv⟩
  have e1 := e24_csi_eq_internal M.toExtMetric K ⟨u, hu⟩ ⟨v, hv⟩
  have e2 := e24_csi_eq_internal N.toExtMetric K ⟨u, hu⟩ ⟨v, hv⟩
  simp only at e1 e2
  rw [← e1, ← e2] at h
  exact h

/-! ## §3. The deterministic sandwich (as `o1w_mid_sandwich`) -/

theorem o1wm_sandwich (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    {c₁ : ℝ} {F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))} {as : Finset ℝ} {β : ℝ} {M₀ : Set (Space p.d)}
    {c₀ : ℝ} (hdat : O1WMData c₁ F as β M₀ c₀) {x : Space p.d}
    {R ρ' δ : ℝ} (hR : 0 < R) (hρ' : 0 < ρ') (hcap : cappedConstraint x R ⊆ Metric.ball x ρ')
    (hsph : Metric.sphere x |R| ⊆ Metric.ball x ρ') (φ : Distribution p.d)
    (g₀ : C(Space p.d, ℝ)) (hG : T18D1R4PairGood p D E R x (t18taNorm (φ + ofCont g₀)))
    (hosc : ∀ y ∈ Metric.ball x ρ', ∀ z ∈ Metric.ball x ρ', |g₀ y - g₀ z| ≤ δ) (t : ℝ) :
    (t18taNorm (φ + ofCont g₀) ∈ o1wmLocEv p D E c F as β M₀ c₀ x R t →
      φ ∈ o1wmLocEv p D E c F as β M₀ c₀ x R (t + 2 * (p.ξ.1 * δ))) ∧
    (φ ∈ o1wmLocEv p D E c F as β M₀ c₀ x R t →
      t18taNorm (φ + ofCont g₀) ∈ o1wmLocEv p D E c F as β M₀ c₀ x R (t + 2 * (p.ξ.1 * δ))) := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  set X := t18taNorm (φ + ofCont g₀) with hX
  set C := sphereAvg (φ + ofCont g₀) 1 0 with hC
  set f : C(Space p.d, ℝ) := ContinuousMap.const (Space p.d) C - g₀ with hf
  have hφ : addFun X f = φ := t18d1r4_fine_eq φ g₀
  have hfz : ∀ z, f z = C - g₀ z := fun z => rfl
  set m := g₀ x with hm
  have hxb : x ∈ Metric.ball x ρ' := Metric.mem_ball_self hρ'
  have hgb : ∀ z ∈ Metric.ball x ρ', m - δ ≤ g₀ z ∧ g₀ z ≤ m + δ := by
    intro z hz
    have := hosc z hz x hxb
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  set lo := p.ξ.1 * (C - m - δ) with hlo
  set hi := p.ξ.1 * (C - m + δ) with hhi
  have hlo' : ∀ z ∈ cappedConstraint x R, lo ≤ p.ξ.1 * f z := by
    intro z hz
    rw [hfz]
    exact mul_le_mul_of_nonneg_left (by linarith [(hgb z (hcap hz)).2]) hξ
  have hhi' : ∀ z ∈ cappedConstraint x R, p.ξ.1 * f z ≤ hi := by
    intro z hz
    rw [hfz]
    exact mul_le_mul_of_nonneg_left (by linarith [(hgb z (hcap hz)).1]) hξ
  have heqD : ∀ u v, D φ (u, v) =
      (D X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v) := by
    intro u v
    have := hG.weylD f u v
    rwa [hφ] at this
  have heqE : ∀ u v, E φ (u, v) =
      (E X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v) := by
    intro u v
    have := hG.weylE f u v
    rwa [hφ] at this
  -- the regions
  set S : Set (Space p.d) := (fun y => x + R • y) '' M₀ with hS
  have hSK : S ⊆ cappedConstraint x R := (o1wm_region_buf hdat.M₀_buf x hR).trans (o1wm_buf_cap x hR)
  have hqS : ∀ v ∈ F, x + R • HigherDimLFPP.ratPt v.1 ∈ S ∧ x + R • HigherDimLFPP.ratPt v.2 ∈ S :=
    fun v hv => ⟨⟨_, (hdat.F_mem v hv).1, rfl⟩, ⟨_, (hdat.F_mem v hv).2, rfl⟩⟩
  have hWD : ∀ {u w : Space p.d}, u ∈ cappedConstraint x R → w ∈ cappedConstraint x R →
      ENNReal.ofReal (Real.exp lo) * o1wmCsi (D X).toExtMetric (cappedConstraint x R) u w ≤
        o1wmCsi (D φ).toExtMetric (cappedConstraint x R) u w ∧
      o1wmCsi (D φ).toExtMetric (cappedConstraint x R) u w ≤
        ENNReal.ofReal (Real.exp hi) * o1wmCsi (D X).toExtMetric (cappedConstraint x R) u w :=
    fun hu hw => o1wm_weyl_csi (D X) (D φ) hG.valD p.ξ.1 f heqD _ hlo' hhi' hu hw
  have hWE : ∀ {u w : Space p.d}, u ∈ S → w ∈ S →
      ENNReal.ofReal (Real.exp lo) * o1wmCsi (E X).toExtMetric S u w ≤ o1wmCsi (E φ).toExtMetric S u w ∧
      o1wmCsi (E φ).toExtMetric S u w ≤ ENNReal.ofReal (Real.exp hi) * o1wmCsi (E X).toExtMetric S u w :=
    fun hu hw => o1wm_weyl_csi (E X) (E φ) hG.valE p.ξ.1 f heqE S (fun z hz => hlo' z (hSK hz))
      (fun z hz => hhi' z (hSK hz)) hu hw
  -- the unit
  set ι := ∫ u, f (x + R • u) ∂(unitSphereProb p.d) with hι
  have hιb := t18d1r4_sphere_integral_bounds hd f x R (lo := C - m - δ) (hi := C - m + δ)
    (fun y hy => by rw [hfz]; linarith [(hgb y (hsph hy)).2])
    (fun y hy => by rw [hfz]; linarith [(hgb y (hsph hy)).1])
  have hunit : i11RawUnit p c R x φ = i11RawUnit p c R x X * Real.exp (p.ξ.1 * ι) := by
    rw [← t18d1r4_unit_rel p c R x hG.conv f, hφ]
  have hunit' : i11RawUnit p c R x X = i11RawUnit p c R x φ * Real.exp (-(p.ξ.1 * ι)) := by
    rw [hunit, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hι1 : p.ξ.1 * ι ≤ p.ξ.1 * (C - m + δ) := mul_le_mul_of_nonneg_left hιb.2 hξ
  have hι2 : p.ξ.1 * (C - m - δ) ≤ p.ξ.1 * ι := mul_le_mul_of_nonneg_left hιb.1 hξ
  have e1 : p.ξ.1 * (C - m + δ) = p.ξ.1 * (C - m - δ) + 2 * (p.ξ.1 * δ) := by ring
  have hsX : 0 < i11RawUnit p c R x X := i11RawUnit_pos p hc R x X hR
  have hsφ : 0 < i11RawUnit p c R x φ := i11RawUnit_pos p hc R x φ hR
  have hExK : o1wExit x R ⊆ cappedConstraint x R := o1wm_exit_sub x hR
  constructor
  · rintro ⟨v, hv, a, ha, h1, h2, h3⟩
    obtain ⟨hq1, hq2⟩ := hqS v hv
    obtain ⟨r1, r2, r3⟩ := o1wm_test_step (Ex := o1wExit x R) (hdat.as_pos a ha) hdat.β_pos hdat.c₀_pos hsX
      (hWD (hSK hq1) (hSK hq2)).1 (fun y hy => (hWD (hSK hq1) (hExK hy)).1) (hWE hq1 hq2).2 hunit
      (γ := p.ξ.1 * ι) (Δ := 2 * (p.ξ.1 * δ)) (by linarith) (by linarith) h1 h2 h3
    exact ⟨v, hv, a, ha, r1, r2, r3⟩
  · rintro ⟨v, hv, a, ha, h1, h2, h3⟩
    obtain ⟨hq1, hq2⟩ := hqS v hv
    obtain ⟨r1, r2, r3⟩ := o1wm_test_step (Ex := o1wExit x R) (hdat.as_pos a ha) hdat.β_pos hdat.c₀_pos hsφ
      (t18d1r4_exp_neg_mul_le (hWD (hSK hq1) (hSK hq2)).2)
      (fun y hy => t18d1r4_exp_neg_mul_le (hWD (hSK hq1) (hExK hy)).2)
      (t18d1r4_le_exp_neg_mul (hWE hq1 hq2).1) hunit'
      (γ := -(p.ξ.1 * ι)) (Δ := 2 * (p.ξ.1 * δ)) (by linarith) (by linarith) h1 h2 h3
    exact ⟨v, hv, a, ha, r1, r2, r3⟩

/-! ## §4. Measurability and locality of the local test -/

theorem o1wm_measurable_unit (p : Parameters) (c : ℝ → ℝ) (R : ℝ) (x : Space p.d) :
    Measurable fun φ : Distribution p.d => i11RawUnit p c R x φ := by
  unfold i11RawUnit
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_sphereAvg_left R x)))

theorem o1wm_measurable_csi (p : Parameters) {D : Rule p} (hD : BorelRule D) {K : Set (Space p.d)}
    (hK : IsCompact K) :
    Measurable fun q : Distribution p.d × (Space p.d × Space p.d) =>
      Appendix.constrainedSpeedInf (fun u v => (D q.1).toExtMetric (u, v)) K q.2.1 q.2.2 := by
  have hc : Measurable (fun q : Distribution p.d × (Space p.d × Space p.d) =>
      ((D q.1, q.2) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) :=
    ((s18_measurable_rule hD).comp measurable_fst).prodMk measurable_snd
  have h2 := (t18d1r4_measurable_csi (d := p.d) hK).comp hc
  exact h2

theorem o1wm_measurable_csi_pt (p : Parameters) {D : Rule p} (hD : BorelRule D) {K : Set (Space p.d)}
    (hK : IsCompact K) (u w : Space p.d) :
    Measurable fun φ : Distribution p.d =>
      Appendix.constrainedSpeedInf (fun a b => (D φ).toExtMetric (a, b)) K u w := by
  have hc : Measurable (fun φ : Distribution p.d =>
      ((D φ, (u, w)) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) :=
    (s18_measurable_rule hD).prodMk measurable_const
  have h2 := (t18d1r4_measurable_csi (d := p.d) hK).comp hc
  exact h2

theorem o1wm_measurable_csi_snd (p : Parameters) {D : Rule p} (hD : BorelRule D) {K : Set (Space p.d)}
    (hK : IsCompact K) (u : Space p.d) :
    Measurable fun q : Distribution p.d × Space p.d =>
      Appendix.constrainedSpeedInf (fun a b => (D q.1).toExtMetric (a, b)) K u q.2 := by
  have hc : Measurable (fun q : Distribution p.d × Space p.d =>
      ((D q.1, (u, q.2)) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) :=
    ((s18_measurable_rule hD).comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have h2 := (t18d1r4_measurable_csi (d := p.d) hK).comp hc
  exact h2

/-- **The local test is universally measurable**: a finite union of intersections of two Borel sets (the
endpoint and path tests at fixed points) and a co-projection (the exit test, `UMeasurableSet.setOf_forall`). -/
theorem o1wm_uMeasurable_locEv (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    (c : ℝ → ℝ) (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))) (as : Finset ℝ) (β : ℝ) {M₀ : Set (Space p.d)}
    (hM₀ : IsCompact M₀) (c₀ : ℝ) (x : Space p.d) (R t : ℝ) :
    LQGMetric.UMeasurableSet (o1wmLocEv p D E c F as β M₀ c₀ x R t) := by
  have hK : IsCompact (cappedConstraint x R) := isCompact_cappedConstraint x R
  have hS : IsCompact ((fun y => x + R • y) '' M₀) := o1wm_isCompact_region hM₀ x R
  have hu := o1wm_measurable_unit p c R x
  have hcD : ∀ u w : Space p.d, Measurable fun φ : Distribution p.d =>
      Appendix.constrainedSpeedInf (fun a b => (D φ).toExtMetric (a, b)) (cappedConstraint x R) u w :=
    fun u w => o1wm_measurable_csi_pt p hD hK u w
  have hcE : ∀ u w : Space p.d, Measurable fun φ : Distribution p.d =>
      Appendix.constrainedSpeedInf (fun a b => (E φ).toExtMetric (a, b)) ((fun y => x + R • y) '' M₀) u w :=
    fun u w => o1wm_measurable_csi_pt p hE hS u w
  let A : (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℝ → Set (Distribution p.d) := fun v a =>
    {φ | ENNReal.ofReal (Real.exp (-t) * (a * i11RawUnit p c R x φ)) <
      Appendix.constrainedSpeedInf (fun a b => (D φ).toExtMetric (a, b)) (cappedConstraint x R)
        (x + R • HigherDimLFPP.ratPt v.1) (x + R • HigherDimLFPP.ratPt v.2)}
  let B : (Fin p.d → ℚ) × (Fin p.d → ℚ) → Set (Distribution p.d) := fun v =>
    {φ | ∀ y ∈ o1wExit x R, ENNReal.ofReal (Real.exp (-t) * (β * i11RawUnit p c R x φ)) ≤
      Appendix.constrainedSpeedInf (fun a b => (D φ).toExtMetric (a, b)) (cappedConstraint x R)
        (x + R • HigherDimLFPP.ratPt v.1) y}
  let Cs : (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℝ → Set (Distribution p.d) := fun v a =>
    {φ | Appendix.constrainedSpeedInf (fun a b => (E φ).toExtMetric (a, b)) ((fun y => x + R • y) '' M₀)
        (x + R • HigherDimLFPP.ratPt v.1) (x + R • HigherDimLFPP.ratPt v.2) <
      ENNReal.ofReal (Real.exp t * (c₀ * a * i11RawUnit p c R x φ))}
  have hA : ∀ v a, MeasurableSet (A v a) := fun v a =>
    measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.mul hu)))
      (hcD _ _)
  have hC : ∀ v a, MeasurableSet (Cs v a) := fun v a =>
    measurableSet_lt (hcE _ _)
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.mul hu)))
  have hB : ∀ v, LQGMetric.UMeasurableSet (B v) := by
    intro v
    let S : Set (Distribution p.d × Space p.d) := {q | q.2 ∉ o1wExit x R} ∪ {q |
      ENNReal.ofReal (Real.exp (-t) * (β * i11RawUnit p c R x q.1)) ≤
        Appendix.constrainedSpeedInf (fun a b => (D q.1).toExtMetric (a, b)) (cappedConstraint x R)
          (x + R • HigherDimLFPP.ratPt v.1) q.2}
    have hExm : MeasurableSet (o1wExit x R) := (o1w_exit_compact' x R).measurableSet
    have hSm : MeasurableSet S := by
      refine (measurable_snd hExm).compl.union ?_
      exact measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.mul
          (hu.comp measurable_fst))))
        (o1wm_measurable_csi_snd p hD hK _)
    have h := LQGMetric.UMeasurableSet.setOf_forall hSm
    have hBS : B v = {φ | ∀ y, (φ, y) ∈ S} := by
      ext φ
      constructor
      · intro hφ y
        by_cases hy : y ∈ o1wExit x R
        · exact Or.inr (hφ y hy)
        · exact Or.inl hy
      · intro hφ y hy
        rcases hφ y with h1 | h1
        · exact absurd hy h1
        · exact h1
    rw [hBS]
    exact h
  have heq : o1wmLocEv p D E c F as β M₀ c₀ x R t =
      ⋃ v : {v // v ∈ F}, ⋃ a : {a // a ∈ as}, (A v.1 a.1 ∩ B v.1 ∩ Cs v.1 a.1) := by
    ext φ
    constructor
    · rintro ⟨v, hv, a, ha, h1, h2, h3⟩
      exact mem_iUnion.2 ⟨⟨v, hv⟩, mem_iUnion.2 ⟨⟨a, ha⟩, ⟨⟨h1, h2⟩, h3⟩⟩⟩
    · intro h
      obtain ⟨⟨v, hv⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨⟨a, ha⟩, ⟨⟨h1, h2⟩, h3⟩⟩ := mem_iUnion.1 h
      exact ⟨v, hv, a, ha, h1, h2, h3⟩
  rw [heq]
  exact LQGMetric.UMeasurableSet.iUnion fun v => LQGMetric.UMeasurableSet.iUnion fun a =>
    ((LQGMetric.UMeasurableSet.of_measurableSet (hA v.1 a.1)).inter (hB v.1)).inter
      (LQGMetric.UMeasurableSet.of_measurableSet (hC v.1 a.1))

/-- Internal distances that agree on `K × K` give equal constrained speed infima at points of `K`. -/
theorem o1wm_csi_congr {d : ℕ} {M N : ExtMetric (Space d)} {K : Set (Space d)}
    (h : ∀ q : K × K, M.internal K q = N.internal K q) {u w : Space d} (hu : u ∈ K) (hw : w ∈ K) :
    o1wmCsi M K u w = o1wmCsi N K u w := by
  have e1 := e24_csi_eq_internal M K ⟨u, hu⟩ ⟨w, hw⟩
  have e2 := e24_csi_eq_internal N K ⟨u, hu⟩ ⟨w, hw⟩
  simp only at e1 e2
  show Appendix.constrainedSpeedInf (fun a b => M (a, b)) K u w =
    Appendix.constrainedSpeedInf (fun a b => N (a, b)) K u w
  rw [e1, e2]
  exact h (⟨u, hu⟩, ⟨w, hw⟩)

/-- One direction of locality, from equal constrained speed infima and equal units. -/
theorem o1wm_locEv_of_eq (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) {c₁ : ℝ}
    {F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))} {as : Finset ℝ} {β : ℝ} {M₀ : Set (Space p.d)} {c₀ : ℝ}
    (hdat : O1WMData c₁ F as β M₀ c₀) {x : Space p.d} {R : ℝ} (hR : 0 < R) {φ φ' : Distribution p.d}
    (hKD : ∀ {u w}, u ∈ cappedConstraint x R → w ∈ cappedConstraint x R →
      o1wmCsi (D φ).toExtMetric (cappedConstraint x R) u w = o1wmCsi (D φ').toExtMetric (cappedConstraint x R) u w)
    (hSE : ∀ {u w}, u ∈ (fun y => x + R • y) '' M₀ → w ∈ (fun y => x + R • y) '' M₀ →
      o1wmCsi (E φ).toExtMetric ((fun y => x + R • y) '' M₀) u w =
        o1wmCsi (E φ').toExtMetric ((fun y => x + R • y) '' M₀) u w)
    (hu : i11RawUnit p c R x φ = i11RawUnit p c R x φ') (t : ℝ)
    (h : φ ∈ o1wmLocEv p D E c F as β M₀ c₀ x R t) : φ' ∈ o1wmLocEv p D E c F as β M₀ c₀ x R t := by
  obtain ⟨v, hv, a, ha, h1, h2, h3⟩ := h
  have hSK := (o1wm_region_buf hdat.M₀_buf x hR).trans (o1wm_buf_cap x hR)
  have hq1 : x + R • HigherDimLFPP.ratPt v.1 ∈ (fun y => x + R • y) '' M₀ := ⟨_, (hdat.F_mem v hv).1, rfl⟩
  have hq2 : x + R • HigherDimLFPP.ratPt v.2 ∈ (fun y => x + R • y) '' M₀ := ⟨_, (hdat.F_mem v hv).2, rfl⟩
  refine ⟨v, hv, a, ha, ?_, fun y hy => ?_, ?_⟩
  · rw [← hu, ← hKD (hSK hq1) (hSK hq2)]; exact h1
  · rw [← hu, ← hKD (hSK hq1) (o1wm_exit_sub x hR hy)]; exact h2 y hy
  · rw [← hu, ← hSE hq1 hq2]; exact h3

/-- **The local test is constant on the fibres of the restriction to an open `U`** containing the capped
constraint and the unit's sphere, wherever both rules' internal metrics on `U` agree. -/
theorem o1wm_locEv_congr (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) {c₁ : ℝ}
    {F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))} {as : Finset ℝ} {β : ℝ} {M₀ : Set (Space p.d)} {c₀ : ℝ}
    (hdat : O1WMData c₁ F as β M₀ c₀) {x : Space p.d} {R : ℝ} (hR : 0 < R)
    (U : TopologicalSpace.Opens (Space p.d))
    (hKU : cappedConstraint x R ⊆ (U : Set (Space p.d)))
    (hSU : Metric.sphere x |R| ⊆ (U : Set (Space p.d))) {φ φ' : Distribution p.d}
    (hD : ∀ e : U × U, (D φ).toExtMetric.internal U e = (D φ').toExtMetric.internal U e)
    (hE : ∀ e : U × U, (E φ).toExtMetric.internal U e = (E φ').toExtMetric.internal U e)
    (hr : restrictTo U φ = restrictTo U φ') (t : ℝ) :
    φ ∈ o1wmLocEv p D E c F as β M₀ c₀ x R t ↔ φ' ∈ o1wmLocEv p D E c F as β M₀ c₀ x R t := by
  have hSK := (o1wm_region_buf hdat.M₀_buf x hR).trans (o1wm_buf_cap x hR)
  have hKD := S14.constrained_eq_of_internal_eq (D φ).toExtMetric (D φ').toExtMetric hKU hD
  have hKE := S14.constrained_eq_of_internal_eq (E φ).toExtMetric (E φ').toExtMetric (hSK.trans hKU) hE
  obtain ⟨Fs, -, hFs⟩ := exists_measurable_sphereAvg_eq_restrictTo (U := U) (r := R) (z := x) hSU
  have hu : i11RawUnit p c R x φ = i11RawUnit p c R x φ' := by
    unfold i11RawUnit
    rw [hFs φ, hFs φ', hr]
  constructor
  · exact o1wm_locEv_of_eq p D E c hdat hR (fun hu' hw' => o1wm_csi_congr hKD hu' hw')
      (fun hu' hw' => o1wm_csi_congr hKE hu' hw') hu t
  · exact o1wm_locEv_of_eq p D E c hdat hR (fun hu' hw' => (o1wm_csi_congr hKD hu' hw').symm)
      (fun hu' hw' => (o1wm_csi_congr hKE hu' hw').symm) hu.symm t

/-! ## §5. The fine transfer (as `o1w_mid_fineTransfer`) -/

section FT
open HigherDimLFPP

theorem o1wm_fineTransfer (p : Parameters) {D E : Rule p}
    (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r) (ARev pRev : ℝ) (T : Set ℝ) {c₁ : ℝ}
    {Fm : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))} {as : Finset ℝ} {β : ℝ} {M₀ : Set (Space p.d)} {c₀ : ℝ}
    (hdat : O1WMData c₁ Fm as β M₀ c₀) {τ : ℝ} (hτ : 0 < τ) :
    T18TAFineTransferOn p D E c ARev pRev T (Real.sqrt p.d)
      (fun _ x j => o1wmLocEv p D E c Fm as β M₀ c₀ x ((64 : ℝ) ^ j) 0)
      (fun _ x j => o1wmLocEv p D E c Fm as β M₀ c₀ x ((64 : ℝ) ^ j) τ) := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set δ : ℝ := τ / (4 * p.ξ.1) with hδdef
  have hδ0 : 0 < δ := div_pos hτ (by positivity)
  have hξδ : 2 * (p.ξ.1 * δ) = τ / 2 := by rw [hδdef]; field_simp; ring
  intro η hη
  refine ⟨δ, hδ0, ?_⟩
  intro Ω _ P _ F g hF hg hlgf b₂ _ j _ x
  -- geometry of the footprint
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  have hsd : 1 ≤ Real.sqrt p.d := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p.d))
  set ρ' : ℝ := 5 * (Real.sqrt p.d * R) with hρ'def
  have hρ' : 0 < ρ' := by positivity
  let U : TopologicalSpace.Opens (Space p.d) := ⟨Metric.ball x ρ', Metric.isOpen_ball⟩
  have hcap : cappedConstraint x R ⊆ Metric.ball x ρ' := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ Real.sqrt p.d * cubicalRadius (y - x) := norm_le_sqrt_mul_cubicalRadius _
      _ ≤ Real.sqrt p.d * (4 * R) := mul_le_mul_of_nonneg_left hy.2 (Real.sqrt_nonneg _)
      _ < ρ' := by rw [hρ'def]; nlinarith
  have hsph : Metric.sphere x |R| ⊆ Metric.ball x ρ' := by
    intro y hy
    rw [Metric.mem_sphere, abs_of_pos hR] at hy
    rw [Metric.mem_ball, hy, hρ'def]
    nlinarith
  -- the law of the pair (fine field, coarse field)
  let Ψ : Ω → Distribution p.d × C(Space p.d, ℝ) := fun ω => (F ω, g ω)
  have hΨ : Measurable Ψ := hF.prodMk hg
  let ν : Measure (Distribution p.d × C(Space p.d, ℝ)) := P.map Ψ
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  have : Nonempty (Distribution p.d × C(Space p.d, ℝ)) := ⟨(0, 0)⟩
  let H : Distribution p.d × C(Space p.d, ℝ) → Distribution p.d := fun q => q.1 + ofCont q.2
  have hHm : Measurable H := measurable_addFun
  have hνH : ν.map H = P.map (fun ω => F ω + ofCont (g ω)) := Measure.map_map hHm hΨ
  have hHlgf : IsWholeSpaceLGF H ν :=
    S13.isWholeSpaceLGF_of_map hHm (by rw [hνH]; exact hlgf.map_id)
  have hfst : IsLGFPlusCont (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1) ν := by
    refine ⟨measurable_fst, fun q => -(q.2), measurable_snd.neg, ?_⟩
    have he : (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1 - ofCont (-(q.2))) = H := by
      funext q
      simp only [H, ofCont_neg, sub_neg_eq_add]
    rw [he]
    exact hHlgf
  let X : Distribution p.d × C(Space p.d, ℝ) → Distribution p.d := fun q => t18taNorm (H q)
  have hXlgf : IsWholeSpaceLGF X ν :=
    hHlgf.addConst (c := fun q => -sphereAvg (H q) 1 0)
      ((measurable_sphereAvg_left 1 0).comp hHm).neg
  have hXlaw : ν.map X = i11Law p := t18ta_wn_law p ν H hHlgf
  -- pathwise facts at the normalized full field
  have hval : ∀ M : LSCMetric (Space p.d), MetricBallsBoundedInput M.toExtMetric →
      Continuous M.toExtMetric.val := by
    intro M hM
    apply M.continuous_val_of_bounded_balls
    intro y
    refine (hM y 1 ENNReal.one_lt_top).subset fun z hz => ?_
    change M (y, z) ≤ 1
    exact (le_of_eq (M.toExtMetric.comm y z)).trans hz
  have hgood : ∀ᵐ q ∂ν, T18D1R4PairGood p D E R x (X q) := by
    have hwD := hDpre.weyl ν X hXlgf.isLGFPlusCont
    have hwE := hEpre.weyl ν X hXlgf.isLGFPlusCont
    have hbD := S13.ae_comp_of_map_eq hXlgf.measurable.aemeasurable hXlaw hBD
    have hbE := S13.ae_comp_of_map_eq hXlgf.measurable.aemeasurable hXlaw hBE
    have hcv := hXlgf.ae_exists_tendsto_sphereAvgSeq hd2 hR x
    filter_upwards [hwD, hwE, hbD, hbE, hcv] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, hval _ h3, hval _ h4, h5⟩
  -- locality of both rules for the fine field on the footprint
  obtain ⟨FnD, -, hFnD⟩ := hDpre.locality ν (fun q => q.1) hfst U
  obtain ⟨FnE, -, hFnE⟩ := hEpre.locality ν (fun q => q.1) hfst U
  -- the fine event and a Borel version of it
  have hEvU := o1wm_uMeasurable_locEv p hDpre.borel hEpre.borel c Fm as β hdat.M₀_cpt c₀ x R (τ / 2)
  set Ev := o1wmLocEv p D E c Fm as β M₀ c₀ x R (τ / 2) with hEv
  let Ev' : Set (Distribution p.d × C(Space p.d, ℝ)) := (fun q => q.1) ⁻¹' Ev
  have hEv'n : NullMeasurableSet Ev' ν :=
    (hEvU.preimage measurable_fst).nullMeasurableSet ν
  let M' := toMeasurable ν Ev'
  have hM'm : MeasurableSet M' := measurableSet_toMeasurable _ _
  have hM'ae : M' =ᵐ[ν] Ev' := hEv'n.toMeasurable_ae_eq
  -- fibre constancy on a conull Borel set
  let G0 : Set (Distribution p.d × C(Space p.d, ℝ)) := {q |
    (∀ e : U × U, Assembly.internal (D q.1) U e.1 e.2 = FnD (restrictTo U q.1) e) ∧
    (∀ e : U × U, Assembly.internal (E q.1) U e.1 e.2 = FnE (restrictTo U q.1) e) ∧
    (q ∈ M' ↔ q ∈ Ev')}
  have hG0 : ∀ᵐ q ∂ν, q ∈ G0 := by
    filter_upwards [hFnD, hFnE, hM'ae] with q h1 h2 h3
    exact ⟨h1, h2, Iff.of_eq h3⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG0)
  have hSae : ∀ᵐ q ∂ν, q ∈ Nᶜ := by
    change ∀ᵐ q ∂ν, q ∉ N
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN0)
  have hSG : ∀ q ∈ Nᶜ, q ∈ G0 := by
    intro q hq
    by_contra hn
    exact hq (hN hn)
  have hconst : ∀ q ∈ Nᶜ, ∀ q' ∈ Nᶜ, restrictTo U q.1 = restrictTo U q'.1 →
      M'.indicator (fun _ => (1 : ℝ)) q = M'.indicator (fun _ => (1 : ℝ)) q' := by
    intro q hq q' hq' hr
    obtain ⟨hqD, hqE, hqM⟩ := hSG q hq
    obtain ⟨hq'D, hq'E, hq'M⟩ := hSG q' hq'
    have hiff : q ∈ M' ↔ q' ∈ M' := by
      rw [hqM, hq'M]
      exact o1wm_locEv_congr p D E c hdat hR U hcap hsph
        (fun e => (hqD e).trans ((congrArg (fun t => FnD t e) hr).trans (hq'D e).symm))
        (fun e => (hqE e).trans ((congrArg (fun t => FnE t e) hr).trans (hq'E e).symm)) hr _
    by_cases hm : q ∈ M'
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (hiff.2 h))]
  have hrm : Measurable (fun q : Distribution p.d × C(Space p.d, ℝ) => restrictTo U q.1) :=
    (measurable_restrictTo U).comp measurable_fst
  have hfm : Measurable (M'.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hM'm
  obtain ⟨Y, hY, hYeq⟩ := S13.local_version_factor ν _ hrm _ hfm hNm.compl hSae hconst
  -- the good event on `Ω`
  let Good : Distribution p.d × C(Space p.d, ℝ) → Prop := fun q =>
    T18D1R4PairGood p D E R x (X q) ∧
      Y (restrictTo U q.1) = M'.indicator (fun _ => (1 : ℝ)) q ∧ (q ∈ M' ↔ q ∈ Ev')
  have hGoodν : ∀ᵐ q ∂ν, Good q := by
    filter_upwards [hgood, hYeq, hM'ae] with q h1 h2 h3
    exact ⟨h1, h2, Iff.of_eq h3⟩
  have hGoodP : ∀ᵐ ω ∂P, Good (Ψ ω) := ae_of_ae_map hΨ.aemeasurable hGoodν
  refine ⟨{ω | Y (restrictTo U (F ω)) = 1}, {ω | ¬ Good (Ψ ω)}, ?_, ?_, ?_, ?_⟩
  · exact (t18d1r4_measurable_restrictTo F U) (hY (measurableSet_singleton (1 : ℝ)))
  · rw [ae_iff.1 hGoodP]
    exact zero_le
  · rintro ω ⟨hSW, hosc⟩
    by_cases hgω : Good (Ψ ω)
    · left
      obtain ⟨hG1, hG2, hG3⟩ := hgω
      have hEvω : F ω ∈ Ev := by
        have h := (o1wm_sandwich p D E c hc hdat hR hρ' hcap hsph (F ω) (g ω) hG1 hosc 0).1 hSW
        rwa [zero_add, hξδ] at h
      have hM : Ψ ω ∈ M' := hG3.2 hEvω
      change Y (restrictTo U (F ω)) = 1
      rw [hG2, indicator_of_mem hM]
    · right
      exact hgω
  · rintro ω ⟨hW, hosc⟩
    by_cases hgω : Good (Ψ ω)
    · left
      obtain ⟨hG1, hG2, hG3⟩ := hgω
      have hY1 : Y (restrictTo U (F ω)) = 1 := hW
      have hM : Ψ ω ∈ M' := by
        by_contra hm
        rw [hG2, indicator_of_notMem hm] at hY1
        exact zero_ne_one hY1
      have hEvω : F ω ∈ Ev := hG3.1 hM
      have hres := (o1wm_sandwich p D E c hc hdat hR hρ' hcap hsph (F ω) (g ω) hG1 hosc (τ / 2)).2 hEvω
      rw [hξδ, add_halves] at hres
      exact hres
    · right
      exact hgω



end FT

/-! ## §6. The amplification on explicit trial placements (as `o1w_mid_outer_trials`) -/

section Amp
open HigherDimLFPP

theorem o1wm_norm_e0 (p : Parameters) : ‖o1wE0 p‖ = 1 := by
  simp [o1wE0]

/-- **Lemma 13.30 amplified in trial boxes on explicit placements**: from Lemma 13.30 at one trial
(`T18TALemma1330On` for the strict local test), for every number `m` of boxes and budget `η > 0`, a trial count `n`
and an integer spacing `g` such that at every capped level `j` and all box centres `cen`, every box has a trial
`cen i + 64^j (k g) e₀` passing the local test with reserve `τ`, outside probability `η`. -/
theorem o1wm_outer_trials (p : Parameters) {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E)
    (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    (hc : ∀ r, 0 < r → 0 < c r) {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) {b₂ c₁ : ℝ}
    {Fm : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))} {as : Finset ℝ} {β : ℝ} {M₀ : Set (Space p.d)} {c₀ : ℝ}
    (hdat : O1WMData c₁ Fm as β M₀ c₀) {B₁ B₂ : ℝ → Space p.d → ℤ → Set (Distribution p.d)}
    (H1330 : T18TALemma1330On p D E c ARev pRev {b₂}
      (fun _ x j => o1wmLocEv p D E c Fm as β M₀ c₀ x ((64 : ℝ) ^ j) 0) B₁ B₂)
    {τ : ℝ} (hτ : 0 < τ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n g : ℕ, ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ cen : Fin m → Space p.d,
      i11Law p {h | ¬ ∀ i, ∃ k : Fin n, h ∈ o1wmLocEv p D E c Fm as β M₀ c₀
        (cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * g)) • o1wE0 p) ((64 : ℝ) ^ j) τ} ≤ ENNReal.ofReal η := by
  -- no box: nothing to prove
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    refine ⟨1, 0, fun j _ cen => ?_⟩
    refine le_trans (measure_mono (t := (∅ : Set (Distribution p.d))) fun h hh => hh fun i => i.elim0) ?_
    simp
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hd0 : 0 < p.d := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the number of trials per box
  obtain ⟨n, hn, htr⟩ := exists_trials (p := 3 * pRev / 8) (ζ := η / m) (by positivity)
    (by linarith) (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the per-trial failure budget of the oscillation and exceptional events
  set η' : ℝ := min (η / (8 * m * n)) (pRev / 8) with hη'def
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'1 : η' ≤ η / (8 * m * n) := min_le_left _ _
  have hη'2 : η' ≤ pRev / 8 := min_le_right _ _
  -- the fine transfer, the split and its ratio `L`
  obtain ⟨δ, hδ, hrest⟩ := o1wm_fineTransfer p hDpre hEpre hBD hBE c hc ARev pRev {b₂} hdat hτ η' hη'
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝒢, Rk, F, g, hRk, hwhole, hrange, hindep, hosc⟩ := whiteNoiseSplit hd
  obtain ⟨L₀, hL₀, hoscL⟩ := hosc η' δ hη' hδ
  set L : ℝ := max L₀ 1 with hLdef
  have hL : L₀ ≤ L := le_max_left _ _
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the placement
  have he : ‖o1wE0 p‖ = 1 := o1wm_norm_e0 p
  set κ : ℝ := Real.sqrt p.d with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by exact_mod_cast hd0)
  set A : ℝ := (5 + Rk * L) * κ with hAdef
  have hA : 0 < A := by positivity
  set gN : ℕ := ⌈2 * A⌉₊ with hgN
  have hgA : 2 * A ≤ (gN : ℝ) := Nat.le_ceil _
  refine ⟨n, gN, fun j hj cen => ?_⟩
  -- scales at level `j`
  set s : ℝ := κ * (64 : ℝ) ^ j with hsdef
  set b : ℝ := L * s with hbdef
  set ρ' : ℝ := 5 * s + Rk * b with hρ'def
  have h64j : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hs : 0 < s := mul_pos hκ h64j
  have hb : 0 < b := mul_pos hLpos hs
  have hρ' : 0 ≤ ρ' := by positivity
  have hρ'A : ρ' = A * (64 : ℝ) ^ j := by simp only [hρ'def, hbdef, hsdef, hAdef]; ring
  set ρ'' : ℝ := (64 : ℝ) ^ j * gN / 2 with hρ''def
  have hρ''0 : 0 ≤ ρ'' := by positivity
  have hρ'ρ'' : ρ' ≤ ρ'' := by rw [hρ'A, hρ''def]; nlinarith
  obtain ⟨hFm, hgm, hFg⟩ := hwhole b hb
  set X : Ω₀ → Distribution p.d := fun ω => t18taNorm (F b ω + ofCont (g b ω)) with hXdef
  have hXm : AEMeasurable X P₀ := (t18ta_measurable_norm hFg.measurable).aemeasurable
  have hXlaw : P₀.map X = i11Law p := t18ta_wn_law p P₀ _ hFg
  -- the trial centres
  set zc : Fin m → Fin n → Space p.d :=
    fun i k => cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * gN)) • o1wE0 p with hzcdef
  have hzc : ∀ i k, zc i k = cen i + (2 * ρ'' * ((k : ℕ) : ℝ)) • o1wE0 p := by
    intro i k
    simp only [hzcdef, hρ''def]
    congr 2
    ring
  have hdisj : ∀ i, Pairwise fun k k' : Fin n =>
      Disjoint (Metric.ball (zc i k) ρ') (Metric.ball (zc i k') ρ') := by
    intro i k k' hkk
    rw [hzc i k, hzc i k']
    exact ((t18ta_line_placement he hρ''0 (cen i)).2 hkk).mono (Metric.ball_subset_ball hρ'ρ'')
      (Metric.ball_subset_ball hρ'ρ'')
  -- the fine and exceptional events at every trial
  have hex : ∀ (i : Fin m) (k : Fin n), ∃ Wf Bad : Set Ω₀,
      MeasurableSet[fieldSigmaOn (F b) (Metric.ball (zc i k) (5 * (κ * (64 : ℝ) ^ j)))] Wf ∧
      P₀ Bad ≤ ENNReal.ofReal η' ∧
      X ⁻¹' o1wmLocEv p D E c Fm as β M₀ c₀ (zc i k) ((64 : ℝ) ^ j) 0 ∩
          t18taOscGood (g b) (zc i k) (5 * (κ * (64 : ℝ) ^ j)) δ ⊆ Wf ∪ Bad ∧
      Wf ∩ t18taOscGood (g b) (zc i k) (5 * (κ * (64 : ℝ) ^ j)) δ ⊆
          X ⁻¹' o1wmLocEv p D E c Fm as β M₀ c₀ (zc i k) ((64 : ℝ) ^ j) τ ∪ Bad :=
    fun i k => hrest Ω₀ P₀ (F b) (g b) hFm hgm hFg b₂ (mem_singleton b₂) j hj (zc i k)
  choose Wf Bad hWf hBad hWfSW hWfRW using hex
  let O : Fin m → Fin n → Set Ω₀ := fun i k =>
    t18taOscGood (g b) (zc i k) (5 * s) δ ∩ (Bad i k)ᶜ
  have hOc : ∀ i k, P₀ (O i k)ᶜ ≤ ENNReal.ofReal (2 * η') := by
    intro i k
    have hosc' : P₀ (t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ ≤ ENNReal.ofReal η' := by
      rw [t18ta_oscGood_compl]
      exact hoscL L hL s hs (zc i k)
    calc P₀ (O i k)ᶜ
        = P₀ ((t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ ∪ Bad i k) := by
          simp only [O, Set.compl_inter, compl_compl]
      _ ≤ P₀ (t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ + P₀ (Bad i k) := measure_union_le _ _
      _ ≤ ENNReal.ofReal η' + ENNReal.ofReal η' := add_le_add hosc' (hBad i k)
      _ = ENNReal.ofReal (2 * η') := by
          rw [← ENNReal.ofReal_add hη'.le hη'.le]; ring_nf
  -- the strict witness has probability `≥ 3 pRev / 4` at every trial (Lemma 13.30)
  have hSW : ∀ i k, ENNReal.ofReal (3 * pRev / 4) ≤
      P₀ (X ⁻¹' o1wmLocEv p D E c Fm as β M₀ c₀ (zc i k) ((64 : ℝ) ^ j) 0) := by
    intro i k
    obtain ⟨hnm, hB1, hB2, hsub⟩ := H1330 b₂ (mem_singleton b₂) j hj (zc i k)
    have hcap : ENNReal.ofReal pRev ≤ i11Law p (s18CappedEvent p E D c (zc i k) ((64 : ℝ) ^ j) b₂ ARev) := by
      rw [s18_cappedEvent_eq_cappedProbability p hE hD c (zc i k) h64j b₂ ARev]
      exact hj
    have h1 : ENNReal.ofReal pRev ≤
        i11Law p (o1wmLocEv p D E c Fm as β M₀ c₀ (zc i k) ((64 : ℝ) ^ j) 0) +
          ENNReal.ofReal (pRev / 4) := by
      refine hcap.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
      refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
      rw [add_assoc]
      refine add_le_add le_rfl ((add_le_add hB1 hB2).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    have h2 : ENNReal.ofReal pRev - ENNReal.ofReal (pRev / 4) ≤
        i11Law p (o1wmLocEv p D E c Fm as β M₀ c₀ (zc i k) ((64 : ℝ) ^ j) 0) := tsub_le_iff_right.mpr h1
    rw [← ENNReal.ofReal_sub _ (by positivity)] at h2
    rw [← t18ta_map_apply hXm hXlaw hnm]
    refine le_trans (le_of_eq ?_) h2
    congr 1
    ring
  -- the fine witness has probability `≥ 3 pRev / 8` at every trial
  have hfine : ∀ i k, ENNReal.ofReal (3 * pRev / 8) ≤ P₀ (Wf i k) := by
    intro i k
    have h := fine_witness_prob P₀ _ (O i k) (Wf i k) (by positivity) (hSW i k) ((hOc i k).trans
      (ENNReal.ofReal_le_ofReal (by linarith))) fun ω hωO => ?_
    · rwa [show 3 * pRev / 4 / 2 = 3 * pRev / 8 by ring] at h
    · rcases hWfSW i k ⟨hωO.1, hωO.2.1⟩ with h | h
      · exact h
      · exact absurd h hωO.2.2
  -- independence of the fine blocks within every box
  have hind : ∀ i, iIndepSet (Wf i) P₀ := fun i =>
    t18ta_iIndepSet_of_split 𝒢 Rk b (F b) (hrange b hb) (hindep b hb) (zc i) (ρ := 5 * s)
      (by positivity) (hdisj i) (Wf i) (hWf i)
  have hWfm : ∀ i k, MeasurableSet (Wf i k) := fun i k => t18ta_fieldSigmaOn_le hFm _ _ (hWf i k)
  -- amplification in every box
  have hcard : ((Finset.univ : Finset (Fin m)).card : ℝ) = m := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hamp := marks_in_all_boxes P₀ (Finset.univ : Finset (Fin m))
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) hn Wf O (fun i k => Wf i k ∩ O i k)
    (fun i => ⋃ k, Wf i k ∩ O i k) (fun i k => hWfm i k) (fun i _ => hind i)
    (p := 3 * pRev / 8) (ζ := η) (by positivity) (by linarith) hη (fun i _ k => hfine i k)
    (fun i _ k => (hOc i k).trans (ENNReal.ofReal_le_ofReal (by
      rw [hcard]
      have he1 : η / m / (4 * n) = η / (8 * m * n) * 2 := by field_simp; ring
      rw [he1]; linarith)))
    (fun _ _ _ => le_rfl) (fun i _ k => subset_iUnion (fun k => Wf i k ∩ O i k) k)
    (by rw [hcard]; exact htr.le)
  -- on the good event every box carries a trial passing the relaxed test
  set G : Set Ω₀ := ⋂ i, ⋃ k, Wf i k ∩ O i k with hGdef
  have hGc : Gᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin m)), (⋃ k, Wf i k ∩ O i k)ᶜ := by
    simp only [hGdef, compl_iInter, Finset.mem_univ, iUnion_true]
  set BadS : Set (Distribution p.d) := {h | ¬ ∀ i, ∃ k : Fin n, h ∈ o1wmLocEv p D E c Fm as β M₀ c₀
    (zc i k) ((64 : ℝ) ^ j) τ} with hBadS
  have hGbad : X ⁻¹' BadS ⊆ Gᶜ := by
    intro ω hω hG
    apply hω
    intro i
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hG i)
    obtain ⟨hkW, hkO⟩ := hk
    rcases hWfRW i k ⟨hkW, hkO.1⟩ with h | h
    · exact ⟨k, h⟩
    · exact absurd h hkO.2
  have hBadU : LQGMetric.UMeasurableSet BadS := by
    have : BadS = (⋂ i, ⋃ k : Fin n, o1wmLocEv p D E c Fm as β M₀ c₀ (zc i k) ((64 : ℝ) ^ j) τ)ᶜ := by
      ext h
      simp only [hBadS, mem_compl_iff, mem_iInter, mem_iUnion, Set.mem_ofPred_eq]
    rw [this]
    exact (LQGMetric.UMeasurableSet.iInter fun i => LQGMetric.UMeasurableSet.iUnion fun k =>
      o1wm_uMeasurable_locEv p hDpre.borel hEpre.borel c Fm as β hdat.M₀_cpt c₀ _ _ τ).compl
  calc i11Law p BadS = P₀ (X ⁻¹' BadS) :=
        t18ta_map_apply hXm hXlaw (hBadU.nullMeasurableSet (i11Law p))
    _ ≤ P₀ Gᶜ := measure_mono hGbad
    _ ≤ ENNReal.ofReal (η / 2) := by rw [hGc]; exact hamp
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

end Amp

/-! ## §7. The single-trial input and the reduction -/

theorem o1wm_csi_eq_internalEDist {d : ℕ} (M : ExtMetric (Space d)) (K : Set (Space d)) (x y : Space d) :
    o1wmCsi M K x y = internalEDist (M.pt '' K) (M.pt x) (M.pt y) := by
  rw [← Appendix.constrainedSpeedInf_eq_internalEDist (M.pt '' K)]
  have hK : M.pt '' K = K := Set.image_id K
  rw [hK]
  rfl

/-- **The relaxed local test is Lemma 13.30's local witness** with the constants `(e^{-τ} as, e^{-τ} β, e^{2τ} c₀)`. -/
theorem o1wm_locWit_of_ev (p : Parameters) {D E : Rule p} {c : ℝ → ℝ} {c₁ : ℝ}
    {F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))} {as : Finset ℝ} {β : ℝ} {M₀ : Set (Space p.d)} {c₀ : ℝ}
    (hdat : O1WMData c₁ F as β M₀ c₀) {x : Space p.d} {R τ : ℝ} (hR : 0 < R) {h : Distribution p.d}
    (hh : h ∈ o1wmLocEv p D E c F as β M₀ c₀ x R τ) :
    O1WMLocWit p D E c F (as.image fun a => Real.exp (-τ) * a) (Real.exp (-τ) * β) M₀
      (c₀ * Real.exp (2 * τ)) x R h := by
  obtain ⟨v, hv, a, ha, h1, h2, h3⟩ := hh
  have hSK := (o1wm_region_buf hdat.M₀_buf x hR).trans (o1wm_buf_cap x hR)
  have hq1 : x + R • HigherDimLFPP.ratPt v.1 ∈ cappedConstraint x R := hSK ⟨_, (hdat.F_mem v hv).1, rfl⟩
  have hq2 : x + R • HigherDimLFPP.ratPt v.2 ∈ cappedConstraint x R := hSK ⟨_, (hdat.F_mem v hv).2, rfl⟩
  refine ⟨v, hv, Real.exp (-τ) * a, Finset.mem_image_of_mem _ ha, ⟨_, hq1⟩, ⟨_, hq2⟩, rfl, rfl, ?_, ?_, ?_⟩
  · have e := e24_csi_eq_internal (D h).toExtMetric (cappedConstraint x R) ⟨_, hq1⟩ ⟨_, hq2⟩
    simp only at e
    rw [← e, mul_assoc]
    exact h1
  · intro y hy
    have e := e24_csi_eq_internal (D h).toExtMetric (cappedConstraint x R) ⟨_, hq1⟩ y
    simp only at e
    rw [← e, mul_assoc]
    exact h2 y hy
  · rw [← o1wm_csi_eq_internalEDist]
    refine lt_of_lt_of_le h3 (le_of_eq ?_)
    congr 1
    rw [show 2 * τ = τ + τ by ring, Real.exp_add, Real.exp_neg]
    have := Real.exp_pos τ
    field_simp

/-- **Named input: Lemma 13.30 at one trial, in finite-menu local form** (paper 4249–4356), in the project's
vocabulary `T18TALemma1330On` (T18-TA): for every input of field 4's O1 gate, Lemma 13.30's finite data
(`O1WMData`: a finite rational menu `F` in a compact trial region `M₀` of the unit buffer, finitely many positive
thresholds `as` below an exit threshold `β`, a ratio `c₀ < c₁`) such that at every trial `(x, 64^j)` of a capped
level the reverse capped event is covered by the strict local test `o1wmLocEv … 0` and two failures of probability
`≤ pRev/8` each (the quantile failure of (13.23) and the menu failure of 4312–4318). -/
def O1WitMenuTrialInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ →
      ∃ (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))) (as : Finset ℝ) (β : ℝ) (M₀ : Set (Space p.d)) (c₀ : ℝ),
        O1WMData c₁ F as β M₀ c₀ ∧ ∃ B₁ B₂ : ℝ → Space p.d → ℤ → Set (Distribution p.d),
          T18TALemma1330On p D E c ARev pRev {b₂}
            (fun _ x j => o1wmLocEv p D E c F as β M₀ c₀ x ((64 : ℝ) ^ j) 0) B₁ B₂

/-- **The amplified local input from Lemma 13.30 at one trial** (fine transfer and amplification PROVED here). -/
theorem o1witMenu_locAmp_of_trial (p : Parameters) (H : O1WitMenuTrialInput p) : O1WitMenuLocAmpInput p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
  obtain ⟨F, as, β, M₀, c₀, hdat, B₁, B₂, H1330⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
  have hc0 : ∀ r, 0 < r → 0 < c r := fun r hr => (hc r hr).1
  have hBD := I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ) D hD
  have hBE := I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ) E hE
  -- the reserve `τ` with `c₀ e^{2τ} < c₁`
  have hc₀ := hdat.c₀_pos
  have hratio : 1 < c₁ / c₀ := (one_lt_div hc₀).2 hdat.c₀_lt
  set τ : ℝ := Real.log (c₁ / c₀) / 4 with hτdef
  have hlog : 0 < Real.log (c₁ / c₀) := Real.log_pos hratio
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hc₀τ : c₀ * Real.exp (2 * τ) < c₁ := by
    have h1 : Real.exp (2 * τ) < c₁ / c₀ := by
      rw [← Real.exp_log (by linarith : 0 < c₁ / c₀)]
      exact Real.exp_lt_exp.2 (by rw [hτdef]; linarith)
    rw [lt_div_iff₀ hc₀] at h1
    linarith
  refine ⟨F, as.image fun a => Real.exp (-τ) * a, Real.exp (-τ) * β, M₀, c₀ * Real.exp (2 * τ),
    by positivity, hc₀τ, ?_, mul_pos (Real.exp_pos _) hdat.β_pos, ?_, hdat.M₀_buf, hdat.F_mem, ?_⟩
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    exact mul_pos (Real.exp_pos _) (hdat.as_pos a ha)
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    exact mul_lt_mul_of_pos_left (hdat.as_lt a ha) (Real.exp_pos _)
  · intro m η hη
    obtain ⟨n, g, Hn⟩ := o1wm_outer_trials p hD hE hDpre hEpre hBD hBE c hc0 hp0 hp1 hdat H1330 hτ m hη
    refine ⟨n, g, fun j hj cen => le_trans (measure_mono ?_) (Hn j hj cen)⟩
    intro h hh hall
    apply hh
    intro i
    obtain ⟨k, hk⟩ := hall i
    exact ⟨k, o1wm_locWit_of_ev p hdat (zpow_pos (by norm_num) j) hk⟩

/-- **Lemma 13.30's witnesses in unit finite-menu form, per shift, from Lemma 13.30 at one trial.** -/
theorem o1witMenu_holds_trial (p : Parameters) (H : O1WitMenuTrialInput p) : O1WitMenuSigAll p :=
  o1witMenu_holds_loc p (o1witMenu_locAmp_of_trial p H)

end PositiveQMetric

#print axioms PositiveQMetric.o1wm_test_step
#print axioms PositiveQMetric.o1wm_weyl_csi
#print axioms PositiveQMetric.o1wm_sandwich
#print axioms PositiveQMetric.o1wm_uMeasurable_locEv
#print axioms PositiveQMetric.o1wm_locEv_congr
#print axioms PositiveQMetric.o1wm_fineTransfer
#print axioms PositiveQMetric.o1wm_outer_trials
#print axioms PositiveQMetric.o1wm_locWit_of_ev
#print axioms PositiveQMetric.o1witMenu_locAmp_of_trial
#print axioms PositiveQMetric.o1witMenu_holds_trial
