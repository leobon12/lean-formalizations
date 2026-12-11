import PositiveQMetric.S18.O1WitMenuAmp
import PositiveQMetric.S08.GeodAttachDensity
import PositiveQMetric.S08.GeodAttachLocal
import PositiveQMetric.S17.Comparison

/-!
# O1-TrialB (1/2): Lemma 13.30 at one trial — the deterministic localization at centre `0`

Lemma 13.30 (paper 4249–4356), in the finite-menu local form `o1wmLocEv … 0` of O1-Geo round 9, at the
centre `0` and radius `R`, for two extended metrics `A` (the reverse capped witness's geodesic metric, `E`)
and `B` (the tested metric, `D`) with `cs·B ≤ A ≤ Cu·B` and Euclidean-continuous values:

* `o1witTrialB_cross_out`, `o1witTrialB_cross_in`: a Euclidean-continuous curve that crosses the shell
  `{r₁ ≤ ρ ≤ r₂}` has length at least the shell's sphere-to-sphere crossing bound (intermediate values);
* `o1witTrialB_stay`: a curve from the band `{R ≤ ρ ≤ 2R}` shorter than the crossing bound of the two
  shells `{5R/8 ≤ ρ ≤ R}`, `{2R ≤ ρ ≤ 11R/4}` stays in the open shell `{5R/8 < ρ < 11R/4}`;
* `o1witTrialB_region_lt`: hence a `K`-internal access below that bound is an internal access in the
  closed trial region `{5R/8 ≤ ρ ≤ 11R/4}` (= `R·M₀`, `M₀ = o1witTrialBM₀`);
* `o1witTrialB_exit_le`: the exit test: every `B`-curve from `{7R/8 ≤ ρ ≤ 17R/8}` to `{ρ ∈ {R/2, 3R}}`
  costs at least `ℓ s / Cu`, from the `A`-crossings of `{R/2 ≤ ρ ≤ 7R/8}` and `{17R/8 ≤ ρ ≤ 3R}`;
* **`o1witTrialB_det`**: the capped witness of `(A, B)` at `(0, R)` with ratio `b₂`, the five crossing
  bounds, T08-GA's access at the window `Mw` (`S08GAAccess A Cacc R Mw`, cost `≤ η s`) and the parameter
  inequalities give two menu points `w± ∈ s08gaMenu d Mw` with `ratPt w± ∈ M₀` and a grid threshold `n g`
  (`1 ≤ n`, `n g < β`) passing the strict local test (endpoint test, exit test, upper path test in `R·M₀`).

The proof is the paper's: cut the middle crossing into `N` pieces of equal `A`-length; the `B[K]`
triangle inequality selects a piece with `B[K](u, v) > b₂ t` (no global/constrained comparison is needed,
since the test itself is `K`-internal); attach both ends to menu vertices (T08-GA); the accesses cost
`≤ η s / cs` in `B` (`internal_le_mul_of_dist_le`) and stay in `R·M₀` (crossing barrier); a grid point
lies in the threshold window, whose length is at least `g`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {d : ℕ}

/-- The unit trial region `M₀ = {5/8 ≤ ρ ≤ 11/4}` (compact, inside the unit buffer `{1/2 < ρ < 3}`). -/
def o1witTrialBM₀ (d : ℕ) : Set (Space d) :=
  {y | 5 / 8 ≤ cubicalRadius y ∧ cubicalRadius y ≤ 11 / 4}

theorem o1witTrialB_isCompact_M₀ : IsCompact (o1witTrialBM₀ d) := by
  have hcl : IsClosed (o1witTrialBM₀ d) :=
    (isClosed_le continuous_const i11_cubicalRadius_continuous).inter
      (isClosed_le i11_cubicalRadius_continuous continuous_const)
  refine (isCompact_closedBall (0 : Space d) (Real.sqrt d * (11 / 4))).of_isClosed_subset hcl ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_sqrt_mul_cubicalRadius y).trans
    (mul_le_mul_of_nonneg_left hy.2 (Real.sqrt_nonneg _))

theorem o1witTrialB_M₀_buf : ∀ y ∈ o1witTrialBM₀ d, 1 / 2 < cubicalRadius y ∧ cubicalRadius y < 3 :=
  fun _ hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- A crossing bound of the shell `{r₁ ≤ ρ ≤ r₂}` (sphere to sphere, centre `0`). -/
def O1WitTrialBCross (A : ExtMetric (Space d)) (r₁ r₂ m : ℝ) : Prop :=
  ∀ x y : Space d, cubicalRadius x = r₁ → cubicalRadius y = r₂ → ENNReal.ofReal m ≤ A (x, y)

theorem o1witTrialB_radius_contOn {A : ExtMetric (Space d)} (hval : Continuous A.val) {P : ℝ → Space d}
    {a b : ℝ} (hP : A.IsCurve P a b) : ContinuousOn (fun t => cubicalRadius (P t)) (Icc a b) := by
  have hc : ContinuousOn P (Icc a b) := hval.comp_continuousOn hP.2
  exact i11_cubicalRadius_continuous.comp_continuousOn hc

/-- **Outward crossing**: a curve from `{ρ ≤ r₁}` to `{ρ ≥ r₂}` has length at least the crossing bound. -/
theorem o1witTrialB_cross_out {A : ExtMetric (Space d)} (hval : Continuous A.val) {P : ℝ → Space d}
    {a b : ℝ} (hP : A.IsCurve P a b) {r₁ r₂ m : ℝ} (hcr : O1WitTrialBCross A r₁ r₂ m) (hr : r₁ ≤ r₂)
    (ha : cubicalRadius (P a) ≤ r₁) (hb : r₂ ≤ cubicalRadius (P b)) :
    ENNReal.ofReal m ≤ A.len P a b := by
  have hf := o1witTrialB_radius_contOn hval hP
  obtain ⟨t₂, ht₂, hft₂⟩ := intermediate_value_Icc hP.1 hf ⟨ha.trans hr, hb⟩
  have hf' : ContinuousOn (fun t => cubicalRadius (P t)) (Icc a t₂) :=
    hf.mono (Icc_subset_Icc le_rfl ht₂.2)
  obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc ht₂.1 hf'
    ⟨ha, by simp only at hft₂; rw [hft₂]; exact hr⟩
  have h1 : ENNReal.ofReal m ≤ A (P t₁, P t₂) := hcr _ _ hft₁ hft₂
  exact h1.trans ((A.le_len P ht₁.2).trans (curveLength_mono _ ht₁.1 ht₂.2))

/-- **Inward crossing**: a curve from `{ρ ≥ r₂}` to `{ρ ≤ r₁}` has length at least the crossing bound. -/
theorem o1witTrialB_cross_in {A : ExtMetric (Space d)} (hval : Continuous A.val) {P : ℝ → Space d}
    {a b : ℝ} (hP : A.IsCurve P a b) {r₁ r₂ m : ℝ} (hcr : O1WitTrialBCross A r₁ r₂ m) (hr : r₁ ≤ r₂)
    (ha : r₂ ≤ cubicalRadius (P a)) (hb : cubicalRadius (P b) ≤ r₁) :
    ENNReal.ofReal m ≤ A.len P a b := by
  have hf := o1witTrialB_radius_contOn hval hP
  obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc' hP.1 hf ⟨hb, hr.trans ha⟩
  have hf' : ContinuousOn (fun t => cubicalRadius (P t)) (Icc a t₁) :=
    hf.mono (Icc_subset_Icc le_rfl ht₁.2)
  obtain ⟨t₂, ht₂, hft₂⟩ := intermediate_value_Icc' ht₁.1 hf'
    ⟨by simp only at hft₁; rw [hft₁]; exact hr, ha⟩
  have h1 : ENNReal.ofReal m ≤ A (P t₂, P t₁) := by
    rw [A.comm]
    exact hcr _ _ hft₁ hft₂
  exact h1.trans ((A.le_len P ht₂.2).trans (curveLength_mono _ ht₂.1 ht₁.2))

/-- **A short curve from the band stays in the open trial shell.** -/
theorem o1witTrialB_stay {A : ExtMetric (Space d)} (hval : Continuous A.val) {P : ℝ → Space d}
    {a b : ℝ} (hP : A.IsCurve P a b) {R m : ℝ} (hR : 0 < R)
    (hc3 : O1WitTrialBCross A (5 * R / 8) R m) (hc4 : O1WitTrialBCross A (2 * R) (11 * R / 4) m)
    (ha1 : R ≤ cubicalRadius (P a)) (ha2 : cubicalRadius (P a) ≤ 2 * R)
    (hlen : A.len P a b < ENNReal.ofReal m) :
    ∀ t ∈ Icc a b, 5 * R / 8 < cubicalRadius (P t) ∧ cubicalRadius (P t) < 11 * R / 4 := by
  intro t ht
  have hPt : A.IsCurve P a t := ⟨ht.1, hP.2.mono (Icc_subset_Icc le_rfl ht.2)⟩
  have hsub : A.len P a t ≤ A.len P a b := curveLength_mono _ le_rfl ht.2
  constructor
  · by_contra hn
    push Not at hn
    have := o1witTrialB_cross_in hval hPt hc3 (by linarith) ha1 hn
    exact absurd (this.trans hsub) (not_le.2 hlen)
  · by_contra hn
    push Not at hn
    have := o1witTrialB_cross_out hval hPt hc4 (by linarith) ha2 hn
    exact absurd (this.trans hsub) (not_le.2 hlen)

/-- The closed shell `{5R/8 ≤ ρ ≤ 11R/4}` is the placed unit region `0 + R·M₀`. -/
theorem o1witTrialB_mem_region {R : ℝ} (hR : 0 < R) {y : Space d}
    (h1 : 5 * R / 8 ≤ cubicalRadius y) (h2 : cubicalRadius y ≤ 11 * R / 4) :
    y ∈ (fun z => (0 : Space d) + R • z) '' o1witTrialBM₀ d := by
  refine ⟨R⁻¹ • y, ⟨?_, ?_⟩, ?_⟩
  · rw [i11_cubicalRadius_smul, abs_of_pos (inv_pos.2 hR)]
    rw [le_inv_mul_iff₀ hR]
    linarith
  · rw [i11_cubicalRadius_smul, abs_of_pos (inv_pos.2 hR)]
    rw [inv_mul_le_iff₀ hR]
    linarith
  · simp only [zero_add]
    exact smul_inv_smul₀ hR.ne' y

/-- **An access inside `K` below the barrier is an access inside the trial region.** -/
theorem o1witTrialB_region_lt {A : ExtMetric (Space d)} (hval : Continuous A.val) {R m m' : ℝ}
    (hR : 0 < R) (hc3 : O1WitTrialBCross A (5 * R / 8) R m) (hc4 : O1WitTrialBCross A (2 * R) (11 * R / 4) m)
    (hmm : m' ≤ m) {K : Set (Space d)} (u w : K) (hu1 : R ≤ cubicalRadius (u : Space d))
    (hu2 : cubicalRadius (u : Space d) ≤ 2 * R)
    (hint : A.internal K (u, w) < ENNReal.ofReal m') :
    internalEDist (A.pt '' ((fun z => (0 : Space d) + R • z) '' o1witTrialBM₀ d)) (A.pt u) (A.pt w) <
      ENNReal.ofReal m' := by
  rw [A.internal_eq_iInf_len] at hint
  simp only [iInf_lt_iff] at hint
  obtain ⟨P, a, b, hP, -, hstart, hend, hcost⟩ := hint
  have hstay := o1witTrialB_stay hval hP hR hc3 hc4 (by rw [hstart]; exact hu1)
    (by rw [hstart]; exact hu2) (hcost.trans_le (ENNReal.ofReal_le_ofReal hmm))
  have hU : MapsTo P (Icc a b) ((fun z => (0 : Space d) + R • z) '' o1witTrialBM₀ d) :=
    fun t ht => o1witTrialB_mem_region hR (hstay t ht).1.le (hstay t ht).2.le
  have h := internalEDist_le_curveLength (Y := A.pt '' ((fun z => (0 : Space d) + R • z) ''
    o1witTrialBM₀ d)) hP.1 hP.2 fun t ht => ⟨P t, hU ht, rfl⟩
  rw [← hstart, ← hend]
  exact h.trans_lt hcost

/-- The upper comparison turns an `A`-crossing into a `B`-crossing. -/
theorem o1witTrialB_cross_of_upper {A B : ExtMetric (Space d)} {Cu : ℝ} (hCu : 0 < Cu)
    (hup : ∀ x y, A (x, y) ≤ ENNReal.ofReal Cu * B (x, y)) {r₁ r₂ m : ℝ}
    (hcr : O1WitTrialBCross A r₁ r₂ m) : O1WitTrialBCross B r₁ r₂ (m / Cu) := by
  intro x y hx hy
  have h1 := (hcr x y hx hy).trans (hup x y)
  by_contra hn
  push Not at hn
  have hC0 : ENNReal.ofReal Cu ≠ 0 := by simpa using hCu
  have h2 := ENNReal.mul_lt_mul_left hC0 ENNReal.ofReal_ne_top hn
  rw [mul_comm (B (x, y)), mul_comm (ENNReal.ofReal (m / Cu)), ← ENNReal.ofReal_mul hCu.le,
    mul_div_cancel₀ m hCu.ne'] at h2
  exact absurd h1 (not_le.2 h2)

/-- **The exit test**: a `B`-curve inside any constraint from `{7R/8 ≤ ρ ≤ 17R/8}` to the exit spheres. -/
theorem o1witTrialB_exit_le {B : ExtMetric (Space d)} (hval : Continuous B.val) {R m : ℝ} (hR : 0 < R)
    (hc1 : O1WitTrialBCross B (R / 2) (7 * R / 8) m) (hc2 : O1WitTrialBCross B (17 * R / 8) (3 * R) m)
    (K : Set (Space d)) (q y : K) (hq1 : 7 * R / 8 ≤ cubicalRadius (q : Space d))
    (hq2 : cubicalRadius (q : Space d) ≤ 17 * R / 8)
    (hy : cubicalRadius ((y : Space d) - 0) = R / 2 ∨ cubicalRadius ((y : Space d) - 0) = 3 * R) :
    ENNReal.ofReal m ≤ B.internal K (q, y) := by
  rw [B.internal_eq_iInf_len]
  refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP =>
    le_iInf fun _ => le_iInf fun hstart => le_iInf fun hend => ?_
  rw [sub_zero] at hy
  rcases hy with hy | hy
  · exact o1witTrialB_cross_in hval hP hc1 (by linarith) (by rw [hstart]; exact hq1)
      (by rw [hend, hy])
  · exact o1witTrialB_cross_out hval hP hc2 (by linarith) (by rw [hstart]; exact hq2)
      (by rw [hend, hy])

/-- **The chain selection**: if the `B[K]` distance of the two ends exceeds `b₂ N t`, one of the `N`
consecutive pieces has `B[K]` distance `> b₂ t`. -/
theorem o1witTrialB_select (B : ExtMetric (Space d)) (K : Set (Space d)) (f : ℕ → K) {N : ℕ}
    {b₂ t : ℝ}
    (h : ENNReal.ofReal (b₂ * (N * t)) < B.internal K (f 0, f N)) :
    ∃ i < N, ENNReal.ofReal (b₂ * t) < B.internal K (f i, f (i + 1)) := by
  have hchain : ∀ n, B.internal K (f 0, f n) ≤
      ∑ i ∈ Finset.range n, B.internal K (f i, f (i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (B.internal_triangle _ (f 0) (f n) (f (n + 1))).trans (add_le_add ih le_rfl)
  by_contra hno
  push Not at hno
  have h2 : ∑ i ∈ Finset.range N, B.internal K (f i, f (i + 1)) ≤
      ∑ _i ∈ Finset.range N, ENNReal.ofReal (b₂ * t) :=
    Finset.sum_le_sum fun i hi => hno i (Finset.mem_range.1 hi)
  have h3 : ∑ _i ∈ Finset.range N, ENNReal.ofReal (b₂ * t) = ENNReal.ofReal (b₂ * (N * t)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  exact absurd ((hchain N).trans (h2.trans h3.le)) (not_le.2 h)

/-- An `A`-internal access of cost `≤ m` costs `≤ m / cs` in `B` when `cs B ≤ A`. -/
theorem o1witTrialB_access_B {A B : ExtMetric (Space d)} {cs : ℝ} (hcs : 0 < cs)
    (hlo : ∀ x y, ENNReal.ofReal cs * B (x, y) ≤ A (x, y)) (K : Set (Space d)) (p : K × K) {m : ℝ}
    (h : A.internal K p ≤ ENNReal.ofReal m) : B.internal K p ≤ ENNReal.ofReal (m / cs) := by
  set k : ℝ≥0 := (1 / cs).toNNReal with hk
  have hk0 : k ≠ 0 := by
    rw [hk]; simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hkc : (k : ℝ≥0∞) = ENNReal.ofReal (1 / cs) := rfl
  have hBA : ∀ x y, B (x, y) ≤ (k : ℝ≥0∞) * A (x, y) := by
    intro x y
    rw [hkc]
    calc B (x, y) = ENNReal.ofReal (1 / cs) * (ENNReal.ofReal cs * B (x, y)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hcs.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (1 / cs) * A (x, y) := by gcongr; exact hlo x y
  calc B.internal K p ≤ (k : ℝ≥0∞) * A.internal K p := ExtMetric.internal_le_mul_of_dist_le hk0 hBA K p
    _ ≤ ENNReal.ofReal (1 / cs) * ENNReal.ofReal m := by rw [hkc]; gcongr
    _ = ENNReal.ofReal (m / cs) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem o1witTrialB_mem_cap {R : ℝ} {y : Space d} (h1 : R / 4 ≤ cubicalRadius y)
    (h2 : cubicalRadius y ≤ 4 * R) : y ∈ cappedConstraint (0 : Space d) R := by
  refine ⟨?_, ?_⟩ <;> simp only [sub_zero] <;> linarith

/-- **Lemma 13.30 at one trial, deterministic localization at centre `0`.** -/
theorem o1witTrialB_det {A B : ExtMetric (Space d)} (hAval : Continuous A.val)
    (hBval : Continuous B.val) {cs Cu : ℝ} (hcs : 0 < cs) (hCu : 0 < Cu)
    (hlo : ∀ x y, ENNReal.ofReal cs * B (x, y) ≤ A (x, y))
    (hup : ∀ x y, A (x, y) ≤ ENNReal.ofReal Cu * B (x, y))
    {R s b₂ AH am ℓ η c₀ g β Cacc : ℝ} {N Mw : ℕ} (hR : 0 < R) (hs : 0 < s) (hb₂ : 0 < b₂)
    (hN : 0 < N) (hη : 0 < η) (hg : 0 < g) (hc₀ : 0 < c₀) (ham : 0 < am)
    (hmid : O1WitTrialBCross A R (2 * R) (am * s))
    (hc1 : O1WitTrialBCross A (R / 2) (7 * R / 8) (ℓ * s)) (hc2 : O1WitTrialBCross A (17 * R / 8) (3 * R) (ℓ * s))
    (hc3 : O1WitTrialBCross A (5 * R / 8) R (ℓ * s)) (hc4 : O1WitTrialBCross A (2 * R) (11 * R / 4) (ℓ * s))
    (hacc : S08GAAccess A Cacc R Mw)
    (hcost : (1 + Cacc) * (Cacc / (1 + Cacc)) ^ (Mw / 2 - 2) * (AH * s) ≤ η * s)
    (hη2 : 2 * η ≤ ℓ) (hβ : β * Cu ≤ ℓ)
    (hgap : g + η * (4 / c₀ + 2 / cs) ≤ (b₂ - 1 / c₀) * am / N)
    (hβN : b₂ * AH / N ≤ β)
    (hW : CappedWitness A B 0 R b₂ s AH) :
    ∃ w₁ ∈ s08gaMenu d Mw, ∃ w₂ ∈ s08gaMenu d Mw,
      HigherDimLFPP.ratPt w₁ ∈ o1witTrialBM₀ d ∧ HigherDimLFPP.ratPt w₂ ∈ o1witTrialBM₀ d ∧
      ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * g < β ∧
        ENNReal.ofReal ((n * g) * s) < o1wmCsi B (cappedConstraint 0 R)
          (R • HigherDimLFPP.ratPt w₁) (R • HigherDimLFPP.ratPt w₂) ∧
        (∀ y ∈ o1wExit 0 R, ENNReal.ofReal (β * s) ≤
          o1wmCsi B (cappedConstraint 0 R) (R • HigherDimLFPP.ratPt w₁) y) ∧
        o1wmCsi A ((fun z => (0 : Space d) + R • z) '' o1witTrialBM₀ d)
          (R • HigherDimLFPP.ratPt w₁) (R • HigherDimLFPP.ratPt w₂) <
          ENNReal.ofReal (c₀ * (n * g) * s) := by
  obtain ⟨a, b, P, tu, tv, hab, hgeo, hunit, hcont, hlenAH, hPa, hPb, hatu, htuv, htvb, hPu, hPv,
    hband, hwit⟩ := hW
  set Q : ℝ → Space d := fun t => (P t : Space d) with hQdef
  have hlenQ : ∀ x y, a ≤ x → x ≤ y → y ≤ b → A.len Q x y = ENNReal.ofReal (y - x) :=
    fun x y h1 h2 h3 => e24_unitSpeed_len A hunit h1 h2 h3
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- the middle crossing length
  set ℓm : ℝ := tv - tu with hℓmdef
  have hℓm0 : 0 < ℓm := by rw [hℓmdef]; linarith
  have hℓmlo : am * s ≤ ℓm := by
    have h1 := hmid (Q tu) (Q tv) (by rw [← sub_zero (Q tu)]; exact hPu)
      (by rw [← sub_zero (Q tv)]; exact hPv)
    have h2 := (A.le_len Q htuv.le).trans_eq (hlenQ tu tv hatu htuv.le htvb)
    exact (ENNReal.ofReal_le_ofReal_iff hℓm0.le).1 (h1.trans h2)
  have hℓmhi : ℓm ≤ AH * s := by rw [hℓmdef]; linarith
  -- the pieces
  set t' : ℝ := ℓm / N with ht'def
  have ht'0 : 0 < t' := div_pos hℓm0 hNr
  have hNt : (N : ℝ) * t' = ℓm := by rw [ht'def]; field_simp
  set τ : ℕ → ℝ := fun k => min (tu + k * t') tv with hτdef
  have hτle : ∀ k, k ≤ N → τ k = tu + k * t' := by
    intro k hk
    apply min_eq_left
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    have : (k : ℝ) * t' ≤ N * t' := mul_le_mul_of_nonneg_right this ht'0.le
    linarith
  have hτmem : ∀ k, τ k ∈ Icc tu tv := by
    intro k
    refine ⟨le_min ?_ htuv.le, min_le_right _ _⟩
    have : 0 ≤ (k : ℝ) * t' := by positivity
    linarith
  set f : ℕ → (cappedConstraint (0 : Space d) R) := fun k => P (τ k) with hfdef
  have hf0 : f 0 = P tu := by
    show P (τ 0) = P tu
    rw [hτle 0 (Nat.zero_le _)]; simp
  have hfN : f N = P tv := by
    show P (τ N) = P tv
    rw [hτle N le_rfl, hNt, hℓmdef]; congr 1; ring
  -- the selected piece
  have hwit' : ENNReal.ofReal (b₂ * (N * t')) < B.internal (cappedConstraint (0 : Space d) R) (f 0, f N) := by
    rw [hf0, hfN, hNt, ENNReal.ofReal_mul hb₂.le, ← hlenQ tu tv hatu htuv.le htvb]
    exact hwit
  obtain ⟨i, hiN, hsel⟩ := o1witTrialB_select B (cappedConstraint (0 : Space d) R) f hwit'
  have hτi : τ i = tu + i * t' := hτle i hiN.le
  have hτi1 : τ (i + 1) = tu + ((i + 1 : ℕ) : ℝ) * t' := hτle (i + 1) hiN
  have hτlt : τ i ≤ τ (i + 1) := by
    rw [hτi, hτi1]; push_cast; nlinarith
  have hτab : ∀ k, τ k ∈ Icc a b := fun k => ⟨hatu.trans (hτmem k).1, (hτmem k).2.trans htvb⟩
  set u' : Space d := Q (τ i) with hu'def
  set v' : Space d := Q (τ (i + 1)) with hv'def
  have hband' : ∀ k, R ≤ cubicalRadius (Q (τ k)) ∧ cubicalRadius (Q (τ k)) ≤ 2 * R := by
    intro k
    have := hband (τ k) (hτmem k)
    simpa only [sub_zero] using this
  -- geodesic contacts and the menu access
  have hlenL : A.len Q a b ≤ ENNReal.ofReal (AH * s) := by
    rw [hlenQ a b le_rfl hab le_rfl]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcontact : ∀ k, S08GeodesicContact A R (AH * s) (Q (τ k)) := fun k =>
    ⟨a, b, P, hab, hgeo, hcont, hlenL, hPa, hPb, τ k, hτab k, rfl⟩
  have hacc' : ∀ k, ∃ w ∈ s08gaMenu d Mw,
      cubicalRadius (R • HigherDimLFPP.ratPt w - Q (τ k)) ≤ R / 8 ∧
      ∃ (hx : Q (τ k) ∈ (cappedConstraint (0 : Space d) R)) (hq : R • HigherDimLFPP.ratPt w ∈ (cappedConstraint (0 : Space d) R)),
        A.internal (cappedConstraint (0 : Space d) R) (⟨Q (τ k), hx⟩, ⟨R • HigherDimLFPP.ratPt w, hq⟩) ≤ ENNReal.ofReal (η * s) := by
    intro k
    obtain ⟨w, hw, hloc, hx, hq, hint⟩ := hacc (AH * s) (Q (τ k))
      (by rw [sub_zero]; exact (hband' k).1) (by rw [sub_zero]; exact (hband' k).2) (hcontact k)
    exact ⟨w, hw, hloc, hx, hq, hint.trans (ENNReal.ofReal_le_ofReal hcost)⟩
  obtain ⟨w₁, hw₁, hloc₁, hx₁, hq₁, hint₁⟩ := hacc' i
  obtain ⟨w₂, hw₂, hloc₂, hx₂, hq₂, hint₂⟩ := hacc' (i + 1)
  set q₁ : Space d := R • HigherDimLFPP.ratPt w₁ with hq₁def
  set q₂ : Space d := R • HigherDimLFPP.ratPt w₂ with hq₂def
  -- radii of the menu points
  have hrad : ∀ (k : ℕ) (q : Space d), cubicalRadius (q - Q (τ k)) ≤ R / 8 →
      7 * R / 8 ≤ cubicalRadius q ∧ cubicalRadius q ≤ 17 * R / 8 := by
    intro k q hq
    have t1 := cubicalRadius_sub_le q (Q (τ k)) 0
    have t2 := cubicalRadius_sub_le (Q (τ k)) q 0
    have t3 := cubicalRadius_sub_comm (Q (τ k)) q
    simp only [sub_zero] at t1 t2
    have := hband' k
    constructor <;> linarith
  have hr₁ := hrad i q₁ hloc₁
  have hr₂ := hrad (i + 1) q₂ hloc₂
  have hM : ∀ w : Fin d → ℚ, 7 * R / 8 ≤ cubicalRadius (R • HigherDimLFPP.ratPt w) →
      cubicalRadius (R • HigherDimLFPP.ratPt w) ≤ 17 * R / 8 →
      HigherDimLFPP.ratPt w ∈ o1witTrialBM₀ d := by
    intro w h1 h2
    rw [i11_cubicalRadius_smul, abs_of_pos hR] at h1 h2
    refine ⟨?_, ?_⟩
    · by_contra hn
      push Not at hn
      have := mul_lt_mul_of_pos_left hn hR
      linarith
    · by_contra hn
      push Not at hn
      have := mul_lt_mul_of_pos_left hn hR
      linarith
  -- B-costs of the accesses
  have hηs : 0 ≤ η * s := by positivity
  have hB₁ := o1witTrialB_access_B hcs hlo (cappedConstraint (0 : Space d) R) (⟨u', hx₁⟩, ⟨q₁, hq₁⟩) hint₁
  have hB₂ := o1witTrialB_access_B hcs hlo (cappedConstraint (0 : Space d) R) (⟨v', hx₂⟩, ⟨q₂, hq₂⟩) hint₂
  -- the window
  set τs : ℝ := t' / s with hτsdef
  have hτs_lo : am / N ≤ τs := by
    rw [hτsdef, ht'def, div_div, le_div_iff₀ (by positivity)]
    calc am / N * (N * s) = am * s := by field_simp
      _ ≤ ℓm := hℓmlo
  have hτs_hi : τs ≤ AH / N := by
    rw [hτsdef, ht'def, div_div, div_le_iff₀ (by positivity)]
    calc ℓm ≤ AH * s := hℓmhi
      _ = AH / N * (N * s) := by field_simp
  have hcoef : 0 < b₂ - 1 / c₀ := by
    have h1 : 0 < g + η * (4 / c₀ + 2 / cs) := by positivity
    have h2 : 0 < (b₂ - 1 / c₀) * am / N := lt_of_lt_of_le h1 hgap
    by_contra hn
    push Not at hn
    have : (b₂ - 1 / c₀) * am / N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn ham.le) hNr.le
    linarith
  set lo : ℝ := (τs + 4 * η) / c₀ with hlodef
  set hi : ℝ := b₂ * τs - 2 * η / cs with hhidef
  have hτs0 : 0 < τs := by positivity
  have hlo0 : 0 < lo := by positivity
  have hclo : c₀ * lo = τs + 4 * η := by rw [hlodef]; exact mul_div_cancel₀ _ hc₀.ne'
  have hτss : τs * s = t' := by rw [hτsdef]; exact div_mul_cancel₀ _ hs.ne'
  have hgaplo : lo + g ≤ hi := by
    have h1 : (b₂ - 1 / c₀) * am / N ≤ (b₂ - 1 / c₀) * τs := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hτs_lo hcoef.le
    have h2 : hi - lo = (b₂ - 1 / c₀) * τs - η * (4 / c₀ + 2 / cs) := by
      rw [hhidef, hlodef]; ring
    linarith
  have hhiβ : hi < β := by
    have h1 : b₂ * τs ≤ b₂ * AH / N := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hτs_hi hb₂.le
    have h2 : 0 < 2 * η / cs := by positivity
    rw [hhidef]; linarith
  set n : ℕ := ⌈lo / g⌉₊ with hndef
  have hn1 : lo ≤ n * g := by
    have := Nat.le_ceil (lo / g)
    rw [div_le_iff₀ hg] at this
    exact this
  have hn2 : (n : ℝ) * g < lo + g := by
    have := Nat.ceil_lt_add_one (div_nonneg hlo0.le hg.le)
    rw [← hndef] at this
    have h3 : (n : ℝ) * g < (lo / g + 1) * g := mul_lt_mul_of_pos_right this hg
    rw [add_mul, div_mul_cancel₀ lo hg.ne', one_mul] at h3
    exact h3
  have hnpos : 1 ≤ n := by
    rw [hndef, Nat.one_le_ceil_iff]; positivity
  have hng_hi : (n : ℝ) * g ≤ hi := by linarith
  -- the upper path in the trial region
  set Reg : Set (Space d) := (fun z => (0 : Space d) + R • z) '' o1witTrialBM₀ d with hRegdef
  have hη2s : 2 * η * s ≤ ℓ * s := mul_le_mul_of_nonneg_right hη2 hs.le
  have hlt2 : ∀ (k : ℕ) (q : Space d) (hx : Q (τ k) ∈ (cappedConstraint (0 : Space d) R)) (hq : q ∈ (cappedConstraint (0 : Space d) R)),
      A.internal (cappedConstraint (0 : Space d) R) (⟨Q (τ k), hx⟩, ⟨q, hq⟩) ≤ ENNReal.ofReal (η * s) →
      internalEDist (A.pt '' Reg) (A.pt (Q (τ k))) (A.pt q) < ENNReal.ofReal (2 * η * s) := by
    intro k q hx hq h
    refine o1witTrialB_region_lt hAval hR hc3 hc4 hη2s (K := cappedConstraint (0 : Space d) R) ⟨Q (τ k), hx⟩ ⟨q, hq⟩
      (hband' k).1 (hband' k).2 (h.trans_lt ?_)
    have hηs' : 0 < η * s := mul_pos hη hs
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hA₁ := hlt2 i q₁ hx₁ hq₁ hint₁
  have hA₂ := hlt2 (i + 1) q₂ hx₂ hq₂ hint₂
  have hpiece : internalEDist (A.pt '' Reg) (A.pt u') (A.pt v') ≤ ENNReal.ofReal t' := by
    have hsub : Icc (τ i) (τ (i + 1)) ⊆ Icc a b := Icc_subset_Icc (hτab i).1 (hτab (i + 1)).2
    have hsub' : Icc (τ i) (τ (i + 1)) ⊆ Icc tu tv := Icc_subset_Icc (hτmem i).1 (hτmem (i + 1)).2
    have h1 := internalEDist_le_curveLength (Y := A.pt '' Reg) (P := A.pt ∘ Q) hτlt
      (hgeo.1.2.mono hsub) fun t ht => ⟨Q t, by
        have := hband t (hsub' ht)
        simp only [sub_zero] at this
        exact o1witTrialB_mem_region hR (by linarith [this.1]) (by linarith [this.2]), rfl⟩
    calc internalEDist (A.pt '' Reg) (A.pt u') (A.pt v') ≤ curveLength (A.pt ∘ Q) (τ i) (τ (i + 1)) := h1
      _ = A.len Q (τ i) (τ (i + 1)) := rfl
      _ = ENNReal.ofReal (τ (i + 1) - τ i) := hlenQ _ _ (hτab i).1 hτlt (hτab (i + 1)).2
      _ = ENNReal.ofReal t' := by rw [hτi, hτi1]; push_cast; ring_nf
  have hupper : o1wmCsi A Reg q₁ q₂ < ENNReal.ofReal (c₀ * (n * g) * s) := by
    rw [o1wm_csi_eq_internalEDist]
    have hReg : A.pt '' Reg = Reg := Set.image_id Reg
    calc internalEDist (A.pt '' Reg) (A.pt q₁) (A.pt q₂)
        ≤ internalEDist (A.pt '' Reg) (A.pt q₁) (A.pt u') +
            (internalEDist (A.pt '' Reg) (A.pt u') (A.pt v') +
              internalEDist (A.pt '' Reg) (A.pt v') (A.pt q₂)) :=
          (internalEDist_triangle _ _ _ _).trans (add_le_add le_rfl (internalEDist_triangle _ _ _ _))
      _ ≤ internalEDist (A.pt '' Reg) (A.pt q₁) (A.pt u') +
            (ENNReal.ofReal t' + ENNReal.ofReal (2 * η * s)) :=
          add_le_add le_rfl (add_le_add hpiece hA₂.le)
      _ < ENNReal.ofReal (2 * η * s) + (ENNReal.ofReal t' + ENNReal.ofReal (2 * η * s)) := by
          rw [internalEDist_comm]
          exact ENNReal.add_lt_add_right (by finiteness) hA₁
      _ = ENNReal.ofReal (c₀ * lo * s) := by
          rw [← ENNReal.ofReal_add ht'0.le (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1
          rw [hclo, add_mul, hτss]
          ring
      _ ≤ ENNReal.ofReal (c₀ * (n * g) * s) := by
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 hc₀.le) hs.le)
  -- the endpoint test
  have hlower : ENNReal.ofReal ((n * g) * s) < o1wmCsi B (cappedConstraint (0 : Space d) R) q₁ q₂ := by
    have e : o1wmCsi B (cappedConstraint (0 : Space d) R) q₁ q₂ = B.internal (cappedConstraint (0 : Space d) R) (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩) := by
      rw [o1wm_csi_eq_internalEDist]; rfl
    rw [e]
    by_contra hn
    push Not at hn
    have hhi0 : 0 < hi := by linarith
    have hhis : 0 ≤ hi * s := by positivity
    have hle : B.internal (cappedConstraint (0 : Space d) R) (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩) ≤ ENNReal.ofReal (hi * s) :=
      hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hng_hi hs.le))
    have htri : B.internal (cappedConstraint (0 : Space d) R) (f i, f (i + 1)) ≤ B.internal (cappedConstraint (0 : Space d) R) (⟨u', hx₁⟩, ⟨q₁, hq₁⟩) +
        B.internal (cappedConstraint (0 : Space d) R) (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩) + B.internal (cappedConstraint (0 : Space d) R) (⟨q₂, hq₂⟩, ⟨v', hx₂⟩) := by
      have e1 : f i = ⟨u', hx₁⟩ := Subtype.ext rfl
      have e2 : f (i + 1) = ⟨v', hx₂⟩ := Subtype.ext rfl
      rw [e1, e2]
      exact (B.internal_triangle _ _ ⟨q₂, hq₂⟩ _).trans
        (add_le_add (B.internal_triangle _ _ _ _) le_rfl)
    have hB₂' : B.internal (cappedConstraint (0 : Space d) R) (⟨q₂, hq₂⟩, ⟨v', hx₂⟩) ≤ ENNReal.ofReal (η * s / cs) := by
      rw [B.internal_comm]; exact hB₂
    have hsum : B.internal (cappedConstraint (0 : Space d) R) (f i, f (i + 1)) ≤ ENNReal.ofReal (b₂ * t') := by
      refine htri.trans ((add_le_add (add_le_add hB₁ hle) hB₂').trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) hhis, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      congr 1
      rw [hhidef, sub_mul, mul_assoc, hτss]
      ring
    exact absurd hsel (not_lt.2 hsum)
  -- the exit test
  have hexit : ∀ y ∈ o1wExit 0 R, ENNReal.ofReal (β * s) ≤ o1wmCsi B (cappedConstraint (0 : Space d) R) q₁ y := by
    intro y hy
    have hyK : y ∈ (cappedConstraint (0 : Space d) R) := by
      rcases hy with h | h <;> rw [sub_zero] at h <;>
        exact o1witTrialB_mem_cap (by rw [h]; linarith) (by rw [h]; linarith)
    have e : o1wmCsi B (cappedConstraint (0 : Space d) R) q₁ y = B.internal (cappedConstraint (0 : Space d) R) (⟨q₁, hq₁⟩, ⟨y, hyK⟩) := by
      rw [o1wm_csi_eq_internalEDist]; rfl
    rw [e]
    have hb1 := o1witTrialB_cross_of_upper hCu hup hc1
    have hb2 := o1witTrialB_cross_of_upper hCu hup hc2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (o1witTrialB_exit_le hBval hR hb1 hb2 (cappedConstraint (0 : Space d) R) ⟨q₁, hq₁⟩ ⟨y, hyK⟩ hr₁.1 hr₁.2 hy)
    rw [le_div_iff₀ hCu]
    calc β * s * Cu = (β * Cu) * s := by ring
      _ ≤ ℓ * s := mul_le_mul_of_nonneg_right hβ hs.le
  exact ⟨w₁, hw₁, w₂, hw₂, hM w₁ hr₁.1 hr₁.2, hM w₂ hr₂.1 hr₂.2, n, hnpos, by linarith,
    hlower, hexit, hupper⟩

end PositiveQMetric
