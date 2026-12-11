import PositiveQMetric.S18.EIngrCross
import PositiveQMetric.S18.EIngrGauss
import PositiveQMetric.S18.AssemblyGoodFacts
import PositiveQMetric.S14.Endpoint
import PositiveQMetric.S18.C7Rev3

/-!
# EscG: the escape shell (E) from a global mesoscopic event (QAUDIT-9 §M2, ruling Q70)

QAUDIT-9 §M adopted route (ii): (E) at every heavy-bin label follows deterministically from one
global mesoscopic event, which is small by Lemma 13.2's polynomial lower tail and Gaussian minima
on the mesoscopic lattice. This file proves §M's producer and its deterministic link.

* `c7EscGEvent`, `T18F4EscG`: §M2's definitions, verbatim.
* **`escG_holds : T18F4EscG p`** (no hypothesis), from §M's three sub-lemmas:
  - G1 `eingr_canonical_annulus_rate` (`S18/EIngrCross.lean`; LFPP inverse moments of every order,
    `S11InverseCrossingLFPP`, through the open-miss limit argument of
    `s21sq_canonical_annulus_uniformA`);
  - G2 `escg_shell_rate`: the same tail at every scale and centre in `D`'s own profile unit
    (`eingr_canonical_annulus_rate_of_profile` and the translation step `escg_shellEvent_le`);
  - G3 the Gaussian minimum on the lattice: per point `egauss_tail` (`S18/EIngrGauss.lean`) with
    Lemma 2.1's variance bound, union over `≤ (27 R/s)^d` lattice points.
* **`c7EscG_escapeShell`**: §M's link, with ONE added hypothesis
  `hballs : MetricBallsBoundedInput (D ω).toExtMetric`. §M's typed form only has
  `ω ∈ s18GoodField p D`, which gives the length property but not the Euclidean continuity of
  finite-length curves that the crossing argument `S13.radialCross_le_dist` needs (`D` is an
  arbitrary rule there). Bounded balls give it (`escg_curve_continuous`), and hold a.s. for
  canonical rules (`I13CanonicalBoundedBallsInput_holdsA`).
* `c7EscGEventB` (the event plus that null set), `T18F4EscGB`, `escGB_holds`,
  `c7EscG_escapeShellB`: the same producer and link with the null set absorbed in the event, so the
  link takes exactly §M's hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces

/-! ## §1. §M2's definitions -/

/-- (E)'s global bad event. `s = t18MesoRadius R (c7Nν ε ν)/2`; centres on the lattice of mesh `s/4` in
`{|y|_∞ ≤ 3R}`; the cube shell `[5s/4, 7s/4]` about `y` has `D`-crossing below `m·ε^{θ₀}·u_R(0)`. -/
def c7EscGEvent (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ν θ₀ m ε R : ℝ) : Set (Distribution p.d) :=
  {ω | ∃ k : Fin p.d → ℤ,
    cubicalRadius (gridPoint (t18MesoRadius R (c7Nν ε ν) / 8) k) ≤ 3 * R ∧
    ∃ x w : Space p.d,
      cubicalRadius (x - gridPoint (t18MesoRadius R (c7Nν ε ν) / 8) k) =
        5 / 8 * t18MesoRadius R (c7Nν ε ν) ∧
      cubicalRadius (w - gridPoint (t18MesoRadius R (c7Nν ε ν) / 8) k) =
        7 / 8 * t18MesoRadius R (c7Nν ε ν) ∧
      (D ω).toExtMetric (x, w) < ENNReal.ofReal (m * ε ^ θ₀ * i11RawUnit p c R 0 ω)}

/-- EscG (replaces EscC7 as (E)'s producer). `ν₀` depends on `p, θ₀` only. -/
def T18F4EscG (p : Parameters) : Prop :=
  0 < Q p → ∀ θ₀ : ℝ, 0 < θ₀ → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ ≤ 1 ∧
    ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, I11RescalingProfile p E c → ∀ ν : ℝ, 0 < ν → ν < ν₀ → ∀ m η : ℝ, 0 < η →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (c7EscGEvent p D c ν θ₀ m ε R) ≤ η

/-! ## §2. G2: the polynomial tail at every scale and centre -/

/-- The shell event at centre `y`: some pair `ρ(x − y) = a`, `ρ(w − y) = b` has `A`-distance below
`t·u(s, y)`. -/
def escgShellEvent (p : Parameters) (A : Rule p) (c : ℝ → ℝ) (y : Space p.d) (a b s t : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ ∀ x w : Space p.d, cubicalRadius (x - y) = a → cubicalRadius (w - y) = b →
    ENNReal.ofReal (t * i11RawUnit p c s y h) ≤ i11Metric A h (x, w)}

/-- **One translation step for a general annulus** (as `c7r_crossEvent_le`). -/
theorem escg_shellEvent_le (p : Parameters) {A : Rule p} (hA : Canonical p A) (c : ℝ → ℝ)
    {y y' v : Space p.d} (hy : y' + v = y) (a b : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    i11Law p (escgShellEvent p A c y a b s t) ≤ i11Law p (escgShellEvent p A c y' a b s t) := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ escgShellEvent p A c y a b s t →
      h ∈ tlShift v ⁻¹' escgShellEvent p A c y' a b s t := by
    filter_upwards [tl_canonical_shift p hA v, tl_ae_sphereAvg_shift p v y hs] with h hAh hu hW
    have hy' : y - v = y' := by rw [← hy, add_sub_cancel_right]
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hunit : i11RawUnit p c s y h = l * i11RawUnit p c s y' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hy', mul_add, Real.exp_add]
      ring
    simp only [escgShellEvent, mem_preimage, mem_ofPred_eq] at hW ⊢
    intro hcross
    apply hW
    intro x w hx hw
    have hx' : cubicalRadius ((x - v) - y') = a := by
      rw [← hy', sub_sub_sub_cancel_right]; exact hx
    have hw' : cubicalRadius ((w - v) - y') = b := by
      rw [← hy', sub_sub_sub_cancel_right]; exact hw
    have h1 := hcross (x - v) (w - v) hx' hw'
    have hAxy := hAh (x - v) (w - v)
    rw [sub_add_cancel, sub_add_cancel] at hAxy
    change ENNReal.ofReal (t * i11RawUnit p c s y h) ≤ A h (x, w)
    rw [hAxy, hunit, show t * (l * i11RawUnit p c s y' (tlShift v h)) =
      l * (t * i11RawUnit p c s y' (tlShift v h)) by ring, ENNReal.ofReal_mul hl0.le]
    gcongr
    exact h1
  calc i11Law p (escgShellEvent p A c y a b s t)
      ≤ i11Law p (tlShift v ⁻¹' escgShellEvent p A c y' a b s t) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (escgShellEvent p A c y' a b s t) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (escgShellEvent p A c y' a b s t) := by rw [tl_map_shift p v]

/-- **G2: Lemma 13.2's lower tail with a polynomial rate, at every scale and centre** (`D`'s own
profile `c`): for `0 < α < β` and every order `m > 0` there is `C ≥ 0` with
`P(some pair on {ρ(· − y) = αs} × {ρ(· − y) = βs} has D-distance < t·u(s, y)) ≤ C·t^m`. -/
theorem escg_shell_rate (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 < s → ∀ y : Space p.d,
      i11Law p (escgShellEvent p D c y (α * s) (β * s) s t) ≤ ENNReal.ofReal (C * t ^ m) := by
  obtain ⟨K, hK, hX⟩ := eingr_canonical_annulus_rate_of_profile (s21sq_xferA_of_pos p hQ) hc
    hα hαβ hm
  refine ⟨K, hK, fun t ht s hs y => ?_⟩
  calc i11Law p (escgShellEvent p D c y (α * s) (β * s) s t)
      ≤ i11Law p (escgShellEvent p D c 0 (α * s) (β * s) s t) :=
        escg_shellEvent_le p hD c (zero_add y) _ _ hs t
    _ ≤ i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = α * s → cubicalRadius y = β * s →
          ENNReal.ofReal (t * i11RawUnit p c s 0 h) ≤ i11Metric D h (x, y)} := by
        refine measure_mono fun h hh hgood => hh ?_
        intro x w hx hw
        rw [sub_zero] at hx hw
        exact hgood x w hx hw
    _ ≤ ENNReal.ofReal (K * t ^ m) := hX t ht s hs

/-! ## §3. The mesoscopic radius and the lattice -/

/-- `64^{c7Nν ε ν} < 64·ε^{−ν}` for `0 < ε < 1`, `ν ≥ 0`. -/
theorem escg_pow_lt {ε ν : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν : 0 ≤ ν) :
    (64 : ℝ) ^ (c7Nν ε ν) < 64 * (ε ^ ν)⁻¹ := by
  have hx : 0 ≤ ν * Real.logb 64 ε⁻¹ :=
    mul_nonneg hν (Real.logb_nonneg (by norm_num) (one_le_inv₀ hε |>.mpr hε1.le))
  have hN : ((c7Nν ε ν : ℕ) : ℝ) < ν * Real.logb 64 ε⁻¹ + 1 := by
    unfold c7Nν; exact Nat.ceil_lt_add_one hx
  rw [← Real.rpow_natCast]
  calc (64 : ℝ) ^ ((c7Nν ε ν : ℕ) : ℝ) < (64 : ℝ) ^ (ν * Real.logb 64 ε⁻¹ + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hN
    _ = (64 : ℝ) ^ (ν * Real.logb 64 ε⁻¹) * 64 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ = (ε ^ ν)⁻¹ * 64 := by
        rw [mul_comm ν, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64),
          Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε), Real.inv_rpow hε.le]
    _ = 64 * (ε ^ ν)⁻¹ := by ring

/-- **Bounds on the mesoscopic radius** `M = t18MesoRadius R (c7Nν ε ν)`:
`ε^ν R/1024 < M ≤ 4ε^ν R` and `M ≤ 4R`. -/
theorem escg_meso_bounds {ε ν R : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν : 0 ≤ ν) (hR : 0 < R) :
    ε ^ ν * R / 1024 < t18MesoRadius R (c7Nν ε ν) ∧
      t18MesoRadius R (c7Nν ε ν) ≤ 4 * (ε ^ ν * R) ∧ t18MesoRadius R (c7Nν ε ν) ≤ 4 * R := by
  obtain ⟨h1, h2⟩ := o15ex_j0_bounds hR (c7Nν ε ν)
  have hεν : 0 < ε ^ ν := Real.rpow_pos_of_pos hε ν
  have hP := escg_pow_lt hε hε1 hν
  have h64 : (0 : ℝ) < (64 : ℝ) ^ (c7Nν ε ν) := pow_pos (by norm_num) _
  have h1' : (1 : ℝ) ≤ (64 : ℝ) ^ (c7Nν ε ν) := one_le_pow₀ (by norm_num)
  refine ⟨?_, c7r3_meso_le hε hR, ?_⟩
  · unfold t18MesoRadius
    have hlow : ε ^ ν * R / 4096 < R / 64 ^ (c7Nν ε ν + 1) := by
      rw [pow_succ, div_lt_div_iff₀ (by norm_num) (by positivity)]
      have : (64 : ℝ) ^ (c7Nν ε ν) * 64 * ε ^ ν < 4096 := by
        have := mul_lt_mul_of_pos_right hP hεν
        rw [mul_assoc 64, inv_mul_cancel₀ hεν.ne', mul_one] at this
        nlinarith
      nlinarith
    linarith
  · unfold t18MesoRadius
    have : R / 64 ^ (c7Nν ε ν) ≤ R := div_le_self hR.le h1'
    linarith

/-- Lattice points of cubical radius `≤ B` have index in `{−⌈B/u⌉, …, ⌈B/u⌉}^d`. -/
theorem escg_gridIndex_mem {d : ℕ} {u B : ℝ} (hu : 0 < u) {k : Fin d → ℤ}
    (hk : cubicalRadius (gridPoint u k) ≤ B) : k ∈ gridIndex d ⌈B / u⌉₊ := by
  rw [gridIndex, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 : |(k i : ℝ) * u| ≤ B := by
    have := norm_le_pi_norm (fun j : Fin d => (gridPoint u k) j) i
    rw [Real.norm_eq_abs] at this
    have e : (gridPoint u k) i = (k i : ℝ) * u := by simp [gridPoint]
    rw [← e]
    exact this.trans hk
  rw [abs_mul, abs_of_pos hu] at h1
  have h3 : |(k i : ℝ)| ≤ B / u := by rw [le_div_iff₀ hu]; exact h1
  have h4 : B / u ≤ (⌈B / u⌉₊ : ℝ) := Nat.le_ceil _
  rw [abs_le] at h3
  constructor
  · have : (-(((⌈B / u⌉₊ : ℕ) : ℤ) : ℝ)) ≤ ((k i : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((k i : ℤ) : ℝ) ≤ (((⌈B / u⌉₊ : ℕ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-! ## §4. The deterministic link -/

/-- **Bounded metric balls make finite-length curves Euclidean continuous** (a finite-length curve
stays in one metric ball, hence in a Euclidean ball; then `continuousOn_ambient_of_bounded`). -/
theorem escg_curve_continuous {X : Type*} [MetricSpace X] [ProperSpace X] (D : LSCMetric X)
    (hB : MetricBallsBoundedInput D.toExtMetric) {P : ℝ → X} (hP : D.toExtMetric.IsCurve P 0 1)
    (hl : D.toExtMetric.len P 0 1 < ⊤) : ContinuousOn P (Icc 0 1) := by
  obtain ⟨r, hr⟩ := (hB (P 0) _ hl).subset_closedBall (P 0)
  refine S14.continuousOn_ambient_of_bounded D hP.2 (x := P 0) (R := r) fun t ht => ?_
  have h1 : D.toExtMetric (P 0, P t) ≤ D.toExtMetric.len P 0 1 := by
    refine (D.toExtMetric.le_len P ht.1).trans ?_
    rw [← D.toExtMetric.len_add P ht.1 ht.2]
    exact le_self_add
  exact hr h1

/-- **The deterministic link (§M2), with bounded metric balls at `ω`**: off the event
`c7EscGEvent … (2·mE)`, (E) holds at every label of a heavy bin (unit `u_i ≤ 2q·u_R(0)`,
`q ≤ ε^{θ₀}`) whose centre lies in `{ρ ≤ 2R}` and whose radius is at most `M/8`. -/
theorem c7EscG_escapeShell {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ν θ₀ mE ε R B₀ : ℝ}
    {nc J : ℕ} {b : ℕ × Fin nc × Fin J × ℕ} {ω : Distribution p.d} (hg : ω ∈ s18GoodField p D)
    (hballs : MetricBallsBoundedInput (D ω).toExtMetric)
    (hω : ω ∉ c7EscGEvent p D c ν θ₀ (2 * mE) ε R) (hmE : 0 ≤ mE) (_hε : 0 < ε) (hR : 0 < R)
    (hcR : 0 ≤ c R) (hb : b ∈ assemblyBins nc J B₀ θ₀ ε) (S0 : Finset (T18C4Lab p.d))
    (hband : ∀ i ∈ S0, cubicalRadius i.1 ≤ 2 * R)
    (hrad : ∀ i ∈ S0, 8 * t18c4radR i ≤ t18MesoRadius R (c7Nν ε ν))
    (hbin : ∀ i ∈ S0, i11RawUnit p c (t18c4radR i) i.1 ω ≤
      2 * assemblyQ b * i11RawUnit p c R 0 ω) :
    c7EscapeShell p D c ν mE ε R ω S0 := by
  intro i hi
  set M := t18MesoRadius R (c7Nν ε ν) with hM
  have hM0 : 0 < M := by rw [hM]; unfold t18MesoRadius; positivity
  have hM4 : M ≤ 4 * R := by
    have h1 := (o15ex_j0_bounds hR (c7Nν ε ν)).1
    have h1' : (1 : ℝ) ≤ (64 : ℝ) ^ (c7Nν ε ν) := one_le_pow₀ (by norm_num)
    have : R / 64 ^ (c7Nν ε ν) ≤ R := div_le_self hR.le h1'
    rw [hM]; unfold t18MesoRadius; linarith
  refine ⟨M / 2, by linarith [hrad i hi], by linarith, ?_⟩
  intro x w hx hw
  obtain ⟨k, -, hk⟩ := exists_gridPoint_near (u := M / 8) (by positivity) (hband i hi)
  set y := gridPoint (M / 8) k with hy
  have hzy : cubicalRadius (y - i.1) ≤ M / 16 := by
    rw [cubicalRadius_sub_comm]; linarith [hk]
  have hy3 : cubicalRadius (gridPoint (M / 8) k) ≤ 3 * R := by
    have h := cubicalRadius_sub_le y i.1 0
    simp only [sub_zero] at h
    linarith [hband i hi]
  -- off the event
  have hoff : ∀ x' w' : Space p.d, cubicalRadius (x' - y) = 5 / 8 * M →
      cubicalRadius (w' - y) = 7 / 8 * M →
      ENNReal.ofReal (2 * mE * ε ^ θ₀ * i11RawUnit p c R 0 ω) ≤ (D ω).toExtMetric (x', w') := by
    intro x' w' hx' hw'
    by_contra hlt
    exact hω ⟨k, hy3, x', w', hx', hw', lt_of_not_ge hlt⟩
  -- the crossing of the lattice shell
  have hcont : ∀ {P : ℝ → Space p.d}, (D ω).toExtMetric.IsCurve P 0 1 →
      (D ω).toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1) :=
    fun hP hl => escg_curve_continuous (D ω) hballs hP hl
  have hf : Continuous fun q : Space p.d => cubicalRadius (q - y) :=
    i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)
  have hxle : cubicalRadius (x - y) ≤ 5 / 8 * M := by
    have h := cubicalRadius_sub_le x i.1 y
    have hzy' : cubicalRadius (i.1 - y) ≤ M / 16 := by rw [cubicalRadius_sub_comm]; exact hzy
    linarith
  have hwge : 7 / 8 * M ≤ cubicalRadius (w - y) := by
    have h := cubicalRadius_sub_le w y i.1
    linarith
  have hrad' := S13.radialCross_le_dist (D ω) hg.2.1 hcont hf
    (by linarith : 5 / 8 * M ≤ 7 / 8 * M) hxle hwge
  -- the units
  have hq : assemblyQ b ≤ ε ^ θ₀ := (Finset.mem_filter.mp hb).2
  have huR : 0 ≤ i11RawUnit p c R 0 ω := mul_nonneg hcR (Real.exp_pos _).le
  have hunit : mE * i11RawUnit p c (t18c4radR i) i.1 ω ≤
      2 * mE * ε ^ θ₀ * i11RawUnit p c R 0 ω := by
    calc mE * i11RawUnit p c (t18c4radR i) i.1 ω
        ≤ mE * (2 * assemblyQ b * i11RawUnit p c R 0 ω) := mul_le_mul_of_nonneg_left (hbin i hi) hmE
      _ ≤ mE * (2 * ε ^ θ₀ * i11RawUnit p c R 0 ω) := by gcongr
      _ = 2 * mE * ε ^ θ₀ * i11RawUnit p c R 0 ω := by ring
  refine (ENNReal.ofReal_le_ofReal hunit).trans (le_trans ?_ hrad')
  exact le_iInf fun u => le_iInf fun v => hoff u.1 v.1 u.2 v.2

/-! ## §5. The producer -/

/-- **The deterministic core of the producer**: on the lattice shell's crossing bound at the
shell's own unit and the Gaussian increment bound, the crossing beats `m·ε^{θ₀}·u_R(0)`. -/
theorem escg_det {p : Parameters} {c cD : ℝ → ℝ} {ε θ₀ κ ν β s R a m Kc C₁ : ℝ} (y : Space p.d)
    (ω : Distribution p.d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 0 < s) (hsR : s ≤ R)
    (hcR : 0 ≤ c R) (hcDR : 0 < cD R) (hC₁ : 0 < C₁) (hKc : 0 < Kc)
    (hcDs : C₁⁻¹ * (s / R) ^ (p.ξ.1 * Q p + 1) ≤ cD s / cD R)
    (hcc : c R ≤ Kc * cD R) (hratio : ε ^ ν / 2048 ≤ s / R)
    (hinc : -(a * Real.log (R / s)) ≤
      HigherDimLQGMetric.sphereAvg ω s y - HigherDimLQGMetric.sphereAvg ω R 0)
    (hβ : β = p.ξ.1 * Q p + 1 + p.ξ.1 * a) (hβ0 : 0 ≤ β)
    (hexp : κ + ν * β ≤ 3 * θ₀ / 4)
    (hsmall : max m 1 * Kc * C₁ * 2048 ^ β * ε ^ (θ₀ / 4) ≤ 1) :
    m * ε ^ θ₀ * i11RawUnit p c R 0 ω ≤ ε ^ κ * i11RawUnit p cD s y ω := by
  have hR : 0 < R := hs.trans_le hsR
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set ρ : ℝ := s / R with hρ
  have hρ0 : 0 < ρ := div_pos hs hR
  set U : ℝ := i11RawUnit p cD R 0 ω with hU
  have hU0 : 0 < U := mul_pos hcDR (Real.exp_pos _)
  set eR : ℝ := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω R 0) with heR
  -- Step 1: `u_{cD}(s, y) ≥ C₁⁻¹ ρ^β U`
  have hlogρ : Real.log (R / s) = -Real.log ρ := by
    rw [hρ, ← Real.log_inv, inv_div]
  have hexpinc : eR * ρ ^ (p.ξ.1 * a) ≤
      Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω s y) := by
    rw [heR, Real.rpow_def_of_pos hρ0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hinc hξ.le
    rw [hlogρ] at this
    nlinarith
  have hcDs' : C₁⁻¹ * ρ ^ (p.ξ.1 * Q p + 1) * cD R ≤ cD s := by
    rw [le_div_iff₀ hcDR] at hcDs; exact hcDs
  have hstep1 : C₁⁻¹ * ρ ^ β * U ≤ i11RawUnit p cD s y ω := by
    have hρβ : ρ ^ β = ρ ^ (p.ξ.1 * Q p + 1) * ρ ^ (p.ξ.1 * a) := by
      rw [hβ, Real.rpow_add hρ0]
    unfold i11RawUnit
    rw [hU, i11RawUnit, hρβ]
    have hA0 : 0 ≤ C₁⁻¹ * ρ ^ (p.ξ.1 * Q p + 1) * cD R := by positivity
    calc C₁⁻¹ * (ρ ^ (p.ξ.1 * Q p + 1) * ρ ^ (p.ξ.1 * a)) *
          (cD R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω R 0))
        = (C₁⁻¹ * ρ ^ (p.ξ.1 * Q p + 1) * cD R) * (eR * ρ ^ (p.ξ.1 * a)) := by rw [heR]; ring
      _ ≤ cD s * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω s y) :=
          mul_le_mul hcDs' hexpinc (by positivity) (hA0.trans hcDs')
  -- Step 2: `ρ^β ≥ ε^{νβ}/2048^β`
  have hstep2 : ε ^ (ν * β) / 2048 ^ β ≤ ρ ^ β := by
    have h := Real.rpow_le_rpow (by positivity) hratio hβ0
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hε.le] at h
    exact h
  -- Step 3: combine
  have hεθ : ε ^ θ₀ = ε ^ (θ₀ / 4) * ε ^ (3 * θ₀ / 4) := by
    rw [← Real.rpow_add hε]; congr 1; ring
  have h34 : ε ^ (3 * θ₀ / 4) ≤ ε ^ (κ + ν * β) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 hexp
  have hκνβ : ε ^ (κ + ν * β) = ε ^ κ * ε ^ (ν * β) := Real.rpow_add hε _ _
  set mp : ℝ := max m 1 with hmp
  have hmp1 : 1 ≤ mp := le_max_right _ _
  have h2048 : 0 < (2048 : ℝ) ^ β := by positivity
  have huc : i11RawUnit p c R 0 ω ≤ Kc * U := by
    rw [hU]; exact c7r_unit_le hcc 0 ω
  have huc0 : 0 ≤ i11RawUnit p c R 0 ω := mul_nonneg hcR (Real.exp_pos _).le
  have hεθ0 : 0 ≤ ε ^ θ₀ := (Real.rpow_pos_of_pos hε _).le
  calc m * ε ^ θ₀ * i11RawUnit p c R 0 ω
      ≤ mp * ε ^ θ₀ * i11RawUnit p c R 0 ω := by
        gcongr; exact le_max_left _ _
    _ ≤ mp * ε ^ θ₀ * (Kc * U) := by gcongr
    _ = (mp * Kc * C₁ * 2048 ^ β * ε ^ (θ₀ / 4)) * ε ^ (3 * θ₀ / 4) * (C₁⁻¹ / 2048 ^ β * U) := by
        rw [hεθ]; field_simp
    _ ≤ 1 * ε ^ (κ + ν * β) * (C₁⁻¹ / 2048 ^ β * U) := by
        gcongr
    _ = ε ^ κ * (C₁⁻¹ * (ε ^ (ν * β) / 2048 ^ β) * U) := by rw [hκνβ]; ring
    _ ≤ ε ^ κ * (C₁⁻¹ * ρ ^ β * U) := by gcongr
    _ ≤ ε ^ κ * i11RawUnit p cD s y ω := by gcongr


/-! ### Pieces of the producer (kept as separate declarations) -/

/-- Union bound over a finite family of events. -/
theorem escg_union_le (p : Parameters) {ι : Type*} (G : Finset ι) (S : ι → Set (Distribution p.d))
    {q : ℝ} (h : ∀ k ∈ G, i11Law p (S k) ≤ ENNReal.ofReal q) :
    i11Law p (⋃ k ∈ G, S k) ≤ ENNReal.ofReal ((G.card : ℝ) * q) := by
  calc i11Law p (⋃ k ∈ G, S k) ≤ ∑ k ∈ G, i11Law p (S k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ G, ENNReal.ofReal q := Finset.sum_le_sum h
    _ = ENNReal.ofReal ((G.card : ℝ) * q) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

open Classical in
/-- The mesoscopic lattice of §M2: mesh `s/4`, points of cubical radius `≤ 3R`. -/
def escgGrid (p : Parameters) (R s : ℝ) : Finset (Fin p.d → ℤ) :=
  (gridIndex p.d ⌈3 * R / (s / 4)⌉₊).filter (fun k => cubicalRadius (gridPoint (s / 4) k) ≤ 3 * R)

theorem escg_mem_grid {p : Parameters} {R s : ℝ} (hs : 0 < s) {k : Fin p.d → ℤ}
    (hk : cubicalRadius (gridPoint (s / 4) k) ≤ 3 * R) : k ∈ escgGrid p R s := by
  classical
  unfold escgGrid
  exact Finset.mem_filter.mpr ⟨escg_gridIndex_mem (by positivity) hk, hk⟩

theorem escg_grid_radius {p : Parameters} {R s : ℝ} {k : Fin p.d → ℤ} (hk : k ∈ escgGrid p R s) :
    cubicalRadius (gridPoint (s / 4) k) ≤ 3 * R := by
  classical
  unfold escgGrid at hk
  exact (Finset.mem_filter.mp hk).2

/-- The lattice has at most `(27 R/s)^d` points (`0 < s ≤ R`). -/
theorem escg_grid_card (p : Parameters) {R s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    ((escgGrid p R s).card : ℝ) ≤ (27 * (R / s)) ^ p.d := by
  classical
  unfold escgGrid
  refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
  rw [gridIndex_card]
  have hR : 0 < R := hs.trans_le hsR
  have hK : (⌈3 * R / (s / 4)⌉₊ : ℝ) ≤ 12 * (R / s) + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * R / (s / 4) by positivity)
    have e : 3 * R / (s / 4) = 12 * (R / s) := by field_simp; ring
    linarith
  have h1 : 1 ≤ R / s := by rw [le_div_iff₀ hs, one_mul]; exact hsR
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-- Lemma 2.1's variance bound on the lattice: `Var(h_s(y) − h_R(0)) ≤ log(R/s) + K₃` for
`ρ(y) ≤ 3R`, `0 < s ≤ R`. -/
theorem escg_var_le (p : Parameters) :
    ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ {s R : ℝ} (y : Space p.d), 0 < s → s ≤ R → cubicalRadius y ≤ 3 * R →
      Var[fun h : Distribution p.d => HigherDimLQGMetric.sphereAvg h s y -
        HigherDimLQGMetric.sphereAvg h R 0; i11Law p] ≤ Real.log (R / s) + K₃ := by
  obtain ⟨Kv, hKv⟩ := HigherDimLQGMetric.exists_variance_sphereAvg_sub_le (i11_two_le_dim p)
  refine ⟨6 * Real.sqrt p.d + |Kv|, by positivity, fun {s R} y hs hsR hy => ?_⟩
  have hR : 0 < R := hs.trans_le hsR
  have h1 := (hKv (i11_isNormalizedLGF_id p).1 hs hR y 0).1 hsR
  have hn : ‖y - 0‖ / R ≤ 3 * Real.sqrt p.d := by
    rw [sub_zero, div_le_iff₀ hR]
    have := norm_le_sqrt_mul_cubicalRadius y
    nlinarith [Real.sqrt_nonneg (p.d : ℝ)]
  have h2 : max 0 (Real.log (‖y - 0‖ / R)) ≤ 3 * Real.sqrt p.d :=
    max_le (by positivity) ((Real.log_le_self (by positivity)).trans hn)
  have h3 : Kv ≤ |Kv| := le_abs_self _
  refine le_trans h1 ?_
  linarith

/-- The arithmetic of G2's union: `N·C₂·ε^{2d} ≤ η/2`. -/
theorem escg_G2_arith {d : ℕ} (hd : 1 ≤ d) {N Y ε C₂ η : ℝ} (hN : N ≤ (27 * Y) ^ d) (hY : 0 ≤ Y)
    (hYε : Y * ε ≤ 2048) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC₂ : 0 ≤ C₂)
    (hεη : ε ≤ η / (2 * ((55296 : ℝ) ^ d * C₂ + 1))) :
    N * (C₂ * ε ^ (2 * d)) ≤ η / 2 := by
  have h55 : (0 : ℝ) ≤ (55296 : ℝ) ^ d := by positivity
  have h1 : N * ε ^ (2 * d) ≤ (55296 : ℝ) ^ d * ε := by
    calc N * ε ^ (2 * d) ≤ (27 * Y) ^ d * ε ^ (2 * d) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (27 * Y * ε ^ 2) ^ d := by rw [pow_mul, ← mul_pow]
      _ ≤ (55296 * ε) ^ d := by
          apply pow_le_pow_left₀ (by positivity)
          have e : 27 * Y * ε ^ 2 = 27 * (Y * ε) * ε := by ring
          rw [e]; nlinarith
      _ = (55296 : ℝ) ^ d * ε ^ d := mul_pow _ _ _
      _ ≤ (55296 : ℝ) ^ d * ε := by
          gcongr
          exact pow_le_of_le_one hε.le hε1 (by omega)
  have hpos : 0 < 2 * ((55296 : ℝ) ^ d * C₂ + 1) := by
    have := mul_nonneg h55 hC₂; linarith
  have h2 : 2 * ((55296 : ℝ) ^ d * C₂ + 1) * ε ≤ η := by
    rw [le_div_iff₀ hpos] at hεη; linarith
  have h3 : C₂ * ((55296 : ℝ) ^ d * ε) ≤ η / 2 := by nlinarith
  calc N * (C₂ * ε ^ (2 * d)) = C₂ * (N * ε ^ (2 * d)) := by ring
    _ ≤ C₂ * ((55296 : ℝ) ^ d * ε) := mul_le_mul_of_nonneg_left h1 hC₂
    _ ≤ η / 2 := h3

/-- The arithmetic of G3's union: `N·e^{−(aL)²/(2(L+K₃))} ≤ η/2` for `a² = 4d`, `N ≤ (27e^L)^d`,
`L ≥ L₀ ≥ max(1, log(2·27^d e^{2dK₃}/η))`. -/
theorem escg_G3_arith {d : ℕ} (hd : 1 ≤ d) {N L L₀ K₃ a η : ℝ} (hK₃ : 0 ≤ K₃) (hη : 0 < η)
    (ha2 : a ^ 2 = 4 * d) (hL₀1 : 1 ≤ L₀)
    (hL₀ : Real.log (2 * ((27 : ℝ) ^ d * Real.exp (2 * d * K₃)) / η) ≤ L₀) (hL : L₀ ≤ L)
    (hN : N ≤ (27 * Real.exp L) ^ d) :
    N * Real.exp (-(a * L) ^ 2 / (2 * (L + K₃))) ≤ η / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hLK : 0 < L + K₃ := by linarith
  set Cg : ℝ := (27 : ℝ) ^ d * Real.exp (2 * d * K₃) with hCg
  have hCg0 : 0 < Cg := by positivity
  have hexp1 : (d : ℝ) * L + -(a * L) ^ 2 / (2 * (L + K₃)) ≤ 2 * d * K₃ - d * L := by
    have e : (a * L) ^ 2 = 4 * d * L ^ 2 := by rw [mul_pow, ha2]
    rw [e, neg_div]
    have : 2 * d * L - 2 * d * K₃ ≤ 4 * d * L ^ 2 / (2 * (L + K₃)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d) (sq_nonneg K₃)]
    linarith
  have hN' : N ≤ (27 : ℝ) ^ d * Real.exp (d * L) := by
    refine hN.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]
  have hL0e : Real.exp (-L₀) ≤ η / (2 * Cg) := by
    calc Real.exp (-L₀) ≤ Real.exp (-Real.log (2 * Cg / η)) := Real.exp_le_exp.mpr (by linarith)
      _ = η / (2 * Cg) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc N * Real.exp (-(a * L) ^ 2 / (2 * (L + K₃)))
      ≤ (27 : ℝ) ^ d * Real.exp (d * L) * Real.exp (-(a * L) ^ 2 / (2 * (L + K₃))) :=
        mul_le_mul_of_nonneg_right hN' (Real.exp_pos _).le
    _ = (27 : ℝ) ^ d * Real.exp (d * L + -(a * L) ^ 2 / (2 * (L + K₃))) := by
        rw [Real.exp_add]; ring
    _ ≤ (27 : ℝ) ^ d * Real.exp (2 * d * K₃ - d * L) := by gcongr
    _ = Cg * Real.exp (-(d * L)) := by
        rw [hCg, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Cg * Real.exp (-L₀) := by
        gcongr
        nlinarith
    _ ≤ Cg * (η / (2 * Cg)) := by gcongr
    _ = η / 2 := by field_simp

/-- **The scale facts at `s = t18MesoRadius R (c7Nν ε ν)/2`** for `ε < min(1, e^{−(L₀+log 2)/ν})`:
`s > 0`, `log(R/s) ≥ L₀`, `R/s ≤ 2048/ε` and `ε^ν/2048 ≤ s/R`. -/
theorem escg_scale {ε ν R L₀ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hR : 0 < R) (hε₂ : ε < Real.exp (-((L₀ + Real.log 2) / ν))) :
    0 < t18MesoRadius R (c7Nν ε ν) / 2 ∧
      L₀ ≤ Real.log (R / (t18MesoRadius R (c7Nν ε ν) / 2)) ∧
      R / (t18MesoRadius R (c7Nν ε ν) / 2) ≤ 2048 / ε ∧
      ε ^ ν / 2048 ≤ t18MesoRadius R (c7Nν ε ν) / 2 / R := by
  obtain ⟨hMlo, hMhi, -⟩ := escg_meso_bounds hε hε1 hν.le hR
  have hεν : 0 < ε ^ ν := Real.rpow_pos_of_pos hε ν
  have hενle : ε ≤ ε ^ ν := by
    have := Real.rpow_le_rpow_of_exponent_ge hε hε1.le hν1
    rwa [Real.rpow_one] at this
  generalize hs : t18MesoRadius R (c7Nν ε ν) / 2 = s
  have hslo : ε ^ ν * R / 2048 < s := by rw [← hs]; linarith
  have hshi : s ≤ 2 * (ε ^ ν * R) := by rw [← hs]; linarith
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hslo
  refine ⟨hs0, ?_, ?_, ?_⟩
  · have h1 : 1 / (2 * ε ^ ν) ≤ R / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]; nlinarith
    have h2 : Real.log (1 / (2 * ε ^ ν)) = -Real.log 2 - ν * Real.log ε := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hεν.ne', Real.log_rpow hε]; ring
    have h3 : Real.log ε < -((L₀ + Real.log 2) / ν) := by
      rw [← Real.log_exp (-((L₀ + Real.log 2) / ν))]
      exact Real.log_lt_log hε hε₂
    have h4 : L₀ + Real.log 2 < -(ν * Real.log ε) := by
      have := mul_lt_mul_of_pos_left h3 hν
      rw [mul_neg, mul_div_cancel₀ _ hν.ne'] at this
      linarith
    have h5 := Real.log_le_log (by positivity) h1
    rw [h2] at h5
    linarith
  · rw [div_le_div_iff₀ hs0 hε]
    have : ε * R ≤ ε ^ ν * R := mul_le_mul_of_nonneg_right hενle hR.le
    linarith
  · rw [div_le_div_iff₀ (by norm_num) hR]; linarith

/-- **The event sits in the two lattice families** (deterministic): if every lattice increment
above `−aL` forces `m·ε^{θ₀}u_R(0) ≤ t·u_{cD}(s, y)`, then the event is covered by the shell
failures at `t·u_{cD}(s, y)` and the increment failures. -/
theorem escg_event_sub (p : Parameters) (D : Rule p) (c cD : ℝ → ℝ) {ν θ₀ m ε R s t a L : ℝ}
    (hs : s = t18MesoRadius R (c7Nν ε ν) / 2) (hs0 : 0 < s)
    (hdet : ∀ (y : Space p.d) (ω : Distribution p.d), -(a * L) <
      HigherDimLQGMetric.sphereAvg ω s y - HigherDimLQGMetric.sphereAvg ω R 0 →
      m * ε ^ θ₀ * i11RawUnit p c R 0 ω ≤ t * i11RawUnit p cD s y ω) :
    c7EscGEvent p D c ν θ₀ m ε R ⊆
      (⋃ k ∈ escgGrid p R s,
        escgShellEvent p D cD (gridPoint (s / 4) k) (5 / 4 * s) (7 / 4 * s) s t) ∪
      (⋃ k ∈ escgGrid p R s, {h | HigherDimLQGMetric.sphereAvg h s (gridPoint (s / 4) k) -
        HigherDimLQGMetric.sphereAvg h R 0 ≤ -(a * L)}) := by
  have hM8 : t18MesoRadius R (c7Nν ε ν) / 8 = s / 4 := by rw [hs]; ring
  have hM5 : 5 / 8 * t18MesoRadius R (c7Nν ε ν) = 5 / 4 * s := by rw [hs]; ring
  have hM7 : 7 / 8 * t18MesoRadius R (c7Nν ε ν) = 7 / 4 * s := by rw [hs]; ring
  rintro ω ⟨k, hk3, x, w, hx, hw, hlt⟩
  rw [hM8] at hk3 hx hw
  rw [hM5] at hx
  rw [hM7] at hw
  have hkG : k ∈ escgGrid p R s := escg_mem_grid hs0 hk3
  by_contra hcon
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
  obtain ⟨h2, h3⟩ := hcon
  have hc2 := h2 k hkG
  have hc3 := h3 k hkG
  simp only [escgShellEvent, mem_ofPred_eq, not_not] at hc2
  simp only [mem_ofPred_eq, not_le] at hc3
  have hcr := hc2 x w hx hw
  have hd := hdet (gridPoint (s / 4) k) ω hc3
  exact absurd (lt_of_lt_of_le hlt (le_trans (ENNReal.ofReal_le_ofReal hd) hcr)) (lt_irrefl _)

/-- **EscG PROVED** (`T18F4EscG`, QAUDIT-9 §M2): with `ν₀ = min 1 (θ₀/(4(ξQ + 1 + 2ξ√d)))`, for
every `ν < ν₀`, `m` and `η > 0` there is `ε₀ > 0` such that for `ε < ε₀` and every `R > 0`, the
global mesoscopic event `c7EscGEvent` has probability `≤ η`. -/
theorem escG_holds (p : Parameters) : T18F4EscG p := by
  intro hQ θ₀ hθ₀
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd1 : 1 ≤ p.d := by have := i11_two_le_dim p; omega
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ^ 2 = 4 * p.d :=
    ⟨2 * Real.sqrt p.d, by positivity, by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring⟩
  obtain ⟨β, hβ, hβ0⟩ : ∃ β : ℝ, β = p.ξ.1 * Q p + 1 + p.ξ.1 * a ∧ 0 < β :=
    ⟨_, rfl, by positivity⟩
  refine ⟨min 1 (θ₀ / (4 * β)), lt_min one_pos (div_pos hθ₀ (by linarith)), min_le_left _ _, ?_⟩
  intro D E hD hDpre hE hEpre c hc ν hν hνν₀ m η hη
  have hν1 : ν < 1 := lt_of_lt_of_le hνν₀ (min_le_left _ _)
  have hνβ : ν * β ≤ θ₀ / 4 := by
    have h := lt_of_lt_of_le hνν₀ (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h
    linarith
  -- constants
  obtain ⟨cD, hcD, Kc, hKc1, hKc⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hKc1
  obtain ⟨C₁, hC₁, hCr⟩ := t18pdcr_rawProfileRatio hQ hD hcD 1 one_pos
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  obtain ⟨m', hm'0, hκm'⟩ : ∃ m' : ℝ, 0 < m' ∧ θ₀ / 2 * m' = ((2 * p.d : ℕ) : ℝ) :=
    ⟨4 * p.d / θ₀, div_pos (by positivity) hθ₀, by push_cast; field_simp; ring⟩
  obtain ⟨C₂, hC₂, hX2⟩ := escg_shell_rate p hQ hD hcD (α := 5 / 4) (β := 7 / 4)
    (by norm_num) (by norm_num) hm'0
  obtain ⟨K₃, hK₃, hVar⟩ := escg_var_le p
  obtain ⟨A, hA, hA0⟩ : ∃ A : ℝ, A = max m 1 * Kc * C₁ * 2048 ^ β ∧ 0 < A := by
    refine ⟨_, rfl, ?_⟩
    have : 0 < max m 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ,
      L₀ = max 1 (Real.log (2 * ((27 : ℝ) ^ p.d * Real.exp (2 * p.d * K₃)) / η)) := ⟨_, rfl⟩
  have hden : 0 < 2 * ((55296 : ℝ) ^ p.d * C₂ + 1) := by
    have := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 55296) p.d) hC₂; linarith
  obtain ⟨ε₁, hε₁, hε₁0⟩ : ∃ ε₁ : ℝ, ε₁ = A⁻¹ ^ (4 / θ₀) ∧ 0 < ε₁ :=
    ⟨_, rfl, Real.rpow_pos_of_pos (inv_pos.mpr hA0) _⟩
  obtain ⟨ε₂, hε₂, hε₂0⟩ : ∃ ε₂ : ℝ, ε₂ = Real.exp (-((L₀ + Real.log 2) / ν)) ∧ 0 < ε₂ :=
    ⟨_, rfl, Real.exp_pos _⟩
  obtain ⟨ε₃, hε₃, hε₃0⟩ : ∃ ε₃ : ℝ, ε₃ = η / (2 * ((55296 : ℝ) ^ p.d * C₂ + 1)) ∧ 0 < ε₃ :=
    ⟨_, rfl, div_pos hη hden⟩
  refine ⟨min (min (1 / 2) ε₁) (min ε₂ ε₃),
    lt_min (lt_min (by norm_num) hε₁0) (lt_min hε₂0 hε₃0), fun ε hε R hR => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  have hεh : ε < 1 / 2 := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₁ : ε < ε₁ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hεε₂ : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε < ε₃ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε < 1 := by linarith
  -- the scale
  obtain ⟨hs0, hLge, hRs2048, hratio⟩ :=
    escg_scale hε0 hε1 hν hν1.le hR (hε₂ ▸ hεε₂ : ε < Real.exp (-((L₀ + Real.log 2) / ν)))
  generalize hsdef : t18MesoRadius R (c7Nν ε ν) / 2 = s at hs0 hLge hRs2048 hratio
  generalize hLdef : Real.log (R / s) = L at hLge
  have hL1 : 1 ≤ L := le_trans (hL₀ ▸ le_max_left _ _) hLge
  have hRs : R / s = Real.exp L := by rw [← hLdef, Real.exp_log (div_pos hR hs0)]
  have hsR : s ≤ R := by
    have : 1 ≤ R / s := by rw [hRs]; exact Real.one_le_exp (by linarith)
    rwa [le_div_iff₀ hs0, one_mul] at this
  -- the deterministic step
  have hsmall : max m 1 * Kc * C₁ * 2048 ^ β * ε ^ (θ₀ / 4) ≤ 1 := by
    have h1 : ε ^ (θ₀ / 4) ≤ ε₁ ^ (θ₀ / 4) :=
      Real.rpow_le_rpow hε0.le hεε₁.le (by positivity)
    have h2 : ε₁ ^ (θ₀ / 4) = A⁻¹ := by
      rw [hε₁, ← Real.rpow_mul (inv_pos.mpr hA0).le,
        show 4 / θ₀ * (θ₀ / 4) = 1 by field_simp, Real.rpow_one]
    rw [h2] at h1
    rw [← hA]
    calc A * ε ^ (θ₀ / 4) ≤ A * A⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hA0.ne'
  have hdet : ∀ (y : Space p.d) (ω : Distribution p.d), -(a * L) <
      HigherDimLQGMetric.sphereAvg ω s y - HigherDimLQGMetric.sphereAvg ω R 0 →
      m * ε ^ θ₀ * i11RawUnit p c R 0 ω ≤ ε ^ (θ₀ / 2) * i11RawUnit p cD s y ω := by
    intro y ω hinc
    exact escg_det (κ := θ₀ / 2) (ν := ν) y ω hε0 hε1.le hs0 hsR (hc R hR).1.le (hcD R hR).1
      hC₁0 hKc0 (hCr s R hs0 hsR).1 (hKc R hR).2 hratio (by rw [hLdef]; exact hinc.le) hβ
      hβ0.le (by linarith) hsmall
  have hsub := escg_event_sub p D c cD (θ₀ := θ₀) (m := m) (t := ε ^ (θ₀ / 2)) hsdef.symm hs0 hdet
  have hcard := escg_grid_card p hs0 hsR
  -- G2's union
  have hG2 : i11Law p (⋃ k ∈ escgGrid p R s,
      escgShellEvent p D cD (gridPoint (s / 4) k) (5 / 4 * s) (7 / 4 * s) s (ε ^ (θ₀ / 2))) ≤
      ENNReal.ofReal (η / 2) := by
    refine (escg_union_le p _ _ fun k _ =>
      hX2 (ε ^ (θ₀ / 2)) (Real.rpow_pos_of_pos hε0 _) s hs0 (gridPoint (s / 4) k)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hpow : (ε ^ (θ₀ / 2)) ^ m' = ε ^ (2 * p.d) := by
      rw [← Real.rpow_mul hε0.le, hκm', Real.rpow_natCast]
    rw [hpow]
    have hYε : R / s * ε ≤ 2048 := by rw [le_div_iff₀ hε0] at hRs2048; linarith
    exact escg_G2_arith hd1 hcard (div_pos hR hs0).le hYε hε0 hε1.le hC₂ (hε₃ ▸ hεε₃.le)
  -- G3's union
  have hG3 : i11Law p (⋃ k ∈ escgGrid p R s, {h | HigherDimLQGMetric.sphereAvg h s
      (gridPoint (s / 4) k) - HigherDimLQGMetric.sphereAvg h R 0 ≤ -(a * L)}) ≤
      ENNReal.ofReal (η / 2) := by
    refine (escg_union_le p _ _ (q := Real.exp (-(a * L) ^ 2 / (2 * (L + K₃)))) fun k hk => ?_).trans ?_
    · have hV := hVar (gridPoint (s / 4) k) hs0 hsR (escg_grid_radius hk)
      rw [hLdef] at hV
      have hG := egauss_gaussian p hs0 hR (gridPoint (s / 4) k) 0
      exact egauss_tail hG.1 hG.2 hV (by positivity)
    · apply ENNReal.ofReal_le_ofReal
      rw [hRs] at hcard
      exact escg_G3_arith hd1 hK₃ hη ha2 (hL₀ ▸ le_max_left _ _) (hL₀ ▸ le_max_right _ _)
        hLge hcard
  -- assemble
  have hmeas : i11Law p (c7EscGEvent p D c ν θ₀ m ε R) ≤ ENNReal.ofReal η := by
    calc i11Law p (c7EscGEvent p D c ν θ₀ m ε R)
        ≤ i11Law p _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hG2 hG3
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal hη.le hmeas

/-! ## §6. The null set of the link absorbed in the event -/

/-- **§M2's event with the link's null set added** (QAUDIT-9 §M2: "add that null set to the
member"): the fields at which `D` has an unbounded finite metric ball. -/
def c7EscGEventB (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ν θ₀ m ε R : ℝ) :
    Set (Distribution p.d) :=
  c7EscGEvent p D c ν θ₀ m ε R ∪ {ω | ¬ MetricBallsBoundedInput (D ω).toExtMetric}

/-- `T18F4EscG` for the event with the null set added. -/
def T18F4EscGB (p : Parameters) : Prop :=
  0 < Q p → ∀ θ₀ : ℝ, 0 < θ₀ → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ν₀ ≤ 1 ∧
    ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, I11RescalingProfile p E c → ∀ ν : ℝ, 0 < ν → ν < ν₀ → ∀ m η : ℝ, 0 < η →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (c7EscGEventB p D c ν θ₀ m ε R) ≤ η

/-- **EscG with the null set, PROVED**: the added set is null for canonical `D`
(`I13CanonicalBoundedBallsInput_holdsA`), so the bound of `escG_holds` carries over. -/
theorem escGB_holds (p : Parameters) : T18F4EscGB p := by
  intro hQ θ₀ hθ₀
  obtain ⟨ν₀, h0, h1, H⟩ := escG_holds p hQ θ₀ hθ₀
  refine ⟨ν₀, h0, h1, fun {D E} hD hDpre hE hEpre c hc ν hν hνν₀ m η hη => ?_⟩
  obtain ⟨ε₀, hε₀, Hε⟩ := H hD hDpre hE hEpre c hc ν hν hνν₀ m η hη
  refine ⟨ε₀, hε₀, fun ε hε R hR => ?_⟩
  have hnull : i11Law p {ω | ¬ MetricBallsBoundedInput (D ω).toExtMetric} = 0 := by
    rw [← ae_iff]
    exact I13CanonicalBoundedBallsInput_holdsA (s21sq_xferA_of_pos p hQ) D hD
  have heq : i11Law p (c7EscGEventB p D c ν θ₀ m ε R) = i11Law p (c7EscGEvent p D c ν θ₀ m ε R) :=
    le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (measure_mono subset_union_left)
  have h := Hε ε hε R hR
  simp only [Measure.real] at h ⊢
  rw [heq]
  exact h

/-- **The deterministic link with exactly §M2's hypotheses**, off the event with the null set
added. -/
theorem c7EscG_escapeShellB {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ν θ₀ mE ε R B₀ : ℝ}
    {nc J : ℕ} {b : ℕ × Fin nc × Fin J × ℕ} {ω : Distribution p.d} (hg : ω ∈ s18GoodField p D)
    (hω : ω ∉ c7EscGEventB p D c ν θ₀ (2 * mE) ε R) (hmE : 0 ≤ mE) (hε : 0 < ε) (hR : 0 < R)
    (hcR : 0 ≤ c R) (hb : b ∈ assemblyBins nc J B₀ θ₀ ε) (S0 : Finset (T18C4Lab p.d))
    (hband : ∀ i ∈ S0, cubicalRadius i.1 ≤ 2 * R)
    (hrad : ∀ i ∈ S0, 8 * t18c4radR i ≤ t18MesoRadius R (c7Nν ε ν))
    (hbin : ∀ i ∈ S0, i11RawUnit p c (t18c4radR i) i.1 ω ≤
      2 * assemblyQ b * i11RawUnit p c R 0 ω) :
    c7EscapeShell p D c ν mE ε R ω S0 :=
  c7EscG_escapeShell hg (not_not.mp fun h => hω (Or.inr h)) (fun h => hω (Or.inl h)) hmE hε hR
    hcR hb S0 hband hrad hbin

end PositiveQMetric

#print axioms PositiveQMetric.escg_shellEvent_le
#print axioms PositiveQMetric.escg_shell_rate
#print axioms PositiveQMetric.escg_pow_lt
#print axioms PositiveQMetric.escg_meso_bounds
#print axioms PositiveQMetric.escg_gridIndex_mem
#print axioms PositiveQMetric.escg_curve_continuous
#print axioms PositiveQMetric.c7EscG_escapeShell
#print axioms PositiveQMetric.escg_det
#print axioms PositiveQMetric.escg_union_le
#print axioms PositiveQMetric.escg_grid_card
#print axioms PositiveQMetric.escg_var_le
#print axioms PositiveQMetric.escg_G2_arith
#print axioms PositiveQMetric.escg_G3_arith
#print axioms PositiveQMetric.escg_scale
#print axioms PositiveQMetric.escg_event_sub
#print axioms PositiveQMetric.escG_holds
#print axioms PositiveQMetric.escGB_holds
#print axioms PositiveQMetric.c7EscG_escapeShellB
