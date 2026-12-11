import PositiveQMetric.S18.C7Probes
import PositiveQMetric.S18.T18SpanAnnular
import PositiveQMetric.S15.BridgedSpanLink
import PositiveQMetric.S15.BridgedCappedOccupation
import PositiveQMetric.S18.O17C6OccDet
import PositiveQMetric.S21.ShellQuantileCanonicalQ
import PositiveQMetric.Prelim.E24CappedLabels
import PositiveQMetric.S18.O1Box

/-!
# C7-Rev1: field 4's C7 plan, revised after AUD-K-1 / AUD-K-2 and O1-Box (QAUDIT-9 §K′)

Every corrected statement of §K′ that is cheap to typecheck, and the proofs that were cheap:

* **`T18F4SpanC7R` — PROVED** (`c7r_spanC7R_holds`, from L3b's engine `t18sa_core_nested_ann`). The
  repair of `T18F4SpanC7` (false: `audk1_spanC7_top`, `audk2_spanC7_forces_length`): good field, the
  label strictly below the window level (`j + 1 < j₀`, so the chain is non-vacuous,
  `c7r_depth_pos`), ends beyond `R/16` (hence outside every chain box, `c7r_mesoRadius_le`), and the
  terminal term `q^n·L` in the conclusion. Its absorption: `c7r_terminal_absorb`, `c7r_depth_ge`,
  `c7r_span_absorbed`.
* **Event 3 on the outer shell** (AUD-K-1 F1): `c7r_profileSum_vanish_outer`, `c7r_event3_outer`,
  `c7r_hlowO_of_work`, `c7r_event3_of_work` (the field theorem's construction, re-checked).
* **The D/E profile bridge** (AUD-K-1 F4, AUD-K-2 F3): the one open bridge `T18F4ProfileBridgeC7`;
  from it, O2, O17 and O1C7-X at the record's profile are PROVED: `c7r_armEnv_marginal_E`,
  `c7r_F4O17_E`, `c7r_crossE_of_bridge`.
* **O1C7-X at `D`'s own profile — PROVED** by the working route (`c7r_crossD`:
  `s21sq_canonical_annulus_of_profileA` + `s21sq_xferA_of_pos` + the translation `c7r_crossEvent_le`).
* **O1C7** restated (`T18F4O1C7`): event-only restoration, `1 < c₁·b₂`, one microscopic ratio with
  `b'`, `rG` after it (O1-Box F2), the adopted contract `T18C7CtrR` (O1-Box F1); its consumer
  `c7r_marginal_oneShift` (single-`σ` amplification, PROVED) and the union bound
  `c7r_work_marginal_union` (PROVED).
* **Order of constants**: `c7r_rI_after_a`, `c7r_aD_placed`.
* **Consistency core extended**: `c7r_ctr_witness` — a placed label datum with arm data and a genuine
  discount satisfying `T18C7Ctr` and `T18C7CtrR` at every label.

Report: `planning/reports/C7-Design.md` (§ C7-Rev1).
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-- A point of the open box of radius `s > 0` has cubical radius `< s`. -/
theorem c7r_rad_lt_of_mem_obox {d : ℕ} {x w : Space d} {s : ℝ} (hs : 0 < s)
    (hw : w ∈ HigherDimLFPP.DGZ.obox x s) : cubicalRadius (w - x) < s := by
  rw [s20go_cubicalRadius_eq]; exact (s20_mem_obox_iff hs).mp hw

/-- A point of cubical radius `≤ s` lies in the closed box of radius `s`. -/
theorem c7r_mem_cbox_of_rad {d : ℕ} {x w : Space d} {s : ℝ} (hs : 0 ≤ s)
    (hw : cubicalRadius (w - x) ≤ s) : w ∈ HigherDimLFPP.DGZ.cbox x s := by
  rw [s20go_cubicalRadius_eq] at hw; exact (s20_mem_cbox_iff hs).mpr hw

/-- **The window radius is at most `R/16`** once the window is at least one 64-adic level below
the macroscopic level (`N₀ ≥ 1`). -/
theorem c7r_mesoRadius_le {R : ℝ} (hR : 0 < R) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    t18MesoRadius R N₀ ≤ R / 16 := by
  unfold t18MesoRadius t18MesoLevel
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hfl : (64 : ℝ) ^ (⌊Real.logb 64 R⌋ : ℤ) ≤ R := by
    have h1 : (64 : ℝ) ^ (⌊Real.logb 64 R⌋ : ℤ) = (64 : ℝ) ^ ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) :=
      (Real.rpow_intCast 64 _).symm
    rw [h1]
    calc (64 : ℝ) ^ ((⌊Real.logb 64 R⌋ : ℤ) : ℝ) ≤ (64 : ℝ) ^ (Real.logb 64 R) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
      _ = R := Real.rpow_logb h64 (by norm_num) hR
  have hN : (64 : ℝ) ≤ (64 : ℝ) ^ N₀ := le_self_pow₀ (by norm_num) (by omega)
  rw [zpow_sub₀ h64.ne', zpow_natCast]
  have hpos : (0 : ℝ) < (64 : ℝ) ^ N₀ := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 16)]
  nlinarith [zpow_pos h64 (⌊Real.logb 64 R⌋ : ℤ)]

/-- The chain below a label strictly under the window level has at least one shell
(non-vacuity of `t18ChainEnv`; the audits' vacuous instances have `j₀ ≤ j + 1`). -/
theorem c7r_depth_pos {j₀ j : ℤ} (hj : j + 1 < j₀) : 1 ≤ (j₀ - (j + 1)).toNat := by omega

/-- **`T18F4SpanC7R` — the span from the chain environment, in the engine's form** (C7-Rev1's
repair of `T18F4SpanC7`, refuted by AUD-K-1/AUD-K-2): at a good field, for a label strictly below
the window level (`j + 1 < j₀`, so the chain has `n ≥ 1` shells), with the chain environment at
the label's own centre, the window box in the constraint and both ends of the geodesic beyond
`R/16` (hence outside every chain box, the engine's `hend`), any two visits of the label's
`4r`-box (`r = 64^{j+1}`) are at most `AHc·u(r)` plus the terminal term `q^n·L` apart,
`q = εc/(1+εc)`. -/
def T18F4SpanC7R (p : Parameters) : Prop :=
  ∀ (D : Rule p) (c : ℝ → ℝ), (∀ r, 0 < r → 0 < c r) →
  ∀ (εc AHc : ℝ), 0 < εc → 0 ≤ AHc → ∀ (R : ℝ), 0 < R → ∀ (N₀ : ℕ), 1 ≤ N₀ →
  ∀ (ω : Distribution p.d), ω ∈ s18GoodField p D → ∀ (z : Space p.d) (j : ℤ),
    j + 1 < t18MesoLevel R N₀ →
    t18ChainEnv p D c εc AHc R ω z (t18MesoLevel R N₀) (j + 1) →
    (∀ w : Space p.d, cubicalRadius (w - z) ≤ t18MesoRadius R N₀ →
      w ∈ cappedConstraint (0 : Space p.d) R) →
    ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
      ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
      R / 16 < cubicalRadius ((Q 0 : Space p.d) - z) →
      R / 16 < cubicalRadius ((Q L : Space p.d) - z) →
      ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L,
        cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * (64 : ℝ) ^ (j + 1) →
        cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * (64 : ℝ) ^ (j + 1) →
        τ₂ - τ₁ ≤ AHc * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω +
          (εc / (1 + εc)) ^ (t18MesoLevel R N₀ - (j + 1)).toNat * L

/-- **`T18F4SpanC7R` holds** (from L3b's engine `t18sa_core_nested_ann` on the chain
`ρ_k = 4·64^{j₀−k}`, `k ≤ n`). -/
theorem c7r_spanC7R_holds (p : Parameters) : T18F4SpanC7R p := by
  intro D c hc εc AHc hεc hAHc R hR N₀ hN₀ ω hg z j hj henv hbox L Q hgeo hunit h0 hLend
    τ₁ hτ₁ τ₂ hτ₂ hr₁ hr₂
  set j₀ : ℤ := t18MesoLevel R N₀ with hj₀
  set n : ℕ := (j₀ - (j + 1)).toNat with hn
  set A := (D ω).toExtMetric with hA
  set P : ℝ → Space p.d := fun t => (Q t : Space p.d) with hPdef
  set qq : ℝ := εc / (1 + εc) with hqq
  have hqq0 : 0 ≤ qq := div_nonneg hεc.le (by linarith)
  have hval : Continuous A.val := hg.2.2
  have hL0 : 0 ≤ L := hgeo.1.1
  have hP : A.IsCurve P 0 L := hgeo.1
  have hamb : ContinuousOn P (Icc 0 L) := hval.comp_continuousOn hgeo.1.2
  have hPK : MapsTo P (Icc 0 L) (cappedConstraint (0 : Space p.d) R) := fun t _ => (Q t).2
  have hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u) :=
    fun u v hu huv hv => S15.len_eq_of_hasUnitSpeedOn hunit hu huv hv
  have htime : S15.ConstrainedTimeGeodesic A (cappedConstraint (0 : Space p.d) R) P L := t18o17_timeGeodesic hgeo hunit
  -- the chain radii
  set ρ : ℕ → ℝ := fun k => 4 * (64 : ℝ) ^ (j₀ - (k : ℤ)) with hρdef
  have hρpos : ∀ k, 0 < ρ k := fun k => by simp only [hρdef]; positivity
  have hρs : ∀ k : ℕ, ρ (k + 1) = 4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1) := fun k => by
    simp only [hρdef]; push_cast; rw [sub_sub]
  have hρmono : ∀ k : ℕ, ρ k ≤ ρ 0 := fun k => by
    simp only [hρdef]
    gcongr
    · norm_num
    · omega
  have hρ0 : ρ 0 = t18MesoRadius R N₀ := by simp [hρdef, t18MesoRadius, hj₀]
  have hnZ : ((n : ℕ) : ℤ) = j₀ - (j + 1) := Int.toNat_of_nonneg (by omega)
  have hρn : ρ n = 4 * (64 : ℝ) ^ (j + 1) := by
    simp only [hρdef]; congr 2; rw [hnZ]; ring
  have hmeso : t18MesoRadius R N₀ ≤ R / 16 := c7r_mesoRadius_le hR hN₀
  -- units and cores of the chain environment
  set sU : ℕ → ℝ := fun k => i11RawUnit p c ((64 : ℝ) ^ (j₀ - (k : ℤ) - 1)) z ω with hsUdef
  have hsU : ∀ k, 0 < sU k := fun k => by
    simp only [hsUdef, i11RawUnit]; exact mul_pos (hc _ (by positivity)) (Real.exp_pos _)
  set X : ℕ → ℝ≥0∞ := fun k => S15.localCoreExcess
      (S15.localRho A (S15.annulusBox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1))
        (4 * (64 : ℝ) ^ (j₀ - (k : ℤ)))))
      (S15.annulusBox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1)) (4 * (64 : ℝ) ^ (j₀ - (k : ℤ))) ∩ (cappedConstraint (0 : Space p.d) R))
      (HigherDimLFPP.DGZ.cbox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ) - 1)))
      (HigherDimLFPP.DGZ.obox z (4 * (64 : ℝ) ^ (j₀ - (k : ℤ)))) εc (sU k) with hXdef
  set a : ℕ → ℝ := fun k => qq ^ (n - 1 - k) * sU k with hadef
  have ha : ∀ k, 0 < a k := fun k => by
    simp only [hadef]; exact mul_pos (pow_pos (div_pos hεc (by linarith)) _) (hsU k)
  set u : ℝ := i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω with hudef
  have hu0 : 0 ≤ u := by
    simp only [hudef, i11RawUnit]; exact (mul_pos (hc _ (by positivity)) (Real.exp_pos _)).le
  have henv' : ∑ k ∈ Finset.range n, ENNReal.ofReal (a k) * X k ≤ ENNReal.ofReal (AHc * u) :=
    henv
  have hXfin : ∀ k ∈ Finset.range n, X k ≠ ⊤ := by
    intro k hk htop
    have h1 : ENNReal.ofReal (a k) * X k ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (a k) * X k :=
      Finset.single_le_sum (f := fun k => ENNReal.ofReal (a k) * X k) (fun _ _ => zero_le) hk
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (ha k)).ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (h1.trans henv'))
  set Y : ℕ → ℝ := fun k => (X k).toReal with hYdef
  -- the engine
  have hcore : ∀ k < n, S15.localCoreExcess
      (S15.localRho A ((fun k => S15.annulusBox z (ρ (k + 1)) (ρ k)) k))
      (S15.annulusBox z (ρ (k + 1)) (ρ k) ∩ (cappedConstraint (0 : Space p.d) R)) (HigherDimLFPP.DGZ.cbox z (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox z (ρ k)) εc (sU k) ≤ ENNReal.ofReal (Y k) := by
    intro k hk
    simp only [hYdef]
    rw [ENNReal.ofReal_toReal (hXfin k (Finset.mem_range.mpr hk)), hρs k]
  have hend : ∀ k < n, P 0 ∉ HigherDimLFPP.DGZ.obox z (ρ k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox z (ρ k) := by
    intro k _
    have hk0 : ρ k ≤ R / 16 := (hρmono k).trans (hρ0 ▸ hmeso)
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have := c7r_rad_lt_of_mem_obox (hρpos k) hm
      exact absurd h0 (not_lt.mpr (this.le.trans hk0))
    · have := c7r_rad_lt_of_mem_obox (hρpos k) hm
      exact absurd hLend (not_lt.mpr (this.le.trans hk0))
  have hUK : ∀ k < n, (fun k => S15.annulusBox z (ρ (k + 1)) (ρ k)) k ⊆ (cappedConstraint (0 : Space p.d) R) := by
    intro k _ w hw
    apply hbox
    have hmem : w ∈ HigherDimLFPP.DGZ.cbox z (ρ k) := hw.1
    exact (t18o17_rad_le_of_mem_cbox (hρpos k).le hmem).trans (hρ0 ▸ hρmono k)
  have hρdec : ∀ k < n, ρ (k + 1) ≤ ρ k := fun k _ => by
    simp only [hρdef]
    gcongr
    · norm_num
    · omega
  have hY0 : ∀ k < n, 0 ≤ Y k := fun k _ => ENNReal.toReal_nonneg
  have hKU : ∀ k < n, S15.annulusBox z (ρ (k + 1)) (ρ k) ∩ (cappedConstraint (0 : Space p.d) R) ⊆
      (fun k => S15.annulusBox z (ρ (k + 1)) (ρ k)) k := fun k _ => inter_subset_left
  have heng := t18sa_core_nested_ann hval (fun k => S15.annulusBox z (ρ (k + 1)) (ρ k)) z ρ
    hεc.le sU Y n hUK hρdec (fun k _ => hsU k) hY0 hKU hcore hP hamb hspd htime hPK hend
  -- the core sum is at most `AHc·u`
  have hsum : ∑ k ∈ Finset.range n, qq ^ (n - 1 - k) * (sU k * Y k) ≤ AHc * u := by
    have hnn : ∀ k ∈ Finset.range n, 0 ≤ a k * Y k := fun k _ =>
      mul_nonneg (ha k).le ENNReal.toReal_nonneg
    have heq : ∑ k ∈ Finset.range n, qq ^ (n - 1 - k) * (sU k * Y k) =
        ∑ k ∈ Finset.range n, a k * Y k :=
      Finset.sum_congr rfl fun k _ => by simp only [hadef]; ring
    rw [heq]
    have h1 : ENNReal.ofReal (∑ k ∈ Finset.range n, a k * Y k) ≤ ENNReal.ofReal (AHc * u) := by
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) henv'
      rw [ENNReal.ofReal_mul (ha k).le, hYdef, ENNReal.ofReal_toReal (hXfin k hk)]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hAHc hu0)).mp h1
  -- the two visits
  have hv₁ : τ₁ ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox z (ρ n)) :=
    ⟨hτ₁, by rw [hρn]; exact c7r_mem_cbox_of_rad (by positivity) hr₁⟩
  have hv₂ : τ₂ ∈ S15.visitTimes P L (HigherDimLFPP.DGZ.cbox z (ρ n)) :=
    ⟨hτ₂, by rw [hρn]; exact c7r_mem_cbox_of_rad (by positivity) hr₂⟩
  have hspan0 := S15.visitSpan_le P hL0 (HigherDimLFPP.DGZ.cbox z (ρ 0))
  calc τ₂ - τ₁ ≤ S15.visitSpan P L (HigherDimLFPP.DGZ.cbox z (ρ n)) := S15.sub_le_visitSpan hv₁ hv₂
    _ ≤ qq ^ n * S15.visitSpan P L (HigherDimLFPP.DGZ.cbox z (ρ 0)) +
        ∑ k ∈ Finset.range n, qq ^ (n - 1 - k) * (sU k * Y k) := heng
    _ ≤ qq ^ n * L + AHc * u := add_le_add (mul_le_mul_of_nonneg_left hspan0 (pow_nonneg hqq0 _)) hsum
    _ = AHc * u + qq ^ n * L := add_comm _ _

/-! ## The terminal term (the paper's `q^m L = o(ε^{B₀+1} S)`, 4415–4417) -/

/-- **Absorbing the terminal term** (deterministic): `q^n L ≤ u` once the depth is at least `n₁`,
the geodesic length is at most `M·S` (the near-maximal event's `hDle`, `M = AUp + 2η`), the bin
unit gives `θ·S ≤ u` (`t18pdc3c_assemblyQ_ge`: `θ = ε^{B₀}/2`), and `q^{n₁}·M ≤ θ` (the choice of
`εc` after `B₀`, then `ε` small). -/
theorem c7r_terminal_absorb {qq L M S u θ : ℝ} {n n₁ : ℕ} (hq0 : 0 ≤ qq) (hq1 : qq ≤ 1)
    (hn : n₁ ≤ n) (hL : L ≤ M * S) (hS : 0 ≤ S) (hM : 0 ≤ M) (hθ : qq ^ n₁ * M ≤ θ)
    (hu : θ * S ≤ u) : qq ^ n * L ≤ u := by
  have h1 : qq ^ n ≤ qq ^ n₁ := pow_le_pow_of_le_one hq0 hq1 hn
  have h2 : 0 ≤ qq ^ n := pow_nonneg hq0 _
  calc qq ^ n * L ≤ qq ^ n * (M * S) := mul_le_mul_of_nonneg_left hL h2
    _ ≤ qq ^ n₁ * (M * S) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hM hS)
    _ = (qq ^ n₁ * M) * S := by ring
    _ ≤ θ * S := mul_le_mul_of_nonneg_right hθ hS
    _ ≤ u := hu

/-- **The depth of the chain below a label** (deterministic): if `64^{m + N₀ + 1} · 64^{j+1} ≤ R`
then the chain from the window level to the label's level `j + 1` has at least `m` shells. -/
theorem c7r_depth_ge {R : ℝ} (hR : 0 < R) {N₀ m : ℕ} {j : ℤ}
    (h : (64 : ℝ) ^ ((m : ℤ) + N₀ + 1 + (j + 1)) ≤ R) :
    m ≤ (t18MesoLevel R N₀ - (j + 1)).toNat := by
  have hk : ((m : ℤ) + N₀ + 1 + (j + 1)) ≤ ⌊Real.logb 64 R⌋ := by
    apply Int.le_floor.mpr
    rw [Real.le_logb_iff_rpow_le (by norm_num) hR]
    rw [Real.rpow_intCast]; exact h
  unfold t18MesoLevel
  omega

/-- **The two consumers of the span, fed** (deterministic): with the span lemma's conclusion and
the terminal term absorbed (`q^n L ≤ u`), any two visits of the `4r`-box are at most `(AHc + 1)·u`
apart. This is the premise of O17's occupation event at `AH := AHc + 1` and, since the collar
`{2r ≤ ρ ≤ 4r}` lies in the `4r`-box, the clock clause at any `ℓp ≥ AHc + 1`. -/
theorem c7r_span_absorbed {AHc u T τ₁ τ₂ : ℝ} (hspan : τ₂ - τ₁ ≤ AHc * u + T) (hT : T ≤ u) :
    τ₂ - τ₁ ≤ (AHc + 1) * u := by linarith

/-! ## Event 3 on the outer shell `[4r, 8r]` (AUD-K-1 F1's repair) -/

/-- **A label's summed profile vanishes on its shell at scale `s`** (`s18_profileSum_vanish_shell`
at any scale): its own bump lies in `{ρ < s·rad}`, the other bumps of `Z ⊆ S0` lie in
`{ρ < gm·rad_j}` and miss the shell by the color separation when `gm ≤ wm` and `2s ≤ wm`.
At C7 (`rad = r/2`, `gm = 4`, `wm = 2·K.wm ≥ 16`) with `s = 8` this is the outer shell
`[4r, 8r]`. -/
theorem c7r_profileSum_vanish_outer {d : ℕ} {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space d → ℝ) (S0 Z : Finset Lab) (hZ : Z ⊆ S0) (z : Lab → Space d)
    (rad : Lab → ℝ) (hrad : ∀ i ∈ S0, 0 < rad i) {gm wm s : ℝ} (hgw : gm ≤ wm)
    (hsw : 2 * s ≤ wm)
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i})
    (hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j))
    {i : Lab} (hi : i ∈ Z) (hsuppi : tsupport (f i) ⊆ {w | cubicalRadius (w - z i) < s * rad i})
    (F : C(Space d, ℝ)) (hF : ∀ w, F w = ∑ j ∈ Z, f j w) :
    ∀ w, s * rad i ≤ cubicalRadius (w - z i) → cubicalRadius (w - z i) ≤ 2 * (s * rad i) →
      F w = 0 := by
  intro w hw1 hw2
  rw [hF]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_contra hne
  have hsup : w ∈ tsupport (f j) := subset_tsupport _ (Function.mem_support.mpr hne)
  by_cases hji : j = i
  · subst hji
    exact absurd (hsuppi hsup) (not_lt.mpr hw1)
  · have h1 : cubicalRadius (w - z j) < gm * rad j := hsuppf j (hZ hj) hsup
    have h2 := hcolor i (hZ hi) j (hZ hj) (Ne.symm hji)
    have h3 := cubicalRadius_sub_le (z i) w (z j)
    rw [cubicalRadius_sub_comm (z i) w] at h3
    have hri := hrad i (hZ hi)
    have hrj := hrad j (hZ hj)
    nlinarith

/-- **Event 3's crossing on the outer shell** (the C5 field theorem's block, `PathInsertFieldDC5`
640–650, moved to the shell `[8·rad, 16·rad] = [4r, 8r]`): at a good field, if the output profile
vanishes on the outer shell and the label carries the outer crossing `hlowO` with charge
`mO ≥ a·q·S`, then the discounted field crosses the outer shell at charge `aD·q·S` (`aD ≤ a`). -/
theorem c7r_event3_outer (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) {z : Space p.d} {rad mO a aD q S : ℝ}
    (hrad : 0 < rad)
    (hvan : ∀ w, 8 * rad ≤ cubicalRadius (w - z) → cubicalRadius (w - z) ≤ 2 * (8 * rad) →
      F w = 0)
    (hlowO : MiddleShellLowerCrossing (D h).toExtMetric z (8 * rad) mO)
    (hmOLB : a * q * S ≤ mO) (haD : aD ≤ a) (hq : 0 ≤ q) (hS : 0 ≤ S) :
    MiddleShellLowerCrossing (D (addFun h (-F))).toExtMetric z (8 * rad) (aD * q * S) := by
  have hcr := s18_middleShellLowerCrossing_shift p D hg F (by positivity) hvan hlowO
  intro x y hx hy
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcr x y hx hy)
  have : aD * q * S ≤ a * q * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haD hq) hS
  linarith

/-- **The core's outer-crossing fields, fed by `t18WorkC7`'s third conjunct** (deterministic): the
Work's crossing of `[4r, 8r]` at charge `aO·u`, with `a ≤ aO` and the bin's unit range `q·S ≤ u`,
is the core field `hlowO` at `8·rad` (`rad = r/2`) with `mO := aO·u` and `hmOLB : a·q·S ≤ mO`. -/
theorem c7r_hlowO_of_work {d : ℕ} {A : ExtMetric (Space d)} {z : Space d} {r aO u a q S : ℝ}
    (hW : MiddleShellLowerCrossing A z (4 * r) (aO * u)) (haO : a ≤ aO) (ha : 0 ≤ a)
    (hqS0 : 0 ≤ q * S) (hqS : q * S ≤ u) :
    MiddleShellLowerCrossing A z (8 * (r / 2)) (aO * u) ∧ a * q * S ≤ aO * u := by
  refine ⟨by rw [show 8 * (r / 2) = 4 * r by ring]; exact hW, ?_⟩
  calc a * q * S = a * (q * S) := by ring
    _ ≤ aO * u := mul_le_mul haO hqS hqS0 (ha.trans haO)

/-- **Event 3 from the Work, end to end** (deterministic; the field theorem's construction of
event 3 re-checked at C7): `t18WorkC7`'s outer crossing at the label `(z, r)`, `a ≤ aO`, `aD ≤ a`,
the unit range `q·S ≤ u` and the output profile vanishing on `[4r, 8r]` give event 3's crossing
`MiddleShellLowerCrossing (D (h − F)) z (4r) (aD·q·S)` at `radR = 4r`. -/
theorem c7r_event3_of_work (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) {z : Space p.d} {r aO u a aD q S : ℝ}
    (hr : 0 < r)
    (hW : MiddleShellLowerCrossing (D h).toExtMetric z (4 * r) (aO * u)) (haO : a ≤ aO)
    (ha : 0 ≤ a) (haD : aD ≤ a) (hq : 0 ≤ q) (hS : 0 ≤ S) (hqS : q * S ≤ u)
    (hvan : ∀ w, 4 * r ≤ cubicalRadius (w - z) → cubicalRadius (w - z) ≤ 2 * (4 * r) → F w = 0) :
    MiddleShellLowerCrossing (D (addFun h (-F))).toExtMetric z (4 * r) (aD * q * S) := by
  obtain ⟨hlowO, hmOLB⟩ := c7r_hlowO_of_work hW haO ha (mul_nonneg hq hS) hqS
  have h8 : 8 * (r / 2) = 4 * r := by ring
  have hvan' : ∀ w, 8 * (r / 2) ≤ cubicalRadius (w - z) →
      cubicalRadius (w - z) ≤ 2 * (8 * (r / 2)) → F w = 0 := by
    rw [h8]; exact hvan
  have := c7r_event3_outer p D hg F (by positivity : 0 < r / 2) hvan' hlowO hmOLB haD hq hS
  rwa [h8] at this

/-- At C7's shapes the outer shell's vanishing holds: own support `ρ < 2r < 4r = 8·(r/2)`
(`hsuppA`), other supports at `gm·rad_j = 2r_j`, and `2·8 ≤ wm = 2·K.wm` (`K.wm ≥ 8`). -/
theorem c7r_outer_scale_ok (K : T18C7Consts) : (4 : ℝ) ≤ 2 * K.wm ∧ 2 * 8 ≤ 2 * K.wm := by
  have := K.wm_ge
  constructor <;> linarith

/-! ## The D/E profile bridge (AUD-K-1 F4, AUD-K-2 F3) -/

/-- **The profile bridge** (open obligation O0-Prof): for a canonical `PreStrong` pair and a
rescaling profile `c` of `E` (the record's), `D` has a rescaling profile `cD` within a deterministic
factor `Kc` of `c` at every radius. Route: `i11_exists_rescalingProfile` (for `D`), Corollary 13.9's
two-sided comparison `i11_comparison` (inputs from the proved mixed bound and locality), and
`profiles_comparable_of_ae_metric_comparison` with Lemma 13.2's quantiles. -/
def T18F4ProfileBridgeC7 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, I11RescalingProfile p E c →
      ∃ cD : ℝ → ℝ, I11RescalingProfile p D cD ∧ ∃ Kc : ℝ, 1 ≤ Kc ∧
        ∀ r, 0 < r → cD r ≤ Kc * c r ∧ c r ≤ Kc * cD r

/-- Units follow their profiles (same sphere average). -/
theorem c7r_unit_le {p : Parameters} {c c' : ℝ → ℝ} {K r : ℝ} (h : c r ≤ K * c' r)
    (z : Space p.d) (ω : Distribution p.d) :
    i11RawUnit p c r z ω ≤ K * i11RawUnit p c' r z ω := by
  unfold i11RawUnit
  have he := Real.exp_pos (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω r z)
  nlinarith

/-- **The arm environment moves from `cD` to `c`** (deterministic; both conjuncts are lower
bounds): at `cD` with `(Kc·ℓp, Kc·ℓm)` it holds at `c` with `(ℓp, ℓm)` when `c ≤ Kc·cD`. -/
theorem c7r_armEnv_transfer {p : Parameters} {D : Rule p} {c cD : ℝ → ℝ} {ρc ℓp Hm αm ℓm Kc : ℝ}
    {z : Space p.d} {r : ℝ} {h : Distribution p.d} (hℓp : 0 ≤ ℓp) (hℓm : 0 ≤ ℓm)
    (hHm : 0 < Hm) (hr : 0 < r) (hcr : c r ≤ Kc * cD r)
    (henv : o2c6ArmEnv p D cD ρc (Kc * ℓp) Hm αm (Kc * ℓm) z r h) :
    o2c6ArmEnv p D c ρc ℓp Hm αm ℓm z r h := by
  obtain ⟨h1, h2⟩ := henv
  refine ⟨fun a ha b hb => le_trans (ENNReal.ofReal_le_ofReal ?_) (h1 a ha b hb),
    fun a b ha hb => le_trans (ENNReal.ofReal_le_ofReal ?_) (h2 a b ha hb)⟩
  · have hX : 0 ≤ (‖a - b‖ / (Hm * r)) ^ (1 / αm) :=
      Real.rpow_nonneg (div_nonneg (norm_nonneg _) (mul_pos hHm hr).le) _
    calc ℓp * c r * (‖a - b‖ / (Hm * r)) ^ (1 / αm)
        ≤ ℓp * (Kc * cD r) * (‖a - b‖ / (Hm * r)) ^ (1 / αm) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcr hℓp) hX
      _ = Kc * ℓp * cD r * (‖a - b‖ / (Hm * r)) ^ (1 / αm) := by ring
  · calc ℓm * c r ≤ ℓm * (Kc * cD r) := mul_le_mul_of_nonneg_left hcr hℓm
      _ = Kc * ℓm * cD r := by ring

/-- **O2 at the record's profile `c` (E's), from the bridge** (proved from O2C6-Marg's
`o2c6_C6_mono` at `D`'s own profile): for every clock ceiling `ℓp > 0` and failure level `q₃ > 0`
there are `Hm₀ αm ℓm₀` such that every C7 record with `K.ℓp = ℓp`, `K.αm = αm`, `Hm₀ ≤ K.Hm`,
`K.ℓm ≤ ℓm₀` has the environment at `c` at every level and centre with probability `≥ 1 − q₃`. -/
theorem c7r_armEnv_marginal_E (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c cD : ℝ → ℝ} (hcD : I11RescalingProfile p D cD) {Kc : ℝ}
    (hKc : 1 ≤ Kc) (hcomp : ∀ r, 0 < r → c r ≤ Kc * cD r) {ℓp : ℝ} (hℓp : 0 < ℓp) :
    ∀ q₃ : ℝ, 0 < q₃ → ∃ Hm₀ αm ℓm₀ : ℝ, 0 < Hm₀ ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < ℓm₀ ∧ ℓm₀ ≤ ℓp ∧
      ∀ K : T18C7Consts, K.ℓp = ℓp → K.αm = αm → Hm₀ ≤ K.Hm → K.ℓm ≤ ℓm₀ →
        ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
          i11Law p {h | ¬ t18ArmEnvC7 p D c K z r h} ≤ ENNReal.ofReal q₃ := by
  intro q₃ hq₃
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hKc
  obtain ⟨Hm₀, αm, ℓm₀, hH, hα0, hα1, hℓ, hℓp', hnd, hK⟩ :=
    o2c6_C6_mono p hQ hD hDpre hcD (mul_pos hKc0 hℓp) q₃ hq₃
  refine ⟨Hm₀, αm, ℓm₀ / Kc, hH, hα0, hα1, div_pos hℓ hKc0, ?_, ?_⟩
  · rw [div_le_iff₀ hKc0]; linarith [hℓp', mul_comm Kc ℓp]
  intro K hKℓp hKα hKH hKℓm r hr z
  have hℓmK : 0 < Kc * K.ℓm := mul_pos hKc0 K.h_clk.1
  have hℓmle : Kc * K.ℓm ≤ Kc * K.ℓp := mul_le_mul_of_nonneg_left K.h_clk.2 hKc0.le
  have hpow : (0 : ℝ) ≤ (Kc * ℓp) ^ αm := Real.rpow_nonneg (by positivity) _
  have hnd' : 2 < K.Hm * (Kc * K.ℓp) ^ K.αm := by
    rw [hKℓp, hKα]
    exact hnd.trans_le (mul_le_mul_of_nonneg_right hKH hpow)
  set K6 := o2c6Consts K.Hm K.αm (Kc * K.ℓm) (Kc * K.ℓp) K.h_mod.1 K.h_mod.2.1 K.h_mod.2.2.1
    hℓmK hℓmle hnd' with hK6
  have hm : K6.ℓm ≤ ℓm₀ := by
    show Kc * K.ℓm ≤ ℓm₀
    have := (le_div_iff₀ hKc0).mp hKℓm
    linarith [mul_comm K.ℓm Kc]
  have h6 := hK K6 (by show Kc * K.ℓp = Kc * ℓp; rw [hKℓp]) hKα hKH hm r hr z
  refine le_trans (measure_mono ?_) h6
  intro h hh hgood
  apply hh
  have hgood' : o2c6ArmEnv p D cD 2 (Kc * K.ℓp) K.Hm K.αm (Kc * K.ℓm) z r h := hgood
  have := c7r_armEnv_transfer (le_of_lt K.h_clk.1 |>.trans K.h_clk.2) K.h_clk.1.le
    K.h_mod.1 hr (hcomp r hr) hgood'
  simpa [t18ArmEnvC7, K.ρc_eq] using this

/-- **The occupation clause moves from `cD` to `c`** (an upper bound: the constant grows by `Kc`). -/
theorem c7r_occClause_transfer {p : Parameters} {c cD : ℝ → ℝ} (hcD : ∀ r, 0 < r → 0 < cD r)
    {K6 : t18o17_T18C6Consts} {K : T18C7Consts} {Kc : ℝ} (hKc : 0 ≤ Kc) (hρ : K6.ρc = 2)
    (hH : K6.Hm * Kc ≤ K.Hm) (hβ : K.βm ≤ K6.βm) (hK6H : 0 ≤ K6.Hm) {z : Space p.d} {r : ℝ}
    (hr : 0 < r) (hcr : cD r ≤ Kc * c r) {ω : Distribution p.d} {P : ℝ → Space p.d} {L : ℝ}
    (h : t18o17_T18OccClauseInC6 p cD K6 z r ω P L) : c7OccClause p c K z r ω P L := by
  intro τ hτ hcol hin δ hδ hδ1
  have hcol' : P τ ∈ t18o2Col K6.ρc z r := by rw [hρ, ← K.ρc_eq]; exact hcol
  obtain ⟨h1, h2⟩ := h τ hτ hcol' hin δ hδ hδ1
  have huD : 0 ≤ i11RawUnit p cD r z ω := mul_nonneg (hcD r hr).le (Real.exp_pos _).le
  have hu : i11RawUnit p cD r z ω ≤ Kc * i11RawUnit p c r z ω := c7r_unit_le hcr z ω
  have hp1 : δ ^ K6.βm ≤ δ ^ K.βm := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hβ
  have hp0 : 0 ≤ δ ^ K6.βm := Real.rpow_nonneg hδ.le _
  have hmono : K6.Hm * i11RawUnit p cD r z ω * δ ^ K6.βm ≤
      K.Hm * i11RawUnit p c r z ω * δ ^ K.βm := by
    have hu' : 0 ≤ i11RawUnit p c r z ω := by
      by_contra hneg
      push Not at hneg
      have : Kc * i11RawUnit p c r z ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hKc hneg.le
      have hz : i11RawUnit p cD r z ω = 0 := le_antisymm (hu.trans this) huD
      have := mul_pos (hcD r hr) (Real.exp_pos (p.ξ.1 * HigherDimLQGMetric.sphereAvg ω r z))
      unfold i11RawUnit at hz; linarith
    calc K6.Hm * i11RawUnit p cD r z ω * δ ^ K6.βm
        ≤ K6.Hm * (Kc * i11RawUnit p c r z ω) * δ ^ K6.βm :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hK6H) hp0
      _ = (K6.Hm * Kc) * i11RawUnit p c r z ω * δ ^ K6.βm := by ring
      _ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K6.βm :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH hu') hp0
      _ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm :=
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg ((mul_nonneg hK6H hKc).trans hH) hu')
  exact ⟨fun t ht hb => (h1 t ht hb).trans hmono, fun t ht hb => (h2 t ht hb).trans hmono⟩

/-- **O17 at the record's profile `c` (E's), from the bridge** (proved from O17C6-Occ's
`t18o17_F4O17C6In_holds` at `D`'s own profile `cD`, span premise at `AH·Kc`, constant `Hm·Kc`). -/
theorem c7r_F4O17_E (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c cD : ℝ → ℝ} (hcD : I11RescalingProfile p D cD) {Kc : ℝ}
    (hKc : 1 ≤ Kc) (hcomp : ∀ r, 0 < r → cD r ≤ Kc * c r ∧ c r ≤ Kc * cD r) (AH : ℝ)
    (hAH : 0 < AH) (q₅ : ℝ) (hq₅ : 0 < q₅) :
    ∃ Hm₀ βm₀ : ℝ, 0 < Hm₀ ∧ 0 < βm₀ ∧ ∀ K : T18C7Consts, Hm₀ ≤ K.Hm → K.βm ≤ βm₀ →
      ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p (c7OccEvent p D c K AH z r)ᶜ ≤ ENNReal.ofReal q₅ := by
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hKc
  obtain ⟨Hm, βm, hHm, hβm, hO⟩ :=
    t18o17_F4O17C6In_holds p hQ hD hDpre cD hcD (AH * Kc) (mul_pos hAH hKc0) q₅ hq₅
  refine ⟨Hm * Kc, βm, mul_pos hHm hKc0, hβm, fun K hKH hKβ r hr z => ?_⟩
  have hcpos : ∀ r, 0 < r → 0 < cD r := fun r hr => (hcD r hr).1
  refine le_trans (measure_mono ?_) (hO (c7ToO17 Hm βm hHm hβm) rfl rfl rfl r hr z)
  intro ω hω
  show ¬ _
  intro hall
  apply hω
  intro R L Qp hg hu hspan h0 hL h0' hL' hbox
  have hspan' : ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L,
      cubicalRadius ((Qp τ₁ : Space p.d) - z) ≤ 4 * r →
      cubicalRadius ((Qp τ₂ : Space p.d) - z) ≤ 4 * r →
      τ₂ - τ₁ ≤ AH * Kc * i11RawUnit p cD r z ω := by
    intro τ₁ h₁ τ₂ h₂ hr₁ hr₂
    have := hspan τ₁ h₁ τ₂ h₂ hr₁ hr₂
    have hu' := c7r_unit_le (hcomp r hr).2 z ω
    calc τ₂ - τ₁ ≤ AH * i11RawUnit p c r z ω := this
      _ ≤ AH * (Kc * i11RawUnit p cD r z ω) := mul_le_mul_of_nonneg_left hu' hAH.le
      _ = AH * Kc * i11RawUnit p cD r z ω := by ring
  exact c7r_occClause_transfer hcpos hKc0.le rfl hKH hKβ hHm.le hr (hcomp r hr).1
    (hall R L Qp hg hu hspan' h0 hL h0' hL' hbox)

/-! ## O1C7-X: the crossing quantiles in label units (the working route, AUD-K-2 F4) -/

/-- The crossing failure event with shell radius `R'` and unit radius `R` (centre `w`). -/
def c7rCrossEvent (p : Parameters) (A : Rule p) (c : ℝ → ℝ) (w : Space p.d) (R' R m : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ MiddleShellLowerCrossing (i11Metric A h) w R' (m * i11RawUnit p c R w h)}

/-- **One translation step** (as `e24_crossingEvent_le`, shell radius and unit radius apart). -/
theorem c7r_crossEvent_le (p : Parameters) {A : Rule p} (hA : Canonical p A) (c : ℝ → ℝ)
    {w w' v : Space p.d} (hw : w' + v = w) {R' R : ℝ} (hR : 0 < R) (m : ℝ) :
    i11Law p (c7rCrossEvent p A c w R' R m) ≤ i11Law p (c7rCrossEvent p A c w' R' R m) := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ c7rCrossEvent p A c w R' R m →
      h ∈ tlShift v ⁻¹' c7rCrossEvent p A c w' R' R m := by
    filter_upwards [tl_canonical_shift p hA v, tl_ae_sphereAvg_shift p v w hR] with h hAh hu hW
    have hw' : w - v = w' := by rw [← hw, add_sub_cancel_right]
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hunit : i11RawUnit p c R w h = l * i11RawUnit p c R w' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hw', mul_add, Real.exp_add]
      ring
    simp only [c7rCrossEvent, mem_preimage, mem_ofPred_eq] at hW ⊢
    intro hcross
    apply hW
    intro x y hx hy
    have hx' : cubicalRadius ((x - v) - w') = R' := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hx
    have hy' : cubicalRadius ((y - v) - w') = 2 * R' := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hy
    have h1 := hcross (x - v) (y - v) hx' hy'
    have hAxy := hAh (x - v) (y - v)
    rw [sub_add_cancel, sub_add_cancel] at hAxy
    change ENNReal.ofReal (m * i11RawUnit p c R w h) ≤ A h (x, y)
    rw [hAxy, hunit, show m * (l * i11RawUnit p c R w' (tlShift v h)) =
      l * (m * i11RawUnit p c R w' (tlShift v h)) by ring, ENNReal.ofReal_mul hl0.le]
    gcongr
    exact h1
  calc i11Law p (c7rCrossEvent p A c w R' R m)
      ≤ i11Law p (tlShift v ⁻¹' c7rCrossEvent p A c w' R' R m) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (c7rCrossEvent p A c w' R' R m) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (c7rCrossEvent p A c w' R' R m) := by rw [tl_map_shift p v]

/-- **O1C7-X at `D`'s own profile, PROVED** (Lemma 13.2's quantile in label units): for every
ratio `ρ₁ > 0` and `q > 0` there is a charge `a > 0` with
`P(¬ MiddleShellLowerCrossing (D h) z (ρ₁ r) (a·u_r(z))) ≤ q` at every radius and centre.
Route: `s21sq_canonical_annulus_of_profileA` (with `s21sq_xferA_of_pos`) at `(ρ₁, 2ρ₁)`, centre 0,
then the translation `c7r_crossEvent_le`. -/
theorem c7r_crossD (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∀ q : ℝ, 0 < q → ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
      i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (ρ₁ * r)
        (a * i11RawUnit p c r z h)} ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, hq'⟩ := s21sq_canonical_annulus_of_profileA (s21sq_xferA_of_pos p hQ) hc hρ₁
    (by linarith : ρ₁ < 2 * ρ₁) q hq
  refine ⟨ℓ, hℓ, fun r hr z => ?_⟩
  calc i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (ρ₁ * r)
        (ℓ * i11RawUnit p c r z h)}
      = i11Law p (c7rCrossEvent p D c z (ρ₁ * r) r ℓ) := rfl
    _ ≤ i11Law p (c7rCrossEvent p D c 0 (ρ₁ * r) r ℓ) := c7r_crossEvent_le p hD c (zero_add z) hr ℓ
    _ ≤ i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = ρ₁ * r →
          cubicalRadius y = 2 * ρ₁ * r →
          ENNReal.ofReal (ℓ * i11RawUnit p c r 0 h) ≤ i11Metric D h (x, y)} := by
        refine measure_mono fun h hh hgood => hh ?_
        intro x y hx hy
        rw [sub_zero] at hx hy
        exact hgood x y hx (by rw [hy]; ring)
    _ ≤ ENNReal.ofReal q := hq' r hr

/-- **O1C7-X at the record's profile** (the statement field 4 consumes: `c` is `E`'s profile). -/
def T18F4CrossC7E (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, I11RescalingProfile p E c → ∀ ρ₁ : ℝ, 0 < ρ₁ → ∀ q : ℝ, 0 < q →
      ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
        i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (ρ₁ * r)
          (a * i11RawUnit p c r z h)} ≤ ENNReal.ofReal q

/-- **O1C7-X at the record's profile from the bridge** (proved: `c7r_crossD` at `cD`, charge
divided by `Kc`). -/
theorem c7r_crossE_of_bridge (p : Parameters) (hB : T18F4ProfileBridgeC7 p) : T18F4CrossC7E p := by
  intro hQ D E hD hDpre hE hEpre c hc ρ₁ hρ₁ q hq
  obtain ⟨cD, hcD, Kc, hKc, hcomp⟩ := hB hQ hD hDpre hE hEpre c hc
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hKc
  obtain ⟨a, ha, hX⟩ := c7r_crossD p hQ hD hcD hρ₁ q hq
  refine ⟨a / Kc, div_pos ha hKc0, fun r hr z => le_trans (measure_mono ?_) (hX r hr z)⟩
  intro h hh hgood
  apply hh
  intro x y hx hy
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hgood x y hx hy)
  have hu := c7r_unit_le (hcomp r hr).2 z h
  calc a / Kc * i11RawUnit p c r z h ≤ a / Kc * (Kc * i11RawUnit p cD r z h) :=
        mul_le_mul_of_nonneg_left hu (div_pos ha hKc0).le
    _ = a * i11RawUnit p cD r z h := by field_simp

/-! ## O1C7's marginal by a union bound (AUD-K-2 F1 repair (i)) -/

/-- **The full working event's marginal from its four parts** (deterministic union bound): the
event-only part (O1C7's restoration amplified by `o1p_marginal_of_trialRestore`), the environment
(O2 at `c`), and the two crossings (O1C7-X at `c`), each at `q₀/4`. -/
theorem c7r_work_marginal_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (aH aO : ℝ)
    (K : T18C7Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (z : Space p.d) (j : ℤ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hev : i11Law p {h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ≤ ENNReal.ofReal (q₀ / 4))
    (henv : i11Law p {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h} ≤
      ENNReal.ofReal (q₀ / 4))
    (hcr₁ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
      (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 4))
    (hcr₂ : i11Law p {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
      (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} ≤ ENNReal.ofReal (q₀ / 4)) :
    i11Law p {h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ≤ ENNReal.ofReal q₀ := by
  have hsub : {h | ¬ t18WorkC7 p D E c aH aO K Θ h z j} ⊆
      (({h | ¬ t18pdc3bWork p D E Θ h z (j + 1)} ∪
        {h | ¬ t18ArmEnvC7 p D c K z ((64 : ℝ) ^ (j + 1)) h}) ∪
        {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z ((64 : ℝ) ^ (j + 1) / 2)
          (aH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)}) ∪
        {h | ¬ MiddleShellLowerCrossing (D h).toExtMetric z (4 * (64 : ℝ) ^ (j + 1))
          (aO * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z h)} := by
    intro h hh
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨⟨⟨⟨k, hk⟩, henv'⟩, h1⟩, h2⟩ := hno
    exact hh ⟨⟨k, hk, henv'⟩, h1, h2⟩
  have hq4 : (0 : ℝ) ≤ q₀ / 4 := by positivity
  calc i11Law p {h | ¬ t18WorkC7 p D E c aH aO K Θ h z j}
      ≤ i11Law p _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (q₀ / 4) + ENNReal.ofReal (q₀ / 4) + ENNReal.ofReal (q₀ / 4) +
          ENNReal.ofReal (q₀ / 4) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add hev henv)) hcr₁)) hcr₂)
    _ = ENNReal.ofReal q₀ := by
        rw [← ENNReal.ofReal_add hq4 hq4, ← ENNReal.ofReal_add (by positivity) hq4,
          ← ENNReal.ofReal_add (by positivity) hq4]
        congr 1; ring

/-! ## The order of constants (AUD-K-1 F3) -/

/-- **The inactive budget is chosen after the core's charge** (`rI < C·a/32` is satisfiable for any
`a > 0` fixed before it; the builder's `hinact : inact₀ < C·(a/2)/16` with `inactL = rI`). -/
theorem c7r_rI_after_a {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∃ rI : ℝ, 0 < rI ∧ rI < C * (a / 2) / 16 :=
  ⟨C * (a / 2) / 32, by positivity, by linarith [show 0 < C * (a / 2) by positivity]⟩

/-- **`aD` placed last among the charges**: `aD := min (min a' a) aO` satisfies all three bounds
(`haDK : aD ≤ K.a'`, the core's `aD ≤ L.a`, event 3's `aD ≤ aO`) and is positive. -/
theorem c7r_aD_placed {a' a aO : ℝ} (h1 : 0 < a') (h2 : 0 < a) (h3 : 0 < aO) :
    ∃ aD : ℝ, 0 < aD ∧ aD ≤ a' ∧ aD ≤ a ∧ aD ≤ aO :=
  ⟨min (min a' a) aO, lt_min (lt_min h1 h2) h3, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩

/-! ## The adopted contract `T18C7CtrR` (O1-Box F1) and a non-degenerate witness -/

/-- **A placed C7 label datum with a genuine discount satisfies the strict contract `T18C7Ctr`
and the adopted contract `T18C7CtrR`** at every label `(z, r)`, `r > 0` (O1-Box's tent template
`o1box_C7_discount_inhabited`, placed by `o1boxPlaceC7`): the contract with arm data is inhabited
and does not force the zero profile. -/
theorem c7r_ctr_witness (p : Parameters) (ξ : ℝ) (c : ℝ → ℝ) (c₁ : ℝ) (K : T18C7Consts)
    (z : Space p.d) {r : ℝ} (hr : 0 < r) :
    ∃ θ : T18PDc3bArmData p.d, T18C7Ctr ξ c K θ z r θ.base.f θ.base.U c₁ ∧
      T18C7CtrR ξ c K θ z r θ.base.f θ.base.U c₁ ∧ ∃ w, 0 < θ.base.f w := by
  obtain ⟨τ, hOK, -, w₀, hw₀⟩ := o1box_C7_discount_inhabited p K
  have hctr := o1box_placeC7_ctr ξ c c₁ K τ hOK z hr
  refine ⟨o1boxPlaceC7 ξ c c₁ K τ z r, hctr, hctr.toR, z + r • w₀, ?_⟩
  have hf : (o1boxPlaceC7 ξ c c₁ K τ z r).base.f (z + r • w₀) = τ.f w₀ := by
    show τ.f (r⁻¹ • (z + r • w₀ - z)) = τ.f w₀
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hf]; exact hw₀

/-! ## The single-shift amplification (O1-Box F2: one microscopic ratio, constants after it) -/

/-- **Restoration at ONE shift gives the marginal at that shift** (the single-`σ` form of
`o1p_marginal_of_trialRestore`; same proof): for every `q > 0` there is `η > 0` (depending only on
`q` and `pRev`) such that, for every reserve `ρ`, threshold `b₂` and admission factor `θa`, there is
`σ₁` (independent of the working event) with: at every single shift `σ ≥ σ₁`, a per-trial
restoration bound `≤ η` at `σ` for a null-measurable `Work` gives `P(¬Work) ≤ q` at `σ`. So the
template family, `b'` and `rG` may be chosen after `σ` (Lemma 13.28's order, 4137–4166). -/
theorem c7r_marginal_oneShift (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) {q : ℝ} (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (b₂ θa : ℝ), 0 < θa →
      ∃ σ₁ : ℤ, ∀ σ : ℤ, σ₁ ≤ σ → ∀ (Work : Distribution p.d → Space p.d → ℤ → Prop),
        (∀ z J, NullMeasurableSet {h | Work h z J} (i11Law p)) →
        (∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
          ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
          i11Law p (T18D1R4DistRW p D E c ARev ρ b₂ x j ∩ {h | ¬ Work h z (j + σ)}) ≤
            ENNReal.ofReal η) →
        ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
          i11Law p {h | ¬ Work h z (j + σ)} ≤ ENNReal.ofReal q := by
  obtain ⟨n, hn, hT⟩ := o1p_outer_trials p hD hE hDpre hEpre hBD hBE c hp hp1 1 (half_pos hq)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨q / 2 / n, by positivity, fun ρ hρ0 hρ1 b₂ θa hθa => ?_⟩
  obtain ⟨σ₁, hσ₁⟩ := hT ρ hρ0 hρ1 b₂ (fun _ z _ => z) θa hθa
  refine ⟨σ₁, fun σ hσ Work hWork hR j hj z => ?_⟩
  obtain ⟨zc, hzc, hS⟩ := hσ₁ σ hσ j hj z
  have h1 := hS {h | ¬ Work h z (j + σ)} (hWork z (j + σ)).compl
  have hsub : {h | ¬ Work h z (j + σ)} ∩ o1pTrialMarks p D E c ARev ρ b₂ zc j ⊆
      ⋃ k : Fin n, (T18D1R4DistRW p D E c ARev ρ b₂ (zc 0 k) j ∩ {h | ¬ Work h z (j + σ)}) := by
    intro h ⟨hW, hM⟩
    simp only [o1pTrialMarks, mem_iInter, mem_iUnion] at hM
    obtain ⟨k, hk⟩ := hM 0
    exact mem_iUnion.2 ⟨k, hk, hW⟩
  have hk : ∀ k : Fin n, i11Law p (T18D1R4DistRW p D E c ARev ρ b₂ (zc 0 k) j ∩
      {h | ¬ Work h z (j + σ)}) ≤ ENNReal.ofReal (q / 2 / n) := by
    intro k
    refine hR j hj z (zc 0 k) ?_
    have := hzc 0 k
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  calc i11Law p {h | ¬ Work h z (j + σ)}
      ≤ i11Law p ({h | ¬ Work h z (j + σ)} ∩ o1pTrialMarks p D E c ARev ρ b₂ zc j) +
          ENNReal.ofReal (q / 2) := h1
    _ ≤ (∑ _k : Fin n, ENNReal.ofReal (q / 2 / n)) + ENNReal.ofReal (q / 2) := by
        refine add_le_add ((measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun k _ => hk k))) le_rfl
    _ = ENNReal.ofReal q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

/-! ## O1C7, restated (AUD-K-2 F1 repair (i), O1-Box F1/F2, AUD-J-1's `1 < c₁·b₂`) -/

/-- **O1C7 — Lemma 13.28 at one failure level, one threshold and one microscopic ratio.**
* the constants `K₀` (all but `b'`, `rG`) are fixed before `η`; no crossing or environment constant
  is a binder (the restoration is on the **event-only** working event `t18pdc3bWork`; the full
  `t18WorkC7`'s marginal is the union bound `c7r_work_marginal_union`);
* `∀ c₁, 1 < c₁·b₂` (O1-Real F-c₁);
* the geometry `θa r₀ ρ' v` before the shift; then for every `σ₁` one shift `σ ≥ σ₁` and the template
  data at that shift, with `b'`, `rG` (in `K`) chosen after `σ` (O1-Box F2);
* the contract is the adopted `T18C7CtrR` (`f ≤ 0` on the buffers, O1-Box F1);
* the profiles carry a Cameron–Martin bound (the record's `hF`). -/
def T18F4O1C7 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η : ℝ, 0 < η →
    ∃ (θa r₀ ρ' : ℝ) (v : ℤ → Space p.d),
      0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧
      (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
      ∀ σ₁ : ℤ, ∃ σ : ℤ, σ₁ ≤ σ ∧
        ∃ (K : T18C7Consts) (fL : Space p.d → ℤ → ℕ → Space p.d → ℝ)
          (UL : Space p.d → ℤ → ℕ → Set (Space p.d))
          (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
          O1BoxAgreeC7 K K₀ ∧
          (∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (fL z J k) (UL z J k) c₁) ∧
          (∃ M : ℝ, 0 ≤ M ∧ ∀ z J k, IsCMBounded (fL z J k) M) ∧
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
            ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
            i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
              {h | ¬ t18pdc3bWork p D E Θ h (z + v (j + σ)) (j + σ)}) ≤ ENNReal.ofReal η

/-! ## O9-Sel (label selection), statement typechecked -/

open Classical in
/-- **O9-Sel** (deterministic, double counting; AUD-K-1 §3.4 PASS-WITH-NOTES): off O9's density
event, at most half of the window levels have more than an eighth of a bin's centres without the
chain environment at their own centre and own level. Used at `j = i.2.1` (label level `J = j + 1`
in `T18F4SpanC7R`, see §K′ item 4). §K's text lacked `open Classical in` (no `DecidablePred`). -/
def T18F4O9SelC7 (p : Parameters) : Prop :=
  ∀ (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ) (N₀ : ℕ) (ε R : ℝ) (h : Distribution p.d),
    h ∉ t18ExChainD p D c εc AHc N₀ ε R → ∀ S : Finset (Space p.d), (↑S ⊆ t18ChainGridD p ε R) →
      2 * {j ∈ scaleWin ε R | S.card < 8 * (S.filter fun x' =>
          ¬ t18ChainEnv p D c εc AHc R h x' (t18MesoLevel R N₀) j).card}.ncard ≤
        (scaleWin ε R).ncard

/-! ## O6 at the adopted contract (watch item W-fb) -/

/-- **O6C7r** (open; new with the adopted contract): O6 (`t18c5_hobl_of_cert`) at `T18C7CtrR` with the
restoration budgets `rI·u`, `rG·u` **without** the factor `e^{ξ fb}`. Under `T18C7CtrR` the profile
may be negative on the buffers (the hole collars carry the wall weight), and the proved O6 pays
`e^{ξ fb}` (`f ≥ −fb` there). The builder needs `inactL < C·a/32` with `rI` fixed before the
profiles, so a factor depending on the profiles' wall depth cannot be paid in that order. The paper
restores inside the holes' cores at weight `1` (4151–4166), so the factor should not arise; this
item records that the certificate (O1-Box's `O1RealCertAt`) must keep its restoration routes in
`{f = 0}`. -/
def T18F4O6C7r (p : Parameters) : Prop :=
  ∀ {D E : Rule p}, Canonical p D → Canonical p E → ∀ (c : ℝ → ℝ) (K : T18C7Consts)
    (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ), 0 < r →
    T18C7CtrR p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1 →
    ∀ (ω : Distribution p.d), ω ∈ s18GoodField p D → ω ∈ s18GoodField p E →
    ∀ (F : C(Space p.d, ℝ)), (∀ w ∈ θ.base.B, F w = θ.base.f w) →
      (∀ w ∈ Metric.sphere z r, F w = 0) →
      addFun ω F ∈ t18pdc3bEvent D E r z θ →
      ∀ P : C(unitInterval, Space p.d),
        (ω, P) ∈ S17.localAdmissibleCodes D E (fun _ => 1) θ.base.B θ.base.W
          (K.A' * i11RawUnit p c r z ω) →
        (ω, P) ∈ S17.localPathObligation D E (fun _ => 1) θ.base.U (K.b' * i11RawUnit p c r z ω)
          θ.base.c1 θ.base.f θ.base.buffers
          (ENNReal.ofReal (K.rI * i11RawUnit p c r z ω))
          (ENNReal.ofReal (K.rG * i11RawUnit p c r z ω))

end PositiveQMetric

#print axioms PositiveQMetric.c7r_spanC7R_holds
#print axioms PositiveQMetric.c7r_event3_of_work
#print axioms PositiveQMetric.c7r_armEnv_marginal_E
#print axioms PositiveQMetric.c7r_depth_ge
#print axioms PositiveQMetric.c7r_F4O17_E
#print axioms PositiveQMetric.c7r_crossD
#print axioms PositiveQMetric.c7r_crossE_of_bridge
#print axioms PositiveQMetric.c7r_work_marginal_union
#print axioms PositiveQMetric.c7r_ctr_witness
#print axioms PositiveQMetric.c7r_marginal_oneShift
