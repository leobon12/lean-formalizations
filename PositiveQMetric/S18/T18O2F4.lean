import PositiveQMetric.S18.T18WorkR4
import PositiveQMetric.S18.T18PDbField
import PositiveQMetric.S18.T18ArmEnvC4

/-!
# O2-F4: field 4's obligation O2 (the arm-environment marginal of `T18ArmEnvC5`) is FALSE as stated

QAUDIT-9 §I10, obligation O2 (ruling Q50), asks for the marginal

```
theorem t18_armEnv_marginal (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (c : ℝ → ℝ) (hc : I11RescalingProfile p D c) (ρc : ℝ) (hρc : 0 < ρc) :
    ∀ q₃ > 0, ∃ K : T18C5Consts, K.ρc = ρc ∧ ∀ (Kc : Space p.d → ℤ → Set (Space p.d)),
      (∀ z J, {w | ρc * 64 ^ J ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * ρc * 64 ^ J} ⊆ Kc z J) →
      ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃ (fun h z J => T18ArmEnvC5 p D c K (Kc z J) z ((64:ℝ) ^ J) h)
```

This file proves that the statement is false, in two ways.

* **Constants** (`t18o2_marginal_false_of_half_le`, `t18o2_statement_vacuous`): a `T18C5Consts` has
  `a_f < ρc`, `2 ρc < b_f < 1`, so `ρc < 1/2`; at `ρc ≥ 1/2` the conclusion fails for every rule. Hence
  the statement can hold only if no admissible `(p, D, c)` exists at all.
* **Singular points** (`t18o2_finite_ae_of_marginal`, `t18o2_marginal_false_of_infiniteDistance`):
  clause (iii) of the arm environment (the `D[Kc]`-diameter of the collar is at most `ℓp c r`) bounds
  the recentred distance between *every* two points of the collar. So the marginal, for every `q₃`,
  forces: almost surely no two points of any collar are at infinite distance, and (collars with integer
  centres and all 64-adic radii cover every pair of points) almost surely `D_h(x, y) < ∞` for all
  `x, y`. A rule with singular points (Definition 1.1 allows them; for `Q < √(2d)` the points of
  thickness in `(Q, √(2d))` are singular) therefore refutes O2. The one input this needs is named:
  `T18O2InfiniteDistanceInput`.

* **Clause (i) as well** (`t18o2_clauseI_singular_exit`, F4-Arms F3 checked against `T18ArmEnvC5`):
  clause (i) bounds the length of every geodesic piece inside the collar (`t18o2_clauseI_len_le`), so
  by lower semicontinuity no geodesic starting near a singular point `s` with `closedBall s δ` in the
  collar can reach distance `δ` from `s`. Removing clause (iii) alone does not repair O2.

The definitions of QAUDIT-9 §I2–§I3 (`T18C5Consts`, `t18Rescale`, `T18ArmEnvC5`; R8-F4Final's
`S18/T18WorkR5.lean`, not built when this packet started) are copied verbatim under the
`T18O2`/`t18o2` prefix. Bridge: `T18ArmEnvC5 p D c K = T18O2ArmEnvC5 p D c ⟨K.a_f, …, K.h_wm⟩` by
`rfl` (R8's later `h_band` with `b_f < 1/2` maps into §I2's `b_f < 1` by weakening; then every
statement here transfers, and refutation 1 holds already at `ρc ≥ 1/4`).

The last section states the weakest correct form (`T18O2ArmEnvW`, `T18O2MarginalW`): the clauses of
the environment that survive singular points (internal lower barrier, internal crossing lower bound),
and proves that it still yields (13.16)'s first modulus for every arm whose clock is at most `ℓp c r`
(`t18o2w_firstModulus`). Report: `planning/reports/O2-F4.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## §I2–§I3 verbatim (R8-F4Final's `T18WorkR5.lean`), prefixed -/

/-- Verbatim copy of `T18C5Consts` (QAUDIT-9 §I2). -/
structure T18O2C5Consts where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  a' : ℝ
  b' : ℝ
  A' : ℝ
  rI : ℝ
  rG : ℝ
  Λ' : ℝ
  wm : ℝ
  h_af : 0 < a_f
  h_band : a_f < ρc ∧ 2 * ρc < b_f ∧ b_f < 1
  h_mod : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm
  h_clk : 0 < ℓm ∧ ℓm ≤ ℓp
  h_thr : 0 < a' ∧ 0 < b' ∧ 0 < A' ∧ 0 < rI ∧ 0 < rG
  h_span : 2 * Λ' ≤ A'
  h_wm : 2 ≤ wm

/-- Verbatim copy of `t18Rescale` (QAUDIT-9 §I2). -/
def t18o2Rescale {d : ℕ} (z : Space d) (r u : ℝ) (code : S17.ArmCode (Space d)) :
    S17.ArmCode (Space d) :=
  (⟨fun t => r⁻¹ • (code.1 t - z), by fun_prop⟩, code.2 / u)

/-- Verbatim copy of `T18ArmEnvC5` (QAUDIT-9 §I3). -/
def T18O2ArmEnvC5 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18O2C5Consts)
    (Kc : Set (Space p.d)) (z : Space p.d) (r : ℝ) (h : Distribution p.d) : Prop :=
  let col := {w : Space p.d | K.ρc * r ≤ cubicalRadius (w - z) ∧
    cubicalRadius (w - z) ≤ 2 * K.ρc * r}
  (∀ (γ : C(unitInterval, Space p.d)) (L : ℝ), (∀ t, γ t ∈ col) →
      T18UnitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric γ L →
      T18PDc3bModulus K.Hm K.αm K.βm (t18o2Rescale z r (c r) (γ, L))) ∧
  (∀ a b : Space p.d, cubicalRadius (a - z) = K.ρc * r → cubicalRadius (b - z) = 2 * K.ρc * r →
      ENNReal.ofReal (K.ℓm * c r) ≤ (D (t18wlRec r z h)).toExtMetric (a, b)) ∧
  (∀ a ∈ col, ∀ b ∈ col,
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) Kc (a, b) ≤
        ENNReal.ofReal (K.ℓp * c r))

/-! ## O2, exactly as stated -/

/-- **O2's conclusion** for one rule `D`, profile `c` and collector level `ρc` (QAUDIT-9 §I10,
verbatim with `T18C5Consts`/`T18ArmEnvC5` → the prefixed copies). -/
def T18O2Marginal (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ρc : ℝ) : Prop :=
  ∀ q₃ > 0, ∃ K : T18O2C5Consts, K.ρc = ρc ∧ ∀ (Kc : Space p.d → ℤ → Set (Space p.d)),
    (∀ z J, {w | ρc * 64 ^ J ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * ρc * 64 ^ J} ⊆
      Kc z J) →
    ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃
      (fun h z J => T18O2ArmEnvC5 p D c K (Kc z J) z ((64:ℝ) ^ J) h)

/-- **Obligation O2 (`t18_armEnv_marginal`) as a proposition**, with exactly §I10's hypotheses. -/
def T18O2Statement : Prop :=
  ∀ (p : Parameters), 0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p D c → ∀ (ρc : ℝ), 0 < ρc → T18O2Marginal p D c ρc

/-! ## Refutation 1: the constants force `ρc < 1/2` -/

/-- Every constant record has `0 < ρc < 1/2` (`a_f < ρc`, `2 ρc < b_f < 1`). -/
theorem t18o2_consts_rho (K : T18O2C5Consts) : 0 < K.ρc ∧ K.ρc < 1 / 2 := by
  have h1 := K.h_af
  obtain ⟨h2, h3, h4⟩ := K.h_band
  constructor <;> linarith

/-- **O2's conclusion fails at every `ρc ≥ 1/2`, for every rule and profile.** -/
theorem t18o2_marginal_false_of_half_le (p : Parameters) (D : Rule p) (c : ℝ → ℝ) {ρc : ℝ}
    (hρc : 1 / 2 ≤ ρc) : ¬ T18O2Marginal p D c ρc := by
  intro H
  obtain ⟨K, hK, -⟩ := H 1 one_pos
  have := (t18o2_consts_rho K).2
  linarith

/-- **O2 holds only vacuously**: if the statement were true, no rule satisfying its hypotheses
would exist (instantiate it at `ρc = 1`). -/
theorem t18o2_statement_vacuous (hO2 : T18O2Statement) (p : Parameters) (hQ : 0 < Q p)
    {D : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (c : ℝ → ℝ) :
    ¬ I11RescalingProfile p D c := fun hc =>
  t18o2_marginal_false_of_half_le p D c (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (hO2 p hQ hD hDpre c hc 1 one_pos)

/-! ## Refutation 2: the marginal forbids infinite distances -/

/-- The closed collar `{ρ r ≤ |w − z|_∞ ≤ 2 ρ r}`. -/
def t18o2Col {d : ℕ} (ρ : ℝ) (z : Space d) (r : ℝ) : Set (Space d) :=
  {w | ρ * r ≤ cubicalRadius (w - z) ∧ cubicalRadius (w - z) ≤ 2 * ρ * r}

/-- **Clause (iii) bounds the recentred distance between any two points of the collar**
(deterministic: `D ≤ D[Kc]` for the weight `1`, `t18pdc3bR4_le_weightedDistOn`). -/
theorem t18o2_armEnv_dist_lt_top {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K : T18O2C5Consts}
    {Kc : Set (Space p.d)} {z : Space p.d} {r : ℝ} {h : Distribution p.d}
    (henv : T18O2ArmEnvC5 p D c K Kc z r h) {a b : Space p.d} (ha : a ∈ t18o2Col K.ρc z r)
    (hb : b ∈ t18o2Col K.ρc z r) : (D (t18wlRec r z h)).toExtMetric (a, b) < ⊤ := by
  have h3 := henv.2.2 a ha b hb
  have hle := t18pdc3bR4_le_weightedDistOn (D (t18wlRec r z h)).toExtMetric (fun _ => (1 : ℝ)) Kc
    (c := 1) (fun _ _ => le_rfl) a b
  rw [ENNReal.ofReal_one, one_mul] at hle
  exact lt_of_le_of_lt (hle.trans h3) ENNReal.ofReal_lt_top

/-- Under the constant Weyl rule, the recentred metric is infinite exactly where `D_h` is. -/
theorem t18o2_rec_eq_top_iff {p : Parameters} {D : Rule p} {h : Distribution p.d} {r : ℝ}
    {z : Space p.d}
    (hW : (D (t18wlRec r z h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -sphereAvg h r z)) (Real.exp_pos _))
    (x y : Space p.d) :
    (D (t18wlRec r z h)).toExtMetric (x, y) = ⊤ ↔ (D h).toExtMetric (x, y) = ⊤ := by
  rw [hW, ExtMetric.scale_apply]
  have h0 : ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg h r z)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  constructor
  · intro hx
    by_contra hne
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne hx
  · intro hx
    rw [hx]
    exact ENNReal.mul_top h0

/-- **The marginal makes infinite recentred distances in a collar a null event**, at every centre
and level (for every `q₃ > 0` the event lies in the arm environment's failure, of measure `≤ q₃`). -/
theorem t18o2_collar_null {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {ρc : ℝ}
    (H : T18O2Marginal p D c ρc) (z : Space p.d) (J : ℤ) :
    i11Law p {h | ∃ a ∈ t18o2Col ρc z ((64:ℝ) ^ J), ∃ b ∈ t18o2Col ρc z ((64:ℝ) ^ J),
      (D (t18wlRec ((64:ℝ) ^ J) z h)).toExtMetric (a, b) = ⊤} = 0 := by
  set B := {h | ∃ a ∈ t18o2Col ρc z ((64:ℝ) ^ J), ∃ b ∈ t18o2Col ρc z ((64:ℝ) ^ J),
      (D (t18wlRec ((64:ℝ) ^ J) z h)).toExtMetric (a, b) = ⊤} with hB
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  rw [zero_add]
  obtain ⟨K, hK, hgood⟩ := H (ε : ℝ) (by exact_mod_cast hε)
  have hJ := hgood (fun z J => t18o2Col ρc z ((64:ℝ) ^ J)) (fun _ _ => subset_rfl) J z
  have hsub : B ⊆ {h | ¬ T18O2ArmEnvC5 p D c K (t18o2Col ρc z ((64:ℝ) ^ J)) z ((64:ℝ) ^ J) h} := by
    rintro h ⟨a, ha, b, hb, hab⟩ henv
    rw [← hK] at ha hb
    exact (t18o2_armEnv_dist_lt_top henv ha hb).ne hab
  calc i11Law p B ≤ _ := measure_mono hsub
    _ ≤ ENNReal.ofReal (ε : ℝ) := hJ
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- **The marginal makes `D_h` a.s. finite on every collar** (constant Weyl rule of `PreStrong`). -/
theorem t18o2_collar_finite_ae {p : Parameters} {D : Rule p} (hDpre : PreStrong p D)
    {c : ℝ → ℝ} {ρc : ℝ} (H : T18O2Marginal p D c ρc) (z : Space p.d) (J : ℤ) :
    ∀ᵐ h ∂i11Law p, ∀ a ∈ t18o2Col ρc z ((64:ℝ) ^ J), ∀ b ∈ t18o2Col ρc z ((64:ℝ) ^ J),
      (D h).toExtMetric (a, b) < ⊤ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (t18o2_collar_null H z J),
    t18wl_rec_eq_scale_ae p D hDpre] with h hB hW a ha b hb
  refine lt_top_iff_ne_top.mpr fun hab => hB ⟨a, ha, b, hb, ?_⟩
  exact (t18o2_rec_eq_top_iff (hW ((64:ℝ) ^ J) z) a b).mpr hab

/-! ### Covering pairs of points by collars with integer centres -/

/-- The triangle inequality for the cubical radius. -/
theorem t18o2_cr_sub_le {d : ℕ} (a b c : Space d) :
    cubicalRadius (a - c) ≤ cubicalRadius (a - b) + cubicalRadius (b - c) := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a - c) i) = (fun i => (a - b) i) + (fun i => (b - c) i) := by
    funext i
    simp
  rw [this]
  exact norm_add_le _ _

theorem t18o2_cr_sub_comm {d : ℕ} (a b : Space d) :
    cubicalRadius (a - b) = cubicalRadius (b - a) := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a - b) i) = -(fun i => (b - a) i) := by
    funext i
    simp
  rw [this, norm_neg]

/-- The integer lattice point with coordinates `⌊x i⌋`. -/
def t18o2Floor {d : ℕ} (k : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

theorem t18o2_cr_floor_le {d : ℕ} (x : Space d) :
    cubicalRadius (x - t18o2Floor (fun i => ⌊x i⌋)) ≤ 1 := by
  unfold cubicalRadius
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp only [t18o2Floor, PiLp.sub_apply, Real.norm_eq_abs]
  have h0 := Int.floor_le (x i)
  have h1 := Int.lt_floor_add_one (x i)
  rw [abs_le]
  constructor <;> linarith

/-- The vector `s e₀`, of cubical radius `s ≥ 0`. -/
def t18o2Axis {d : ℕ} (hd : 0 < d) (s : ℝ) : Space d :=
  WithLp.toLp 2 (fun i => if i = ⟨0, hd⟩ then s else 0)

theorem t18o2_cr_axis {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    cubicalRadius (t18o2Axis hd s) = s := by
  unfold cubicalRadius
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hs).mpr fun i => ?_
    simp only [t18o2Axis, Real.norm_eq_abs]
    split_ifs
    · simp [abs_of_nonneg hs]
    · simpa using hs
  · have h0 := norm_le_pi_norm (fun i : Fin d => (t18o2Axis hd s) i) ⟨0, hd⟩
    simpa [t18o2Axis, Real.norm_eq_abs, abs_of_nonneg hs] using h0

/-- **Any two points lie in one collar with an integer centre and a 64-adic radius.** -/
theorem t18o2_exists_collar {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) (x y : Space d) :
    ∃ (k : Fin d → ℤ) (J : ℤ), x ∈ t18o2Col ρ (t18o2Floor k) ((64:ℝ) ^ J) ∧
      y ∈ t18o2Col ρ (t18o2Floor k) ((64:ℝ) ^ J) := by
  set δ := cubicalRadius (y - x) with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (δ + 1) / ρ) (by norm_num : (1 : ℝ) < 64)
  set R : ℝ := (64:ℝ) ^ (n : ℤ) with hR
  have hRn : R = (64:ℝ) ^ n := by rw [hR, zpow_natCast]
  have hρR : 2 * (δ + 1) ≤ ρ * R := by
    rw [hRn]
    have := (div_lt_iff₀ hρ).mp hn
    linarith
  set t : ℝ := 3 / 2 * (ρ * R) with ht
  have hR0 : 0 < R := by rw [hRn]; positivity
  have ht0 : 0 ≤ t := by positivity
  set zs : Space d := x - t18o2Axis hd t with hzs
  set z : Space d := t18o2Floor (fun i => ⌊zs i⌋) with hz
  have hxzs : cubicalRadius (x - zs) = t := by
    rw [hzs, sub_sub_cancel]
    exact t18o2_cr_axis hd ht0
  have hzz : cubicalRadius (zs - z) ≤ 1 := t18o2_cr_floor_le zs
  have hzz' : cubicalRadius (z - zs) ≤ 1 := by rw [t18o2_cr_sub_comm]; exact hzz
  -- `|x − z|` within `1` of `t`
  have hx1 : cubicalRadius (x - z) ≤ t + 1 := by
    have := t18o2_cr_sub_le x zs z
    linarith
  have hx2 : t - 1 ≤ cubicalRadius (x - z) := by
    have := t18o2_cr_sub_le x z zs
    linarith
  have hyx : cubicalRadius (y - x) = δ := rfl
  have hxy : cubicalRadius (x - y) = δ := by rw [t18o2_cr_sub_comm]
  have hy1 : cubicalRadius (y - z) ≤ t + 1 + δ := by
    have := t18o2_cr_sub_le y x z
    linarith
  have hy2 : t - 1 - δ ≤ cubicalRadius (y - z) := by
    have := t18o2_cr_sub_le x y z
    linarith
  have h2 : 2 ≤ ρ * R := by linarith
  refine ⟨fun i => ⌊zs i⌋, n, ?_, ?_⟩
  · show ρ * R ≤ cubicalRadius (x - z) ∧ cubicalRadius (x - z) ≤ 2 * ρ * R
    constructor <;> linarith
  · show ρ * R ≤ cubicalRadius (y - z) ∧ cubicalRadius (y - z) ≤ 2 * ρ * R
    constructor <;> linarith

/-- **The marginal (at any `ρc`) makes `D_h` a.s. finite everywhere**: almost surely no two points
are at infinite distance, i.e. `D_h` has no singular point. -/
theorem t18o2_finite_ae_of_marginal {p : Parameters} {D : Rule p} (hDpre : PreStrong p D)
    {c : ℝ → ℝ} {ρc : ℝ} (H : T18O2Marginal p D c ρc) :
    ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d, (D h).toExtMetric (x, y) < ⊤ := by
  have hρ : 0 < ρc := by
    obtain ⟨K, hK, -⟩ := H 1 one_pos
    rw [← hK]
    exact (t18o2_consts_rho K).1
  have hd : 0 < p.d := by have := p.dimension; omega
  have hall : ∀ᵐ h ∂i11Law p, ∀ kJ : (Fin p.d → ℤ) × ℤ,
      ∀ a ∈ t18o2Col ρc (t18o2Floor kJ.1) ((64:ℝ) ^ kJ.2),
        ∀ b ∈ t18o2Col ρc (t18o2Floor kJ.1) ((64:ℝ) ^ kJ.2), (D h).toExtMetric (a, b) < ⊤ :=
    ae_all_iff.mpr fun kJ => t18o2_collar_finite_ae hDpre H _ kJ.2
  filter_upwards [hall] with h hh x y
  obtain ⟨k, J, hx, hy⟩ := t18o2_exists_collar hd hρ x y
  exact hh (k, J) x hx y hy

/-- **The named input of the supercritical regime**: with positive probability two points are at
infinite `D_h`-distance (a singular point exists). Definition 1.1 allows this ("neither finite
diameter of those sets nor finiteness at their every point"); for `0 < Q < √(2d)` every point of
thickness `α ∈ (Q, √(2d))` is singular. Not proved here, and not needed by anything but the
refutation below. -/
def T18O2InfiniteDistanceInput (p : Parameters) (D : Rule p) : Prop :=
  ¬ ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d, (D h).toExtMetric (x, y) < ⊤

/-- **O2 is false for every rule with singular points**, at every `ρc` and every profile. -/
theorem t18o2_marginal_false_of_infiniteDistance (p : Parameters) {D : Rule p}
    (hDpre : PreStrong p D) (hinf : T18O2InfiniteDistanceInput p D) (c : ℝ → ℝ) (ρc : ℝ) :
    ¬ T18O2Marginal p D c ρc := fun H => hinf (t18o2_finite_ae_of_marginal hDpre H)

/-- **O2 as stated forces every admissible rule to be finite** (no singular points), for every rule
of its hypotheses: so it cannot serve the regime `0 < Q < √(2d)`. -/
theorem t18o2_statement_forces_finite (hO2 : T18O2Statement) (p : Parameters) (hQ : 0 < Q p)
    {D : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (c : ℝ → ℝ)
    (hc : I11RescalingProfile p D c) :
    ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d, (D h).toExtMetric (x, y) < ⊤ :=
  t18o2_finite_ae_of_marginal hDpre (hO2 p hQ hD hDpre c hc (1 / 4) (by norm_num))

/-! ## Clause (i) also fails near a singular point (F4-Arms F3 against `T18ArmEnvC5`)

Clause (i) bounds the length of every isometric piece lying in the collar by `Hm c r (‖Δ‖/r)^βm`
(its second modulus at `s = 0`, `t = 1`). By lower semicontinuity, pieces starting near a singular
point and reaching a fixed sphere around it have unbounded length. So clause (i) forbids such pieces;
in the supercritical regime they exist (nonsingular points are dense and joined to far points by
geodesics), hence dropping clause (iii) alone does not repair O2. -/

/-- **The tube lemma for a lower semicontinuous function infinite on `{s} × S`**, `S` compact. -/
theorem t18o2_lsc_tube {X : Type*} [TopologicalSpace X] {f : X × X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {s : X} {S : Set X} (hS : IsCompact S)
    (hsS : ∀ w ∈ S, f (s, w) = ⊤) {M : ℝ≥0∞} (hM : M < ⊤) :
    ∀ᶠ x in nhds s, ∀ w ∈ S, M < f (x, w) :=
  hS.eventually_forall_of_forall_eventually fun w hw =>
    hf (s, w) M (by show M < f (s, w); rw [hsS w hw]; exact hM)

/-- **Clause (i) bounds the length of every isometric piece in the collar.** -/
theorem t18o2_clauseI_len_le {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K : T18O2C5Consts}
    {Kc : Set (Space p.d)} {z : Space p.d} {r : ℝ} (hr : 0 < r) (hcr : 0 < c r)
    {h : Distribution p.d} (henv : T18O2ArmEnvC5 p D c K Kc z r h) {P : ℝ → Space p.d} {a b : ℝ}
    (hab : a < b) (hP : ContinuousOn P (Icc a b))
    (hgeo : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D (t18wlRec r z h)).toExtMetric (P x, P y) = ENNReal.ofReal (y - x))
    (hcol : ∀ x ∈ Icc a b, P x ∈ t18o2Col K.ρc z r) :
    b - a ≤ K.Hm * c r * (‖P b - P a‖ / r) ^ K.βm := by
  have hgeo1 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D (t18wlRec r z h)).toExtMetric (P x, P y) = ENNReal.ofReal (1 * (y - x)) := by
    intro x hx y hy hxy
    rw [one_mul]
    exact hgeo x hx y hy hxy
  have hU := t18ae_unitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric one_pos hab hP hgeo1
  have hmod := henv.1 (t18aeCode P hab.le hP) (1 * (b - a))
    (fun u => by rw [t18aeCode_apply]; exact hcol _ (t18ae_affine_mem hab.le u)) hU
  have h01 := (hmod 0 1).2
  have e1 : (t18o2Rescale z r (c r) (t18aeCode P hab.le hP, 1 * (b - a))).1 1 -
      (t18o2Rescale z r (c r) (t18aeCode P hab.le hP, 1 * (b - a))).1 0 = r⁻¹ • (P b - P a) := by
    show r⁻¹ • (t18aeCode P hab.le hP 1 - z) - r⁻¹ • (t18aeCode P hab.le hP 0 - z) = _
    rw [t18aeCode_one, t18aeCode_zero, ← smul_sub, sub_sub_sub_cancel_right]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr] at h01
  have e2 : (t18o2Rescale z r (c r) (t18aeCode P hab.le hP, 1 * (b - a))).2 = (b - a) / c r := by
    show 1 * (b - a) / c r = _
    rw [one_mul]
  rw [e2] at h01
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero, abs_one, mul_one] at h01
  rw [div_le_iff₀ hcr] at h01
  rw [inv_mul_eq_div] at h01
  linarith

/-- **Clause (i) forbids isometric pieces in the collar from near a singular point to a sphere
around it.** If `s` is at infinite recentred distance from every other point, then for each `δ > 0`
some `η > 0` admits no isometric piece inside the collar starting within `η` of `s` and ending at
Euclidean distance `δ` from `s`. -/
theorem t18o2_clauseI_singular {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K : T18O2C5Consts}
    {Kc : Set (Space p.d)} {z : Space p.d} {r : ℝ} (hr : 0 < r) (hcr : 0 < c r)
    {h : Distribution p.d} (henv : T18O2ArmEnvC5 p D c K Kc z r h) {s : Space p.d}
    (hs : ∀ w, w ≠ s → (D (t18wlRec r z h)).toExtMetric (s, w) = ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (P : ℝ → Space p.d) (a b : ℝ), a < b → ContinuousOn P (Icc a b) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
        (D (t18wlRec r z h)).toExtMetric (P x, P y) = ENNReal.ofReal (y - x)) →
      (∀ x ∈ Icc a b, P x ∈ t18o2Col K.ρc z r) → ‖P a - s‖ < η → ‖P b - s‖ = δ → False := by
  set Λ : ℝ := K.Hm * c r * ((δ + 1) / r) ^ K.βm with hΛ
  have htube := t18o2_lsc_tube (D (t18wlRec r z h)).lowerSemicontinuous (s := s)
    (isCompact_sphere s δ) (fun w hw => hs w (by
      intro hws
      rw [hws, mem_sphere_iff_norm, sub_self, norm_zero] at hw
      exact hδ.ne' hw.symm)) (ENNReal.ofReal_lt_top (r := Λ))
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp htube
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, fun P a b hab hP hgeo hcol ha hb => ?_⟩
  have hlen := t18o2_clauseI_len_le hr hcr henv hab hP hgeo hcol
  have hΔ : ‖P b - P a‖ ≤ δ + 1 := by
    have h1 : ‖P b - P a‖ ≤ ‖P b - s‖ + ‖s - P a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev s] at h1
    have h2 : ‖P a - s‖ < 1 := ha.trans_le (min_le_right _ _)
    linarith
  have hmono : (‖P b - P a‖ / r) ^ K.βm ≤ ((δ + 1) / r) ^ K.βm :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hΔ hr.le) K.h_mod.2.2.2.le
  have hHc : 0 ≤ K.Hm * c r := mul_nonneg K.h_mod.1.le hcr.le
  have hbaΛ : b - a ≤ Λ := hlen.trans (mul_le_mul_of_nonneg_left hmono hHc)
  have hfar := hball (P a) (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ha.trans_le (min_le_left _ _)) (P b) (by rw [mem_sphere_iff_norm]; exact hb)
  replace hfar : ENNReal.ofReal Λ < (D (t18wlRec r z h)).toExtMetric (P a, P b) := hfar
  rw [hgeo a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab.le] at hfar
  exact absurd (ENNReal.ofReal_le_ofReal hbaΛ) (not_le.mpr hfar)

/-- **First exit from a ball**: a continuous path from inside `B(s, δ)` to its complement has an
initial piece inside the closed ball ending on the sphere. -/
theorem t18o2_first_exit {d : ℕ} {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) {s : Space d} {δ : ℝ} (ha : ‖P a - s‖ < δ)
    (hb : δ ≤ ‖P b - s‖) :
    ∃ e ∈ Ioc a b, ‖P e - s‖ = δ ∧ ∀ x ∈ Icc a e, ‖P x - s‖ ≤ δ := by
  have hg : ContinuousOn (fun x => ‖P x - s‖) (Icc a b) := (hP.sub continuousOn_const).norm
  set T := Icc a b ∩ (fun x => ‖P x - s‖) ⁻¹' Ici δ with hT
  have hTc : IsClosed T := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbT : b ∈ T := ⟨right_mem_Icc.2 hab, hb⟩
  have hTne : T.Nonempty := ⟨b, hbT⟩
  have hTbdd : BddBelow T := ⟨a, fun x hx => hx.1.1⟩
  set e := sInf T with he
  have heT : e ∈ T := hTc.csInf_mem hTne hTbdd
  have hae : a < e := by
    rcases eq_or_lt_of_le heT.1.1 with h | h
    · exfalso
      have h2 : δ ≤ ‖P e - s‖ := heT.2
      rw [← h] at h2
      linarith
    · exact h
  have heb : e ≤ b := csInf_le hTbdd hbT
  have hlt : ∀ x ∈ Ico a e, ‖P x - s‖ ≤ δ := by
    intro x hx
    by_contra hcon
    rw [not_le] at hcon
    have hxT : x ∈ T := ⟨⟨hx.1, hx.2.le.trans heb⟩, hcon.le⟩
    exact absurd (csInf_le hTbdd hxT) (not_le.mpr hx.2)
  have hS : IsClosed (Icc a e ∩ (fun x => ‖P x - s‖) ⁻¹' Iic δ) :=
    (hg.mono (Icc_subset_Icc_right heb)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Icc a e ⊆ Icc a e ∩ (fun x => ‖P x - s‖) ⁻¹' Iic δ := by
    have h1 : closure (Ico a e) ⊆ Icc a e ∩ (fun x => ‖P x - s‖) ⁻¹' Iic δ :=
      closure_minimal (fun x hx => ⟨Ico_subset_Icc_self hx, hlt x hx⟩) hS
    rwa [closure_Ico hae.ne] at h1
  have hall : ∀ x ∈ Icc a e, ‖P x - s‖ ≤ δ := fun x hx => (hsub hx).2
  exact ⟨e, ⟨hae, heb⟩, le_antisymm (hall e (right_mem_Icc.2 hae.le)) heT.2, hall⟩

/-- **Clause (i) forbids every geodesic leaving a ball around a singular point from nearby.** If `s`
is at infinite recentred distance from every other point and `closedBall s δ` lies in the collar,
then some `η > 0` admits no isometric path starting within `η` of `s` and reaching distance `δ` from
`s`. In the supercritical regime nonsingular points are dense and joined by geodesics to far points,
so this contradicts clause (i) whenever the collar contains a singular point in its interior. -/
theorem t18o2_clauseI_singular_exit {p : Parameters} {D : Rule p} {c : ℝ → ℝ}
    {K : T18O2C5Consts} {Kc : Set (Space p.d)} {z : Space p.d} {r : ℝ} (hr : 0 < r)
    (hcr : 0 < c r) {h : Distribution p.d} (henv : T18O2ArmEnvC5 p D c K Kc z r h)
    {s : Space p.d} (hs : ∀ w, w ≠ s → (D (t18wlRec r z h)).toExtMetric (s, w) = ⊤) {δ : ℝ}
    (hδ : 0 < δ) (hball : Metric.closedBall s δ ⊆ t18o2Col K.ρc z r) :
    ∃ η > 0, ∀ (P : ℝ → Space p.d) (a b : ℝ), a ≤ b → ContinuousOn P (Icc a b) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
        (D (t18wlRec r z h)).toExtMetric (P x, P y) = ENNReal.ofReal (y - x)) →
      ‖P a - s‖ < η → δ ≤ ‖P b - s‖ → False := by
  obtain ⟨η, hη, hno⟩ := t18o2_clauseI_singular hr hcr henv hs hδ
  refine ⟨min η δ, lt_min hη hδ, fun P a b hab hP hgeo ha hb => ?_⟩
  obtain ⟨e, ⟨hae, heb⟩, hes, hin⟩ :=
    t18o2_first_exit hab hP (ha.trans_le (min_le_right _ _)) hb
  have hsub : Icc a e ⊆ Icc a b := Icc_subset_Icc_right heb
  exact hno P a e hae (hP.mono hsub)
    (fun x hx y hy hxy => hgeo x (hsub hx) y (hsub hy) hxy)
    (fun x hx => hball (by rw [mem_closedBall_iff_norm]; exact hin x hx))
    (ha.trans_le (min_le_left _ _)) hes

/-! ## The weakest correct form

What survives singular points are the two clauses that are *lower* bounds on distances: the crossing
lower bound (clause (ii)) and the compact lower barrier that the paper uses for (13.16)'s first
modulus ("compact lower barriers supply the first modulus", Definition 13.20). Both are stated here in
the internal metric `D[col]` of the closed collar (larger than `D`, so weaker than the global form, and
local). Clause (iii) (a diameter bound) and the universal clause (i) over global geodesic pieces cannot
be part of any environment that holds with high probability when singular points exist; the arm's
clock upper bound and the second modulus are properties of the *path* (span bounds, Lemmas
13.13–13.14) and must come from the path side. -/

/-- **The arm environment that survives singular points** at `(z, r)`: (i′) the lower barrier,
`D[col](a, b) ≥ ℓp c r (‖a − b‖/(Hm r))^{1/αm}` for all `a, b` in the closed collar; (ii′) the crossing
lower bound `D[col](a, b) ≥ ℓm c r` from the collector level to the outer level. -/
def T18O2ArmEnvW (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18O2C5Consts) (z : Space p.d)
    (r : ℝ) (h : Distribution p.d) : Prop :=
  (∀ a ∈ t18o2Col K.ρc z r, ∀ b ∈ t18o2Col K.ρc z r,
    ENNReal.ofReal (K.ℓp * c r * (‖a - b‖ / (K.Hm * r)) ^ (1 / K.αm)) ≤
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) (a, b)) ∧
  (∀ a b : Space p.d, cubicalRadius (a - z) = K.ρc * r → cubicalRadius (b - z) = 2 * K.ρc * r →
    ENNReal.ofReal (K.ℓm * c r) ≤
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) (a, b))

/-- **The corrected marginal** (the weakest correct form of O2, proposed; not proved here): for a
collector level `ρc < 1/2` and a clock ceiling `ℓp` fixed in advance (by the path-side span constant),
every level is good for the corrected environment. -/
def T18O2MarginalW (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ρc ℓp : ℝ) : Prop :=
  ∀ q₃ > 0, ∃ K : T18O2C5Consts, K.ρc = ρc ∧ K.ℓp = ℓp ∧
    ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃ (fun h z J => T18O2ArmEnvW p D c K z ((64:ℝ) ^ J) h)

/-- **O2's corrected statement** (proposed replacement of §I10's O2; same hypotheses plus
`ρc < 1/2` and `0 < ℓp`). -/
def T18O2StatementW : Prop :=
  ∀ (p : Parameters), 0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p D c → ∀ (ρc : ℝ), 0 < ρc → ρc < 1 / 2 →
      ∀ (ℓp : ℝ), 0 < ℓp → T18O2MarginalW p D c ρc ℓp

/-- **The corrected environment still gives (13.16)'s first modulus** for every code in the collar
whose clock is at most `ℓp c r` and which satisfies (13.17) in `D[col]` (an arm piece of a unit-speed
path inside the collar does). -/
theorem t18o2w_firstModulus {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K : T18O2C5Consts}
    {z : Space p.d} {r : ℝ} (hr : 0 < r) {h : Distribution p.d}
    (henv : T18O2ArmEnvW p D c K z r h) (γ : C(unitInterval, Space p.d)) {L : ℝ} (hL : 0 < L)
    (hLp : L ≤ K.ℓp * c r) (hcol : ∀ t, γ t ∈ t18o2Col K.ρc z r)
    (hspd : ∀ s t : unitInterval, (s : ℝ) ≤ t →
      (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r)
        (γ s, γ t) ≤ ENNReal.ofReal (L * ((t : ℝ) - s))) :
    ∀ s t : unitInterval, ‖(t18o2Rescale z r (c r) (γ, L)).1 t -
      (t18o2Rescale z r (c r) (γ, L)).1 s‖ ≤ K.Hm * |(t : ℝ) - s| ^ K.αm := by
  obtain ⟨hH, hα, -, -⟩ := K.h_mod
  have hcr : 0 < K.ℓp * c r := hL.trans_le hLp
  have key : ∀ s t : unitInterval, (s : ℝ) ≤ t →
      ‖γ t - γ s‖ ≤ ((t : ℝ) - s) ^ K.αm * (K.Hm * r) := by
    intro s t hst
    have hts : 0 ≤ (t : ℝ) - s := by linarith
    have h2 := (henv.1 (γ s) (hcol s) (γ t) (hcol t)).trans (hspd s t hst)
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hts)] at h2
    set X := ‖γ s - γ t‖ / (K.Hm * r) with hXdef
    have hX0 : 0 ≤ X := by positivity
    have h3 : X ^ (1 / K.αm) ≤ (t : ℝ) - s := by
      by_contra hlt
      rw [not_le] at hlt
      have : L * ((t : ℝ) - s) < K.ℓp * c r * X ^ (1 / K.αm) :=
        calc L * ((t : ℝ) - s) ≤ K.ℓp * c r * ((t : ℝ) - s) := mul_le_mul_of_nonneg_right hLp hts
          _ < K.ℓp * c r * X ^ (1 / K.αm) := mul_lt_mul_of_pos_left hlt hcr
      linarith
    have h4 : X ≤ ((t : ℝ) - s) ^ K.αm := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) h3 hα.le
      rwa [← Real.rpow_mul hX0, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one] at this
    rw [hXdef, div_le_iff₀ (by positivity)] at h4
    rw [norm_sub_rev]
    exact h4
  intro s t
  show ‖r⁻¹ • (γ t - z) - r⁻¹ • (γ s - z)‖ ≤ K.Hm * |(t : ℝ) - s| ^ K.αm
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_le_iff₀ hr]
  rcases le_total (s : ℝ) t with hst | hts
  · rw [abs_of_nonneg (by linarith)]
    have := key s t hst
    nlinarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]
    have := key t s hts
    nlinarith

/-- **The corrected environment still gives the clock floor**: a code from the collector level to the
outer level whose ends are at `D[col]`-distance at most its clock `L` has `ℓm c r ≤ L`. -/
theorem t18o2w_clock_lower {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {K : T18O2C5Consts}
    {z : Space p.d} {r : ℝ} {h : Distribution p.d} (henv : T18O2ArmEnvW p D c K z r h)
    {a b : Space p.d} (ha : cubicalRadius (a - z) = K.ρc * r)
    (hb : cubicalRadius (b - z) = 2 * K.ρc * r) {L : ℝ} (hL : 0 ≤ L)
    (hab : (D (t18wlRec r z h)).toExtMetric.weightedDistOn (fun _ => 1) (t18o2Col K.ρc z r) (a, b) ≤
      ENNReal.ofReal L) :
    K.ℓm * c r ≤ L :=
  (ENNReal.ofReal_le_ofReal_iff hL).mp ((henv.2 a b ha hb).trans hab)

end PositiveQMetric

end

#print axioms PositiveQMetric.T18O2C5Consts
#print axioms PositiveQMetric.t18o2Rescale
#print axioms PositiveQMetric.T18O2ArmEnvC5
#print axioms PositiveQMetric.T18O2Marginal
#print axioms PositiveQMetric.T18O2Statement
#print axioms PositiveQMetric.t18o2_consts_rho
#print axioms PositiveQMetric.t18o2_marginal_false_of_half_le
#print axioms PositiveQMetric.t18o2_statement_vacuous
#print axioms PositiveQMetric.t18o2Col
#print axioms PositiveQMetric.t18o2_armEnv_dist_lt_top
#print axioms PositiveQMetric.t18o2_rec_eq_top_iff
#print axioms PositiveQMetric.t18o2_collar_null
#print axioms PositiveQMetric.t18o2_collar_finite_ae
#print axioms PositiveQMetric.t18o2_cr_sub_le
#print axioms PositiveQMetric.t18o2_cr_sub_comm
#print axioms PositiveQMetric.t18o2Floor
#print axioms PositiveQMetric.t18o2_cr_floor_le
#print axioms PositiveQMetric.t18o2Axis
#print axioms PositiveQMetric.t18o2_cr_axis
#print axioms PositiveQMetric.t18o2_exists_collar
#print axioms PositiveQMetric.t18o2_finite_ae_of_marginal
#print axioms PositiveQMetric.T18O2InfiniteDistanceInput
#print axioms PositiveQMetric.t18o2_marginal_false_of_infiniteDistance
#print axioms PositiveQMetric.t18o2_statement_forces_finite
#print axioms PositiveQMetric.T18O2ArmEnvW
#print axioms PositiveQMetric.T18O2MarginalW
#print axioms PositiveQMetric.T18O2StatementW
#print axioms PositiveQMetric.t18o2w_firstModulus
#print axioms PositiveQMetric.t18o2w_clock_lower
#print axioms PositiveQMetric.t18o2_lsc_tube
#print axioms PositiveQMetric.t18o2_clauseI_len_le
#print axioms PositiveQMetric.t18o2_clauseI_singular
#print axioms PositiveQMetric.t18o2_first_exit
#print axioms PositiveQMetric.t18o2_clauseI_singular_exit
