import PositiveQMetric.S18.O11C7
import PositiveQMetric.S18.O9PC
import PositiveQMetric.S18.T18CoreBuilderC4

/-!
# O13C7 (1/2): the C7 core builder at one realization (QAUDIT-9 §K5 item 7, §K′3 item 9, §K″2 item 9,
# corrected per ruling Q67)

* `o13c7b_chainSum_up` — one level up the chain: `q · Σ(j + 2) ≤ Σ(j + 1)` for the discounted chain sum
  (`o9pcChainSum`), `q = εc/(1+εc)`.
* `o13c7b_span4` — **the label's `4r`-box span from the per-centre chain** (ruling Q67's (C), O11C7's
  form: a centre `x'` within `r` of the label centre `z`, the chain environment at `x'` to level `j+1`,
  the unit comparison `u(r, x') ≤ Ku·u(r, z)`). The `4r`-box at `z` is not inside the chain's innermost
  hole `cbox x' (4r)` (only the `3r`-box is), but it is inside `cbox x' (4·64r)`: the chain stopped one
  level higher has sum `≤ q⁻¹·AHc·u(r, x')`, so `c7r_spanC7R_holds` at level `j + 2` gives the span
  `≤ AHc·Ku·((1+εc)/εc)·u(r, z) + q^{n−1}·L`.
* `o13c7b_pathArm` — the `4r`-box span and O17's occupation event give the C7 path arm clause (clock on
  the collar `{2r ≤ ρ ≤ 4r}` and `c7OccClause`).
* **`o13c7b_builder_at`** — the C7 survivor core `S18SurvivorLabelCoreRWSPdC6` at one realization, with
  the record's conjuncts (`rad = r/2`, `gm = 4`, `wm = 2·K.wm`, `aD ≤ a`, `(2 + gm)·radM ≤ Hsep`),
  `Hsep = 2·t18MesoRadius R Nm + εR`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. One level up the chain -/

/-- **One level up the chain** (deterministic): `q · Σ_{j+2} ≤ Σ_{j+1}` for the discounted chain sum
`o9pcChainSum` at any centre, `q = εc/(1+εc)`, whenever `j + 2 ≤ j₀`. The sum to level `j+2` has the
terms of the sum to `j+1` except the innermost one, each with one power of `q` less. -/
theorem o13c7b_chainSum_up {p : Parameters} (D : Rule p) (c : ℝ → ℝ) {εc R : ℝ} (hεc : 0 ≤ εc)
    (h : Distribution p.d) (x' : Space p.d) {j₀ j : ℤ} (hj : j + 2 ≤ j₀) :
    ENNReal.ofReal (εc / (1 + εc)) * o9pcChainSum p D c εc R h x' j₀ (j + 2) ≤
      o9pcChainSum p D c εc R h x' j₀ (j + 1) := by
  have hq : 0 ≤ εc / (1 + εc) := div_nonneg hεc (by linarith)
  unfold o9pcChainSum
  set n' := (j₀ - (j + 2)).toNat with hn'
  have hn : (j₀ - (j + 1)).toNat = n' + 1 := by omega
  rw [hn, Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ n')))
  have hk' : k < n' := Finset.mem_range.mp hk
  rw [← mul_assoc, ← ENNReal.ofReal_mul hq]
  congr 2
  have he : n' + 1 - 1 - k = (n' - 1 - k) + 1 := by omega
  rw [he, pow_succ]
  ring

/-! ## §2. The label's `4r`-box span from the per-centre chain -/

/-- **The label's `4r`-box span from the per-centre chain** (deterministic). At a good field, let the
label `(z, j)` (radius `r = 64^{j+1}`) have a chain centre `x'` within `r` of `z` carrying the chain
environment to level `j + 1` (top `t18MesoLevel R Nm`, `Nm ≥ 1`, with `j + 2` still below the top),
the unit comparison `u(r, x') ≤ Ku·u(r, z)`, the window box at `x'` inside `K_{0,R}` and both ends of the
geodesic `R/16`-far from `x'`. Then any two visits of the `4r`-box at `z` are at most
`AHc·Ku·((1+εc)/εc)·u(r, z) + q^{n'}·L` apart, `n' = (top − (j+2)).toNat`. -/
theorem o13c7b_span4 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    {εc AHc Ku : ℝ} (hεc : 0 < εc) (hAHc : 0 ≤ AHc) {R : ℝ} (hR : 0 < R)
    {Nm : ℕ} (hNm : 1 ≤ Nm) {ω : Distribution p.d} (hg : ω ∈ s18GoodField p D)
    (z x' : Space p.d) (j : ℤ) (hj2 : j + 2 < t18MesoLevel R Nm)
    (hzx : cubicalRadius (z - x') ≤ (64 : ℝ) ^ (j + 1))
    (henv : t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R Nm) (j + 1))
    (hKu' : i11RawUnit p c ((64 : ℝ) ^ (j + 1)) x' ω ≤ Ku * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω)
    (hbox : ∀ w : Space p.d, cubicalRadius (w - x') ≤ t18MesoRadius R Nm →
      w ∈ cappedConstraint (0 : Space p.d) R)
    (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hgeo : ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L)
    (hunit : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (h0 : R / 16 < cubicalRadius ((Q 0 : Space p.d) - x'))
    (hL : R / 16 < cubicalRadius ((Q L : Space p.d) - x')) :
    ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L,
      cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * (64 : ℝ) ^ (j + 1) →
      cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * (64 : ℝ) ^ (j + 1) →
      τ₂ - τ₁ ≤ AHc * Ku * ((1 + εc) / εc) * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω +
        (εc / (1 + εc)) ^ (t18MesoLevel R Nm - (j + 2)).toNat * L := by
  intro τ₁ hτ₁ τ₂ hτ₂ hr₁ hr₂
  set q : ℝ := εc / (1 + εc) with hqdef
  have hq : 0 < q := div_pos hεc (by linarith)
  set j₀ := t18MesoLevel R Nm with hj₀
  have hp1 : (0 : ℝ) < (64 : ℝ) ^ (j + 1) := zpow_pos (by norm_num) _
  have hp2 : (0 : ℝ) < (64 : ℝ) ^ (j + 2) := zpow_pos (by norm_num) _
  set ux := i11RawUnit p c ((64 : ℝ) ^ (j + 1)) x' ω with hux
  set ux2 := i11RawUnit p c ((64 : ℝ) ^ (j + 2)) x' ω with hux2
  have hux0 : 0 < ux := c7r2_unit_pos hc hp1 x' ω
  have hux20 : 0 < ux2 := c7r2_unit_pos hc hp2 x' ω
  -- the chain environment one level up, with the constant `AH' := AHc·u(r,x')/(q·u(64r,x'))`
  set AH' : ℝ := AHc * ux / (q * ux2) with hAH'
  have hAH'0 : 0 ≤ AH' := div_nonneg (mul_nonneg hAHc hux0.le) (mul_pos hq hux20).le
  have hAH'u : AH' * ux2 = AHc * ux / q := by
    rw [hAH']; field_simp
  have hj12 : j + 1 + 1 = j + 2 := by ring
  have henv2 : t18ChainEnv p D c εc AH' R ω x' j₀ (j + 2) := by
    rw [o9pc_chainEnv_iff]
    have hup := o13c7b_chainSum_up D c (R := R) hεc.le ω x' (j₀ := j₀) (j := j) (by omega)
    have henv' : o9pcChainSum p D c εc R ω x' j₀ (j + 1) ≤ ENNReal.ofReal (AHc * ux) :=
      (o9pc_chainEnv_iff D c εc AHc R ω x' j₀ (j + 1)).mp henv
    rw [hAH'u]
    have h1 : ENNReal.ofReal q * o9pcChainSum p D c εc R ω x' j₀ (j + 2) ≤
        ENNReal.ofReal (AHc * ux) := hup.trans henv'
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have h2 : o9pcChainSum p D c εc R ω x' j₀ (j + 2) ≤
        ENNReal.ofReal (AHc * ux) / ENNReal.ofReal q := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    rwa [← ENNReal.ofReal_div_of_pos hq] at h2
  -- the `4r`-box at `z` lies in the `4·64r`-box at `x'`
  have h64 : (64 : ℝ) ^ (j + 2) = 64 * (64 : ℝ) ^ (j + 1) := by
    rw [← hj12, zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
  have hin : ∀ τ, cubicalRadius ((Q τ : Space p.d) - z) ≤ 4 * (64 : ℝ) ^ (j + 1) →
      cubicalRadius ((Q τ : Space p.d) - x') ≤ 4 * (64 : ℝ) ^ (j + 1 + 1) := by
    intro τ hτ
    have := cubicalRadius_sub_le (Q τ : Space p.d) z x'
    rw [hj12, h64]; nlinarith
  have hspan := c7r_spanC7R_holds p D c hc εc AH' hεc hAH'0 R hR Nm hNm ω hg x' (j + 1)
    (by omega) (by rw [hj12]; exact henv2) hbox L Q hgeo hunit h0 hL τ₁ hτ₁ τ₂ hτ₂ (hin τ₁ hr₁)
    (hin τ₂ hr₂)
  rw [hj12, hAH'u] at hspan
  have hdiv : AHc * ux / q ≤ AHc * Ku * ((1 + εc) / εc) * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω := by
    have hqinv : 1 / q = (1 + εc) / εc := by rw [hqdef]; field_simp
    calc AHc * ux / q = AHc * ux * (1 / q) := by ring
      _ ≤ AHc * (Ku * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω) * (1 / q) := by
          gcongr
      _ = AHc * Ku * ((1 + εc) / εc) * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) z ω := by
          rw [hqinv]; ring
  linarith

/-! ## §3. The C7 path arm clause from the `4r`-box span -/

/-- **The C7 path arm clause at a label** (deterministic): if any two visits of the `4r`-box at `z`
are at most `AHo·u` apart, `AHo ≤ K.ℓp`, `u ≥ 0`, and the field lies in O17's occupation event at
`AHo` (with the geodesic's ends `R/16`- and `4r`-far and the `4r`-box inside `K_{0,R}`), then the
clock clause (pieces in the collar `{2r ≤ ρ ≤ 4r}` last `≤ ℓp·u`) and the occupation clause hold. -/
theorem o13c7b_pathArm (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C7Consts) {AHo : ℝ}
    (hAHo : AHo ≤ K.ℓp) {ω : Distribution p.d} (z : Space p.d) (r : ℝ)
    (hu : 0 ≤ i11RawUnit p c r z ω) (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hgeo : ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L)
    (hunit : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (hspan4 : ∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * r →
      cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * r → τ₂ - τ₁ ≤ AHo * i11RawUnit p c r z ω)
    (hocc : ω ∈ c7OccEvent p D c K AHo z r)
    (h0 : R / 16 < cubicalRadius ((Q 0 : Space p.d) - z))
    (hL : R / 16 < cubicalRadius ((Q L : Space p.d) - z))
    (h0' : 4 * r < cubicalRadius ((Q 0 : Space p.d) - z))
    (hL' : 4 * r < cubicalRadius ((Q L : Space p.d) - z))
    (hbox4 : ∀ w : Space p.d, cubicalRadius (w - z) ≤ 4 * r → w ∈ cappedConstraint (0 : Space p.d) R) :
    T18PathArmClauseC7 p c K z r ω (fun τ => (Q τ : Space p.d)) L := by
  refine ⟨fun a b ha hab hbL hcol => ?_, hocc R L Q hgeo hunit hspan4 h0 hL h0' hL' hbox4⟩
  have hρ : 2 * K.ρc * r = 4 * r := by rw [K.ρc_eq]; ring
  have hA := (hcol a ⟨le_rfl, hab⟩).2
  have hB := (hcol b ⟨hab, le_rfl⟩).2
  rw [hρ] at hA hB
  have h1 := hspan4 a ⟨ha, hab.trans hbL⟩ b ⟨ha.trans hab, hbL⟩ hA hB
  exact h1.trans (mul_le_mul_of_nonneg_right hAHo hu)

/-! ## §4. The C7 core at one realization -/

open Classical in
/-- **The C7 survivor core builder at one realization** (QAUDIT-9 §K5 item 7 / §K′3 item 9 / §K″2
item 9, corrected per ruling Q67). At good fields `ω` for `D` and `E`, along the common path
`P = s18CommonUnitPath` on `[0, L]` (a unit-speed constrained geodesic `Q`, from `x` to `y`), with the
crossing portion `[u, v]` in the band `11R/8 ≤ |·|_∞ ≤ 13R/8`, for a label set `S0` with D3a's labels
(`T18PDc3aLabelAt`), `t18WorkC7`, the certificates, one common level, the colour separation at
`K.wm`, the unit range, the labels strictly below the mesoscopic top `t18MesoLevel R Nm`, a deep
visit `< r/4` (the core's `hvisit` at `rad = r/2`), the label's `4r`-box span `≤ AHo·u` with O17's
occupation event at `AHo ≤ K.ℓp`, and the span fields `T18CoreSpanAtC7` at
`Hsep = 2·t18MesoRadius R Nm + εR`: the C7 core `S18SurvivorLabelCoreRWSPdC6` exists on exactly `S0`
with the record's conjuncts. Its fields: `z = t18c4zR`, `rad = r/2`, `gm = 4`, `wm = 2·K.wm`,
`m = aH·u` (Work's inner shell `[r/2, r]`), `mO = aO·u` (Work's outer shell `[4r, 8r]`), the far-gap
insertion from the harms input (O5C7) along the path, the span window from D3a's mesoscopic window,
`radM = r/2` at the common level, the label's working data in macro coordinates (as the C4 builder
`t18cb_builder_at`). -/
theorem o13c7b_builder_at (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R)
    (Fb : Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (c₁ κ C δ : ℝ)
    (aD : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH aO : ℝ) (K : T18C7Consts)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n Nm : ℕ)
    (u v q : ℝ) (S0 : Finset (T18C4Lab p.d)) (a AHo : ℝ)
    -- design constants
    (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ)
    (hR : 0 < R) (hcR : 0 < c R) (hε0 : 0 < ε) (hεw : K.wm * ε ≤ 1 / 16) (hε48 : 48 * ε ≤ 1)
    (hwinb : 2 * t18MesoRadius R Nm + 3 * (ε * R) ≤ r₀ / bw ^ N)
    (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (haO : a ≤ aO) (hC : 0 < C)
    (hq : 0 < q) (hθb : θb = a / 2 * k * q) (hρcw : ρc ≤ K.wm)
    (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀)
    (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16)
    (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k)
    (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)))
    (herr : δ / q ≤ C * (a / 2) / 4)
    (hfb : ∀ i z, |f i z| ≤ fb) (hFb : ∀ Z z, Fb Z z = ∑ i ∈ Z, f i z)
    (hsuppA : ∀ i, tsupport (f i) ⊆ {w | t18c4radR i < cubicalRadius (w - t18c4zR i) ∧
      cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i})
    (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i))
    (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i))
    (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i)
    (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁)
    (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0)
    (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i))
    (hbl : 0 ≤ bl) (hbA : bA ≤ bl * q)
    (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b)
    (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i})
    (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W)
    (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (K.wm * t18c4radR i))
    (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀)
    (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i)))
    (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i)))
    (hharmsIn : T18HarmsInputC7 p D c K Θ)
    -- the realization
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hQP : ∀ τ, (Q τ : Space p.d) =
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ)
    (hgeo : ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω))
    (hunit : HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d))
      (Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)))
    (hcont : ContinuousOn (fun τ => (Q τ : Space p.d))
      (Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)))
    (hQ0 : (Q 0 : Space p.d) = x)
    (hQL : (Q (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) : Space p.d) = y)
    (huv : u < v)
    (hband : ∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R)
        x y ω τ) ∧
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ) ≤
        13 * R / 8)
    -- the label set
    (hNk : 2 * k ≤ S0.card)
    (hN : 2 * ⌊(Cw / (1 + Cw)) ^ n * s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω /
      (a * q * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card)
    (hθL : a / 2 * k * q * i11RawUnit p c R 0 ω ≤
      s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω)
    (hlab : ∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n
        (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω)
        (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω) u v t i.2.1 i.1)
    (hWS : ∀ i ∈ S0, t18WorkC7 p D E c aH aO K Θ ω i.1 i.2.1)
    (hcertS : ∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i)
    (hsame : ∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1)
    (hsep : ∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      K.wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1))
    (hunitR : ∀ i ∈ S0, q * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * q * i11RawUnit p c R 0 ω)
    (hmeso : ∀ i ∈ S0, i.2.1 + 1 < t18MesoLevel R Nm)
    (hdeep : ∀ i ∈ S0, ∃ τ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ - i.1) <
        t18c4radR i / 4)
    (hspan4 : ∀ i ∈ S0,
      ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω),
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ₁ - i.1) ≤
        4 * t18c4radR i →
      cubicalRadius (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω τ₂ - i.1) ≤
        4 * t18c4radR i →
      τ₂ - τ₁ ≤ AHo * i11RawUnit p c (t18c4radR i) i.1 ω)
    (hocc : ∀ i ∈ S0, ω ∈ c7OccEvent p D c K AHo i.1 (t18c4radR i))
    (hAHo : AHo ≤ K.ℓp)
    (hspanC : T18CoreSpanAtC7 p D ω f Sel Fb Θ S0 (2 * t18MesoRadius R Nm + ε * R)) :
    ∃ Lc' : S18SurvivorLabelCoreRWSPdC6 p D E ω R k r q f Sel x y Fb c θb U bA c₁ κ C δ,
      Lc'.S0 = S0 ∧ (∀ i ∈ S0, Lc'.z i = t18c4zR i ∧ Lc'.rad i = t18c4radR i / 2) ∧
        (Lc'.gm = 4 ∧ Lc'.wm = 2 * K.wm) ∧ aD ≤ Lc'.a ∧ (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep := by
  obtain ⟨Λw, hinterS, hspanSS, hAΛS⟩ := hspanC
  set P := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y ω with hPdef
  set L := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y ω with hLdef
  set S := i11RawUnit p c R 0 ω with hSdef
  have hS : 0 < S := mul_pos hcR (Real.exp_pos _)
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hc0 : ∀ w : Space p.d, cubicalRadius (w - 0) = cubicalRadius w := fun w => by rw [sub_zero]
  have hwm8 : 8 ≤ K.wm := K.wm_ge
  have hρc : K.ρc = 2 := K.ρc_eq
  have hQfun : (fun s => (Q s : Space p.d)) = P := funext hQP
  have hP0 : P 0 = x := by rw [← hQP, hQ0]
  have hPL : P L = y := by rw [← hQP, hQL]
  have hL0 : 0 ≤ L := hgeo.1.1
  -- the label times
  have hlab' : ∀ i, ∃ t : ℝ, i ∈ S0 → t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4) ∧
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1 := by
    intro i
    by_cases hi : i ∈ S0
    · obtain ⟨t, ht, hl⟩ := hlab i hi
      exact ⟨t, fun _ => ⟨ht, hl⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose τf hτf using hlab'
  have hdeep' : ∀ i, ∃ t : ℝ, i ∈ S0 → t ∈ Icc 0 L ∧ cubicalRadius (P t - i.1) < t18c4radR i / 4 := by
    intro i
    by_cases hi : i ∈ S0
    · obtain ⟨t, ht, hl⟩ := hdeep i hi
      exact ⟨t, fun _ => ⟨ht, hl⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose τd hτd using hdeep'
  -- the per-label geometry
  have hfacts : ∀ i ∈ S0, t18c4radR i ≤ ε * R ∧ R + 2 * t18c4radR i ≤ cubicalRadius i.1 ∧
      R ≤ cubicalRadius i.1 ∧ cubicalRadius i.1 ≤ 2 * R ∧
      R / 16 < cubicalRadius ((x : Space p.d) - i.1) ∧
      R / 16 < cubicalRadius ((y : Space p.d) - i.1) := by
    intro i hi
    obtain ⟨ht, hl⟩ := hτf i hi
    obtain ⟨⟨-, hj1, -⟩, hvis, -, -, hf0, hfL, hlo, hhi, -⟩ := hl
    have hrad : t18c4radR i ≤ ε * R := hj1.2
    have htuv : τf i ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hb1 := (hband (τf i) htuv).1
    have htri := cubicalRadius_sub_le (P (τf i)) i.1 0
    rw [hc0, hc0] at htri
    have hvis' : cubicalRadius (P (τf i) - i.1) < t18c4radR i / 2 := hvis
    have hradpos : 0 < t18c4radR i := t18c4radR_pos i
    refine ⟨hrad, ?_, hlo, hhi, ?_, ?_⟩
    · nlinarith
    · rw [← hP0]; exact hf0
    · rw [← hPL]; exact hfL
  have hradε : ∀ i ∈ S0, K.wm * t18c4radR i ≤ R / 16 := by
    intro i hi
    have h1 := (hfacts i hi).1
    have hw0 : 0 ≤ K.wm := by linarith
    calc K.wm * t18c4radR i ≤ K.wm * (ε * R) := mul_le_mul_of_nonneg_left h1 hw0
      _ = (K.wm * ε) * R := by ring
      _ ≤ 1 / 16 * R := mul_le_mul_of_nonneg_right hεw hR.le
      _ = R / 16 := by ring
  have hxfarW : ∀ i ∈ S0, K.wm * t18c4radR i < cubicalRadius ((x : Space p.d) - i.1) :=
    fun i hi => lt_of_le_of_lt (hradε i hi) (hfacts i hi).2.2.2.2.1
  have hyfarW : ∀ i ∈ S0, K.wm * t18c4radR i < cubicalRadius ((y : Space p.d) - i.1) :=
    fun i hi => lt_of_le_of_lt (hradε i hi) (hfacts i hi).2.2.2.2.2
  have h4W : ∀ i ∈ S0, 4 * t18c4radR i ≤ K.wm * t18c4radR i := fun i _ =>
    mul_le_mul_of_nonneg_right (by linarith) (t18c4radR_pos i).le
  -- the label unit and the recentring constant
  have hunitc : ∀ i, (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * c (t18c4radR i) =
      i11RawUnit p c (t18c4radR i) i.1 ω := by
    intro i
    unfold i11RawUnit
    rw [← Real.exp_neg, mul_neg, neg_neg, mul_comm]
  have hsupp2 : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < 2 * t18c4radR i} :=
    fun i => (hsuppA i).trans fun w hw => hw.2
  -- the macro unit is unchanged by the bumps of a subfamily
  have hinvZ : ∀ Z ⊆ S0, i11RawUnit p c R 0 (addFun ω (-Fb Z)) = S := by
    intro Z hZ
    rw [hSdef]
    unfold i11RawUnit
    rw [t18cb_sphereAvg_addFun_eq_of_vanish ω R 0 (-Fb Z) (fun w hw => ?_)]
    rw [ContinuousMap.neg_apply, hFb, neg_eq_zero]
    refine Finset.sum_eq_zero fun i' hi' => t18cb_f_eq_zero (hsupp2 i') ?_
    have hrs := t18cb_rad_sphere_le (d := p.d) hR.le hw
    have hfar := (hfacts i' (hZ hi')).2.1
    have htri := cubicalRadius_sub_le i'.1 ((0 : Space p.d) + R • w) 0
    rw [hc0, hc0, cubicalRadius_sub_comm] at htri
    show 2 * t18c4radR i' ≤ cubicalRadius ((0 : Space p.d) + R • w - i'.1)
    linarith
  -- the label's `4r`-box lies in `K_{0,R}`
  have hbox4 : ∀ i ∈ S0, ∀ w : Space p.d, cubicalRadius (w - i.1) ≤ 4 * t18c4radR i →
      w ∈ cappedConstraint (0 : Space p.d) R := by
    intro i hi w hw
    have htri1 := cubicalRadius_sub_le w i.1 0
    have htri2 := cubicalRadius_sub_le i.1 w 0
    rw [hc0, hc0] at htri1 htri2
    rw [cubicalRadius_sub_comm] at htri2
    have hlo' := (hfacts i hi).2.2.1
    have hhi' := (hfacts i hi).2.2.2.1
    have h4 := h4W i hi
    have h16 := hradε i hi
    refine ⟨?_, ?_⟩
    · rw [hc0]; linarith
    · rw [hc0]; linarith
  -- the path arm clause at every label (`4r`-box span, O17's occupation event)
  have hArm : ∀ i ∈ S0, T18PathArmClauseC7 p c K i.1 (t18c4radR i) ω
      (fun τ => (Q τ : Space p.d)) L := by
    intro i hi
    have hu0' : 0 ≤ i11RawUnit p c (t18c4radR i) i.1 ω :=
      le_trans (mul_pos hq hS).le (hunitR i hi).1
    have h4 := h4W i hi
    refine o13c7b_pathArm p D c K hAHo i.1 (t18c4radR i) hu0' R L Q hgeo hunit
      (fun τ₁ h₁ τ₂ h₂ hr₁ hr₂ => hspan4 i hi τ₁ h₁ τ₂ h₂ (by rw [← hQP]; exact hr₁)
        (by rw [← hQP]; exact hr₂)) (hocc i hi) ?_ ?_ ?_ ?_ (hbox4 i hi)
    · rw [hQ0]; exact (hfacts i hi).2.2.2.2.1
    · rw [hQL]; exact (hfacts i hi).2.2.2.2.2
    · rw [hQ0]; exact lt_of_le_of_lt h4 (hxfarW i hi)
    · rw [hQL]; exact lt_of_le_of_lt h4 (hyfarW i hi)
  -- the common level and `radM`
  have hne : S0.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have hrad₀ : ∀ i ∈ S0, t18c4radR i = t18c4radR i₀ := by
    intro i hi
    show (64 : ℝ) ^ (i.2.1 + 1) = (64 : ℝ) ^ (i₀.2.1 + 1)
    rw [hsame i hi i₀ hi₀]
  have hr₀ε : t18c4radR i₀ ≤ ε * R := (hfacts i₀ hi₀).1
  have hr₀M : t18c4radR i₀ ≤ t18MesoRadius R Nm := by
    show (64 : ℝ) ^ (i₀.2.1 + 1) ≤ 4 * (64 : ℝ) ^ t18MesoLevel R Nm
    have h1 : (64 : ℝ) ^ (i₀.2.1 + 1) ≤ (64 : ℝ) ^ t18MesoLevel R Nm :=
      zpow_le_zpow_right₀ (by norm_num) (hmeso i₀ hi₀).le
    have h2 : (0 : ℝ) < (64 : ℝ) ^ t18MesoLevel R Nm := zpow_pos (by norm_num) _
    linarith
  refine ⟨{
    S0 := S0
    ξ := p.ξ.1
    hξ := hξ.le
    hk := hk
    hNk := hNk
    z := t18c4zR
    rad := fun i => t18c4radR i / 2
    m := fun i => aH * i11RawUnit p c (t18c4radR i) i.1 ω
    hrad := fun i _ => by have := t18c4radR_pos i; positivity
    gm := 4
    wm := 2 * K.wm
    hgm := by norm_num
    hgw := by linarith
    hsuppf := fun i _ => (hsupp2 i).trans fun w hw => by
      show cubicalRadius (w - t18c4zR i) < 4 * (t18c4radR i / 2)
      have : 4 * (t18c4radR i / 2) = 2 * t18c4radR i := by ring
      rw [this]; exact hw
    hcolor := fun i hi j hj hij => by
      show 2 * K.wm * (t18c4radR i / 2 + t18c4radR j / 2) < cubicalRadius (t18c4zR i - t18c4zR j)
      have e : 2 * K.wm * (t18c4radR i / 2 + t18c4radR j / 2) =
          K.wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (j.2.1 + 1)) := by
        unfold t18c4radR; ring
      rw [e]; exact hsep i hi j hj hij
    hxfar := fun i hi => by
      show 2 * 4 * (t18c4radR i / 2) < cubicalRadius ((x : Space p.d) - t18c4zR i)
      have e : 2 * 4 * (t18c4radR i / 2) = 4 * t18c4radR i := by ring
      rw [e]; exact lt_of_le_of_lt (h4W i hi) (hxfarW i hi)
    hyfar := fun i hi => by
      show max (2 * 4 * (t18c4radR i / 2)) (3 * (t18c4radR i / 2)) <
        cubicalRadius ((y : Space p.d) - t18c4zR i)
      have hrp := t18c4radR_pos i
      have e : 2 * 4 * (t18c4radR i / 2) = 4 * t18c4radR i := by ring
      rw [e]
      refine lt_of_le_of_lt (max_le (h4W i hi) ?_) (hyfarW i hi)
      linarith [h4W i hi]
    hlo := fun i hi => by
      show R / 4 + 2 * K.wm * (t18c4radR i / 2) ≤ cubicalRadius (i.1 - 0)
      have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
      rw [e, hc0]
      linarith [(hfacts i hi).2.2.1, hradε i hi]
    hhi := fun i hi => by
      show cubicalRadius (i.1 - 0) + 2 * K.wm * (t18c4radR i / 2) ≤ 4 * R
      have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
      rw [e, hc0]
      linarith [(hfacts i hi).2.2.2.1, hradε i hi]
    τ₀ := τd
    hτ₀ := fun i hi => (hτd i hi).1
    hvisit := fun i hi => by
      show cubicalRadius (P (τd i) - t18c4zR i) < t18c4radR i / 2 / 2
      have e : t18c4radR i / 2 / 2 = t18c4radR i / 4 := by ring
      rw [e]; exact (hτd i hi).2
    hlow := fun i hi => (hWS i hi).2.1
    mO := fun i => aO * i11RawUnit p c (t18c4radR i) i.1 ω
    hlowO := fun i hi => (c7r_hlowO_of_work (hWS i hi).2.2 haO ha.le (mul_pos hq hS).le
      (hunitR i hi).1).1
    aI := fun i => (t18c4Θ Θ i).base.a / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    haI := fun i _ => div_nonneg (hΘa i).1 (Real.exp_pos _).le
    elig := fun i => {uv | (D ω).toExtMetric.weightedDistOn (fun z' => Real.exp (-p.ξ.1 * f i z'))
      (s18CBall (t18c4zR i) (2 * K.wm * (t18c4radR i / 2))) uv <
        ENNReal.ofReal ((t18c4Θ Θ i).base.a /
          Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) / 2)}
    hinsE := fun i _ u' v' huv' => huv'
    heligD := fun i hi τ hτ hΓ σ hσ0 hστ hfar hgap => by
      have hball : 4 * (t18c4radR i / 2) = K.ρc * t18c4radR i := by rw [hρc]; ring
      have hfar2 : 2 * 4 * (t18c4radR i / 2) = 2 * K.ρc * t18c4radR i := by rw [hρc]; ring
      rw [hball] at hΓ hgap ⊢
      rw [hfar2] at hfar
      obtain ⟨k', -, henv⟩ := (hWS i hi).1
      have hLfar : 2 * K.ρc * t18c4radR i ≤ cubicalRadius ((Q L : Space p.d) - i.1) := by
        rw [hQL, hρc]
        have := h4W i hi
        have := hyfarW i hi
        linarith
      obtain ⟨PQ, hPQ, h0, h1⟩ := hharmsIn ω hωD i henv R L Q hgeo hunit hcont (hArm i hi) hLfar
        τ hτ (by rw [hQP]; exact hΓ) σ hσ0 hστ (by rw [hQP]; exact hfar)
        (fun s hs => by rw [hQP]; exact hgap s hs)
      have hins := t18pdc3bR4_insertion D E (t18c4radR i) i.1 (t18c4Θ Θ i) (hcertS i hi)
        (Real.exp_pos _) (t18cb_rec_eq_scale p D hωD _ _)
        (S := s18CBall (t18c4zR i) (2 * K.wm * (t18c4radR i / 2)))
        (fun w hw => by
          have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
          rw [e]; exact hΘUi i hw)
        (fun x' _ => hΘw i x') hPQ
      rw [h0, h1, hQfun, hQP τ] at hins
      exact hins
    a := a
    S := S
    hq := hq
    hS := hS
    ha := ha
    hmcharge := fun i hi => by
      show (t18c4Θ Θ i).base.a / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) ≤
        aH * i11RawUnit p c (t18c4radR i) i.1 ω
      rw [← hunitc, div_eq_mul_inv]
      have he : 0 ≤ (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
        inv_nonneg.2 (Real.exp_pos _).le
      calc (t18c4Θ Θ i).base.a * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹
          ≤ aH * c (t18c4radR i) * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
            mul_le_mul_of_nonneg_right (hΘa i).2 he
        _ = aH * ((Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * c (t18c4radR i)) := by
            ring
    hmLB := fun i hi => by
      show a * q * S ≤ aH * i11RawUnit p c (t18c4radR i) i.1 ω
      have h1 := (hunitR i hi).1
      have hqS : 0 ≤ q * S := (mul_pos hq hS).le
      calc a * q * S = a * (q * S) := by ring
        _ ≤ aH * (q * S) := mul_le_mul_of_nonneg_right haH hqS
        _ ≤ aH * i11RawUnit p c (t18c4radR i) i.1 ω :=
            mul_le_mul_of_nonneg_left h1 (ha.le.trans haH)
    hmOLB := fun i hi => (c7r_hlowO_of_work (hWS i hi).2.2 haO ha.le (mul_pos hq hS).le
      (hunitR i hi).1).2
    Hsep := 2 * t18MesoRadius R Nm + ε * R
    Λ := (Cw / (1 + Cw)) ^ n * L
    radM := t18c4radR i₀ / 2
    hradM := fun i hi => by
      show t18c4radR i / 2 ≤ t18c4radR i₀ / 2
      rw [hrad₀ i hi]
    hspanF := fun i hi => by
      obtain ⟨t₁, t₂, h12, hlen, hwin'⟩ := (hτf i hi).2.2.2.2.2.2.2.2.2
      refine ⟨t₁, t₂, h12, hlen, fun τ hτ hball => hwin' τ hτ ?_⟩
      refine hball.trans ?_
      calc 2 * t18MesoRadius R Nm + ε * R + 4 * (t18c4radR i₀ / 2)
          ≤ 2 * t18MesoRadius R Nm + 3 * (ε * R) := by linarith
        _ ≤ r₀ / bw ^ N := hwinb
    hN := hN
    hFof := fun Z z => hFb Z z
    C := C
    Arest := Arest₀
    inactive := inact₀
    δ := δ
    H := H₀
    hC := hC
    hH := hH₀
    hArest0 := hArest0
    hrest := hArestH
    hinact0 := hinact0
    hinactH := hinactH
    hinactive := hinact
    herror := herr
    hr := hr
    hθL := by rw [hθb]; exact hθL
    hθu0 := by rw [hθb]; positivity
    hθ := hθb
    hSu := rfl
    hκ := hκ
    hξeq := rfl
    fb := fb
    hfb := hfb
    hCeq := rfl
    hδeq := rfl
    hUsub := fun i _ => by
      have e : 2 * K.wm * (t18c4radR i / 2) = K.wm * t18c4radR i := by ring
      show U i ⊆ s18CBall (t18c4zR i) (2 * K.wm * (t18c4radR i / 2))
      rw [e]; exact hUsub i
    buffers := fun i => (t18c4Θ Θ i).base.buffers
    hbufK := fun i hi m w hw => by
      have hw' : cubicalRadius (w - i.1) ≤ K.wm * t18c4radR i := hΘbuf i m hw
      have htri1 := cubicalRadius_sub_le w i.1 0
      have htri2 := cubicalRadius_sub_le i.1 w 0
      rw [hc0, hc0] at htri1 htri2
      rw [cubicalRadius_sub_comm] at htri2
      have hlo' := (hfacts i hi).2.2.1
      have hhi' := (hfacts i hi).2.2.2.1
      have hr16 := hradε i hi
      refine ⟨?_, ?_⟩
      · rw [hc0]; linarith
      · rw [hc0]; linarith
    wS := fun i => ⇑(t18c4Θ Θ i).base.w.toContinuousMap
    hwS := fun i _ w _ => hΘw i w
    thr := fun _ i => (t18c4Θ Θ i).base.b / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    hthr := fun Z hZ i hi => by
      show bA * i11RawUnit p c R 0 (addFun ω (-Fb Z)) ≤
        (t18c4Θ Θ i).base.b / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
      rw [hinvZ Z hZ.1, div_eq_mul_inv]
      have he : 0 ≤ (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
        inv_nonneg.2 (Real.exp_pos _).le
      have h1 := (hunitR i (hZ.1 hi)).1
      calc bA * S ≤ bl * q * S := mul_le_mul_of_nonneg_right hbA hS.le
        _ = bl * (q * S) := by ring
        _ ≤ bl * i11RawUnit p c (t18c4radR i) i.1 ω := mul_le_mul_of_nonneg_left h1 hbl
        _ = bl * c (t18c4radR i) * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ := by
            rw [← hunitc]; ring
        _ ≤ (t18c4Θ Θ i).base.b * (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ :=
            mul_le_mul_of_nonneg_right (hΘb i) he
    W := fun i => (t18c4Θ Θ i).base.W
    hWopen := fun i _ => (hΘW i).1
    hposW := fun i _ w hw => hposW i w hw
    hxW := fun i hi hxW' => by
      have h1 := (hΘW i).2 hxW'
      have h2 : ρc * t18c4radR i ≤ K.wm * t18c4radR i :=
        mul_le_mul_of_nonneg_right hρcw (t18c4radR_pos i).le
      exact lt_irrefl _ ((h1.trans_le h2).trans (hxfarW i hi))
    hyW := fun i hi hyW' => by
      have h1 := (hΘW i).2 hyW'
      have h2 : ρc * t18c4radR i ≤ K.wm * t18c4radR i :=
        mul_le_mul_of_nonneg_right hρcw (t18c4radR_pos i).le
      exact lt_irrefl _ ((h1.trans_le h2).trans (hyfarW i hi))
    hinter := hinterS
    B := fun i => (t18c4Θ Θ i).base.B
    A := fun i => (t18c4Θ Θ i).base.A / Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1)
    hwSle := fun i _ w => le_of_eq (hΘw i w)
    Λw := Λw
    hspanS := fun Z hZ _ => hspanSS Z hZ
    hAΛ := hAΛS
    hpath := fun Z hZ _ i hi P' hP' => by
      have hiS := hZ.1 hi
      have hc₀ : 0 < Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1) := Real.exp_pos _
      have hinv0 : ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc₀)).ne'
      have hbud : ∀ (Lb Mb : ℝ), 0 ≤ Lb → Lb ≤ Mb → ∀ a' : ℝ≥0∞,
          a' < ENNReal.ofReal (Lb * c (t18c4radR i)) →
          ENNReal.ofReal (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * a' <
            ENNReal.ofReal (2 * Mb * q * S) := by
        intro Lb Mb hLb hLM a' ha'
        refine (ENNReal.mul_lt_mul_right hinv0 ENNReal.ofReal_ne_top ha').trans_le ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le)]
        apply ENNReal.ofReal_le_ofReal
        have h2 := (hunitR i hiS).2
        have hqS : 0 ≤ 2 * q * S := by positivity
        calc (Real.exp (p.ξ.1 * -sphereAvg ω (t18c4radR i) i.1))⁻¹ * (Lb * c (t18c4radR i))
            = Lb * i11RawUnit p c (t18c4radR i) i.1 ω := by rw [← hunitc]; ring
          _ ≤ Lb * (2 * q * S) := mul_le_mul_of_nonneg_left h2 hLb
          _ ≤ Mb * (2 * q * S) := mul_le_mul_of_nonneg_right hLM hqS
          _ = 2 * Mb * q * S := by ring
      exact t18cb_pathObligation_of_cert p D E hωD hωE (hcertS i hiS) (hΘU i) le_rfl (hΘc1 i)
        (hΘf i) (fun a' ha' => hbud inactL inact₀ hinactL.1 hinactL.2 a' (ha'.trans_le (hΘrI i)))
        (fun a' ha' => hbud ArestL Arest₀ hArestL.1 hArestL.2 a' (ha'.trans_le (hΘrG i))) P' hP' },
    rfl, fun i _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, haD, ?_⟩
  show (2 + 4) * (t18c4radR i₀ / 2) ≤ 2 * t18MesoRadius R Nm + ε * R
  linarith

end PositiveQMetric

end
