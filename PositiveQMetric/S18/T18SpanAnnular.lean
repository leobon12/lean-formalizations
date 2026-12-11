import PositiveQMetric.S18.T18SpanDiscounted
import PositiveQMetric.S15.BridgedUniformChain

/-!
# L3b-Annular: Lemma 13.14's core recurrence at a label, with annular cores (field 4, `hAΛ`)

Fix of L3-Span's finding C (`planning/reports/L3-Span.md`). `t18_discountedGeodesic_coreSpan`
(`S18/T18SpanDiscounted.lean`) uses S15's cores on the **full** cubes `cbox z ρ_k`, so its premise
"`F = 0` on `U k ⊇ cbox z ρ_k`" fails at a label whose own bump sits at the centre of those cubes.
The paper (Lemma 13.14, text 3424–3466; Prop. 13.31, 4410–4428) uses **annular** arms and cores:
"For separated perturbation sites, iterate outward from a working ball to the mesoscopic separation
scale. All these annular arms and cores are untouched. The terminal term `q^m L` is smaller than
any fixed power of the microscopic-to-macroscopic ratio by choosing `q` sufficiently small first.
This choice is independent of the eventual discount depth."

The project already has the annular one-shell step, `S15.constrained_core_shell_ann`
(`S15/BridgedUniformChain.lean`): its arms are cut at the last exit from the outer open cube and the
first entrance into the closed inner cube, so they stay in the closed annulus
`annulusBox x r R = cbox x R \ obox x r` (these are the paper's "annular arms"), and its core is
the intrinsic local core of the working set `U ⊇ annulusBox x r R ∩ K`. This file iterates it and
transports it to the discounted geodesic at a label.

* `t18sa_rho_le`: radii nonincreasing up to `n`.
* `t18sa_core_nested_ann`: the nested annular recurrence for a constrained time geodesic,
  `span(cbox x ρ_n) ≤ q^n span(cbox x ρ_0) + Σ_{j<n} q^{n-1-j} s_j Y_j`, `q = ε/(1+ε)`, with the
  annular cores of `annulusBox x ρ_{k+1} ρ_k ∩ K`, hypotheses only for `k < n`.
* `t18sa_coreSpan_weighted_ann`: the same for a unit-speed geodesic of `A^w` when `w = 1` on the
  annular working sets (cores of `A`).
* `t18sa_commonUnitPath_coreSpan_ann`, `t18_discountedGeodesic_coreSpan_ann`: the discounted
  path `Sel (pin (h − F))`, unit-time and `[0,1]`/`D_h`-length forms; `F = 0` is needed **only on
  the annular working sets**, not on the cubes.
* `t18saCoreSpanBound`, **`t18_discountedGeodesic_coreSpan_label`**: the survivor record's
  `hspanS` (`S18SurvivorLabelCoreRWSPd`, `S18/PathInsertCoresD.lean`) verbatim, for every allowed
  `Z` and `i ∈ Z`, with the `Z`-independent bound
  `Λw i = e^{ξ fb} (q^{n_i} e^{ξ fb} D_h[K](x, y) + Σ_{j<n_i} q^{n_i-1-j} s_{i,j} Y_{i,j})`.
  The annuli need only miss the label's own support (`gm·radM ≤ |v − z_i|_∞`) and the companions'
  supports (`|v − z_i|_∞ + gm·radM ≤ Hsep`).
* `t18sa_pow_le_rpow`, **`t18sa_hAΛ_of_budget`**: the record's `hAΛ : W₀ i * Λw i ≤ A i` from the
  two budgets — the terminal term with `q ≤ e^{-a}` and `B log ε⁻¹ ≤ a n_i` (so `q^{n_i} ≤ ε^B`,
  any power `B`, in particular `B ≥ B₀/2 ≥ 1.5`), and the core sum.
* `t18sa_coreSum_le_envelope`: the core sum is at most `v_n A_n` for SV-15.15's envelope recursion
  (`S15.span_le_unit_mul_envelope`), the form in which Lemma 13.14's density bound controls it.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## The nested annular recurrence -/

/-- Radii that are nonincreasing up to `n`. -/
theorem t18sa_rho_le {ρ : ℕ → ℝ} {n : ℕ} (hρ : ∀ k < n, ρ (k + 1) ≤ ρ k) :
    ∀ j k, j ≤ k → k ≤ n → ρ k ≤ ρ j := by
  intro j k hjk hkn
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (hρ k (by omega)).trans (ih (by omega))

/-- **Lemma 13.14's recurrence on nested annuli, constrained geodesic, annular intrinsic cores.**
Over nested boxes `cbox x ρ_k` (`k ≤ n`), with annular working sets
`annulusBox x ρ_{k+1} ρ_k ∩ K ⊆ U_k ⊆ K`, units `s_k > 0` and annular cores at most `Y_k`, the
first-to-last visit span satisfies
`span(cbox x ρ_n) ≤ q^n span(cbox x ρ_0) + Σ_{j<n} q^{n-1-j} s_j Y_j`, `q = ε/(1+ε)`.
Only the shells `k < n` are used. -/
theorem t18sa_core_nested_ann {d : ℕ} {A : ExtMetric (Space d)} (hval : Continuous A.val)
    {Kg : Set (Space d)} (U : ℕ → Set (Space d)) (x : Space d) (ρ : ℕ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (n : ℕ)
    (hUK : ∀ k < n, U k ⊆ Kg) (hρ : ∀ k < n, ρ (k + 1) ≤ ρ k)
    (hsU : ∀ k < n, 0 < sU k) (hY : ∀ k < n, 0 ≤ Y k)
    (hKU : ∀ k < n, S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg ⊆ U k)
    (hcore : ∀ k < n, S15.localCoreExcess (S15.localRho A (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg) (HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k))
    {P : ℝ → Space d} {L : ℝ} (hP : A.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A.len P u v = ENNReal.ofReal (v - u))
    (hgeo : S15.ConstrainedTimeGeodesic A Kg P L) (hPK : MapsTo P (Icc 0 L) Kg)
    (hend : ∀ k < n, P 0 ∉ HigherDimLFPP.DGZ.obox x (ρ k) ∧
      P L ∉ HigherDimLFPP.DGZ.obox x (ρ k)) :
    S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ 0)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) := by
  set q := ε / (1 + ε) with hq
  have hq0 : 0 ≤ q := div_nonneg hε (by linarith)
  set T : ℕ → ℝ := fun k => S15.visitSpan P L (HigherDimLFPP.DGZ.cbox x (ρ k)) with hT
  have hstep : ∀ k < n, T (k + 1) ≤ q * T k + sU k * Y k := by
    intro k hk
    have h := S15.constrained_core_shell_ann hval (hUK k hk) x (hρ k hk) hε (hsU k hk)
      (hY k hk) (hKU k hk) (hcore k hk) hP hambient hspd hgeo hPK (hend k hk).1 (hend k hk).2
    have h2 := S15.affine_of_shortcut hε h
    have h3 : (1 - ε / (1 + ε)) * (sU k * Y k) ≤ sU k * Y k := by
      have : 0 ≤ ε / (1 + ε) := hq0
      nlinarith [mul_nonneg (hsU k hk).le (hY k hk)]
    linarith
  suffices key : ∀ m ≤ n, T m ≤ q ^ m * T 0 +
      ∑ j ∈ Finset.range m, q ^ (m - 1 - j) * (sU j * Y j) from key n le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hn := hstep m (by omega)
    have ih' := ih (by omega)
    calc T (m + 1) ≤ q * T m + sU m * Y m := hn
      _ ≤ q * (q ^ m * T 0 + ∑ j ∈ Finset.range m, q ^ (m - 1 - j) * (sU j * Y j)) +
          sU m * Y m := by
          have := mul_le_mul_of_nonneg_left ih' hq0
          linarith
      _ = q ^ (m + 1) * T 0 +
          ∑ j ∈ Finset.range (m + 1), q ^ (m + 1 - 1 - j) * (sU j * Y j) := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
            mul_add, Finset.mul_sum, pow_succ]
          have hsum : ∑ j ∈ Finset.range m, q * (q ^ (m - 1 - j) * (sU j * Y j)) =
              ∑ j ∈ Finset.range m, q ^ (m - j) * (sU j * Y j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjm : j < m := Finset.mem_range.mp hj
            have he : m - j = (m - 1 - j) + 1 := by omega
            rw [he, pow_succ]
            ring
          rw [hsum]
          ring

/-- **The annular recurrence for a geodesic of `A^w` on untouched annular working sets.** Let `Q`
be a unit-speed `Kg`-geodesic of `A^w` on `[0, L]` with endpoints outside `obox x (ρ k)`, `k < n`.
If `annulusBox x ρ_{k+1} ρ_k ∩ Kg ⊆ U k ⊆ Kg`, `w = 1` on `U k`, and the annular intrinsic cores of
`A` there are at most `Y k`, then `span(cbox x ρ_n) ≤ q^n L + Σ_{j<n} q^{n-1-j} s_j Y_j`. The weight
may be arbitrary inside the inner cube `obox x ρ_n` (where the label's bump sits). -/
theorem t18sa_coreSpan_weighted_ann {d : ℕ} (A : ExtMetric (Space d)) (hval : Continuous A.val)
    (wt : Space d → ℝ) (hw : Continuous (wt ∘ A.val)) (hpos : ∀ v, 0 < wt v)
    {Kg : Set (Space d)} (U : ℕ → Set (Space d)) (x : Space d) (ρ : ℕ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (n : ℕ)
    (hUK : ∀ k < n, U k ⊆ Kg) (hU1 : ∀ k < n, ∀ v ∈ U k, wt v = 1)
    (hρ : ∀ k < n, ρ (k + 1) ≤ ρ k) (hsU : ∀ k < n, 0 < sU k) (hY : ∀ k < n, 0 ≤ Y k)
    (hKU : ∀ k < n, S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg ⊆ U k)
    (hcore : ∀ k < n, S15.localCoreExcess (S15.localRho A (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg) (HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k))
    (Q : ℝ → Kg) {L : ℝ} (hgeo : ConstrainedGeodesic (A.weighted wt hw hpos) Kg Q 0 L)
    (hunit : HasUnitSpeedOn ((A.weighted wt hw hpos).pt ∘ fun t => (Q t : Space d)) (Icc 0 L))
    (hcont : ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L))
    (hend : ∀ k < n, (Q 0 : Space d) ∉ HigherDimLFPP.DGZ.obox x (ρ k) ∧
      (Q L : Space d) ∉ HigherDimLFPP.DGZ.obox x (ρ k)) :
    S15.visitSpan (fun t => (Q t : Space d)) L (HigherDimLFPP.DGZ.cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * L +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) := by
  set A' := A.weighted wt hw hpos with hA'
  set P : ℝ → Space d := fun t => (Q t : Space d) with hPdef
  have hval' : Continuous A'.val := hval.comp (A.continuous_from_weighted wt hw hpos)
  have hL0 : 0 ≤ L := hgeo.1.1
  have hP : A'.IsCurve P 0 L := hgeo.1
  have hspd : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → A'.len P u v = ENNReal.ofReal (v - u) :=
    fun u v hu huv hv => S15.len_eq_of_hasUnitSpeedOn hunit hu huv hv
  have hfin : A'.internal Kg (Q 0, Q L) ≠ ⊤ := by
    rw [← hgeo.2, S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL0 le_rfl]
    exact ENNReal.ofReal_ne_top
  have htime : S15.ConstrainedTimeGeodesic A' Kg P L := by
    intro u v hu huv hv γ e f hγ hγK hγe hγf
    have hsub := constrained_geodesic_subconstraint A' (le_refl _) Q hgeo hfin hu huv hv
    have hint := A'.internal_le_len Kg hγ hγK
    have he : (⟨γ e, hγK (left_mem_Icc.mpr hγ.1)⟩ : Kg) = Q u := Subtype.ext hγe
    have hf : (⟨γ f, hγK (right_mem_Icc.mpr hγ.1)⟩ : Kg) = Q v := Subtype.ext hγf
    rw [he, hf, ← hsub.2] at hint
    rw [← hspd u v hu huv hv]
    exact hint
  have hcore' : ∀ k < n, S15.localCoreExcess (S15.localRho A' (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg) (HigherDimLFPP.DGZ.cbox x (ρ (k + 1)))
      (HigherDimLFPP.DGZ.obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k) := by
    intro k hk
    rw [hA', t18sd_localCoreExcess_weighted_eq A wt hw hpos (U k) (hU1 k hk) (hKU k hk)]
    exact hcore k hk
  have hPK : MapsTo P (Icc 0 L) Kg := fun t _ => (Q t).2
  have hspan := t18sa_core_nested_ann hval' U x ρ hε sU Y n hUK hρ hsU hY hKU hcore' hP hcont
    hspd htime hPK hend
  have hq : 0 ≤ (ε / (1 + ε)) ^ n := pow_nonneg (div_nonneg hε (by linarith)) n
  have h0 := mul_le_mul_of_nonneg_left (S15.visitSpan_le P hL0 (HigherDimLFPP.DGZ.cbox x (ρ 0))) hq
  linarith

/-! ## The discounted geodesic -/

/-- **The annular core form, unit time.** At a good field `h`, let `P` be the unit-speed common
path of `h − F` (length `L' = D_{h−F}[K](x, y)`). Let `annulusBox z ρ_{k+1} ρ_k ∩ K ⊆ U k ⊆ K`
(`k < n`) be annular working sets untouched by `F` (`F = 0` on `U k`; nothing is assumed inside
`obox z ρ_n`), on which the annular intrinsic cores of `D_h` with relative coefficient `ε` and
units `s k` are at most `Y k`. If `W ⊆ cbox z ρ_n` and both endpoints are outside `obox z ρ_0`, any
two visits of `closure W` are at most `q^n L' + Σ_{j<n} q^{n-1-j} s_j Y_j` apart, `q = ε/(1+ε)`. -/
theorem t18sa_commonUnitPath_coreSpan_ann (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (z : Space p.d) (W : Set (Space p.d)) (U : ℕ → Set (Space p.d)) (ρ : ℕ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (n : ℕ)
    (hUK : ∀ k < n, U k ⊆ cappedConstraint (0 : Space p.d) R)
    (hF0 : ∀ k < n, ∀ v ∈ U k, F v = 0)
    (hρ : ∀ k < n, ρ (k + 1) ≤ ρ k) (hρn : 0 < ρ n)
    (hsU : ∀ k < n, 0 < sU k) (hY : ∀ k < n, 0 ≤ Y k)
    (hKU : ∀ k < n, S15.annulusBox z (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space p.d) R ⊆
      U k)
    (hcore : ∀ k < n, S15.localCoreExcess (S15.localRho (D h).toExtMetric (U k))
      (S15.annulusBox z (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space p.d) R)
      (HigherDimLFPP.DGZ.cbox z (ρ (k + 1))) (HigherDimLFPP.DGZ.obox z (ρ k)) ε (sU k) ≤
        ENNReal.ofReal (Y k))
    (hW : W ⊆ s18CBall z (ρ n))
    (hx : ρ 0 ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : ρ 0 ≤ cubicalRadius ((y : Space p.d) - z)) :
    ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))),
    ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F))),
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₁ ∈
        closure W →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) τ₂ ∈
        closure W →
      τ₂ - τ₁ ≤ (ε / (1 + ε)) ^ n *
          s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) := by
  set g := addFun h (-F) with hgdef
  set wt : Space p.d → ℝ := fun v => Real.exp (-p.ξ.1 * F v) with hwt
  have hw : Continuous (wt ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hDg : (D g).toExtMetric = (D h).toExtMetric.weighted wt hw hpos :=
    s18_baseField_eq_weighted p D hg F
  obtain ⟨L', hL'pos, hLL', hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    t18sd_basePath_speed p D Sel x y hxy hSelRel h hg F hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (s18BasePath Sel F h) with hγ
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y g
    with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / (L' : ℝ)) := fun τ => by
    simp only [hPdef, s18CommonUnitPath, hLL', hγ, s18BasePath, hgdef]
  obtain ⟨hP, -, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D g).toExtMetric x y γ hγc hγK hγ0 hγ1 rfl hL'pos hspeed hIL P hPγ
  have hγall : ∀ t, γ t ∈ cappedConstraint (0 : Space p.d) R := by
    intro t
    have h1 := hγK (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    rw [hγ, Set.IccExtend_val] at h1
    rw [hγ, Set.IccExtend_apply]
    exact h1
  let Q : ℝ → cappedConstraint (0 : Space p.d) R := fun τ => ⟨P τ, by rw [hPγ]; exact hγall _⟩
  have hQ0 : Q 0 = x := Subtype.ext hP0
  have hQL : Q L' = y := Subtype.ext hPL
  have hgeo : ConstrainedGeodesic (D g).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L' := by
    refine ⟨hP, ?_⟩
    rw [S15.len_eq_of_hasUnitSpeedOn hunit le_rfl hL'pos.le le_rfl, hQ0, hQL, hIL, sub_zero,
      ENNReal.ofReal_coe_nnreal]
  have hPc : ContinuousOn P (Icc 0 (L' : ℝ)) := by
    rw [show P = fun τ => γ (τ / (L' : ℝ)) from funext hPγ]
    exact ((ContinuousMap.IccExtendCM (s18BasePath Sel F h)).continuous.comp
      (continuous_id.div_const _)).continuousOn
  rw [hDg] at hgeo hunit
  have hU1 : ∀ k < n, ∀ v ∈ U k, wt v = 1 := by
    intro k hk v hv
    simp only [hwt, hF0 k hk v hv, mul_zero, Real.exp_zero]
  have hle := t18sa_rho_le hρ
  have hend : ∀ k < n, (Q 0 : Space p.d) ∉ HigherDimLFPP.DGZ.obox z (ρ k) ∧
      (Q L' : Space p.d) ∉ HigherDimLFPP.DGZ.obox z (ρ k) := by
    intro k hk
    have hk0 : ρ k ≤ ρ 0 := hle 0 k (Nat.zero_le k) hk.le
    have hkpos : 0 < ρ k := lt_of_lt_of_le hρn (hle k n hk.le le_rfl)
    rw [hQ0, hQL]
    exact ⟨fun hm => absurd ((t18sd_mem_obox_iff hkpos).mp hm) (not_lt.mpr (hk0.trans hx)),
      fun hm => absurd ((t18sd_mem_obox_iff hkpos).mp hm) (not_lt.mpr (hk0.trans hy))⟩
  have hspan := t18sa_coreSpan_weighted_ann (D h).toExtMetric hg.2.2 wt hw hpos U z ρ hε sU Y n
    hUK hU1 hρ hsU hY hKU hcore Q hgeo hunit hPc hend
  have hclosed : IsClosed (s18CBall z (ρ n)) :=
    isClosed_le (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))
      continuous_const
  have hcl : closure W ⊆ HigherDimLFPP.DGZ.cbox z (ρ n) := fun v hv =>
    (t18pdc3a_mem_cbox_iff hρn.le).mpr (closure_minimal hW hclosed hv)
  intro τ₁ hτ₁ τ₂ hτ₂ h1 h2
  rw [hLL'] at hτ₁ hτ₂ ⊢
  have hv1 : τ₁ ∈ S15.visitTimes (fun t => (Q t : Space p.d)) L'
      (HigherDimLFPP.DGZ.cbox z (ρ n)) := ⟨hτ₁, hcl h1⟩
  have hv2 : τ₂ ∈ S15.visitTimes (fun t => (Q t : Space p.d)) L'
      (HigherDimLFPP.DGZ.cbox z (ρ n)) := ⟨hτ₂, hcl h2⟩
  exact (S15.sub_le_visitSpan hv1 hv2).trans hspan

/-- **The annular core form, `[0, 1]` parametrization, `D_h`-length** (the `hspanS` shape with
`Λw = e^{ξ f⁺} (q^n D_{h−F}[K](x, y) + Σ_{j<n} q^{n-1-j} s_j Y_j)`). Hypotheses as in
`t18sa_commonUnitPath_coreSpan_ann`, plus `F ≤ f⁺`. -/
theorem t18_discountedGeodesic_coreSpan_ann (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ))
    (hfin : (D (addFun h (-F))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤)
    (z : Space p.d) (W : Set (Space p.d)) (U : ℕ → Set (Space p.d)) (ρ : ℕ → ℝ) {ε fp : ℝ}
    (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (n : ℕ)
    (hUK : ∀ k < n, U k ⊆ cappedConstraint (0 : Space p.d) R)
    (hF0 : ∀ k < n, ∀ v ∈ U k, F v = 0)
    (hρ : ∀ k < n, ρ (k + 1) ≤ ρ k) (hρn : 0 < ρ n)
    (hsU : ∀ k < n, 0 < sU k) (hY : ∀ k < n, 0 ≤ Y k)
    (hKU : ∀ k < n, S15.annulusBox z (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space p.d) R ⊆
      U k)
    (hcore : ∀ k < n, S15.localCoreExcess (S15.localRho (D h).toExtMetric (U k))
      (S15.annulusBox z (ρ (k + 1)) (ρ k) ∩ cappedConstraint (0 : Space p.d) R)
      (HigherDimLFPP.DGZ.cbox z (ρ (k + 1))) (HigherDimLFPP.DGZ.obox z (ρ k)) ε (sU k) ≤
        ENNReal.ofReal (Y k))
    (hW : W ⊆ s18CBall z (ρ n))
    (hx : ρ 0 ≤ cubicalRadius ((x : Space p.d) - z))
    (hy : ρ 0 ≤ cubicalRadius ((y : Space p.d) - z)) (hfp : ∀ v, F v ≤ fp) :
    ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₁ ∈ closure W →
      IccExtend zero_le_one (s18BasePath Sel F h) τ₂ ∈ closure W →
      (D h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel F h)) τ₁ τ₂ ≤
        ENNReal.ofReal (Real.exp (p.ξ.1 * fp) * ((ε / (1 + ε)) ^ n *
          s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-F)) +
          ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j))) :=
  t18sd_len_le_of_unitSpan p D Sel x y hxy hSelRel h hg F hfin W hfp
    (t18sa_commonUnitPath_coreSpan_ann p D Sel x y hxy hSelRel h hg F hfin z W U ρ hε sU Y n
      hUK hF0 hρ hρn hsU hY hKU hcore hW hx hy)

/-! ## At a label: the survivor record's `hspanS` -/

/-- The annular core span bound of a label:
`e^{ξ fb} (q^n (e^{ξ fb} L) + Σ_{j<n} q^{n-1-j} s_j Y_j)`, `q = η/(1+η)`. -/
def t18saCoreSpanBound (ξ fb η : ℝ) (n : ℕ) (L : ℝ) (sU Y : ℕ → ℝ) : ℝ :=
  Real.exp (ξ * fb) * ((η / (1 + η)) ^ n * (Real.exp (ξ * fb) * L) +
    ∑ j ∈ Finset.range n, (η / (1 + η)) ^ (n - 1 - j) * (sU j * Y j))

/-- Points of an annulus box between radii `ρ_n ≤ ρ_{k+1} ≤ ρ_k ≤ ρ_0` lie in the band
`ρ_n ≤ |v − z|_∞ ≤ ρ_0`. -/
theorem t18sa_annulusBox_band {d : ℕ} {z v : Space d} {r R rin rout : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (hin : rin ≤ r) (hout : R ≤ rout) (hv : v ∈ S15.annulusBox z r R) :
    rin ≤ cubicalRadius (v - z) ∧ cubicalRadius (v - z) ≤ rout := by
  refine ⟨hin.trans (not_lt.mp fun h => hv.2 ((t18sd_mem_obox_iff hr).mpr h)),
    ((t18pdc3a_mem_cbox_iff hR).mp hv.1).trans hout⟩

open Classical in
/-- **Lemma 13.14's core recurrence at a label, annular cores (L3b; the record's `hspanS`
verbatim, with a `Z`-independent `Λw` that the record's `hAΛ` consumes).** Data as in
`S18SurvivorLabelCoreRWSPd` (`hsuppf`, `hFof`, `hfb`, `rad ≤ radM`, forbidden pairs at distance
`< Hsep`, `2 gm radM ≤ Hsep`). At every label site `z i`, nested radii `ρ i k` (`k ≤ n i`) with
annular working sets `annulusBox (z i) (ρ i (k+1)) (ρ i k) ∩ K ⊆ U i k ⊆ K` lying in the band
`gm·radM ≤ |v − z_i|_∞`, `|v − z_i|_∞ + gm·radM ≤ Hsep` (outside the label's own support and the
companions' supports), the annular intrinsic cores of the survivor metric `D_h` with one relative
coefficient `η` and units `s i k` at most `Y i k`; `W i ⊆ cbox (z i) (ρ i (n i))`; both endpoints
outside `obox (z i) (ρ i 0)`. Then for every allowed `Z` and `i ∈ Z` the `D_h`-length of the
discounted path between two visits of `closure (W i)` is at most
`t18saCoreSpanBound ξ fb η (n i) (D_h[K](x, y)) (s i) (Y i)`. -/
theorem t18_discountedGeodesic_coreSpan_label (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D)
    (hfinh : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    {α : Type*} [DecidableEq α] (S0 : Finset α) (z : α → Space p.d) (rad : α → ℝ)
    (f : α → Space p.d → ℝ) (Fof : Finset α → C(Space p.d, ℝ)) (W : α → Set (Space p.d))
    {gm Hsep radM fb η : ℝ}
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {v | cubicalRadius (v - z i) < gm * rad i})
    (hradM : ∀ i ∈ S0, rad i ≤ radM) (hgm : 0 ≤ gm) (hfb : ∀ i v, |f i v| ≤ fb)
    (hFof : ∀ Z v, Fof Z v = ∑ i ∈ Z, f i v) (hsep2 : 2 * (gm * radM) ≤ Hsep) (hη : 0 ≤ η)
    (n : α → ℕ) (ρ : α → ℕ → ℝ) (U : α → ℕ → Set (Space p.d)) (sU Y : α → ℕ → ℝ)
    (hρ : ∀ i ∈ S0, ∀ k < n i, ρ i (k + 1) ≤ ρ i k) (hρn : ∀ i ∈ S0, 0 < ρ i (n i))
    (hUK : ∀ i ∈ S0, ∀ k < n i, U i k ⊆ cappedConstraint (0 : Space p.d) R)
    (hKU : ∀ i ∈ S0, ∀ k < n i,
      S15.annulusBox (z i) (ρ i (k + 1)) (ρ i k) ∩ cappedConstraint (0 : Space p.d) R ⊆ U i k)
    (hUband : ∀ i ∈ S0, ∀ k < n i, ∀ v ∈ U i k,
      gm * radM ≤ cubicalRadius (v - z i) ∧ cubicalRadius (v - z i) + gm * radM ≤ Hsep)
    (hsU : ∀ i ∈ S0, ∀ k < n i, 0 < sU i k) (hY : ∀ i ∈ S0, ∀ k < n i, 0 ≤ Y i k)
    (hcore : ∀ i ∈ S0, ∀ k < n i, S15.localCoreExcess (S15.localRho (D h).toExtMetric (U i k))
      (S15.annulusBox (z i) (ρ i (k + 1)) (ρ i k) ∩ cappedConstraint (0 : Space p.d) R)
      (HigherDimLFPP.DGZ.cbox (z i) (ρ i (k + 1))) (HigherDimLFPP.DGZ.obox (z i) (ρ i k)) η
      (sU i k) ≤ ENNReal.ofReal (Y i k))
    (hW : ∀ i ∈ S0, W i ⊆ s18CBall (z i) (ρ i (n i)))
    (hx : ∀ i ∈ S0, ρ i 0 ≤ cubicalRadius ((x : Space p.d) - z i))
    (hy : ∀ i ∈ S0, ρ i 0 ≤ cubicalRadius ((y : Space p.d) - z i)) :
    ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i) →
      (D h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) τ₁ τ₂ ≤
        ENNReal.ofReal (t18saCoreSpanBound p.ξ.1 fb η (n i)
          (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h) (sU i) (Y i)) := by
  intro Z hZ _ i hi τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  have hiS : i ∈ S0 := hZ.1 hi
  have hfb0 : 0 ≤ fb := (abs_nonneg _).trans (hfb i (z i))
  have habs := t18sd_profileSum_abs_le S0 z rad f hsuppf hradM hgm hsep2 hfb hfb0 Z hZ
  have hFup : ∀ v, Fof Z v ≤ fb := fun v => by
    rw [hFof Z v]; exact (le_abs_self _).trans (habs v)
  have hFlo : ∀ v, -fb ≤ Fof Z v := fun v => by
    rw [hFof Z v]; exact neg_le_of_abs_le (habs v)
  -- the selected bumps vanish on the band `gm·radM ≤ |· − z_i| ≤ Hsep − gm·radM`
  have hband := t18sd_untouched_of_labels S0 z rad f (Fof Z) (r_in := gm * radM)
    (r_out := Hsep - gm * radM) hsuppf hradM hgm le_rfl (by linarith) Z hZ (hFof Z) hi
  have hF0 : ∀ k < n i, ∀ v ∈ U i k, Fof Z v = 0 := by
    intro k hk v hv
    obtain ⟨h1, h2⟩ := hUband i hiS k hk v hv
    exact hband v h1 (by linarith)
  -- the discounted length is at most `e^{ξ fb}` times the original one; both finite
  have hcmp := t18sd_commonLength_le p D x y h hg (Fof Z) hFlo
  have hfin : (D (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
      (x, y) < ⊤ :=
    lt_of_le_of_lt hcmp (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinh)
  have hLcmp : s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun h (-Fof Z)) ≤
      Real.exp (p.ξ.1 * fb) * s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h := by
    unfold s18CommonLength
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinh.ne) hcmp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hmain := t18_discountedGeodesic_coreSpan_ann p D Sel x y hxy hSelRel h hg (Fof Z) hfin
    (z i) (W i) (U i) (ρ i) hη (sU i) (Y i) (n i) (hUK i hiS) hF0 (hρ i hiS) (hρn i hiS)
    (hsU i hiS) (hY i hiS) (hKU i hiS) (hcore i hiS) (hW i hiS) (hx i hiS) (hy i hiS) hFup
    τ₁ τ₂ hτ₁ hτ₂ h12 hv1 hv2
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold t18saCoreSpanBound
  have hq : 0 ≤ (η / (1 + η)) ^ n i := pow_nonneg (div_nonneg hη (by linarith)) _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left hLcmp hq
  linarith

/-- **The record's `hspanS` with annular working sets equal to the annulus boxes.** The special
case `U i k = annulusBox (z i) (ρ i (k+1)) (ρ i k) ∩ K` of `t18_discountedGeodesic_coreSpan_label`:
the band condition reduces to the clearances `gm·radM ≤ ρ i (n i)` (inner: the label's own support
lies in the open innermost cube) and `ρ i 0 + gm·radM ≤ Hsep` (outer: the companions' supports
miss the outermost cube). -/
theorem t18_discountedGeodesic_coreSpan_label_box (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D)
    (hfinh : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    {α : Type*} [DecidableEq α] (S0 : Finset α) (z : α → Space p.d) (rad : α → ℝ)
    (f : α → Space p.d → ℝ) (Fof : Finset α → C(Space p.d, ℝ)) (W : α → Set (Space p.d))
    {gm Hsep radM fb η : ℝ}
    (hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {v | cubicalRadius (v - z i) < gm * rad i})
    (hradM : ∀ i ∈ S0, rad i ≤ radM) (hgm : 0 ≤ gm) (hfb : ∀ i v, |f i v| ≤ fb)
    (hFof : ∀ Z v, Fof Z v = ∑ i ∈ Z, f i v) (hsep2 : 2 * (gm * radM) ≤ Hsep) (hη : 0 ≤ η)
    (n : α → ℕ) (ρ : α → ℕ → ℝ) (sU Y : α → ℕ → ℝ)
    (hρ : ∀ i ∈ S0, ∀ k < n i, ρ i (k + 1) ≤ ρ i k) (hρn : ∀ i ∈ S0, 0 < ρ i (n i))
    (hin : ∀ i ∈ S0, gm * radM ≤ ρ i (n i)) (hout : ∀ i ∈ S0, ρ i 0 + gm * radM ≤ Hsep)
    (hsU : ∀ i ∈ S0, ∀ k < n i, 0 < sU i k) (hY : ∀ i ∈ S0, ∀ k < n i, 0 ≤ Y i k)
    (hcore : ∀ i ∈ S0, ∀ k < n i, S15.localCoreExcess (S15.localRho (D h).toExtMetric
        (S15.annulusBox (z i) (ρ i (k + 1)) (ρ i k) ∩ cappedConstraint (0 : Space p.d) R))
      (S15.annulusBox (z i) (ρ i (k + 1)) (ρ i k) ∩ cappedConstraint (0 : Space p.d) R)
      (HigherDimLFPP.DGZ.cbox (z i) (ρ i (k + 1))) (HigherDimLFPP.DGZ.obox (z i) (ρ i k)) η
      (sU i k) ≤ ENNReal.ofReal (Y i k))
    (hW : ∀ i ∈ S0, W i ⊆ s18CBall (z i) (ρ i (n i)))
    (hx : ∀ i ∈ S0, ρ i 0 ≤ cubicalRadius ((x : Space p.d) - z i))
    (hy : ∀ i ∈ S0, ρ i 0 ≤ cubicalRadius ((y : Space p.d) - z i)) :
    ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) →
      IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i) →
      (D h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) τ₁ τ₂ ≤
        ENNReal.ofReal (t18saCoreSpanBound p.ξ.1 fb η (n i)
          (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h) (sU i) (Y i)) := by
  refine t18_discountedGeodesic_coreSpan_label p D Sel x y hxy hSelRel h hg hfinh S0 z rad f Fof
    W hsuppf hradM hgm hfb hFof hsep2 hη n ρ
    (fun i k => S15.annulusBox (z i) (ρ i (k + 1)) (ρ i k) ∩ cappedConstraint (0 : Space p.d) R)
    sU Y hρ hρn (fun i _ k _ => inter_subset_right) (fun i _ k _ => subset_rfl) ?_ hsU hY hcore
    hW hx hy
  intro i hi k hk v hv
  have hle := t18sa_rho_le (hρ i hi)
  have hk1 : ρ i (n i) ≤ ρ i (k + 1) := hle (k + 1) (n i) hk le_rfl
  have hk0 : ρ i k ≤ ρ i 0 := hle 0 k (Nat.zero_le k) hk.le
  have hkpos : 0 < ρ i (k + 1) := lt_of_lt_of_le (hρn i hi) hk1
  have hkR : 0 ≤ ρ i k := le_of_lt (lt_of_lt_of_le hkpos (hle k (k + 1) (Nat.le_succ k) hk))
  obtain ⟨h1, h2⟩ := t18sa_annulusBox_band hkpos hkR ((hin i hi).trans hk1) hk0 hv.1
  exact ⟨h1, by linarith [hout i hi]⟩

/-! ## The record's `hAΛ`: the two budgets -/

/-- **The terminal factor beats any power of `ε`**: if `q ≤ e^{-a}` and `B log ε⁻¹ ≤ a n`, then
`q^n ≤ ε^B` (`ε > 0`, any real `B`). With `n ≍ (1 − ν) log ε⁻¹ / log 64` annuli from the label
scale `r ≤ εR` to the mesoscopic scale `ε^ν R`, this holds once `a ≥ B log 64/(1 − ν)` (up to
rounding): the paper's "choose the span recurrence coefficient so small that its terminal term …
is `o(ε^{B₀+1} S)`" (4411–4412). -/
theorem t18sa_pow_le_rpow {q a ε B : ℝ} {n : ℕ} (hq0 : 0 ≤ q) (hqa : q ≤ Real.exp (-a))
    (hε : 0 < ε) (hn : B * Real.log ε⁻¹ ≤ a * n) : q ^ n ≤ ε ^ B := by
  calc q ^ n ≤ Real.exp (-a) ^ n := pow_le_pow_left₀ hq0 hqa n
    _ = Real.exp (-(a * n)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log ε * B) := by
        apply Real.exp_le_exp.mpr
        rw [Real.log_inv] at hn
        linarith
    _ = ε ^ B := (Real.rpow_def_of_pos hε B).symm

/-- **The record's `hAΛ` from the two budgets.** With `Λw = t18saCoreSpanBound ξ fb η n L s Y`:
if the recurrence factor satisfies `η/(1+η) ≤ e^{-a}` and `B log ε⁻¹ ≤ a n` (so `q^n ≤ ε^B`), the
terminal term `W₀ e^{ξ fb} ε^B e^{ξ fb} L` is at most `A/2` and the core term
`W₀ e^{ξ fb} Σ_{j<n} q^{n-1-j} s_j Y_j` is at most `A/2`, then `W₀ · Λw ≤ A`. -/
theorem t18sa_hAΛ_of_budget {ξ fb η L W₀ A ε B a : ℝ} {n : ℕ} {sU Y : ℕ → ℝ}
    (hW₀ : 0 ≤ W₀) (hη : 0 ≤ η) (hL : 0 ≤ L) (hε : 0 < ε)
    (hqa : η / (1 + η) ≤ Real.exp (-a)) (hn : B * Real.log ε⁻¹ ≤ a * n)
    (hterm : W₀ * (Real.exp (ξ * fb) * (ε ^ B * (Real.exp (ξ * fb) * L))) ≤ A / 2)
    (hcoreB : W₀ * (Real.exp (ξ * fb) *
      ∑ j ∈ Finset.range n, (η / (1 + η)) ^ (n - 1 - j) * (sU j * Y j)) ≤ A / 2) :
    W₀ * t18saCoreSpanBound ξ fb η n L sU Y ≤ A := by
  have hq0 : 0 ≤ η / (1 + η) := div_nonneg hη (by linarith)
  have hpow := t18sa_pow_le_rpow hq0 hqa hε hn
  have hEL : 0 ≤ Real.exp (ξ * fb) * L := mul_nonneg (Real.exp_pos _).le hL
  have h1 : (η / (1 + η)) ^ n * (Real.exp (ξ * fb) * L) ≤ ε ^ B * (Real.exp (ξ * fb) * L) :=
    mul_le_mul_of_nonneg_right hpow hEL
  have h2 : W₀ * (Real.exp (ξ * fb) * ((η / (1 + η)) ^ n * (Real.exp (ξ * fb) * L))) ≤
      W₀ * (Real.exp (ξ * fb) * (ε ^ B * (Real.exp (ξ * fb) * L))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hW₀
  unfold t18saCoreSpanBound
  rw [mul_add, mul_add]
  linarith

/-- **The core sum is controlled by SV-15.15's envelope.** If `s_k ≤ v_{k+1}`,
`v_k ≤ v_{k+1} R_{k+1}`, `A_{k+1} = Y_k + q R_{k+1} A_k` with `A ≥ 0` and `v_0 ≥ 0`, then
`Σ_{j<n} q^{n-1-j} s_j Y_j ≤ v_n A_n` (`S15.span_le_unit_mul_envelope` applied to the partial sums,
which satisfy the recurrence with equality and start at `0`). -/
theorem t18sa_coreSum_le_envelope {q : ℝ} (hq : 0 ≤ q) {sU Y v Ae Rr : ℕ → ℝ}
    (hY : ∀ k, 0 ≤ Y k) (hvu : ∀ k, sU k ≤ v (k + 1))
    (hvR : ∀ k, v k ≤ v (k + 1) * Rr (k + 1))
    (hA : ∀ k, Ae (k + 1) = Y k + q * Rr (k + 1) * Ae k) (hAnn : ∀ k, 0 ≤ Ae k)
    (hv0 : 0 ≤ v 0) :
    ∀ n, ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * (sU j * Y j) ≤ v n * Ae n := by
  set T : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * (sU j * Y j) with hT
  have hrec : ∀ k, T (k + 1) ≤ q * T k + sU k * Y (k + 1 - 1) := by
    intro k
    simp only [hT, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have he : k - j = (k - 1 - j) + 1 := by omega
    rw [he, pow_succ]
    ring
  have hY' : ∀ k, 0 ≤ Y (k - 1) := fun k => hY _
  have hA' : ∀ k, Ae (k + 1) = Y (k + 1 - 1) + q * Rr (k + 1) * Ae k := by
    intro k; rw [Nat.add_sub_cancel]; exact hA k
  have hA0 : T 0 ≤ v 0 * Ae 0 := by
    simp only [hT, Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hv0 (hAnn 0)
  exact S15.span_le_unit_mul_envelope (Y := fun k => Y (k - 1)) hq hrec hY' hvu hvR hA' hAnn hA0

end PositiveQMetric

#print axioms PositiveQMetric.t18sa_core_nested_ann
#print axioms PositiveQMetric.t18sa_coreSpan_weighted_ann
#print axioms PositiveQMetric.t18sa_commonUnitPath_coreSpan_ann
#print axioms PositiveQMetric.t18_discountedGeodesic_coreSpan_ann
#print axioms PositiveQMetric.t18_discountedGeodesic_coreSpan_label
#print axioms PositiveQMetric.t18_discountedGeodesic_coreSpan_label_box
#print axioms PositiveQMetric.t18sa_hAΛ_of_budget
#print axioms PositiveQMetric.t18sa_coreSum_le_envelope
