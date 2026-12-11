import PositiveQMetric.S18.O1WitMenu
import PositiveQMetric.S18.FirstExit

/-!
# O1-Geo, round 9 (part 3): the amplified finite-menu input in LOCAL form

`O1WitMenuAmpInput` (`S18/O1WitMenu.lean`) asks for trial witnesses with a GLOBAL lower bound
`D(x + R q₋, x + R q₊) > a s`. Lemma 13.30 states its witness through local tests (paper 4345–4356): "Require an
upper E-path in the compact constraint M with the indicated strict bound, the endpoint test `D[K](q₋, q₊) > (1+τ)as`,
and the two exit tests `inf_{y ∈ S} D[K](q±, y) > 2βs`. These are functions of actual internal data in U. … Any
global path from `q±` reaching `S` has a first such contact before leaving `K`, so the exit infima are also the
global exit infima. Since `(1+τ)a < 2β`, a putative global endpoint path below the tested threshold could not exit
`K`. The local endpoint test thus implies the global lower bound."

This file states the amplified input with Lemma 13.30's local test (`O1WMLocWit`: an endpoint test and an exit
test on the capped constraint's internal `D`-metric, the `E`-path test in the trial region) and proves the passage
to the global form (`o1wm_loc_global`, by the landed first-exit calculus `exit_inf_eq_constrained_exit_inf` and
`constrained_eq_global_of_below_exit_barrier`, `S18/FirstExit.lean`), hence

* `o1witMenu_amp_of_loc : O1WitMenuLocAmpInput p → O1WitMenuAmpInput p`;
* **`o1witMenu_holds_loc : O1WitMenuLocAmpInput p → O1WitMenuSigAll p`**.

The local form is the one the fine transfer and the amplification need (the trial event reads only internal data
of the trial's capped constraint and the unit's sphere).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The local trial test -/

/-- **Lemma 13.30's local test at the trial `(x, R)`** (paper 4345–4356): a menu pair `v ∈ F` and a threshold
`a ∈ as` with, in the trial unit `s = s_R(x)`,
* the endpoint test `D[K](x + R q₋, x + R q₊) > a s` on the capped constraint `K = cappedConstraint x R`,
* the exit test `D[K](x + R q₋, y) ≥ β s` for every `y` of the exit set `{|y − x| ∈ {R/2, 3R}}`,
* the upper `E`-path test: internal `E`-distance in the trial region `x + R·M₀` below `c₀ a s`. -/
def O1WMLocWit (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ)))
    (as : Finset ℝ) (β : ℝ) (M₀ : Set (Space p.d)) (c₀ : ℝ) (x : Space p.d) (R : ℝ) (h : Distribution p.d) :
    Prop :=
  ∃ v ∈ F, ∃ a ∈ as, ∃ qm qp : cappedConstraint x R,
    (qm : Space p.d) = x + R • HigherDimLFPP.ratPt v.1 ∧ (qp : Space p.d) = x + R • HigherDimLFPP.ratPt v.2 ∧
    ENNReal.ofReal (a * i11RawUnit p c R x h) < (D h).toExtMetric.internal (cappedConstraint x R) (qm, qp) ∧
    (∀ y : cappedConstraint x R, (y : Space p.d) ∈ o1wExit x R →
      ENNReal.ofReal (β * i11RawUnit p c R x h) ≤ (D h).toExtMetric.internal (cappedConstraint x R) (qm, y)) ∧
    internalEDist ((E h).toExtMetric.pt '' ((fun y => x + R • y) '' M₀))
        ((E h).toExtMetric.pt (x + R • HigherDimLFPP.ratPt v.1))
        ((E h).toExtMetric.pt (x + R • HigherDimLFPP.ratPt v.2)) <
      ENNReal.ofReal (c₀ * a * i11RawUnit p c R x h)

/-- The exit set lies in the capped constraint. -/
theorem o1wm_exit_sub {d : ℕ} (x : Space d) {R : ℝ} (hR : 0 < R) : o1wExit x R ⊆ cappedConstraint x R := by
  intro y hy
  rcases hy with h | h
  · exact ⟨by rw [h]; linarith, by rw [h]; linarith⟩
  · exact ⟨by rw [h]; linarith, by rw [h]; linarith⟩

/-- A point of the unit buffer, placed at `(x, R)`, lies in the buffer of `(x, R)`. -/
theorem o1wm_buf_place {d : ℕ} (x : Space d) {R : ℝ} (hR : 0 < R) {u : Space d}
    (hu : 1 / 2 < cubicalRadius u ∧ cubicalRadius u < 3) : x + R • u ∈ o1wBuf x R := by
  have hcr : cubicalRadius (x + R • u - x) = R * cubicalRadius u := by
    rw [add_sub_cancel_left, o1w_cr_smul, abs_of_pos hR]
  refine ⟨?_, ?_⟩ <;> rw [hcr]
  · nlinarith [hu.1]
  · nlinarith [hu.2]

/-- **The local test implies the global one** (paper 4351–4355): for a length metric `D` with continuous values,
the exit test bounds the GLOBAL distances to the exit set (`exit_inf_eq_constrained_exit_inf`), so a global path
below `β s` between the menu points cannot leave the buffer and the endpoint test is the global distance
(`constrained_eq_global_of_below_exit_barrier`). -/
theorem o1wm_loc_global (p : Parameters) {D E : Rule p} {c : ℝ → ℝ}
    {F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))} {as : Finset ℝ} {β : ℝ} {M₀ : Set (Space p.d)} {c₀ : ℝ}
    {x : Space p.d} {R : ℝ} {h : Distribution p.d} (hR : 0 < R) (hs : 0 < i11RawUnit p c R x h)
    (hβ0 : 0 < β) (hβ : ∀ a ∈ as, a < β)
    (hF : ∀ v ∈ F, 1 / 2 < cubicalRadius (HigherDimLFPP.ratPt v.1) ∧ cubicalRadius (HigherDimLFPP.ratPt v.1) < 3)
    (hlen : S18LengthMetricInput (D h).toExtMetric) (hval : Continuous (D h).toExtMetric.val)
    (hW : O1WMLocWit p D E c F as β M₀ c₀ x R h) : O1WMTrialWit p D E c F as M₀ c₀ x R h := by
  obtain ⟨v, hv, a, ha, qm, qp, hqm, hqp, hend, hexit, hpath⟩ := hW
  refine ⟨v, hv, a, ha, ?_, hpath⟩
  set s := i11RawUnit p c R x h with hsdef
  set A := (D h).toExtMetric with hAdef
  have hqmU : (qm : Space p.d) ∈ o1wBuf x R := by rw [hqm]; exact o1wm_buf_place x hR (hF v hv)
  -- the exit test bounds the global distances to the exit set
  have hinf := exit_inf_eq_constrained_exit_inf A hlen hval (cappedConstraint x R) (o1wBuf x R) (o1wExit x R)
    (o1w_buf_open x R) (o1w_closure_buf x hR) (o1w_frontier_buf x R) (o1wm_exit_sub x hR) qm hqmU
  have hbar : ∀ z ∈ o1wExit x R, ENNReal.ofReal (β * s) ≤ A ((qm : Space p.d), z) := by
    have hle : ENNReal.ofReal (β * s) ≤ ⨅ (y : cappedConstraint x R) (_ : (y : Space p.d) ∈ o1wExit x R),
        A.internal (cappedConstraint x R) (qm, y) :=
      le_iInf fun y => le_iInf fun hy => hexit y hy
    rw [← hinf] at hle
    intro z hz
    exact hle.trans (iInf_le_of_le z (iInf_le_of_le hz le_rfl))
  -- a global distance below the barrier is the constrained one
  have hab : ENNReal.ofReal (a * s) < ENNReal.ofReal (β * s) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hβ0 hs)).2 (mul_lt_mul_of_pos_right (hβ a ha) hs)
  by_contra hle
  push Not at hle
  have hle' : A ((qm : Space p.d), (qp : Space p.d)) ≤ ENNReal.ofReal (a * s) := by
    rw [hqm, hqp]; exact hle
  have heq := constrained_eq_global_of_below_exit_barrier A hlen hval (cappedConstraint x R) (o1wBuf x R)
    (o1wExit x R) (o1w_buf_open x R) (o1w_closure_buf x hR) (o1w_frontier_buf x R) qm qp hqmU
    (B := ENNReal.ofReal (β * s)) hbar (lt_of_le_of_lt hle' hab)
  rw [heq] at hend
  exact absurd hend (not_lt.2 hle')

/-! ## §2. The amplified input in local form, and the passage to the global form -/

/-- **Named input: Lemma 13.30's finite-menu witnesses with LOCAL tests, amplified in trial boxes** (paper
4126–4140 with Lemma 13.30, 4275–4356): for every input of field 4's O1 gate, a finite rational menu `F` of pairs
in a trial region `M₀` inside the unit buffer `{1/2 < |·| < 3}`, a finite list `as` of positive thresholds below
an exit threshold `β`, and a ratio `c₀ < c₁`, such that for every number `m` of boxes and every budget `η > 0`
there are a trial count `n` and a spacing `g` with: at every capped level `j` and all box centres, every box has
a trial (spaced `64^j g` along `e₀`) passing Lemma 13.30's local test, outside probability `η`. -/
def O1WitMenuLocAmpInput (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ →
      ∃ (F : Finset ((Fin p.d → ℚ) × (Fin p.d → ℚ))) (as : Finset ℝ) (β : ℝ) (M₀ : Set (Space p.d)) (c₀ : ℝ),
        0 < c₀ ∧ c₀ < c₁ ∧ (∀ a ∈ as, 0 < a) ∧ 0 < β ∧ (∀ a ∈ as, a < β) ∧
        (∀ y ∈ M₀, 1 / 2 < cubicalRadius y ∧ cubicalRadius y < 3) ∧
        (∀ v ∈ F, HigherDimLFPP.ratPt v.1 ∈ M₀ ∧ HigherDimLFPP.ratPt v.2 ∈ M₀) ∧
        ∀ (m : ℕ) (η : ℝ), 0 < η → ∃ n g : ℕ,
          ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ cen : Fin m → Space p.d,
            i11Law p {h | ¬ ∀ i, ∃ k : Fin n, O1WMLocWit p D E c F as β M₀ c₀
              (cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * g)) • o1wE0 p) ((64 : ℝ) ^ j) h} ≤
              ENNReal.ofReal η

/-- **The local form implies the global form**: almost surely `D` is a length metric with continuous values, and
then every local trial witness is a global one (`o1wm_loc_global`). -/
theorem o1witMenu_amp_of_loc (p : Parameters) (H : O1WitMenuLocAmpInput p) : O1WitMenuAmpInput p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
  obtain ⟨F, as, β, M₀, c₀, hc₀, hc₀₁, has, hβ0, hβ, hM₀, hF, Hamp⟩ :=
    H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁
  refine ⟨F, as, M₀, c₀, hc₀, hc₀₁, has, fun y hy => (hM₀ y hy).2.le.trans (by norm_num), hF,
    fun m η hη => ?_⟩
  obtain ⟨n, g, Hn⟩ := Hamp m η hη
  refine ⟨n, g, fun j hj cen => ?_⟩
  have hF' : ∀ v ∈ F, 1 / 2 < cubicalRadius (HigherDimLFPP.ratPt v.1) ∧
      cubicalRadius (HigherDimLFPP.ratPt v.1) < 3 := fun v hv => hM₀ _ (hF v hv).1
  -- the almost-sure regularity of `D`
  have hlenD : ∀ᵐ h ∂i11Law p, S18LengthMetricInput (D h).toExtMetric :=
    s18_lengthMetric_ae_of_preStrong p hDpre (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  have hBD := I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ) D hD
  set N0 : Set (Distribution p.d) :=
    {h | ¬ (S18LengthMetricInput (D h).toExtMetric ∧ Continuous (D h).toExtMetric.val)} with hN0
  have hN0null : i11Law p N0 = 0 := by
    have hae : ∀ᵐ h ∂i11Law p, S18LengthMetricInput (D h).toExtMetric ∧ Continuous (D h).toExtMetric.val := by
      filter_upwards [hlenD, hBD] with h hl hb
      exact ⟨hl, t18wl_continuous_val_of_mbb (D h) hb⟩
    rw [ae_iff] at hae
    exact hae
  have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hsub : {h | ¬ ∀ i, ∃ k : Fin n, O1WMTrialWit p D E c F as M₀ c₀
      (cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * g)) • o1wE0 p) ((64 : ℝ) ^ j) h} ⊆
      {h | ¬ ∀ i, ∃ k : Fin n, O1WMLocWit p D E c F as β M₀ c₀
        (cen i + ((64 : ℝ) ^ j * (((k : ℕ) : ℝ) * g)) • o1wE0 p) ((64 : ℝ) ^ j) h} ∪ N0 := by
    intro h hh
    by_contra hno
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_not, hN0] at hno hh
    obtain ⟨hloc, hlen, hval⟩ := hno
    apply hh
    intro i
    obtain ⟨k, hk⟩ := hloc i
    exact ⟨k, o1wm_loc_global p hR (i11RawUnit_pos p (fun r hr => (hc r hr).1) _ _ _ hR) hβ0 hβ hF' hlen
      hval hk⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal η + 0 := add_le_add (Hn j hj cen) (le_of_eq hN0null)
    _ = ENNReal.ofReal η := add_zero _

/-- **Lemma 13.30's witnesses in unit finite-menu form, per shift, from the local amplified input.** -/
theorem o1witMenu_holds_loc (p : Parameters) (H : O1WitMenuLocAmpInput p) : O1WitMenuSigAll p :=
  o1witMenu_holds p (o1witMenu_amp_of_loc p H)

end PositiveQMetric

#print axioms PositiveQMetric.o1wm_exit_sub
#print axioms PositiveQMetric.o1wm_buf_place
#print axioms PositiveQMetric.o1wm_loc_global
#print axioms PositiveQMetric.o1witMenu_amp_of_loc
#print axioms PositiveQMetric.o1witMenu_holds_loc
