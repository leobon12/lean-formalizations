import SmallParameterAllDim.F.Assembly.Thm11Lp
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.G.Unif.Main
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing

/-!
# PF-T12Lp: the `Lp` half of F's Theorem 1.2 (PLAN-F, packet PF-T12Lp)

F = `source/first-order-every-dimension-2026-10-26.pdf`, p. 4, Theorem 1.2 (second sentence); §8 (8.3)–(8.5) with the
spatial bound of the continuum Proposition 5.1.

`theorem12_lp_of_inputs` has the statement of the frozen anchor `SmallParameterAllDim.theorem12_lp`
(`SmallParameterAllDim/Frozen/F/Thm12Lp.lean`) byte for byte after `:`, with the two open inputs as hypotheses:
* `hRem : F.RemainderLqStmt 2` — PG-L43's `remainder_Lq` (as in `F/Assembly/Thm11Lp.lean`);
* `h51 : F.Prop51ContinuumStmt 2` — PF-51c's planned `prop51_continuum` (PLAN-F §3, Layer E), verbatim after `hd`.
The general form `theorem12_lp_all` holds for every `d ≥ 2` (with `L/d`).

## Route
With `m = med ρ(0, e₁)` (`ρ = rho E`), PF-NORM gives `E = m⁻¹ ρ` everywhere. With `e = ρ − |x − y| − ξ L`, `t = ξ/γ`:
`(E(x,y) − |x − y|)/γ − L/d = (m⁻¹ − 1)|x − y|/γ + (t m⁻¹ − 1/d) L + (m⁻¹/γ) e`. On `K ⊆ B̄_R`:
* `|m⁻¹ − 1|/γ ≤ 2|C_M| γ^{1/512}` and `|t m⁻¹ − 1/d| ≤ (2|C_M| + 3) γ^{1/512}` (PF-81 at `r = 1/512`, PF-82;
  the real bookkeeping is PF-T11Lp's `coeff_bound`);
* `‖sup_{B̄_R} |e|‖_p ≤ C ξ^{1 + 1/512}` (PF-51c), and `m⁻¹/γ · ξ^{1+1/512} ≤ 2 γ^{1/512}`;
* `‖sup_{B̄_R} |L|‖_p < ∞`. This is NOT in the landed `segPairing_spec` (PLAN-F's PF-SP3 `lemma21` third conjunct,
  still open). It is derived here: for one admissible `E` at a small `ξ`,
  `ξ |L| ≤ ρ + 2R + |e|` and `sup_{B̄_R} ρ ≤ 4ⁿ (2R) · A` with `A = holderGrowth` (PG-U `uniform_scale_moments_all`),
  so the fixed number `‖sup |L|‖_p` is finite as soon as one admissible `E` exists — which is the only case where the
  conclusion has content.
Measurability of the suprema: a.s. continuity of `L` (`segPairing_spec`) and a countable dense subset
(`aemeasurable_iSup₂_pair`). Law transfer by `map_eq_normLGFLaw` and `eLpNorm_map_measure`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

namespace SmallParameterAllDim.F

open HigherDimLQGContinuity

variable {d : ℕ}

/-! ## The named input -/

/-- **PF-51c** `prop51_continuum` (PLAN-F §3, Layer E; `F/Spatial/Prop51.lean`), verbatim after `(hd : 2 ≤ d)`:
the continuum Proposition 5.1 of F in every `d`. Discharge: `prop51_continuum hd` (once its own inputs land). -/
def Prop51ContinuumStmt (d : ℕ) : Prop :=
  ∀ R p : ℝ, 1 ≤ R → 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∫⁻ g, (⨆ (x : Rd d) (_ : x ∈ Metric.closedBall (0 : Rd d) R) (y : Rd d)
          (_ : y ∈ Metric.closedBall (0 : Rd d) R),
        ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|) ^ p ∂(normLGFLaw d) ≤
        ENNReal.ofReal (C * ξ ^ ((1 + 1 / 512) * p))

/-! ## The suprema -/

/-- `sup_{x, y ∈ B̄_R} |L_g(x, y)|`. -/
def supL (R : ℝ) (g : DistRd d) : ℝ≥0∞ :=
  ⨆ (x : Rd d) (_ : x ∈ Metric.closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ Metric.closedBall (0 : Rd d) R),
    ENNReal.ofReal |segLenPairing g x y|

/-- `sup_{x, y ∈ B̄_R} |ρ_g(x, y) − |x − y| − ξ L_g(x, y)|` (the integrand of Proposition 5.1). -/
def supErr (ξ : ℝ) (D : DistRd d → ContMetric d) (R : ℝ) (g : DistRd d) : ℝ≥0∞ :=
  ⨆ (x : Rd d) (_ : x ∈ Metric.closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ Metric.closedBall (0 : Rd d) R),
    ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|

/-- `sup_{x, y ∈ B̄_R} ρ_g(x, y)`. -/
def supRho (D : DistRd d → ContMetric d) (R : ℝ) (g : DistRd d) : ℝ≥0∞ :=
  ⨆ (x : Rd d) (_ : x ∈ Metric.closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ Metric.closedBall (0 : Rd d) R),
    ENNReal.ofReal ((rho D g).1 (x, y))

/-- **Measurability of a double supremum** over `A × A` of a family that is measurable at each pair and a.s.
continuous in the pair: it equals the supremum over a countable dense subset. -/
theorem aemeasurable_iSup₂_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Set (Rd d))
    (F : Ω → Rd d × Rd d → ℝ≥0∞) (hm : ∀ q, Measurable fun ω => F ω q)
    (hc : ∀ᵐ ω ∂μ, Continuous (F ω)) :
    AEMeasurable (fun ω => ⨆ x ∈ A, ⨆ y ∈ A, F ω (x, y)) μ := by
  obtain ⟨T, hTc, hTA, hAT⟩ := TopologicalSpace.exists_countable_dense_subset A
  have hmeasT : Measurable fun ω => ⨆ x ∈ T, ⨆ y ∈ T, F ω (x, y) :=
    Measurable.biSup T hTc fun x _ => Measurable.biSup T hTc fun y _ => hm (x, y)
  refine hmeasT.aemeasurable.congr ?_
  filter_upwards [hc] with ω hω
  refine le_antisymm ?_ ?_
  · calc ⨆ x ∈ T, ⨆ y ∈ T, F ω (x, y) ≤ ⨆ x ∈ T, ⨆ y ∈ A, F ω (x, y) :=
          iSup₂_mono fun x _ => biSup_mono fun y hy => hTA hy
      _ ≤ ⨆ x ∈ A, ⨆ y ∈ A, F ω (x, y) := biSup_mono fun x hx => hTA hx
  · refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    have hsub : T ×ˢ T ⊆ {q : Rd d × Rd d | F ω q ≤ ⨆ x ∈ T, ⨆ y ∈ T, F ω (x, y)} := fun q hq =>
      le_iSup₂_of_le (f := fun x (_ : x ∈ T) => ⨆ y ∈ T, F ω (x, y)) q.1 hq.1
        (le_iSup₂_of_le (f := fun y (_ : y ∈ T) => F ω (q.1, y)) q.2 hq.2 le_rfl)
    have hxy : (x, y) ∈ closure (T ×ˢ T) := by
      rw [closure_prod_eq]; exact ⟨hAT hx, hAT hy⟩
    exact (isClosed_le hω continuous_const).closure_subset_iff.2 hsub hxy

theorem measurable_segLenPairing_apply (x y : Rd d) : Measurable fun g : DistRd d => segLenPairing g x y := by
  unfold segLenPairing
  exact (FaceMedian.measurable_segPairing x y).const_mul _

theorem aemeasurable_supL (hd : 2 ≤ d) (R : ℝ) : AEMeasurable (supL (d := d) R) (normLGFLaw d) := by
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hcont := (segPairing_spec d hd (normLGFLaw d) id hspec.2.1).1
  exact aemeasurable_iSup₂_pair (Metric.closedBall (0 : Rd d) R)
    (fun g q => ENNReal.ofReal |segLenPairing g q.1 q.2|)
    (fun q => ENNReal.measurable_ofReal.comp (measurable_segLenPairing_apply q.1 q.2).abs)
    (hcont.mono fun g hg => ENNReal.continuous_ofReal.comp (continuous_abs.comp hg.1))

theorem aemeasurable_supErr (hd : 2 ≤ d) (ξ : ℝ) {D : DistRd d → ContMetric d} (hD : Measurable D) (R : ℝ) :
    AEMeasurable (supErr ξ D R) (normLGFLaw d) := by
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hcont := (segPairing_spec d hd (normLGFLaw d) id hspec.2.1).1
  exact aemeasurable_iSup₂_pair (Metric.closedBall (0 : Rd d) R)
    (fun g q => ENNReal.ofReal |(rho D g).1 q - ‖q.1 - q.2‖ - ξ * segLenPairing g q.1 q.2|)
    (fun q => ENNReal.measurable_ofReal.comp
      ((((p2_measurable_contMetric_apply (measurable_rho hD) q).sub measurable_const).sub
        ((measurable_segLenPairing_apply q.1 q.2).const_mul ξ)).abs))
    (hcont.mono fun g hg => ENNReal.continuous_ofReal.comp (continuous_abs.comp
      (((rho D g).1.continuous.sub (continuous_fst.sub continuous_snd).norm).sub
        (continuous_const.mul hg.1))))

theorem aemeasurable_supRho {D : DistRd d → ContMetric d} (hD : Measurable D) (R : ℝ) (μ : Measure (DistRd d)) :
    AEMeasurable (supRho D R) μ :=
  aemeasurable_iSup₂_pair (Metric.closedBall (0 : Rd d) R) (fun g q => ENNReal.ofReal ((rho D g).1 q))
    (fun q => ENNReal.measurable_ofReal.comp (p2_measurable_contMetric_apply (measurable_rho hD) q))
    (Eventually.of_forall fun g => ENNReal.continuous_ofReal.comp (rho D g).1.continuous)

/-! ## `Lp` bookkeeping for `ℝ≥0∞`-valued functions -/

/-- From `∫⁻ f^q ≤ ofReal (C a^q)` to `‖f‖_q ≤ max(C, 0)^{1/q} a`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    {q C a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (h : ∫⁻ x, f x ^ q ∂μ ≤ ENNReal.ofReal (C * a ^ q)) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (max C 0 ^ (1 / q) * a) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]
  have h' : ∫⁻ x, f x ^ q ∂μ ≤ ENNReal.ofReal (max C 0 * a ^ q) :=
    h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha _)))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  calc (∫⁻ x, f x ^ q ∂μ) ^ (1 / q) ≤ (ENNReal.ofReal (max C 0 * a ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow h' (by positivity)
    _ = ENNReal.ofReal ((max C 0 * a ^ q) ^ (1 / q)) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC0 (Real.rpow_nonneg ha _)) (by positivity)
    _ = ENNReal.ofReal (max C 0 ^ (1 / q) * a) := by
        rw [Real.mul_rpow hC0 (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
          mul_one_div_cancel hq.ne', Real.rpow_one]

theorem eLpNorm_ofReal_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (a : ℝ) (f : α → ℝ≥0∞)
    (p : ℝ≥0∞) : eLpNorm (fun x => ENNReal.ofReal a * f x) p μ ≤ ENNReal.ofReal a * eLpNorm f p μ := by
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := μ) (f := fun x => ENNReal.ofReal a * f x)
    (g := f) (c := a.toNNReal) (Eventually.of_forall fun x => by simp only [enorm_eq_self]; rfl) p
  rw [ENNReal.smul_def, smul_eq_mul] at h
  exact h

theorem eLpNorm_const_le_prob {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (c : ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) : eLpNorm (fun _ : α => c) p μ = c := by
  rw [eLpNorm_const' c hp0 hp, measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self]

/-! ## Deterministic bound of `ρ` on a ball by the Hölder growth -/

theorem four_pow_mul_inv_two_pow (n : ℕ) : (4 : ℝ≥0∞) ^ n * (2 : ℝ≥0∞)⁻¹ ^ (2 * n) = 1 := by
  rw [pow_mul, ← mul_pow]
  have : (4 : ℝ≥0∞) * (2⁻¹) ^ 2 = 1 := by
    rw [← ENNReal.inv_pow, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp)
  rw [this, one_pow]

/-- On `B̄_R`, `R ≤ 2^{n+2}`, `1 ≤ R`: `ρ(x, y) ≤ 4ⁿ (2R) · holderGrowth β ρ` for `0 < β ≤ 1`. -/
theorem ofReal_le_holderGrowth (ρ : ContMetric d) {R β : ℝ} {n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ 2 ^ (n + 2))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {x y : Rd d} (hx : x ∈ Metric.closedBall (0 : Rd d) R)
    (hy : y ∈ Metric.closedBall (0 : Rd d) R) :
    ENNReal.ofReal (ρ.1 (x, y)) ≤ ENNReal.ofReal (4 ^ n * (2 * R)) * G.holderGrowth β ρ := by
  by_cases hxy : x = y
  · subst hxy
    rw [ρ.2.self_eq_zero x, ENNReal.ofReal_zero]
    exact bot_le
  have hsub : Metric.closedBall (0 : Rd d) R ⊆ Metric.closedBall (0 : Rd d) (2 ^ (n + 2)) :=
    Metric.closedBall_subset_closedBall hRn
  have hH := ofReal_div_le_holderConstRd ρ.1 (hsub hx) (hsub hy) hxy (β := β)
  have hG : holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β ≤ (4 : ℝ≥0∞) ^ n * G.holderGrowth β ρ := by
    have h1 : (2 : ℝ≥0∞)⁻¹ ^ (2 * n) * holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β ≤
        G.holderGrowth β ρ :=
      le_max_of_le_right (le_iSup (fun k : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (2 * k) *
        holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (k + 2))) β) n)
    calc holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β
        = (4 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞)⁻¹ ^ (2 * n) *
            holderConstRd ρ.1 (Metric.closedBall 0 (2 ^ (n + 2))) β) := by
          rw [← mul_assoc, four_pow_mul_inv_two_pow, one_mul]
      _ ≤ (4 : ℝ≥0∞) ^ n * G.holderGrowth β ρ := by gcongr
  have hnorm : ‖x - y‖ ≤ 2 * R := by
    have := norm_sub_le x y
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    linarith
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hpow : ‖x - y‖ ^ β ≤ 2 * R := by
    calc ‖x - y‖ ^ β ≤ (2 * R) ^ β := Real.rpow_le_rpow hpos.le hnorm hβ0.le
      _ ≤ (2 * R) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
      _ = 2 * R := Real.rpow_one _
  have hpowpos : 0 < ‖x - y‖ ^ β := Real.rpow_pos_of_pos hpos β
  have e : ρ.1 (x, y) = ρ.1 (x, y) / ‖x - y‖ ^ β * ‖x - y‖ ^ β := by field_simp
  have hρ0 : 0 ≤ ρ.1 (x, y) := ContMetric.nonneg ρ x y
  calc ENNReal.ofReal (ρ.1 (x, y)) = ENNReal.ofReal (ρ.1 (x, y) / ‖x - y‖ ^ β) * ENNReal.ofReal (‖x - y‖ ^ β) := by
        rw [← ENNReal.ofReal_mul (div_nonneg hρ0 hpowpos.le), ← e]
    _ ≤ ((4 : ℝ≥0∞) ^ n * G.holderGrowth β ρ) * ENNReal.ofReal (2 * R) := by
        gcongr
        exact hH.trans hG
    _ = ENNReal.ofReal (4 ^ n * (2 * R)) * G.holderGrowth β ρ := by
        rw [show ENNReal.ofReal (4 ^ n * (2 * R)) = (4 : ℝ≥0∞) ^ n * ENNReal.ofReal (2 * R) by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]
        ring

theorem le_iSup_ball_pair {R : ℝ} (f : Rd d → Rd d → ℝ≥0∞) {x y : Rd d}
    (hx : x ∈ Metric.closedBall (0 : Rd d) R) (hy : y ∈ Metric.closedBall (0 : Rd d) R) :
    f x y ≤ ⨆ (x : Rd d) (_ : x ∈ Metric.closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ Metric.closedBall (0 : Rd d) R), f x y :=
  le_iSup₂_of_le (f := fun x (_ : x ∈ Metric.closedBall (0 : Rd d) R) =>
    ⨆ (y : Rd d) (_ : y ∈ Metric.closedBall (0 : Rd d) R), f x y) x hx
    (le_iSup₂_of_le (f := fun y (_ : y ∈ Metric.closedBall (0 : Rd d) R) => f x y) y hy le_rfl)

theorem norm_sub_le_two_mul {R : ℝ} {x y : Rd d} (hx : x ∈ Metric.closedBall (0 : Rd d) R)
    (hy : y ∈ Metric.closedBall (0 : Rd d) R) : ‖x - y‖ ≤ 2 * R := by
  have := norm_sub_le x y
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  linarith

/-! ## All moments of `sup_{B̄_R} |L|` -/

/-- **`‖sup_{B̄_R} |L|‖_q < ∞`, given one admissible metric at a small parameter** (from Proposition 5.1 and PG-U's
Hölder-growth moments): `ξ |L| ≤ ρ + 2R + |ρ − |x − y| − ξ L|` and `sup_{B̄_R} ρ ≤ 4ⁿ (2R) · holderGrowth`. -/
theorem eLpNorm_supL_lt_top (hd : 2 ≤ d) (h51 : Prop51ContinuumStmt d) {R : ℝ} (hR : 1 ≤ R) {n : ℕ}
    (hRn : R ≤ 2 ^ (n + 2)) {q : ℝ} (hq : 1 ≤ q) : ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₀,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      eLpNorm (supL (d := d) R) (ENNReal.ofReal q) (normLGFLaw d) < ∞ := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  obtain ⟨ξ₃, C₃, hξ₃, h3⟩ := h51 R q hR hq
  obtain ⟨ξp, CA, hξp, hA⟩ := G.uniform_scale_moments_all hd q hq
  refine ⟨min ξ₃ ξp, lt_min hξ₃ hξp, fun ξ hξ D hD => ?_⟩
  obtain ⟨hξ0, hξ1⟩ := hξ
  have hq0 : (0 : ℝ) < q := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hβ0 : 0 < G.unifBeta d := G.unifBeta_pos hd
  have hβ1 : G.unifBeta d ≤ 1 := (G.unifBeta_lt_one hd).le
  have hDm : Measurable D := hD.measurable
  have hpt : ∀ g, supL R g ≤
      ENNReal.ofReal ξ⁻¹ * (supRho D R g + ENNReal.ofReal (2 * R) + supErr ξ D R g) := by
    intro g
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    have hρ0 : 0 ≤ (rho D g).1 (x, y) := ContMetric.nonneg _ x y
    have hnorm : ‖x - y‖ ≤ 2 * R := norm_sub_le_two_mul hx hy
    have hreal : |segLenPairing g x y| ≤ ξ⁻¹ * ((rho D g).1 (x, y) + 2 * R +
        |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|) := by
      rw [le_inv_mul_iff₀ hξ0]
      have e : ξ * |segLenPairing g x y| = |ξ * segLenPairing g x y| := by
        rw [abs_mul, abs_of_pos hξ0]
      rw [e]
      have hn0 : 0 ≤ ‖x - y‖ := norm_nonneg _
      cases abs_cases (ξ * segLenPairing g x y) <;>
        cases abs_cases ((rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) <;> linarith
    have h1 : ENNReal.ofReal ((rho D g).1 (x, y)) ≤ supRho D R g :=
      le_iSup_ball_pair (fun x y => ENNReal.ofReal ((rho D g).1 (x, y))) hx hy
    have h2 : ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| ≤ supErr ξ D R g :=
      le_iSup_ball_pair (fun x y => ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|)
        hx hy
    calc ENNReal.ofReal |segLenPairing g x y|
        ≤ ENNReal.ofReal (ξ⁻¹ * ((rho D g).1 (x, y) + 2 * R +
            |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ξ⁻¹ * (ENNReal.ofReal ((rho D g).1 (x, y)) + ENNReal.ofReal (2 * R) +
            ENNReal.ofReal |(rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hξ0.le), ENNReal.ofReal_add (by linarith) (abs_nonneg _),
            ENNReal.ofReal_add hρ0 (by linarith)]
      _ ≤ ENNReal.ofReal ξ⁻¹ * (supRho D R g + ENNReal.ofReal (2 * R) + supErr ξ D R g) := by
          gcongr
  have hρpt : ∀ g, supRho D R g ≤ ENNReal.ofReal (4 ^ n * (2 * R)) * G.holderGrowth (G.unifBeta d) (rho D g) :=
    fun g => iSup₂_le fun x hx => iSup₂_le fun y hy =>
      ofReal_le_holderGrowth (rho D g) hR hRn hβ0 hβ1 hx hy
  have hAe : eLpNorm (fun g => G.holderGrowth (G.unifBeta d) (rho D g)) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (max CA 0 ^ (1 / q) * 1) := by
    refine eLpNorm_le_of_lintegral_rpow_le hq0 zero_le_one ?_
    rw [Real.one_rpow, mul_one]
    exact (hA ξ ⟨hξ0, hξ1.trans (min_le_right _ _)⟩ D hD).1
  have hEe : eLpNorm (supErr ξ D R) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (max C₃ 0 ^ (1 / q) * ξ ^ (1 + 1 / 512 : ℝ)) := by
    refine eLpNorm_le_of_lintegral_rpow_le hq0 (Real.rpow_nonneg hξ0.le _) ?_
    rw [← Real.rpow_mul hξ0.le]
    exact h3 ξ ⟨hξ0, hξ1.trans (min_le_left _ _)⟩ D hD
  have hρe : eLpNorm (supRho D R) (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (4 ^ n * (2 * R)) * ENNReal.ofReal (max CA 0 ^ (1 / q) * 1) := by
    calc eLpNorm (supRho D R) (ENNReal.ofReal q) (normLGFLaw d)
        ≤ eLpNorm (fun g => ENNReal.ofReal (4 ^ n * (2 * R)) * G.holderGrowth (G.unifBeta d) (rho D g))
            (ENNReal.ofReal q) (normLGFLaw d) :=
          eLpNorm_mono_enorm fun g => by simp only [enorm_eq_self]; exact hρpt g
      _ ≤ ENNReal.ofReal (4 ^ n * (2 * R)) *
            eLpNorm (fun g => G.holderGrowth (G.unifBeta d) (rho D g)) (ENNReal.ofReal q) (normLGFLaw d) :=
          eLpNorm_ofReal_mul_le _ _ _
      _ ≤ _ := by gcongr
  have hmS : AEMeasurable (supRho D R) (normLGFLaw d) := aemeasurable_supRho hDm R _
  have hmE : AEMeasurable (supErr ξ D R) (normLGFLaw d) := aemeasurable_supErr hd ξ hDm R
  have hsum : eLpNorm (fun g => supRho D R g + ENNReal.ofReal (2 * R) + supErr ξ D R g)
      (ENNReal.ofReal q) (normLGFLaw d) ≤
      ENNReal.ofReal (4 ^ n * (2 * R)) * ENNReal.ofReal (max CA 0 ^ (1 / q) * 1) + ENNReal.ofReal (2 * R) +
        ENNReal.ofReal (max C₃ 0 ^ (1 / q) * ξ ^ (1 + 1 / 512 : ℝ)) := by
    calc eLpNorm (fun g => supRho D R g + ENNReal.ofReal (2 * R) + supErr ξ D R g) (ENNReal.ofReal q)
          (normLGFLaw d)
        ≤ eLpNorm (fun g => supRho D R g + ENNReal.ofReal (2 * R)) (ENNReal.ofReal q) (normLGFLaw d) +
            eLpNorm (supErr ξ D R) (ENNReal.ofReal q) (normLGFLaw d) :=
          eLpNorm_add_le (f := fun g => supRho D R g + ENNReal.ofReal (2 * R)) (g := supErr ξ D R)
            (hmS.add aemeasurable_const).aestronglyMeasurable hmE.aestronglyMeasurable hp1
      _ ≤ (eLpNorm (supRho D R) (ENNReal.ofReal q) (normLGFLaw d) +
            eLpNorm (fun _ : DistRd d => ENNReal.ofReal (2 * R)) (ENNReal.ofReal q) (normLGFLaw d)) +
            eLpNorm (supErr ξ D R) (ENNReal.ofReal q) (normLGFLaw d) := by
          gcongr
          exact eLpNorm_add_le (f := supRho D R) (g := fun _ => ENNReal.ofReal (2 * R))
            hmS.aestronglyMeasurable aestronglyMeasurable_const hp1
      _ ≤ _ := by
          rw [eLpNorm_const_le_prob _ hp0 ENNReal.ofReal_ne_top]
          gcongr
  calc eLpNorm (supL R) (ENNReal.ofReal q) (normLGFLaw d)
      ≤ eLpNorm (fun g => ENNReal.ofReal ξ⁻¹ * (supRho D R g + ENNReal.ofReal (2 * R) + supErr ξ D R g))
          (ENNReal.ofReal q) (normLGFLaw d) :=
        eLpNorm_mono_enorm fun g => by simp only [enorm_eq_self]; exact hpt g
    _ ≤ ENNReal.ofReal ξ⁻¹ * eLpNorm (fun g => supRho D R g + ENNReal.ofReal (2 * R) + supErr ξ D R g)
          (ENNReal.ofReal q) (normLGFLaw d) := eLpNorm_ofReal_mul_le _ _ _
    _ ≤ ENNReal.ofReal ξ⁻¹ * (ENNReal.ofReal (4 ^ n * (2 * R)) * ENNReal.ofReal (max CA 0 ^ (1 / q) * 1) +
          ENNReal.ofReal (2 * R) + ENNReal.ofReal (max C₃ 0 ^ (1 / q) * ξ ^ (1 + 1 / 512 : ℝ))) := by
        gcongr
    _ < ∞ := by simp [lt_top_iff_ne_top, ENNReal.mul_eq_top]

/-- The last real step of `thm12_core`. -/
theorem final_real_bound {R KL C' b c X Y g : ℝ} (h2R : 1 ≤ 2 * R) (hbK : 0 ≤ |b| * KL)
    (hcb : |b| * KL + |c| ≤ Y * g) (hX : X ≤ 2 * C' * g) :
    2 * R * |c| + |b| * KL + X ≤ (2 * R * Y + 2 * C') * g := by
  have h1 : 2 * R * |c| + |b| * KL ≤ 2 * R * (|b| * KL + |c|) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2R) hbK]
  have h2 : 2 * R * (|b| * KL + |c|) ≤ 2 * R * (Y * g) := mul_le_mul_of_nonneg_left hcb (by linarith)
  have e : (2 * R * Y + 2 * C') * g = 2 * R * (Y * g) + 2 * C' * g := by ring
  rw [e]
  linarith

/-! ## The core bound under `normLGFLaw d` -/

/-- **PF-T12Lp core, every `d ≥ 2`, under `normLGFLaw d`.** Given PG-L43's `remainder_Lq` and PF-51c's continuum
Proposition 5.1: for every compact `K ⊂ ℝ^d` and finite `p ≥ 1` there are `C`, `γ₀ > 0` such that for `0 < γ ≤ γ₀`,
`IsParam d γ ξ` and every strong `E` at `(ξ, d/γ + γ/2)` with `med E(0, e₁) = 1`, the supremum over `K × K` of
`|(E(x, y) − |x − y|)/γ − L(x, y)/d|` is a.e.-measurable with `Lp` norm at most `C γ^{1/512}`. -/
theorem thm12_core (hd : 2 ≤ d) (hRem : RemainderLqStmt d) (h51 : Prop51ContinuumStmt d)
    (K : Set (Rd d)) (hK : IsCompact K) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, SmallParameterAllDim.IsParam d γ ξ →
    ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E →
      SmallParameterAllDim.IsLowerMedianOne d E →
      AEMeasurable (fun g => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d‖ₑ) (normLGFLaw d) ∧
      eLpNorm (fun g => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d‖ₑ) p (normLGFLaw d) ≤
        ENNReal.ofReal (C * γ ^ (1 / 512 : ℝ)) := by
  have hGood : EuclidGoodEventStmt d := G.euclid_good_event hd
  have hMom : MaxDevMomentUniformStmt d := G.maxDev_moment_uniform hd
  have hspec := normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hcontL := (segPairing_spec d hd (normLGFLaw d) id hspec.2.1).1
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; simpa using this
  have hq0 : 0 < p.toReal := by linarith
  have hpq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp1; exact absurd hp1 (by norm_num)
  -- the radius `R = 2^{n+2}` with `K ⊆ B̄_R`
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  set n : ℕ := ⌈r₀⌉₊ with hn
  set R : ℝ := 2 ^ (n + 2) with hRdef
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hKR : K ⊆ Metric.closedBall (0 : Rd d) R := by
    refine hr₀.trans (Metric.closedBall_subset_closedBall ?_)
    calc r₀ ≤ n := Nat.le_ceil r₀
      _ ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ R := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨ξ₃, C₃, hξ₃, h3⟩ := h51 R p.toReal hR1 hq1
  obtain ⟨ξ₄, CM, hξ₄, hM⟩ := median_expansion hd hGood hMom hRem (1 / 512) (by norm_num) (by norm_num)
  obtain ⟨ξ₅, hξ₅, hL⟩ := eLpNorm_supL_lt_top hd h51 hR1 (le_refl R) hq1
  set KL : ℝ := (eLpNorm (supL (d := d) R) p (normLGFLaw d)).toReal with hKL
  have hKL0 : 0 ≤ KL := ENNReal.toReal_nonneg
  set A : ℝ := |CM| with hAdef
  have hA0 : 0 ≤ A := abs_nonneg _
  set C' : ℝ := max C₃ 0 ^ (1 / p.toReal) with hC'
  have hC'0 : 0 ≤ C' := Real.rpow_nonneg (le_max_right _ _) _
  refine ⟨2 * R * ((2 * A + 3) * KL + 2 * A) + 2 * C',
    min (min ξ₃ ξ₄) (min ξ₅ (min (1 / 2) (1 / (2 * (A + 1))))),
    lt_min (lt_min hξ₃ hξ₄) (lt_min hξ₅ (lt_min (by norm_num) (by positivity))), ?_⟩
  intro γ hγ ξ hPar E hE hN
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hγ3 : γ ≤ ξ₃ := hγ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ4 : γ ≤ ξ₄ := hγ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ5 : γ ≤ ξ₅ := hγ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγh : γ ≤ 1 / 2 :=
    hγ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγc : γ ≤ 1 / (2 * (A + 1)) :=
    hγ1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hξ0 : 0 < ξ := hPar.1
  have hξγ : ξ ≤ γ := xi_le_gamma_of_isParam hd hγ0 hγh hPar
  have hγ1' : γ ≤ 1 := by linarith
  have hξ1 : ξ ≤ 1 := by linarith
  have hE' : IsStrongExpMetric d ξ (distExp d ξ) E := by rw [hPar.2]; exact hE
  have hEm : Measurable E := hE.measurable
  -- the median of `ρ(0, e₁)` (PF-81 at `r = 1/512`)
  set m : ℝ := LQGMetric.lowerMedian (normLGFLaw d) (fun g => (rho E g).1 (0, e₁ d)) with hmdef
  have hr0 : (0 : ℝ) < 1 / 512 := by norm_num
  have hmb : |m - 1| ≤ CM * ξ ^ (1 + 1 / 512 : ℝ) := hM ξ ⟨hξ0, hξγ.trans hγ4⟩ E hE'
  have hξr1 : ξ ^ (1 / 512 : ℝ) ≤ 1 := Real.rpow_le_one hξ0.le hξ1 hr0.le
  have hξr0 : 0 ≤ ξ ^ (1 / 512 : ℝ) := Real.rpow_nonneg hξ0.le _
  have hmA : |m - 1| ≤ A * ξ * ξ ^ (1 / 512 : ℝ) := by
    calc |m - 1| ≤ CM * ξ ^ (1 + 1 / 512 : ℝ) := hmb
      _ ≤ A * ξ ^ (1 + 1 / 512 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hξ0.le _)
      _ = A * ξ * ξ ^ (1 / 512 : ℝ) := by rw [Real.rpow_add hξ0, Real.rpow_one]; ring
  have hhalf : |m - 1| ≤ 1 / 2 := by
    have h1 : A * ξ * ξ ^ (1 / 512 : ℝ) ≤ A * γ := by
      have : ξ * ξ ^ (1 / 512 : ℝ) ≤ γ := by nlinarith
      nlinarith
    have h2 : A * γ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hγc
      nlinarith
    linarith
  have hm2 : 1 / 2 ≤ m := by linarith [(abs_le.1 hhalf).1]
  have hm0 : 0 < m := by linarith
  have hmi0 : 0 < m⁻¹ := inv_pos.2 hm0
  have hmi2 : m⁻¹ ≤ 2 := by rw [inv_le_comm₀ hm0 (by norm_num)]; linarith
  -- `E = m⁻¹ ρ` everywhere (PF-NORM)
  have hEv : ∀ g x y, (E g).1 (x, y) = m⁻¹ * (rho E g).1 (x, y) := by
    intro g x y
    have h := rho_eq_smul_of_median (normLGFLaw d) (fun F : C(Rd d × Rd d, ℝ) => F (0, e₁ d))
      (fun c _ F => by simp only [ContinuousMap.smul_apply, smul_eq_mul]) hN g
    have h' := congrArg (fun F : C(Rd d × Rd d, ℝ) => F (x, y)) h
    simpa only [ContinuousMap.smul_apply, smul_eq_mul] using h'
  -- the moment of `sup |L|` is finite (one admissible metric exists: `E`)
  have hLfin : eLpNorm (supL (d := d) R) p (normLGFLaw d) < ∞ := by
    rw [← hpq]; exact hL ξ ⟨hξ0, hξγ.trans hγ5⟩ E hE'
  have hLeq : eLpNorm (supL (d := d) R) p (normLGFLaw d) = ENNReal.ofReal KL :=
    (ENNReal.ofReal_toReal hLfin.ne).symm
  -- Proposition 5.1
  have hErr : eLpNorm (supErr ξ E R) p (normLGFLaw d) ≤ ENNReal.ofReal (C' * ξ ^ (1 + 1 / 512 : ℝ)) := by
    rw [← hpq]
    refine eLpNorm_le_of_lintegral_rpow_le hq0 (Real.rpow_nonneg hξ0.le _) ?_
    rw [← Real.rpow_mul hξ0.le]
    exact h3 ξ ⟨hξ0, hξγ.trans hγ3⟩ E hE'
  -- the coefficients
  set b : ℝ := ξ / γ * m⁻¹ - 1 / (d : ℝ) with hb
  set c : ℝ := (1 - m) * m⁻¹ / γ with hc
  -- the pointwise bound
  have hpt : ∀ g, (⨆ x ∈ K, ⨆ y ∈ K, ‖((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d‖ₑ) ≤
      ENNReal.ofReal (2 * R * |c|) + ENNReal.ofReal |b| * supL R g +
        ENNReal.ofReal (m⁻¹ / γ) * supErr ξ E R g := by
    intro g
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    have hxR := hKR hx
    have hyR := hKR hy
    have hnorm : ‖x - y‖ ≤ 2 * R := norm_sub_le_two_mul hxR hyR
    have hid : ((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d =
        c * ‖x - y‖ + b * segLenPairing g x y +
          m⁻¹ / γ * ((rho E g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) := by
      rw [hEv, dist_eq_norm, hb, hc]
      have hγ0' : γ ≠ 0 := hγ0.ne'
      have hm0' : m ≠ 0 := hm0.ne'
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hcoef : 0 < m⁻¹ / γ := div_pos hmi0 hγ0
    have hreal : |((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d| ≤
        2 * R * |c| + |b| * |segLenPairing g x y| +
          m⁻¹ / γ * |(rho E g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| := by
      rw [hid]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_pos hcoef]
      have : |c| * ‖x - y‖ ≤ 2 * R * |c| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)
      linarith
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d|
        ≤ ENNReal.ofReal (2 * R * |c| + |b| * |segLenPairing g x y| +
            m⁻¹ / γ * |(rho E g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (2 * R * |c|) + ENNReal.ofReal |b| * ENNReal.ofReal |segLenPairing g x y| +
            ENNReal.ofReal (m⁻¹ / γ) *
              ENNReal.ofReal |(rho E g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y| := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hcoef.le]
      _ ≤ ENNReal.ofReal (2 * R * |c|) + ENNReal.ofReal |b| * supL R g +
            ENNReal.ofReal (m⁻¹ / γ) * supErr ξ E R g := by
          gcongr
          · exact le_iSup_ball_pair (fun x y => ENNReal.ofReal |segLenPairing g x y|) hxR hyR
          · exact le_iSup_ball_pair
              (fun x y => ENNReal.ofReal |(rho E g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y|) hxR hyR
  -- measurability
  have hmF : AEMeasurable (fun g => ⨆ x ∈ K, ⨆ y ∈ K,
      ‖((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d‖ₑ) (normLGFLaw d) :=
    aemeasurable_iSup₂_pair K
      (fun g q => ‖((E g).1 q - dist q.1 q.2) / γ - segLenPairing g q.1 q.2 / d‖ₑ)
      (fun q => ((((p2_measurable_contMetric_apply hEm q).sub measurable_const).div_const γ).sub
        ((measurable_segLenPairing_apply q.1 q.2).div_const _)).enorm)
      (hcontL.mono fun g hg => ((((E g).1.continuous.sub (continuous_fst.dist continuous_snd)).div_const γ).sub
        (hg.1.div_const _)).enorm)
  refine ⟨hmF, ?_⟩
  have hmL : AEMeasurable (supL (d := d) R) (normLGFLaw d) := aemeasurable_supL hd R
  have hmE : AEMeasurable (supErr ξ E R) (normLGFLaw d) := aemeasurable_supErr hd ξ hEm R
  -- the real bookkeeping
  have hcb := coeff_bound (z := 0) hξ0 hξγ hγ1' hm2 hA0 hmA (by linarith : (1 : ℝ) ≤ d)
    (xi_div_gamma_rate_explicit hd hγ0 hγh hPar) hr0 (by norm_num) le_rfl hKL0
  simp only [zero_mul, mul_zero, zero_add] at hcb
  have hγr0 : 0 ≤ γ ^ (1 / 512 : ℝ) := Real.rpow_nonneg hγ0.le _
  have hξγr : ξ ^ (1 / 512 : ℝ) ≤ γ ^ (1 / 512 : ℝ) := Real.rpow_le_rpow hξ0.le hξγ hr0.le
  have hthird : m⁻¹ / γ * (C' * ξ ^ (1 + 1 / 512 : ℝ)) ≤ 2 * C' * γ ^ (1 / 512 : ℝ) := by
    have e : m⁻¹ / γ * (C' * ξ ^ (1 + 1 / 512 : ℝ)) = m⁻¹ * (ξ / γ) * (C' * ξ ^ (1 / 512 : ℝ)) := by
      rw [Real.rpow_add hξ0, Real.rpow_one]; field_simp
    rw [e]
    have ht1 : ξ / γ ≤ 1 := (div_le_one hγ0).2 hξγ
    have ht0 : 0 ≤ ξ / γ := div_nonneg hξ0.le hγ0.le
    have h1 : m⁻¹ * (ξ / γ) ≤ 2 := by nlinarith
    have h2 : C' * ξ ^ (1 / 512 : ℝ) ≤ C' * γ ^ (1 / 512 : ℝ) := mul_le_mul_of_nonneg_left hξγr hC'0
    have h3' : 0 ≤ C' * ξ ^ (1 / 512 : ℝ) := mul_nonneg hC'0 hξr0
    calc m⁻¹ * (ξ / γ) * (C' * ξ ^ (1 / 512 : ℝ)) ≤ 2 * (C' * ξ ^ (1 / 512 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 h3'
      _ ≤ 2 * (C' * γ ^ (1 / 512 : ℝ)) := by linarith
      _ = 2 * C' * γ ^ (1 / 512 : ℝ) := by ring
  have hfinal : 2 * R * |c| + |b| * KL + m⁻¹ / γ * (C' * ξ ^ (1 + 1 / 512 : ℝ)) ≤
      (2 * R * ((2 * A + 3) * KL + 2 * A) + 2 * C') * γ ^ (1 / 512 : ℝ) := by
    have hcb' : |b| * KL + |c| ≤ ((2 * A + 3) * KL + 2 * A) * γ ^ (1 / 512 : ℝ) := by
      rw [hb, hc]; exact hcb
    exact final_real_bound (by linarith) (mul_nonneg (abs_nonneg _) hKL0) hcb' hthird
  calc eLpNorm (fun g => ⨆ x ∈ K, ⨆ y ∈ K,
        ‖((E g).1 (x, y) - dist x y) / γ - segLenPairing g x y / d‖ₑ) p (normLGFLaw d)
      ≤ eLpNorm (fun g => ENNReal.ofReal (2 * R * |c|) + ENNReal.ofReal |b| * supL R g +
          ENNReal.ofReal (m⁻¹ / γ) * supErr ξ E R g) p (normLGFLaw d) :=
        eLpNorm_mono_enorm fun g => by simp only [enorm_eq_self]; exact hpt g
    _ ≤ eLpNorm (fun g => ENNReal.ofReal (2 * R * |c|) + ENNReal.ofReal |b| * supL R g) p (normLGFLaw d) +
          eLpNorm (fun g => ENNReal.ofReal (m⁻¹ / γ) * supErr ξ E R g) p (normLGFLaw d) :=
        eLpNorm_add_le (f := fun g => ENNReal.ofReal (2 * R * |c|) + ENNReal.ofReal |b| * supL R g)
          (g := fun g => ENNReal.ofReal (m⁻¹ / γ) * supErr ξ E R g)
          (aemeasurable_const.add (hmL.const_mul _)).aestronglyMeasurable
          (hmE.const_mul _).aestronglyMeasurable hp1
    _ ≤ (eLpNorm (fun _ : DistRd d => ENNReal.ofReal (2 * R * |c|)) p (normLGFLaw d) +
          eLpNorm (fun g => ENNReal.ofReal |b| * supL R g) p (normLGFLaw d)) +
          ENNReal.ofReal (m⁻¹ / γ) * eLpNorm (supErr ξ E R) p (normLGFLaw d) := by
        gcongr
        · exact eLpNorm_add_le (f := fun _ => ENNReal.ofReal (2 * R * |c|))
            (g := fun g => ENNReal.ofReal |b| * supL R g) aestronglyMeasurable_const
            (hmL.const_mul _).aestronglyMeasurable hp1
        · exact eLpNorm_ofReal_mul_le _ _ _
    _ ≤ (ENNReal.ofReal (2 * R * |c|) + ENNReal.ofReal |b| * ENNReal.ofReal KL) +
          ENNReal.ofReal (m⁻¹ / γ) * ENNReal.ofReal (C' * ξ ^ (1 + 1 / 512 : ℝ)) := by
        rw [eLpNorm_const_le_prob _ hp0 hp, ← hLeq]
        gcongr
        exact eLpNorm_ofReal_mul_le _ _ _
    _ = ENNReal.ofReal (2 * R * |c| + |b| * KL + m⁻¹ / γ * (C' * ξ ^ (1 + 1 / 512 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (div_pos hmi0 hγ0).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((2 * R * ((2 * A + 3) * KL + 2 * A) + 2 * C') * γ ^ (1 / 512 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hfinal

/-! ## Law transfer -/

/-- **PF-T12Lp, every `d ≥ 2`, on every pinned LGF** (law transfer of `thm12_core`). -/
theorem theorem12_lp_all (hd : 2 ≤ d) (hRem : RemainderLqStmt d) (h51 : Prop51ContinuumStmt d)
    (K : Set (Rd d)) (hK : IsCompact K) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀, ∀ ξ : ℝ, SmallParameterAllDim.IsParam d γ ξ →
    ∀ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) E →
      SmallParameterAllDim.IsLowerMedianOne d E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        AEMeasurable (fun ω => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E (h ω)).1 (x, y) - dist x y) / γ - segLenPairing (h ω) x y / d‖ₑ) P ∧
        eLpNorm (fun ω => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E (h ω)).1 (x, y) - dist x y) / γ - segLenPairing (h ω) x y / d‖ₑ) p P ≤
          ENNReal.ofReal (C * γ ^ (1 / 512 : ℝ)) := by
  obtain ⟨C, γ₀, hγ₀, hcore⟩ := thm12_core hd hRem h51 K hK p hp1 hp
  refine ⟨C, γ₀, hγ₀, fun γ hγ ξ hP E hE hN Ω _ P _ h hh => ?_⟩
  obtain ⟨hm, hb⟩ := hcore γ hγ ξ hP E hE hN
  have hmap := map_eq_normLGFLaw hd P hh
  have hhm : AEMeasurable h P := hh.1.measurable.aemeasurable
  rw [← hmap] at hm hb
  exact ⟨hm.comp_aemeasurable hhm, (eLpNorm_map_measure hm.aestronglyMeasurable hhm).symm.trans_le hb⟩

end SmallParameterAllDim.F

namespace SmallParameterAllDim

/-- **F Theorem 1.2 in `Lp`, given PG-L43 and PF-51c** (PF-T12Lp). The statement after `:` is that of the frozen anchor
`SmallParameterAllDim.theorem12_lp` (`SmallParameterAllDim/Frozen/F/Thm12Lp.lean`), byte for byte; the extra inputs
are PG-L43's `remainder_Lq` (`F.RemainderLqStmt 2`) and PF-51c's continuum Proposition 5.1 (`F.Prop51ContinuumStmt 2`).
The same bound holds in every `d ≥ 2` (`F.theorem12_lp_all`). -/
theorem theorem12_lp_of_inputs (hRem : F.RemainderLqStmt 2) (h51 : F.Prop51ContinuumStmt 2) :
    ∀ K : Set (Rd 2), IsCompact K → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioc (0 : ℝ) γ₀,
      ∀ ξ : ℝ, IsParam 2 γ ξ →
      ∀ E : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (((2 : ℕ) : ℝ) / γ + γ / 2) E → IsLowerMedianOne 2 E →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd 2), IsNormalizedLGF h P →
        AEMeasurable (fun ω => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E (h ω)).1 (x, y) - dist x y) / γ - segLenPairing (h ω) x y / 2‖ₑ) P ∧
        eLpNorm (fun ω => ⨆ x ∈ K, ⨆ y ∈ K,
          ‖((E (h ω)).1 (x, y) - dist x y) / γ - segLenPairing (h ω) x y / 2‖ₑ) p P ≤
          ENNReal.ofReal (C * γ ^ (1 / 512 : ℝ)) := by
  intro K hK p hp1 hp
  exact F.theorem12_lp_all (le_refl 2) hRem h51 K hK p hp1 hp

end SmallParameterAllDim
