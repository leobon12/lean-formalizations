import SmallParameterAllDim.F.Param.Slab
import SmallParameterAllDim.F.Param.BorelCantelli
import SmallParameterAllDim.F.Lp.Prop31
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.G.Remainder.GoodEvent

/-!
# F Proposition 7.1 at the unit pair (packet PF-71 of `planning/PLAN-F.md`)

F = `source/first-order-every-dimension-2026-10-26.pdf`, §7 (pp. 17–19), Proposition 7.1: for every `d ≥ 2`, on a
small parameter window `(0, ξ₀)` carrying Proposition 3.7 (`Prop37ShapeSmall d ξ₀`) and the continuous version `X`
(`PosVersionStmtSmall d ξ₀ X`), almost surely

  `X_ξ(0, e₁) = 1 + ξ H(0, e₁) + O(ξ^{1+β})`  as `ξ ↓ 0` through all real `ξ`, for every `β < 1/16`

(PLAN-F asks for `β < 1/24`; `prop71_pathwise` is that statement, derived from the stronger `prop71_pathwise_sixteenth`).

Route (PLAN-F §3, PF-71): the slab bound `slab_bound_mono` (PF-SLAB) with the evaluation functional
`N = evalN (0, e₁)` at radius `R = 1`, base values from `prop31_unit` (PF-31, rate `ξ^{1+1/8}`, used at `θ = 1/16`),
increments from PF-INC, sup moments of `L` from PF-SP3; then Borel–Cantelli on dyadic slabs (`ae_isBigO_of_slab`,
PF-BC), and the identities `‖0 − e₁‖ = 1`, `L(0, e₁) = H(0, e₁)`.

## Inputs not yet landed (named hypotheses, planned statements verbatim after `(hd : 2 ≤ d)`)
* `RhoIncrementSupLpStmt d` — PF-INC `rho_increment_sup_Lp` (`F/Param/Increment.lean`); discharge
  `fun R p θ₁ => rho_increment_sup_Lp hd R p θ₁`.
* `PairSupMomentStmt d` — the third conjunct of PF-SP3's `lemma21` (`F/Pairing/Lemma21.lean`), with PLAN-F's `pairSup`
  written inline (as in `slab_bound_mono`); discharge `(lemma21 hd).2.2.1`.
* `RemainderLqStmt d` — PG-L43 `remainder_Lq` (defined in `F/Lp/Prop31.lean`, PF-31); discharge `G.remainder_Lq hd`.
PG-L42's two statements are already discharged here by `G.euclid_good_event` and `G.maxDev_moment_uniform`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Metric Asymptotics
open scoped ENNReal
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open SmallParameterAllDim.R2.Win (Prop37ShapeSmall PosVersionStmtSmall)

variable {d : ℕ}

/-! ## The named inputs -/

/-- **PF-INC** `rho_increment_sup_Lp` (PLAN-F §3, Layer F), verbatim after `(hd : 2 ≤ d)`: F (7.5)–(7.6), and the
seed (7.4) under the radius-ten pin. -/
def RhoIncrementSupLpStmt (d : ℕ) : Prop :=
  ∀ R p θ₁ : ℝ, 1 ≤ R → 1 ≤ p → 0 < θ₁ → θ₁ < 1 / 16 →
    ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioc (0 : ℝ) a₀, ∀ ξ ∈ Icc a (2 * a), ∀ η ∈ Icc a (2 * a),
      |ξ - η| ≤ a ^ (1 + 1 / 16 : ℝ) → ∀ D E : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → IsStrongExpMetric d η (distExp d η) E →
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * a ^ ((1 + θ₁) * p))) ∧
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(pinLaw d 10) ≤ ENNReal.ofReal (C * a ^ ((1 + θ₁) * p)))

/-- **PF-SP3** `lemma21`, third conjunct (PLAN-F §3, Layer A), verbatim after `(hd : 2 ≤ d)` with PLAN-F's
`pairSup (fun q => segLenPairing g q.1 q.2) R` written out (it is `⨆ q ∈ B̄_R ×ˢ B̄_R, ofReal |L q|` by definition):
all moments of the sup of the length pairing on `B̄_R × B̄_R` (F Lemma 2.1, finding PF-F5). -/
def PairSupMomentStmt (d : ℕ) : Prop :=
  ∀ R p : ℝ, 0 < R → 1 ≤ p → ∃ C : ℝ,
    ∫⁻ g, (⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
      ENNReal.ofReal |segLenPairing g q.1 q.2|) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C

/-! ## Elementary facts at the unit pair -/

theorem norm_zero_sub_e₁ (hd : 2 ≤ d) : ‖(0 : Rd d) - e₁ d‖ = 1 := by
  rw [zero_sub, norm_neg, HigherDimLFPP.norm_e₁ (by omega)]

theorem segLenPairing_zero_e₁ (hd : 2 ≤ d) (g : DistRd d) :
    segLenPairing g 0 (e₁ d) = segPairing g 0 (e₁ d) := by
  unfold segLenPairing
  rw [dist_eq_norm, norm_zero_sub_e₁ hd, one_mul]

theorem zero_e₁_mem_ball (hd : 2 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    ((0 : Rd d), e₁ d) ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := by
  refine ⟨mem_closedBall_self (by linarith), ?_⟩
  rw [mem_closedBall, dist_zero_right, HigherDimLFPP.norm_e₁ (by omega)]
  exact hR

/-- The evaluation functional at the unit pair, applied to the first-order error. -/
theorem evalN_unit_eq (hd : 2 ≤ d) (F : Rd d × Rd d → ℝ) (g : DistRd d) (ξ : ℝ) :
    evalN ((0 : Rd d), e₁ d) (fun p => F p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) =
      ENNReal.ofReal |F (0, e₁ d) - 1 - ξ * segPairing g 0 (e₁ d)| := by
  unfold evalN
  simp only
  rw [norm_zero_sub_e₁ hd, segLenPairing_zero_e₁ hd]

/-! ## Measurability of the sup of `L` (the slab's `hLmeas`) -/

/-- `g ↦ sup_{B̄_R × B̄_R} |L_g|` is a.e. measurable: a.s. `L_g` is continuous (F Lemma 2.1, `segPairing_spec`), so the
sup equals a sup over a countable dense subset, and each `g ↦ L_g(q)` is measurable. -/
theorem aemeasurable_pairSup_segLenPairing (hd : 2 ≤ d) (R : ℝ) :
    AEMeasurable (fun g : DistRd d => ⨆ (q : Rd d × Rd d)
      (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |segLenPairing g q.1 q.2|) (normLGFLaw d) := by
  obtain ⟨T, hTc, hTK, hKT⟩ := TopologicalSpace.exists_countable_dense_subset
    (closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R)
  have hspec := (normLGFLaw_spec_holds d hd)
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  have hcont := (segPairing_spec d hd (normLGFLaw d) id hspec.2.1).1
  have hmeasT : Measurable fun g : DistRd d => ⨆ q ∈ T, ENNReal.ofReal |segLenPairing g q.1 q.2| := by
    refine Measurable.biSup T hTc fun q _ => ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.abs ?_)
    unfold segLenPairing
    exact (FaceMedian.measurable_segPairing q.1 q.2).const_mul _
  refine hmeasT.aemeasurable.congr ?_
  filter_upwards [hcont] with g hg
  refine le_antisymm (biSup_mono fun q hq => hTK hq) ?_
  refine iSup₂_le fun q hq => ?_
  have hc : Continuous fun q : Rd d × Rd d => ENNReal.ofReal |segLenPairing g q.1 q.2| :=
    ENNReal.continuous_ofReal.comp (continuous_abs.comp hg.1)
  have hclosed : IsClosed {q : Rd d × Rd d | ENNReal.ofReal |segLenPairing g q.1 q.2| ≤
      ⨆ q ∈ T, ENNReal.ofReal |segLenPairing g q.1 q.2|} :=
    isClosed_le hc continuous_const
  have hsub : T ⊆ {q : Rd d × Rd d | ENNReal.ofReal |segLenPairing g q.1 q.2| ≤
      ⨆ q ∈ T, ENNReal.ofReal |segLenPairing g q.1 q.2|} := fun q hq =>
    le_iSup₂ (f := fun q (_ : q ∈ T) => ENNReal.ofReal |segLenPairing g q.1 q.2|) q hq
  exact hclosed.closure_subset_iff.2 hsub (hKT hq)

/-! ## The base values (F (3.7) at rate `ξ^{1+1/16}` in every `L^p`) -/

/-- **Base moments at the unit pair** (PF-31's (3.7), PG-L42 discharged): for every `p ≥ 1`, uniformly over strong
metrics at small `ξ`, `E |ρ(0,e₁) − 1 − ξ H(0,e₁)|^p ≤ C ξ^{(1+1/16) p}` — in the evaluation-functional form the slab
bound asks for. -/
theorem base_unit_moment (hd : 2 ≤ d) (hRem : RemainderLqStmt d) :
    ∀ p : ℝ, 1 ≤ p → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ ξ ∈ Ioc (0 : ℝ) a₀,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, evalN ((0 : Rd d), e₁ d)
            (fun p => (rho D g).1 p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + 1 / 16) * p)) := by
  intro p hp
  obtain ⟨ξ₃, C, hξ₃, hC⟩ := prop31_unit hd (G.euclid_good_event hd) (G.maxDev_moment_uniform hd) hRem p hp
  refine ⟨min ξ₃ 1, (max C 0) ^ p, lt_min hξ₃ one_pos, fun ξ hξ D hD => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hξ3 : ξ ≤ ξ₃ := hξ.2.trans (min_le_left _ _)
  have hξ1 : ξ ≤ 1 := hξ.2.trans (min_le_right _ _)
  have hp0 : 0 < p := by linarith
  obtain ⟨-, hle⟩ := hC ξ ⟨hξ0, hξ3⟩ D hD
  set f : DistRd d → ℝ := fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d) with hfdef
  have hpt : ∀ g, evalN ((0 : Rd d), e₁ d)
      (fun p => (rho D g).1 p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) ^ p =
        ENNReal.ofReal (ξ ^ p) * ‖f g‖ₑ ^ p := by
    intro g
    rw [evalN_unit_eq hd]
    have : (rho D g).1 (0, e₁ d) - 1 - ξ * segPairing g 0 (e₁ d) = ξ * f g := by
      simp only [hfdef]; field_simp
    rw [this, abs_mul, abs_of_pos hξ0, ENNReal.ofReal_mul hξ0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hξ0.le hp0.le, Real.enorm_eq_ofReal_abs]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- `∫⁻ ‖f‖ₑ^p = eLpNorm f p ^ p`
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hint : ∫⁻ g, ‖f g‖ₑ ^ p ∂(normLGFLaw d) = eLpNorm f (ENNReal.ofReal p) (normLGFLaw d) ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rw [hint]
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hle' : eLpNorm f (ENNReal.ofReal p) (normLGFLaw d) ≤ ENNReal.ofReal (max C 0 * ξ ^ (1 / 8 : ℝ)) :=
    hle.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  calc ENNReal.ofReal (ξ ^ p) * eLpNorm f (ENNReal.ofReal p) (normLGFLaw d) ^ p
      ≤ ENNReal.ofReal (ξ ^ p) * ENNReal.ofReal (max C 0 * ξ ^ (1 / 8 : ℝ)) ^ p := by gcongr
    _ = ENNReal.ofReal (ξ ^ p * (max C 0 * ξ ^ (1 / 8 : ℝ)) ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((max C 0) ^ p * ξ ^ ((1 + 1 / 16) * p)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul hξ0.le]
        have h1 : ξ ^ p * ξ ^ (1 / 8 * p) = ξ ^ ((1 + 1 / 8) * p) := by
          rw [← Real.rpow_add hξ0]; ring_nf
        have h2 : ξ ^ ((1 + 1 / 8) * p) ≤ ξ ^ ((1 + 1 / 16) * p) :=
          Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by nlinarith)
        calc ξ ^ p * ((max C 0) ^ p * ξ ^ (1 / 8 * p)) = (max C 0) ^ p * (ξ ^ p * ξ ^ (1 / 8 * p)) := by ring
          _ ≤ (max C 0) ^ p * ξ ^ ((1 + 1 / 16) * p) := by
              rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## Proposition 7.1 -/

/-- **The slab bound at the unit pair** (F (7.7)–(7.8) for `N = evalN (0, e₁)`, `R = 1`): for every `β ∈ (0, 1/16)`,
`P(∃ ξ ∈ [a, 2a], |X_ξ(0,e₁) − 1 − ξ H(0,e₁)| > C a^{1+β}) ≤ C a²` for all small `a`. -/
theorem slab_unit (hd : 2 ≤ d) (hInc : RhoIncrementSupLpStmt d) (hSup : PairSupMomentStmt d)
    (hRem : RemainderLqStmt d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d) (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) :
    ∀ β : ℝ, 0 < β → β < 1 / 16 → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioc (0 : ℝ) a₀,
      normLGFLaw d {g | ∃ ξ ∈ Icc a (2 * a), ENNReal.ofReal (C * a ^ (1 + β)) <
        evalN ((0 : Rd d), e₁ d) (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2)} ≤
        ENNReal.ofReal (C * a ^ (2 : ℝ)) := by
  intro β hβ hβ16
  have hp₀ := zero_e₁_mem_ball (d := d) hd (le_refl (1 : ℝ))
  set θ₁ : ℝ := (β + 1 / 16) / 2 with hθ₁
  have hθ₁a : β < θ₁ := by rw [hθ₁]; linarith
  have hθ₁b : θ₁ < 1 / 16 := by rw [hθ₁]; linarith
  have hNmeas : ∀ ξ, Measurable fun g : DistRd d =>
      evalN ((0 : Rd d), e₁ d) (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) := by
    intro ξ
    simp_rw [evalN_unit_eq hd]
    have hXm : Measurable fun g => X ξ g := hX.1.comp measurable_prodMk_left
    have hXe : Measurable fun g => X ξ g (0, e₁ d) :=
      (continuous_eval_const ((0 : Rd d), e₁ d)).measurable.comp hXm
    exact ENNReal.measurable_ofReal.comp
      (((hXe.sub_const 1).sub ((FaceMedian.measurable_segPairing _ _).const_mul ξ)).abs)
  exact slab_bound_mono hd h0 hc hP hX (le_refl (1 : ℝ)) (evalN ((0 : Rd d), e₁ d)) (evalN_add _)
    (evalN_smul _) (fun F => evalN_le_sup hp₀ F) (fun F G => evalN_mono hp₀ F G) hNmeas hβ hβ16
    le_rfl (base_unit_moment hd hRem)
    ⟨θ₁, hθ₁a, hθ₁b, fun p hp => hInc 1 p θ₁ le_rfl hp (by linarith) hθ₁b⟩
    (aemeasurable_pairSup_segLenPairing hd 1) (fun p hp => hSup 1 p one_pos hp) 2 two_pos

/-- **F Proposition 7.1 at the unit pair, every `β < 1/16`** (every `d ≥ 2`): almost surely, through all real
`ξ ↓ 0`, `X_ξ(0, e₁) = 1 + ξ H(0, e₁) + O(ξ^{1+β})` for every `β ∈ (0, 1/16)`. -/
theorem prop71_pathwise_sixteenth (hd : 2 ≤ d) (hInc : RhoIncrementSupLpStmt d) (hSup : PairSupMomentStmt d)
    (hRem : RemainderLqStmt d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d) (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ β : ℝ, 0 < β → β < 1 / 16 →
      (fun ξ : ℝ => X ξ g (0, e₁ d) - 1 - ξ * segPairing g 0 (e₁ d)) =O[𝓝[>] 0] fun ξ : ℝ => ξ ^ (1 + β) := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hae := ae_isBigO_of_slab (P := normLGFLaw d)
    (Y := fun ξ g => evalN ((0 : Rd d), e₁ d) (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2))
    (θ := 1 / 16) (by norm_num) (slab_unit hd hInc hSup hRem h0 hc hP hX)
  filter_upwards [hae] with g hg β hβ hβ16
  obtain ⟨C, ξ₁, hξ₁, hle⟩ := hg β hβ hβ16
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [Ioc_mem_nhdsGT hξ₁] with ξ hξ
  have h := hle ξ hξ
  simp only [evalN_unit_eq hd] at h
  have hξ0 : 0 < ξ := hξ.1
  have hpow : 0 ≤ ξ ^ (1 + β) := Real.rpow_nonneg hξ0.le _
  have h' : ENNReal.ofReal |X ξ g (0, e₁ d) - 1 - ξ * segPairing g 0 (e₁ d)| ≤
      ENNReal.ofReal (max C 0 * ξ ^ (1 + β)) :=
    h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hpow)] at h'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow]
  exact h'

/-- **PF-71 (PLAN-F §3, plan statement)**: F Proposition 7.1 at the unit pair, `β < 1/24`, every `d ≥ 2`, given the
named inputs PF-INC, PF-SP3 (sup moments of `L`) and PG-L43. -/
theorem prop71_pathwise (hd : 2 ≤ d) (hInc : RhoIncrementSupLpStmt d) (hSup : PairSupMomentStmt d)
    (hRem : RemainderLqStmt d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d) (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ β : ℝ, 0 < β → β < 1 / 24 →
      (fun ξ : ℝ => X ξ g (0, e₁ d) - 1 - ξ * segPairing g 0 (e₁ d)) =O[𝓝[>] 0] fun ξ : ℝ => ξ ^ (1 + β) := by
  filter_upwards [prop71_pathwise_sixteenth hd hInc hSup hRem h0 hc hP hX] with g hg β hβ hβ24
  exact hg β hβ (hβ24.trans (by norm_num))

end SmallParameterAllDim.F
