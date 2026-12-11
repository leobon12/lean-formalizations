import MinkowskiContent.Field.Coupling
import HigherDimLQGMetric.WNSplit.Generic

/-!
# A Gaussian supremum bound for white-noise fields (blueprint C §C.1.1 (A2); packet MC-5)

The generic form of Lemma 3.1 (3.7) needed for the reference profiles of §C.12.G: if `Y` is a continuous version of
`z ↦ W(u z)` with `‖u z − u w‖² ≤ L₀ ‖z − w‖² / a²`, then for every `l ≥ 0`, `r > 0`,
`E sup_{z ∈ B̄(0, r a)} exp(l |Y z − Y 0| / r) ≤ gsupConst d L₀ l`, a constant **independent of `a` and `r`**
(`lintegral_iSup_exp_le`). Route: HigherDimLQGMetric's chaining + Borell–TIS block bound `wns_block_tail` (with
`blockConst d L r = r · blockConst d L 1`), a Gaussian tail `P(S ≥ x) ≤ A e^{−x²/c}` for the normalized supremum `S`, and
the layer-cake lemma `LQGMetric.DDDF.lintegral_exp_le_of_tail` applied to `S²/(2c)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace MinkowskiContent.Profile

variable {d : ℕ}

theorem blockConst_eq_mul (d : ℕ) (L r : ℝ) :
    HigherDimLFPP.Osc.blockConst d L r = r * HigherDimLFPP.Osc.blockConst d L 1 := by
  unfold HigherDimLFPP.Osc.blockConst
  ring

/-- The constant of the Gaussian supremum bound: with `L₁ = max L₀ 1`, `K₀ = blockConst d L₁ 1`, `A = 2e^{K₀²/(2L₁)}`,
`c = 16 L₁`: `e^{l² c / 2} (1 + A)`. -/
def gsupConst (d : ℕ) (L₀ l : ℝ) : ℝ :=
  Real.exp (l ^ 2 * (16 * max L₀ 1) / 2) *
    (1 + 2 * Real.exp (HigherDimLFPP.Osc.blockConst d (max L₀ 1) 1 ^ 2 / (2 * max L₀ 1)))

theorem gsupConst_nonneg (d : ℕ) (L₀ l : ℝ) : 0 ≤ gsupConst d L₀ l := by
  unfold gsupConst
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Gaussian supremum bound** (generic (3.7)): for a continuous version `Y` of `z ↦ W(u z)` with
`‖u z − u w‖² ≤ L₀ ‖z − w‖² / a²`, every `r > 0` and `l ≥ 0`:
`E sup_{z ∈ B̄(0, r a)} exp(l |Y z − Y 0| / r) ≤ gsupConst d L₀ l` (independent of `a`, `r`, `W`). -/
theorem lintegral_iSup_exp_le (hW : IsWhiteNoise P W) {u : Rd d → WN d} {Y : Rd d → Ω → ℝ}
    (hYc : ∀ ω, Continuous fun z => Y z ω) (hYm : ∀ z, Measurable (Y z)) (hYW : ∀ z, Y z =ᵐ[P] W (u z))
    {a L₀ : ℝ} (ha : 0 < a) (hL : ∀ z w, ‖u z - u w‖ ^ 2 ≤ L₀ * ‖z - w‖ ^ 2 / a ^ 2)
    {r : ℝ} (hr : 0 < r) {l : ℝ} (hl : 0 ≤ l) :
    ∫⁻ ω, ⨆ z ∈ closedBall (0 : Rd d) (r * a), ENNReal.ofReal (Real.exp (l * (|Y z ω - Y 0 ω| / r))) ∂P ≤
      ENNReal.ofReal (gsupConst d L₀ l) := by
  have hP := hW.isProbabilityMeasure
  set L₁ : ℝ := max L₀ 1 with hL₁def
  have hL₁ : 0 < L₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL' : ∀ z w, ‖u z - u w‖ ^ 2 ≤ L₁ * ‖z - w‖ ^ 2 / a ^ 2 := fun z w =>
    (hL z w).trans (by gcongr; exact le_max_left _ _)
  set K₀ : ℝ := HigherDimLFPP.Osc.blockConst d L₁ 1 with hK₀def
  have hK₀ : 0 ≤ K₀ := HigherDimLFPP.Osc.blockConst_nonneg d zero_le_one
  set A : ℝ := 2 * Real.exp (K₀ ^ 2 / (2 * L₁)) with hAdef
  have hA : 0 ≤ A := by positivity
  set c : ℝ := 16 * L₁ with hcdef
  have hc : 0 < c := by positivity
  -- the normalized supremum over the compact ball
  set K : Set (Rd d) := closedBall (0 : Rd d) (r * a) with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have h0K : (0 : Rd d) ∈ K := mem_closedBall_self (by positivity)
  have : Nonempty K := ⟨⟨0, h0K⟩⟩
  set f : K → Ω → ℝ := fun z ω => |Y z ω - Y 0 ω| / r with hfdef
  have hfc : ∀ ω, Continuous fun z => f z ω := fun ω =>
    (((hYc ω).comp continuous_subtype_val).sub continuous_const).abs.div_const _
  set S : Ω → ℝ := fun ω => ⨆ z, f z ω with hSdef
  have hbdd : ∀ ω, BddAbove (range fun z => f z ω) := fun ω => (isCompact_range (hfc ω)).bddAbove
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω =>
    (div_nonneg (abs_nonneg _) hr.le).trans (le_ciSup (hbdd ω) (Classical.arbitrary K))
  have hSm : Measurable S := by
    obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq K
    have e : S = fun ω => ⨆ k, f (v k) ω := funext fun ω =>
      LQGMetric.SupTail.iSup_eq_iSup_seq (X := f) hfc hv ω
    rw [e]
    exact Measurable.iSup fun k => (((hYm _).sub (hYm 0)).abs).div_const _
  -- the Gaussian tail of `S`
  have htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | x ≤ S ω} ≤ A * Real.exp (-x ^ 2 / c) := by
    intro x hx
    rcases le_or_gt x (2 * K₀) with hxK | hxK
    · -- small `x`: the bound is `≥ 1`
      have h1 : 1 ≤ A * Real.exp (-x ^ 2 / c) := by
        have hx2 : x ^ 2 ≤ (2 * K₀) ^ 2 := pow_le_pow_left₀ hx hxK 2
        have hexp : 0 ≤ K₀ ^ 2 / (2 * L₁) + -x ^ 2 / c := by
          rw [hcdef]
          have : x ^ 2 / (16 * L₁) ≤ K₀ ^ 2 / (2 * L₁) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [neg_div]
          linarith
        calc (1 : ℝ) ≤ 2 * 1 := by norm_num
          _ ≤ 2 * Real.exp (K₀ ^ 2 / (2 * L₁) + -x ^ 2 / c) := by
              gcongr
              exact Real.one_le_exp hexp
          _ = A * Real.exp (-x ^ 2 / c) := by rw [hAdef, Real.exp_add]; ring
      exact (measureReal_le_one).trans h1
    · -- large `x`: the block bound with `t = r (x/2 − K₀)`
      set s : ℝ := x / 2 - K₀ with hsdef
      have hs : 0 ≤ s := by rw [hsdef]; linarith
      have hblock := HigherDimLQGMetric.wns_block_tail hW hYc hYW ha hL₁.le hL' 0 hr.le
        (mul_nonneg hr.le hs)
      have hsub : {ω | x ≤ S ω} ⊆ {ω | ∃ z ∈ closedBall (0 : Rd d) (r * a),
          HigherDimLFPP.Osc.blockConst d L₁ r + r * s < |Y z ω - Y 0 ω|} := by
        intro ω hω
        simp only [mem_ofPred_eq] at hω ⊢
        have hlt : K₀ + s < S ω := by
          have : 0 < x := lt_of_le_of_lt (by positivity) hxK
          rw [hsdef]
          linarith
        obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hlt
        refine ⟨z, z.2, ?_⟩
        rw [blockConst_eq_mul, ← hK₀def]
        have h2 := (lt_div_iff₀ hr).1 hz
        linarith
      have hP1 : P {ω | x ≤ S ω} ≤ ENNReal.ofReal (2 * Real.exp (-(r * s) ^ 2 / (2 * (r ^ 2 * L₁)))) :=
        (measure_mono hsub).trans hblock
      have e1 : -(r * s) ^ 2 / (2 * (r ^ 2 * L₁)) = -s ^ 2 / (2 * L₁) := by
        field_simp
      rw [e1] at hP1
      have hP2 : P.real {ω | x ≤ S ω} ≤ 2 * Real.exp (-s ^ 2 / (2 * L₁)) := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hP1
      refine hP2.trans ?_
      rw [hAdef, mul_assoc, ← Real.exp_add]
      gcongr
      -- `−s²/(2L₁) ≤ K₀²/(2L₁) − x²/(16 L₁)` since `s² ≥ x²/8 − K₀²`
      have hsq : x ^ 2 / 8 - K₀ ^ 2 ≤ s ^ 2 := by
        rw [hsdef]
        nlinarith [sq_nonneg (x / 4 - K₀)]
      rw [hcdef]
      have h1 : (x ^ 2 / 8 - K₀ ^ 2) / (2 * L₁) ≤ s ^ 2 / (2 * L₁) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have h2 : (x ^ 2 / 8 - K₀ ^ 2) / (2 * L₁) = x ^ 2 / (16 * L₁) - K₀ ^ 2 / (2 * L₁) := by
        field_simp
        ring
      rw [neg_div, neg_div]
      linarith
  -- layer cake for `Z = S²/(2c)`
  set Z : Ω → ℝ := fun ω => S ω ^ 2 / (2 * c) with hZdef
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => by positivity
  have hZm : Measurable Z := (hSm.pow_const 2).div_const _
  have hZtail : ∀ t, 0 < t → 1 * Real.exp (1 * t) * P.real {ω | t ≤ Z ω} ≤ A * Real.exp (-1 * t) := by
    intro t ht
    have hsub : {ω | t ≤ Z ω} ⊆ {ω | Real.sqrt (2 * c * t) ≤ S ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have h2 : 2 * c * t ≤ S ω ^ 2 := by
        rw [hZdef, le_div_iff₀ (by positivity)] at hω
        linarith
      calc Real.sqrt (2 * c * t) ≤ Real.sqrt (S ω ^ 2) := Real.sqrt_le_sqrt h2
        _ = S ω := by rw [Real.sqrt_sq (hS0 ω)]
    have h1 := (measureReal_mono hsub).trans (htail _ (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt (by positivity), show -(2 * c * t) / c = -2 * t by field_simp] at h1
    calc 1 * Real.exp (1 * t) * P.real {ω | t ≤ Z ω}
        ≤ Real.exp t * (A * Real.exp (-2 * t)) := by
          rw [one_mul, one_mul]
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = A * Real.exp (-1 * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hlint := LQGMetric.DDDF.lintegral_exp_le_of_tail hZ0 hZm.aemeasurable one_pos le_rfl one_pos hA hZtail
  simp only [one_mul, mul_zero, Real.exp_zero, div_one, mul_one] at hlint
  -- pointwise: the supremum is `≤ e^{l S} ≤ e^{l² c/2} e^{Z}`
  have hpt : ∀ ω, ⨆ z ∈ closedBall (0 : Rd d) (r * a), ENNReal.ofReal (Real.exp (l * (|Y z ω - Y 0 ω| / r))) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * c / 2)) * ENNReal.ofReal (Real.exp (Z ω)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : |Y z ω - Y 0 ω| / r ≤ S ω := le_ciSup (f := fun z : K => f z ω) (hbdd ω) ⟨z, hz⟩
    have h2 : l * S ω ≤ l ^ 2 * c / 2 + Z ω := by
      have h0 : 0 ≤ (S ω / c - l) ^ 2 * c / 2 := by positivity
      have e : (S ω / c - l) ^ 2 * c / 2 = S ω ^ 2 / (2 * c) - l * S ω + l ^ 2 * c / 2 := by
        field_simp
        ring
      rw [hZdef]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hl]
  calc ∫⁻ ω, ⨆ z ∈ closedBall (0 : Rd d) (r * a), ENNReal.ofReal (Real.exp (l * (|Y z ω - Y 0 ω| / r))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (l ^ 2 * c / 2)) * ENNReal.ofReal (Real.exp (Z ω)) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (l ^ 2 * c / 2)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (l ^ 2 * c / 2)) * ENNReal.ofReal (1 + A) := by gcongr
    _ = ENNReal.ofReal (gsupConst d L₀ l) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, gsupConst]

end MinkowskiContent.Profile
