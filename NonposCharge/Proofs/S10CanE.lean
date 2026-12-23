import NonposCharge.Proofs.S10CanD

/-!
# Proposition 10.5 (`prop:canonsystem`): limits of labels at fixed levels

`Psi ξ q b h = (h, minima of g_0 at the label (0,b) over small cubes)`: convergence of this Borel function of the levels gives `GRec` (`gRec_of_tendsto`). `fieldReg_limit` and `lower_limit` are the closed conditions of (S6).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ}

theorem continuous_labelEta₂ (b l : ℕ) : Continuous fun p : (ℕ → C(Space d, ℝ)) × Space d => labelEta (fun i => (p.1 i : Space d → ℝ)) 0 b l p.2 := by
  have h : ∀ i : ℕ, Continuous fun p : (ℕ → C(Space d, ℝ)) × Space d => p.1 i := fun i => (continuous_apply i).comp continuous_fst
  exact ((h (b + l)).eval (by fun_prop : Continuous fun p : (ℕ → C(Space d, ℝ)) × Space d => (0 : Space d) + (2 : ℝ) ^ (-(b : ℝ)) • p.2)).sub
    ((h b).eval continuous_const)

theorem lsc_gFun (ξ q : ℝ) (b : ℕ) :
    LowerSemicontinuous fun p : (ℕ → C(Space d, ℝ)) × Space d => gFun ξ q (labelEta (fun i => (p.1 i : Space d → ℝ)) 0 b) ⊤ 0 p.2 := by
  refine lowerSemicontinuous_tsum fun i => Continuous.lowerSemicontinuous ?_
  split_ifs
  · exact ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_labelEta₂ b i))))
  · exact continuous_const

/-- The minima of `g_0` over the cubes with radius `1/(n+1)` about the points of a dense sequence. -/
def gmin (ξ q : ℝ) (b : ℕ) (h : ℕ → C(Space d, ℝ)) (m : ℕ × ℕ) : ℝ≥0∞ :=
  ⨅ y : cbox (denseSeq (Space d) m.1) (1 / ((m.2 : ℝ) + 1)), gFun ξ q (labelEta (fun i => (h i : Space d → ℝ)) 0 b) ⊤ 0 y

theorem measurable_gmin (ξ q : ℝ) (b : ℕ) : Measurable (gmin (d := d) ξ q b) := measurable_pi_iff.2 fun m => by
  have : CompactSpace (cbox (denseSeq (Space d) m.1) (1 / ((m.2 : ℝ) + 1))) := isCompact_iff_compactSpace.1 (HigherDimLFPP.Osc.isCompact_box _ _)
  exact (Appendix.lowerSemicontinuous_iInf_compact_parameter ((lsc_gFun ξ q b).comp
    (g := fun p : (ℕ → C(Space d, ℝ)) × cbox (denseSeq (Space d) m.1) (1 / ((m.2 : ℝ) + 1)) => (p.1, (p.2 : Space d))) (by fun_prop))).measurable

def Psi (ξ q : ℝ) (b : ℕ) (h : ℕ → C(Space d, ℝ)) : (ℕ → C(Space d, ℝ)) × (ℕ × ℕ → ℝ≥0∞) := (h, gmin ξ q b h)

theorem measurable_Psi (ξ q : ℝ) (b : ℕ) : Measurable (Psi (d := d) ξ q b) := measurable_id.prodMk (measurable_gmin ξ q b)

theorem gRec_of_tendsto {ξ q : ℝ} {b : ℕ} {h : ℕ → ℕ → C(Space d, ℝ)} {h₀ : ℕ → C(Space d, ℝ)} (H : Tendsto (fun k => Psi ξ q b (h k)) atTop (𝓝 (Psi ξ q b h₀))) :
    GRec ξ q (fun k => labelEta (fun i => (h k i : Space d → ℝ)) 0 b) (labelEta (fun i => (h₀ i : Space d → ℝ)) 0 b) := by
  intro x c hx r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ := (denseRange_denseSeq (Space d)).exists_mem_open (Metric.isOpen_ball (x := x) (ε := 1 / ((n : ℝ) + 1))) ⟨x, Metric.mem_ball_self hpos⟩
  have h1 : ∀ i, |denseSeq (Space d) m i - x i| ≤ 1 / ((n : ℝ) + 1) := fun i => by
    have h2 := (PiLp.norm_apply_le (denseSeq (Space d) m - x) i).trans (mem_ball_iff_norm.1 hm).le
    simpa using h2
  have h3 : gmin ξ q b h₀ (m, n) < c := lt_of_le_of_lt (iInf_le (fun y : cbox (denseSeq (Space d) m) (1 / ((n : ℝ) + 1)) =>
    gFun ξ q (labelEta (fun i => (h₀ i : Space d → ℝ)) 0 b) ⊤ 0 y) ⟨x, fun i => by rw [abs_sub_comm]; exact h1 i⟩) hx
  have h4 : Tendsto (fun k => gmin ξ q b (h k) (m, n)) atTop (𝓝 (gmin ξ q b h₀ (m, n))) :=
    (((continuous_apply (m, n)).comp continuous_snd).tendsto (Psi ξ q b h₀)).comp H
  filter_upwards [h4.eventually (gt_mem_nhds h3)] with k hk
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hk
  refine ⟨y, fun i => ?_, hy⟩
  have h5 := y.2 i
  have h6 := abs_add_le (y.1 i - denseSeq (Space d) m i) (denseSeq (Space d) m i - x i)
  rw [sub_add_sub_cancel] at h6
  linarith [h1 i]

/-! ### Closed conditions -/

section Limits

variable {f : ℕ → ℕ → C(Space d, ℝ)} {f₀ : ℕ → C(Space d, ℝ)} (hf : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (f₀ i)))
include hf

theorem tendsto_labelEta (b l : ℕ) {x : ℕ → Space d} {x₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => labelEta (fun i => (f k i : Space d → ℝ)) 0 b l (x k)) atTop (𝓝 (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b l x₀)) :=
  ((continuous_labelEta₂ b l).tendsto (f₀, x₀)).comp ((tendsto_pi_nhds.2 hf).prodMk_nhds hx)

theorem fieldReg_limit {ξ c : ℝ} {b l : ℕ} (h : ∀ k, FieldReg ξ c (labelEta (fun i => (f k i : Space d → ℝ)) 0 b) l) :
    FieldReg ξ c (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) l := by
  have t : ∀ (l : ℕ) (x : Space d), Tendsto (fun k => labelEta (fun i => (f k i : Space d → ℝ)) 0 b l x) atTop (𝓝 (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b l x)) :=
    fun l x => tendsto_labelEta hf b l tendsto_const_nhds
  exact ⟨fun x hx => le_of_tendsto (t l x).abs (Eventually.of_forall fun k => (h k).1 x hx),
    fun x hx y hy hxy => le_of_tendsto ((t l x).sub (t l y)).abs (Eventually.of_forall fun k => (h k).2.1 x hx y hy hxy),
    fun i h1 h2 x hx => le_of_tendsto ((t (l + i) x).sub (t l x)).abs (Eventually.of_forall fun k => (h k).2.2 i h1 h2 x hx)⟩

theorem tendsto_unit {ξ : ℝ} {b : ℕ} {κ : ℕ → ℕ → PosReal} {κ₀ : ℕ → PosReal} (hκ : Tendsto (fun k => κ k b) atTop (𝓝 (κ₀ b))) :
    Tendsto (fun k => (unitAt ξ (κ k) (fun i => (f k i : Space d → ℝ)) 0 b : ℝ)) atTop (𝓝 (unitAt ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) 0 b : ℝ)) := by
  have h1 : Tendsto (fun k => (κ k b : ℝ)) atTop (𝓝 (κ₀ b : ℝ)) := (continuous_subtype_val.tendsto _).comp hκ
  have h2 : Tendsto (fun k => f k b 0) atTop (𝓝 (f₀ b 0)) := ((continuous_eval_const (0 : Space d)).tendsto (f₀ b)).comp (hf b)
  exact (tendsto_const_nhds.mul h1).mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul h2))

/-- (C2) and the lower bounds in (S6) pass to the limit. -/
theorem lower_limit {ξ q A : ℝ} {b l : ℕ} {κ : ℕ → ℕ → PosReal} {κ₀ : ℕ → PosReal} (hκ : Tendsto (fun k => κ k b) atTop (𝓝 (κ₀ b)))
    {D : ℕ → ExtMetric (Space d)} {D₀ : ExtMetric (Space d)} (hD : EpiLim D D₀)
    (h : ∀ᶠ k in atTop, ∀ x ∈ cbox (0 : Space d) 17, ∀ y, y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) →
      ENNReal.ofReal (A * uFun ξ q (labelEta (fun i => (f k i : Space d → ℝ)) 0 b) l x) ≤ labelMet ξ (κ k) (fun i => (f k i : Space d → ℝ)) (D k) 0 b (x, y)) :
    ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
      ENNReal.ofReal (A * uFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) l x) ≤ labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) D₀ 0 b (x, y) := by
  intro x hx y hy
  by_contra hlt
  obtain ⟨e, he1, he2⟩ := exists_between (not_le.1 hlt)
  set s : PosReal := unitAt ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) 0 b with hs
  set r : ℝ := (2 : ℝ) ^ (-(b : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hsinv : ENNReal.ofReal ((s : ℝ)⁻¹) * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 s.2.le), inv_mul_cancel₀ s.2.ne', ENNReal.ofReal_one]
  have hlab : labelMet ξ κ₀ (fun i => (f₀ i : Space d → ℝ)) D₀ 0 b (x, y) = ENNReal.ofReal ((s : ℝ)⁻¹) * D₀ (0 + r • x, 0 + r • y) := rfl
  have hc : D₀ (0 + r • x, 0 + r • y) < ENNReal.ofReal s * e := by
    rw [hlab] at he1
    have h1 : ENNReal.ofReal s * (ENNReal.ofReal ((s : ℝ)⁻¹) * D₀ (0 + r • x, 0 + r • y)) < ENNReal.ofReal s * e :=
      (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 s.2).ne' ENNReal.ofReal_ne_top).2 he1
    rwa [← mul_assoc, mul_comm (ENNReal.ofReal (s : ℝ)), hsinv, one_mul] at h1
  obtain ⟨X, Y, hX, hY, hXY⟩ := hD.lo _ _ _ hc
  have back : ∀ {Z : ℕ → Space d} {z : Space d}, Tendsto Z atTop (𝓝 (0 + r • z)) → Tendsto (fun k => r⁻¹ • Z k) atTop (𝓝 z) := fun {Z z} hZ => by
    have := hZ.const_smul r⁻¹
    rwa [zero_add, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at this
  have hx' := back hX
  have hy' := back hY
  have h2l : (3 : ℝ) * (2 : ℝ) ^ (-(l : ℝ)) < (2 : ℝ) ^ (2 - (l : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos]
    have : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℝ)) := Real.rpow_pos_of_pos two_pos _
    norm_num
  have e1 : ∀ᶠ k in atTop, r⁻¹ • X k ∈ cbox (0 : Space d) 17 := by
    filter_upwards [eventually_mem_cbox hx' one_pos] with k hk i
    have h1 := hk i; have h2 := hx i
    have h3 := abs_add_le ((r⁻¹ • X k) i - x i) (x i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h3
    linarith
  have e2 : ∀ᶠ k in atTop, r⁻¹ • Y k ∉ obox (r⁻¹ • X k) (3 * (2 : ℝ) ^ (-(l : ℝ))) := eventually_notMem_obox hx' hy' hy h2l
  have hu : Tendsto (fun k => (unitAt ξ (κ k) (fun i => (f k i : Space d → ℝ)) 0 b : ℝ)) atTop (𝓝 (s : ℝ)) := tendsto_unit hf hκ
  have hfin : ENNReal.ofReal s * e ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (he2.trans_le le_top).ne
  have lim1 : Tendsto (fun k => ENNReal.ofReal ((unitAt ξ (κ k) (fun i => (f k i : Space d → ℝ)) 0 b : ℝ)⁻¹) * (ENNReal.ofReal s * e)) atTop
      (𝓝 (ENNReal.ofReal ((s : ℝ)⁻¹) * (ENNReal.ofReal s * e))) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hu.inv₀ s.2.ne')) (Or.inr hfin)
  have lim2 : Tendsto (fun k => ENNReal.ofReal (A * uFun ξ q (labelEta (fun i => (f k i : Space d → ℝ)) 0 b) l (r⁻¹ • X k))) atTop
      (𝓝 (ENNReal.ofReal (A * uFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) l x))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (tendsto_labelEta hf b l hx')))))
  have hle := le_of_tendsto_of_tendsto lim2 lim1 (by
    filter_upwards [h, hXY, e1, e2] with k h1 h2 h3 h4
    refine (h1 _ h3 _ h4).trans ?_
    change ENNReal.ofReal _ * D k (0 + r • r⁻¹ • X k, 0 + r • r⁻¹ • Y k) ≤ _
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, one_smul, zero_add, zero_add]
    exact mul_le_mul' le_rfl h2.le)
  rw [← mul_assoc, hsinv, one_mul] at hle
  exact absurd hle (not_le.2 he2)

end Limits

end NonposCharge.Proofs.S10Can
