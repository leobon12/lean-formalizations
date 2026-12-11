import LBMHigherDim.GMC.Ident.Sphere

/-!
# The Wick GMC as a function of the Gram–Schmidt coordinates (for the 0–1 law of Proposition L1.19)

`𝔐_γ(g)` depends on `g` only through `ξ = ((g, ψ_i))_i`: `wickGMC γ g = seqGMC γ ξ` (`wickGMC_eq_seqGMC`, by definition),
where `seqGMC γ : (ℕ → ℝ) → Measure` is the vague limit of `M_{(n)}[ξ](dx) = e^{γ Σ_{i<n} ξ_i u_i(x) − γ² v_n(x)/2} dx`.
It is measurable (`measurable_seqGMC`), and changing the first `n` coordinates multiplies it by a positive continuous
density: `seqGMC γ (zeroFirst n ξ) = (seqGMC γ ξ).withDensity e^{−γ Σ_{i<n} ξ_i u_i}` (`seqGMC_zeroFirst`). Hence
`{ξ : seqGMC γ ξ U = 0}` is a tail event (`seqGMC_zeroFirst_apply_eq_zero_iff`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The Wick density in Gram–Schmidt coordinates. -/
noncomputable def seqWickDens (d : ℕ) (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) (x : Rd d) : ℝ :=
  Real.exp (γ * ∑ i ∈ Finset.range n, ξ i * kernelPot (gsTest d i) x - γ ^ 2 / 2 * gsVar d n x)

/-- The Wick measures in Gram–Schmidt coordinates. -/
noncomputable def seqWick (d : ℕ) (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : Measure (Rd d) :=
  volume.withDensity fun x => ENNReal.ofReal (seqWickDens d γ n ξ x)

/-- The Wick GMC in Gram–Schmidt coordinates. -/
noncomputable def seqGMC (d : ℕ) (γ : ℝ) (ξ : ℕ → ℝ) : Measure (Rd d) := vagueLim fun n => seqWick d γ n ξ

theorem wickGMC_eq_seqGMC (γ : ℝ) (g : DistRd d) : wickGMC γ g = seqGMC d γ fun i => g (gsTest d i) := rfl

theorem seqWickDens_le (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) (x : Rd d) :
    seqWickDens d γ n ξ x ≤ Real.exp (∑ i ∈ Finset.range n, ξ i ^ 2 / 2) := by
  unfold seqWickDens gsVar
  refine Real.exp_le_exp.2 ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (ξ i - γ * kernelPot (gsTest d i) x)]

theorem measurable_seqWickDens_uncurry (γ : ℝ) (n : ℕ) :
    Measurable fun p : (ℕ → ℝ) × Rd d => seqWickDens d γ n p.1 p.2 := by
  unfold seqWickDens
  exact ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_kernelPot _).comp measurable_snd)).const_mul γ |>.sub
    (((measurable_gsVar d n).comp measurable_snd).const_mul _)).exp

theorem measurable_seqWickDens (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : Measurable (seqWickDens d γ n ξ) :=
  (measurable_seqWickDens_uncurry γ n).comp (measurable_const.prodMk measurable_id)

instance isLocallyFiniteMeasure_seqWick (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : IsLocallyFiniteMeasure (seqWick d γ n ξ) := by
  set C : ℝ := Real.exp (∑ i ∈ Finset.range n, ξ i ^ 2 / 2)
  refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  rw [seqWick, withDensity_apply _ measurableSet_ball]
  calc ∫⁻ y in Metric.ball x 1, ENNReal.ofReal (seqWickDens d γ n ξ y) ≤ ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal C :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (seqWickDens_le γ n ξ y)
    _ = ENNReal.ofReal C * volume (Metric.ball x 1) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem seqWickDens_pos' (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) (x : Rd d) : 0 < seqWickDens d γ n ξ x := Real.exp_pos _

theorem integral_seqWick (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) (f : Rd d → ℝ) :
    ∫ x, f x ∂(seqWick d γ n ξ) = ∫ x, seqWickDens d γ n ξ x * f x := by
  rw [seqWick, integral_withDensity_eq_integral_toReal_smul (measurable_seqWickDens γ n ξ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (seqWickDens_pos' γ n ξ x).le, smul_eq_mul]

theorem seqWickDens_pos (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) (x : Rd d) : 0 < seqWickDens d γ n ξ x := Real.exp_pos _

theorem measurable_seqGMC (γ : ℝ) : Measurable (seqGMC d γ) := by
  have e : seqGMC d γ = fun ξ => vagueLim fun n => seqWick d γ n ξ := rfl
  rw [e]
  refine measurable_vagueLim (μs := fun n ξ => seqWick d γ n ξ) (fun k x => inferInstance) fun k f hf _ => ?_
  simp_rw [integral_seqWick]
  have h : Measurable fun p : (ℕ → ℝ) × Rd d => seqWickDens d γ k p.1 p.2 * f p.2 :=
    (measurable_seqWickDens_uncurry γ k).mul (hf.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

/-! ### Changing finitely many coordinates -/

/-- Set the first `n` coordinates to `0`. -/
def zeroFirst (n : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ := fun i => if i < n then 0 else ξ i

/-- The tilt `e^{−γ Σ_{i<n} ξ_i u_i}`. -/
noncomputable def tiltFirst (d : ℕ) (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) (x : Rd d) : ℝ :=
  Real.exp (-(γ * ∑ i ∈ Finset.range n, ξ i * kernelPot (gsTest d i) x))

theorem continuous_tiltFirst (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : Continuous (tiltFirst d γ n ξ) := by
  unfold tiltFirst
  exact ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_kernelPot hd _)).const_mul γ).neg.rexp

theorem seqWickDens_zeroFirst (γ : ℝ) {n m : ℕ} (hnm : n ≤ m) (ξ : ℕ → ℝ) (x : Rd d) :
    seqWickDens d γ m (zeroFirst n ξ) x = tiltFirst d γ n ξ x * seqWickDens d γ m ξ x := by
  unfold seqWickDens tiltFirst
  rw [← Real.exp_add]
  congr 1
  have e1 := Finset.sum_range_add_sum_Ico (fun i => zeroFirst n ξ i * kernelPot (gsTest d i) x) hnm
  have e2 := Finset.sum_range_add_sum_Ico (fun i => ξ i * kernelPot (gsTest d i) x) hnm
  have e3 : ∑ i ∈ Finset.range n, zeroFirst n ξ i * kernelPot (gsTest d i) x = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [zeroFirst, Finset.mem_range.1 hi]
  have e4 : ∑ i ∈ Finset.Ico n m, zeroFirst n ξ i * kernelPot (gsTest d i) x =
      ∑ i ∈ Finset.Ico n m, ξ i * kernelPot (gsTest d i) x :=
    Finset.sum_congr rfl fun i hi => by simp [zeroFirst, not_lt.2 (Finset.mem_Ico.1 hi).1]
  rw [← e1, ← e2, e3, e4]
  ring

theorem seqWick_zeroFirst (γ : ℝ) {n m : ℕ} (hnm : n ≤ m) (ξ : ℕ → ℝ) :
    seqWick d γ m (zeroFirst n ξ) =
      (seqWick d γ m ξ).withDensity fun x => ENNReal.ofReal (tiltFirst d γ n ξ x) := by
  have hT : Measurable fun x => ENNReal.ofReal (tiltFirst d γ n ξ x) := by
    unfold tiltFirst
    exact ((Finset.measurable_sum _ fun i _ => (measurable_kernelPot _).const_mul _).const_mul γ).neg.exp.ennreal_ofReal
  rw [seqWick, seqWick, ← withDensity_mul _ (measurable_seqWickDens γ m ξ).ennreal_ofReal hT]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [seqWickDens_zeroFirst γ hnm, ENNReal.ofReal_mul (show 0 ≤ tiltFirst d γ n ξ x from (Real.exp_pos _).le),
    mul_comm]

/-- Vague limits only depend on the tail of the sequence. -/
theorem IsVagueLimitSeq.congr_eventually {μs νs : ℕ → Measure (Rd d)} {μ : Measure (Rd d)} (h : IsVagueLimitSeq μs μ)
    (he : ∀ᶠ k in atTop, νs k = μs k) : IsVagueLimitSeq νs μ :=
  ⟨h.1, fun f hf hfc => (h.2 f hf hfc).congr' (he.mono fun k hk => by simp only [hk])⟩

/-- **Changing the first `n` coordinates** multiplies the Wick GMC by `e^{−γ Σ_{i<n} ξ_i u_i}`. -/
theorem seqGMC_zeroFirst (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) :
    seqGMC d γ (zeroFirst n ξ) = (seqGMC d γ ξ).withDensity fun x => ENNReal.ofReal (tiltFirst d γ n ξ x) := by
  have hT := continuous_tiltFirst hd γ n ξ
  have hT0 : ∀ x, 0 ≤ tiltFirst d γ n ξ x := fun x => (Real.exp_pos _).le
  have hev : ∀ᶠ m in atTop, seqWick d γ m (zeroFirst n ξ) =
      (seqWick d γ m ξ).withDensity fun x => ENNReal.ofReal (tiltFirst d γ n ξ x) :=
    eventually_atTop.2 ⟨n, fun m hm => seqWick_zeroFirst γ hm ξ⟩
  by_cases hex : ∃ μ, IsVagueLimitSeq (fun m => seqWick d γ m ξ) μ
  · obtain ⟨μ, hμ⟩ := hex
    have h1 := (hμ.withDensity_ofReal hT hT0).congr_eventually hev
    rw [seqGMC, seqGMC, vagueLim_eq h1, vagueLim_eq hμ]
  · have hex' : ¬∃ μ, IsVagueLimitSeq (fun m => seqWick d γ m (zeroFirst n ξ)) μ := by
      rintro ⟨ν, hν⟩
      refine hex ⟨ν.withDensity fun x => ENNReal.ofReal (Real.exp (γ * ∑ i ∈ Finset.range n,
        ξ i * kernelPot (gsTest d i) x)), ?_⟩
      have hS : Continuous fun x => Real.exp (γ * ∑ i ∈ Finset.range n, ξ i * kernelPot (gsTest d i) x) :=
        ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_kernelPot hd _)).const_mul γ).rexp
      refine (hν.withDensity_ofReal hS fun x => (Real.exp_pos _).le).congr_eventually ?_
      refine eventually_atTop.2 ⟨n, fun m hm => ?_⟩
      have hTm : Measurable fun x => ENNReal.ofReal (tiltFirst d γ n ξ x) := hT.measurable.ennreal_ofReal
      rw [seqWick_zeroFirst γ hm ξ, ← withDensity_mul _ hTm hS.measurable.ennreal_ofReal]
      conv_lhs => rw [← withDensity_one (μ := seqWick d γ m ξ)]
      congr 1
      funext x
      simp only [Pi.mul_apply, Pi.one_apply, tiltFirst]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    rw [seqGMC, seqGMC, vagueLim_of_not hex, vagueLim_of_not hex', withDensity_zero_left]

theorem seqGMC_zeroFirst_apply_eq_zero_iff (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) (ξ : ℕ → ℝ) (U : Set (Rd d)) :
    seqGMC d γ (zeroFirst n ξ) U = 0 ↔ seqGMC d γ ξ U = 0 := by
  rw [seqGMC_zeroFirst hd γ n ξ, withDensity_apply_eq_zero'
    (continuous_tiltFirst hd γ n ξ).measurable.ennreal_ofReal.aemeasurable]
  have e : {x | ENNReal.ofReal (tiltFirst d γ n ξ x) ≠ 0} = univ := by
    ext x
    simp only [mem_setOf_eq, mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  rw [e, univ_inter]

end LBMHigherDim
