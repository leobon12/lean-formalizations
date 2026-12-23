import NonposCharge.Proofs.S14SysD
import NonposCharge.Proofs.S14SysE

/-!
# Proposition 14.4 (`prop:axsystem`): the comparison system

`ax_bounds` is (S6) and `ax_certified` is (S5) for the law of `(W, D̄, Ē)`; with `S14SysA`, `S14SysB` they give the proposition.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys14
open S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X D : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {B B' : Noise d → ExtMetric (Space d)}

omit [NeZero d] in
theorem uFun_nonneg (ξ q : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) (x : Space d) : 0 ≤ uFun ξ q η l x :=
  mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.exp_pos _).le

/-- **(S6)** for `(D̄, Ē)` on the space of noises. -/
theorem bounds_pair (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D)
    (hB : IsBar S X B) (hB' : IsBar S D B') :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ b J : ℕ, 1 ≤ J →
      noiseLaw S {w | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l ∧
        ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l x) ≤
              labelMet ξ (fun j => twoPow (chi K ξ * j)) (fun i => (lev S w i : Space d → ℝ)) (B w) 0 b (x, y) ∧
            ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (fun i => (lev S w i : Space d → ℝ)) 0 b) l x) ≤
              labelMet ξ (fun j => twoPow (chi K ξ * j)) (fun i => (lev S w i : Space d → ℝ)) (B' w) 0 b (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨Cs, hCs, h⟩ := bounds_noise hd hξ hq hD hB'
  refine ⟨Cs, hCs, fun K' hK' => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h K' hK'
  obtain ⟨C₂, hC₂, h2⟩ := tail_noise hd hξ hq hX hB (zero_le_one.trans hK')
  refine ⟨C₁ + C₂ + 1, by positivity, fun b J hJ => ?_⟩
  have h3 := (measure_union_le (μ := noiseLaw S) _ _).trans (add_le_add (h1 b J hJ) (h2 b J))
  have hp : 0 < (2 : ℝ) ^ (-(K' * J)) := Real.rpow_pos_of_pos two_pos _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at h3
  refine (measure_mono fun w hw => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hp.le)))
  by_contra hno
  rw [mem_union, not_or] at hno
  have g1 := not_not.1 hno.1
  have g2 := not_not.1 hno.2
  have i1 : (C₁ + C₂ + 1)⁻¹ ≤ C₁⁻¹ := inv_anti₀ hC₁ (by linarith)
  have i2 : (C₁ + C₂ + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine hw fun l hl => ⟨(g1 l hl).1, fun x hx y hy => ⟨?_, ?_⟩⟩
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (lower_det hξ (q := charge K ξ) rfl (hB.regular w) (lev S w) (g1 l hl).1.2.1 (g2 l hl) hx hy)
    exact mul_le_of_le_one_left (uFun_nonneg _ _ _ _ _) i2
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right i1 (uFun_nonneg _ _ _ _ _))).trans ((g1 l hl).2 x hx y hy)

/-- **(S5)** for `(D̄, Ē)` on the space of noises. -/
theorem cert_pair (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D)
    (hB : IsBar S X B) (hB' : IsBar S D B') {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ L : ℕ, ∀ b : ℕ, noiseLaw S {w | ¬ LabelCertified ξ (charge K ξ) (fun j => twoPow (chi K ξ * j)) (fun j => twoPow (chi K ξ * j))
      (fun i => (lev S w i : Space d → ℝ)) (B w) (B' w) L ⊤ 0 b} ≤ ENNReal.ofReal p₀ := by
  obtain ⟨L₁, h1⟩ := cert_noise hd hξ hq hD hB' (half_pos hp₀)
  obtain ⟨Cs, -, h2⟩ := bounds_pair hd hξ hq hX hD hB hB'
  obtain ⟨C, hC, h2⟩ := h2 1 le_rfl
  have ht : Tendsto (fun L : ℕ => C * (2 : ℝ) ^ (-(1 * (L : ℝ)))) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at h
    refine h.congr fun L => ?_
    rw [one_mul, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
  obtain ⟨L, hL, hLt⟩ := ((eventually_ge_atTop (max (max L₁ 1) ⌈C⌉₊)).and (ht.eventually (eventually_lt_nhds (half_pos hp₀)))).exists
  have hL₁ : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLC : C ≤ L := (Nat.le_ceil C).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  refine ⟨L, fun b => ?_⟩
  have h3 := (measure_union_le (μ := noiseLaw S) _ _).trans (add_le_add (h1 b) ((h2 b L hL1).trans (ENNReal.ofReal_le_ofReal hLt.le)))
  rw [← ENNReal.ofReal_add (half_pos hp₀).le (half_pos hp₀).le, add_halves] at h3
  refine (measure_mono fun w hw => ?_).trans h3
  by_contra hno
  rw [mem_union, not_or] at hno
  have g1 : Certified _ _ _ _ _ _ _ := not_not.1 hno.1
  have g2 := not_not.1 hno.2
  have g := Certified.mono g1 hL₁
  refine hw ⟨g.one_le, g.bound, fun l hl hn Y hY x hx y hy hxy => ?_, g.connect, g.cubes, g.coarse⟩
  rcases hY with rfl | rfl
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (((g2 l hl).2 x hx.1 y hxy).1.trans (le_intDist _ _ _ _))
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hLC) (uFun_nonneg _ _ _ _ _)
  · exact g.lower l hl hn _ (Or.inr rfl) x hx y hy hxy

/-- The scale data of Proposition 14.4 with the law on the space of noises. -/
def data (K : NoiseKernel d) (ξ : ℝ) (S : Setup K P) (B B' : Noise d → ExtMetric (Space d)) : ScaleData d Unit where
  shift := id
  kD j _ := twoPow (chi K ξ * j)
  kE j _ := twoPow (chi K ξ * j)
  law _ := (noiseLaw S).map (trp B B')

theorem axData_eq (hB : IsBar S X B) (hB' : IsBar S D B') : S.axData ξ X D = data K ξ S B B' := by
  have h : (S.axData ξ X D).law = (data K ξ S B B').law := funext fun u => law_eq hB hB' ξ u
  exact congrArg (fun l => (⟨id, fun j _ => twoPow (chi K ξ * j), fun j _ => twoPow (chi K ξ * j), l⟩ : ScaleData d Unit)) h

theorem data_family (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D)
    (hB : IsBar S X B) (hB' : IsBar S D B') : IsScaleFamily K ξ (data K ξ S B B') where
  noise _ := ax_noise hB hB'
  regular _ := ax_regular hB hB'
  cocycle k hk := ax_cocycle K ξ k (by rcases hk with rfl | rfl <;> rfl)
  cameronMartin _ v := ax_cameronMartin hd hξ hq hX hD.1 hB hB' v
  scaling _ V j z hz := ax_scaling hd hξ hq hX hD.1 hB hB' V.1 V.2 j z hz
  local_indep _ V R hR m U j hU hdis := ax_local hd hξ hq hX hD.1 hB hB' V.1 V.2 R hR m U j hU hdis
  certified p₀ hp₀ := by
    obtain ⟨L, hL⟩ := cert_pair hd hξ hq hX hD hB hB' hp₀
    exact ⟨L, fun _ V b => law_le hB hB' V.1 V.2 (fun f D E => LabelCertified ξ (charge K ξ) (fun j => twoPow (chi K ξ * j)) (fun j => twoPow (chi K ξ * j)) f D E L ⊤ 0 b) (hL b)⟩
  bounds := by
    obtain ⟨Cs, hCs, h⟩ := bounds_pair hd hξ hq hX hD hB hB'
    refine ⟨Cs, hCs, fun K' hK' => ?_⟩
    obtain ⟨C, hC, h⟩ := h K' hK'
    exact ⟨C, hC, fun _ V b J hJ => law_le hB hB' V.1 V.2 (fun f D E => ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta f 0 b) l ∧
      ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta f 0 b) l x) ≤ labelMet ξ (fun j => twoPow (chi K ξ * j)) f D 0 b (x, y) ∧
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta f 0 b) l x) ≤ labelMet ξ (fun j => twoPow (chi K ξ * j)) f E 0 b (x, y)) (h b J hJ)⟩

end NonposCharge.Proofs.Sys14

namespace NonposCharge.Proofs
open Sys14

variable {d : ℕ} [NeZero d]

/-- **Proposition 14.4** (`prop:axsystem`): the data with `𝔒 = {ω₀}`, `κ_j = κ'_j = 2^{χj}`, `Π = δ_{ω₀}` and the law of `(W, D̄, Ē)` are a scale system. -/
theorem comparison_scaleSystem (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X D : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsLimitMetric K ξ D)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    IsScaleSystem K ξ (S.axData ξ X D) (Measure.dirac ()) := by
  obtain ⟨B, hB⟩ := exists_bar hd hξ hX S
  obtain ⟨B', hB'⟩ := exists_bar hd hξ hD.1 S
  rw [axData_eq hB hB']
  exact { data_family hd hξ hq hX hD hB hB' with
    borel := inferInstance
    measurable_kD := fun j => measurable_const
    measurable_kE := fun j => measurable_const
    measurable_law := measurable_const
    probability := inferInstance
    invariant := MeasurePreserving.id _ }

end NonposCharge.Proofs
