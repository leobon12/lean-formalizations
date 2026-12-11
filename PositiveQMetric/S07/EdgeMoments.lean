import PositiveQMetric.S07.BridgeMoments
import PositiveQMetric.S07.NormalizedPointMoments
import PositiveQMetric.S07.UpperPathwise

/-!
# SV-07.7 for the fine edge templates, transported to mesh `2⁻ᵐ`

Paper Lemma 7.2 / (7.4) applied to the buffered family (iii) of the
blueprint ("coordinate-neighbor copies with their fixed edge cubes"):
the template is `(0, v; B₂)` with `|v| = 1`. Through the exact split law
(translation to the site and scaling by `r = 2⁻ᵐ`), every fine edge cost
at deleted depth `m` has

`E[cost^u] ≤ M (r B_j)^u`,

which is the edge premise of SV-07.9–.11 (`upperLabel_marginal`,
`endpoint_repair_mass_moment`, `coarse_upper_moment_comparison`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox)
open scoped ENNReal

namespace PositiveQMetric

/-- The unit buffered family `(0, v; B₂)`, `|v| = 1`, with clearance one. -/
theorem unit_buffered_pair_family (d : ℕ) :
    ∃ Γ : E22BufferedFamily d {v : Space d // ‖v‖ = 1},
      ∀ v, Γ.x v = 0 ∧ Γ.y v = v.1 ∧ Γ.domain v = obox (0 : Space d) 2 := by
  let Γ : E22BufferedFamily d {v : Space d // ‖v‖ = 1} :=
    { x := fun _ => 0
      y := fun v => v.1
      domain := fun _ => obox (0 : Space d) 2
      isOpen := fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _
      R := 2 * Real.sqrt (d : ℝ) + 1
      R_pos := by positivity
      bounded := by
        intro _ z hz
        have hzbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) 2 := fun i => (hz i).le
        have hn := HigherDimLFPP.Osc.norm_sub_le_of_mem_box (by norm_num) hzbox
        simp only [sub_zero] at hn
        nlinarith
      separation := 1
      separation_pos := zero_lt_one
      separated := fun v => by simp only [sub_zero, v.2, le_refl]
      clearance := 1
      clearance_pos := zero_lt_one
      segments := 1
      segments_pos := by omega
      vertex := fun v j => if j = 0 then 0 else v.1
      start := fun _ => by simp
      finish := fun _ => by simp
      buffer := by
        intro v j hj t ht z hz
        have hj0 : j = 0 := by omega
        subst j
        simp only [ite_true, zero_add, one_ne_zero, ite_false,
          AffineMap.lineMap_apply_module', sub_zero, add_zero] at hz
        have htnorm : ‖t • (v.1 : Space d)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, v.2, mul_one]
          exact ht.2
        have hzdist : ‖z - t • (v.1 : Space d)‖ < 1 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hz
        have hnorm : ‖z‖ < 2 := by
          have hn := norm_add_le (z - t • v.1) (t • v.1)
          rw [sub_add_cancel] at hn
          linarith
        intro i
        have hi := (PiLp.norm_apply_le z i).trans_lt hnorm
        simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using hi }
  exact ⟨Γ, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The unit lattice displacement of the edge `z → nbr z i neg`. -/
def edgeVec (d : ℕ) (i : Fin d) (neg : Bool) : Space d :=
  latPt 1 (Pi.single i (if neg then -1 else 1))

theorem latPt_nbr {d : ℕ} (r : ℝ) (z : Zd d) (i : Fin d) (neg : Bool) :
    latPt r (DGZ.nbr z i neg) = latPt r z + r • edgeVec d i neg := by
  ext k
  simp only [DGZ.nbr, edgeVec, HigherDimLFPP.DGZ.latPt_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Pi.add_apply, Int.cast_add, one_mul]
  ring

theorem norm_edgeVec {d : ℕ} (i : Fin d) (neg : Bool) : ‖edgeVec d i neg‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ k : Fin d, ‖(edgeVec d i neg) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp only [edgeVec, HigherDimLFPP.DGZ.latPt_apply, Pi.single_eq_same, one_mul]
      split_ifs <;> norm_num
    · intro b _ hb
      simp only [edgeVec, HigherDimLFPP.DGZ.latPt_apply, Pi.single_eq_of_ne hb, Int.cast_zero,
        mul_zero, norm_zero]
      norm_num
    · simp
  rw [this, Real.sqrt_one]

theorem edgeVec_zero_false {d : ℕ} (hd : 0 < d) :
    edgeVec d ⟨0, hd⟩ false = HigherDimLFPP.e₁ d := by
  ext k
  simp only [edgeVec, HigherDimLFPP.DGZ.latPt_apply, one_mul, HigherDimLFPP.e₁]
  by_cases hk : (k : ℕ) = 0
  · have : k = ⟨0, hd⟩ := Fin.ext hk
    subst this
    simp
  · have hne : k ≠ ⟨0, hd⟩ := fun h => hk (by rw [h])
    simp [Pi.single_eq_of_ne hne, hk]

/-- **Fine edge moments at mesh `2⁻ᵐ`** from the template moment of SV-07.7
and the exact split law. -/
theorem fine_edge_moment_of_template
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → C(Space d, ℝ)) (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    {ξ u M : ℝ} (hu : 0 < u) (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hTemplate : ∀ (j : ℕ) (v : Space d), ‖v‖ = 1 →
      Integrable (fun ω => (lfppDistOn ξ (X j ω) (obox (0 : Space d) 2) 0 v / B j) ^ u) P ∧
      (∫ ω, (lfppDistOn ξ (X j ω) (obox (0 : Space d) 2) 0 v / B j) ^ u ∂P) ≤ M) :
    ∀ (j m : ℕ) (z : Zd d) (i : Fin d) (neg : Bool),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω) (obox (latPt (rscale m) z) (2 * rscale m))
        (latPt (rscale m) z) (latPt (rscale m) (DGZ.nbr z i neg))) ^ u ∂P) ≤
        ENNReal.ofReal (M * (rscale m * B j) ^ u) := by
  intro j m z i neg
  set r : ℝ := rscale m with hr
  have hrpos : 0 < r := rscale_pos m
  set x0 : Space d := latPt r z with hx0
  set v : Space d := edgeVec d i neg with hv
  have hBj := hB j
  have himg : (fun w => x0 + rscale m • w) '' obox (0 : Space d) 2 = obox x0 (2 * r) := by
    rw [HigherDimLQGMetric.DGZ.image_obox_smul_add x0 0 hrpos 2, smul_zero, add_zero, mul_comm]
  have hcost : ∀ ω, lfppDistOn ξ (F j m ω) (obox x0 (2 * r)) x0 (latPt r (DGZ.nbr z i neg)) =
      (r * B j) * (lfppDistOn ξ (fun w => F j m ω (x0 + rscale m • w))
        (obox (0 : Space d) 2) 0 v / B j) := by
    intro ω
    rw [latPt_nbr, ← hx0, ← hv, ← himg, bridge_fine_distance_scaling, ← hr]
    field_simp
  have hlaw := bridge_normalized_fine_law (fun n x ω => X n ω x)
    (fun n ω => (X n ω).continuous) G F hSplit ξ 2 u (B j) j m x0 v
  obtain ⟨hint, hbound⟩ := hTemplate j v (norm_edgeVec i neg)
  have hint' := hlaw.integrable_iff.mpr hint
  have hnn : ∀ ω, 0 ≤ lfppDistOn ξ (fun w => F j m ω (x0 + rscale m • w))
      (obox (0 : Space d) 2) 0 v / B j := fun ω =>
    div_nonneg (lfppDistOn_nonneg _ _ _ _ _) hBj.le
  have hpt : ∀ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω) (obox x0 (2 * r)) x0
      (latPt r (DGZ.nbr z i neg))) ^ u =
      ENNReal.ofReal ((r * B j) ^ u) * ENNReal.ofReal ((lfppDistOn ξ
        (fun w => F j m ω (x0 + rscale m • w)) (obox (0 : Space d) 2) 0 v / B j) ^ u) := by
    intro ω
    rw [hcost ω, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (hnn ω)) hu.le,
      Real.mul_rpow (by positivity) (hnn ω), ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun ω => Real.rpow_nonneg (hnn ω) _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq := hlaw.integral_eq
  rw [heq, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (by positivity)

end PositiveQMetric

#print axioms PositiveQMetric.unit_buffered_pair_family
#print axioms PositiveQMetric.fine_edge_moment_of_template
