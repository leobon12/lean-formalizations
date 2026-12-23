import NonposCharge.Proofs.S10SysA
import NonposCharge.Proofs.S10NorA

/-!
# Corollary 10.3 (`cor:certsystem`), part 4: changes of coordinates and weights

`weyl_affMet`: `w` in the coordinates `x ↦ z + r x`. `weyl_aff_exp`: the form used for the fields. `affFam`: the family of `c D(z + r ·, z + r ·)` is a Borel function of `c` and the family of `D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys

variable {d : ℕ}

theorem affMet_affMet (c c' r r' : PosReal) (z : Space d) (D : ExtMetric (Space d)) :
    affMet c r 0 (affMet c' r' z D) = affMet (c * c') (r' * r) z D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [affMet_apply, affMet_apply, affMet_apply, Nor.ofReal_mul, mul_assoc]
  simp only [zero_add, smul_smul, Positive.val_mul]

theorem affMet_back (c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) :
    affMet c⁻¹ r⁻¹ (-((r⁻¹ : PosReal) : ℝ) • z) (affMet c r z D) = D := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [affMet_apply, affMet_apply, ← mul_assoc, ← Nor.ofReal_mul, inv_mul_cancel, Positive.val_one, ENNReal.ofReal_one, one_mul]
  have h : ∀ x : Space d, z + (r : ℝ) • (-((r⁻¹ : PosReal) : ℝ) • z + ((r⁻¹ : PosReal) : ℝ) • x) = x := fun x => by
    have hr : (r : ℝ) * ((r⁻¹ : PosReal) : ℝ) = 1 := by rw [← Positive.val_mul, mul_inv_cancel, Positive.val_one]
    rw [smul_add, smul_smul, smul_smul, mul_neg, hr]; simp
  rw [h, h]

theorem weighted_affMet_le (c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) (w : Space d → ℝ) (x y : Space d) :
    (affMet c r z D).weightedDistOn (w ∘ affE r z) univ (x, y) ≤ ENNReal.ofReal c * D.weightedDistOn w univ (affE r z x, affE r z y) := by
  unfold ExtMetric.weightedDistOn weylDistOn
  simp only [ENNReal.mul_iInf_of_ne (Nor.ofReal_ne_zero c) ENNReal.ofReal_ne_top]
  refine le_iInf fun P => le_iInf fun hP => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  let Q : ℝ → Space d := (affE r z).symm ∘ D.val ∘ P
  have hQ : affE r z ∘ Q = D.val ∘ P := funext fun t => (affE r z).apply_symm_apply _
  have hcur : (affMet c r z D).IsCurve Q 0 1 := affMet_isCurve (by rw [hQ]; exact ⟨zero_le_one, hP⟩)
  have hlen : ∀ u v : ℝ, curveLength ((affMet c r z D).pt ∘ Q) u v = ENNReal.ofReal c * curveLength P u v :=
    fun u v => (affMet_len c r z D Q u v).trans (by rw [hQ]; rfl)
  have h0' : Q 0 = x := by
    change (affE r z).symm (D.val (P 0)) = x
    rw [h0]; exact (affE r z).symm_apply_apply x
  have h1' : Q 1 = y := by
    change (affE r z).symm (D.val (P 1)) = y
    rw [h1]; exact (affE r z).symm_apply_apply y
  refine iInf_le_of_le ((affMet c r z D).pt ∘ Q) (iInf_le_of_le hcur.2 (iInf_le_of_le (congrArg _ h0') (iInf_le_of_le (congrArg _ h1')
    (iInf_le_of_le (fun t _ => ⟨Q t, mem_univ _, rfl⟩) ?_))))
  refine partitionSup_le fun q => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (le_partitionSup q))
  unfold IccPartition.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  have hinf : ∀ u v, infAlong ((w ∘ affE r z) ∘ (affMet c r z D).val) ((affMet c r z D).pt ∘ Q) u v = infAlong (w ∘ D.val) P u v := fun u v => by
    have h : ((w ∘ affE r z) ∘ (affMet c r z D).val) ∘ ((affMet c r z D).pt ∘ Q) = (w ∘ D.val) ∘ P := by
      change w ∘ (affE r z ∘ Q) = _
      rw [hQ]; rfl
    unfold infAlong
    exact iInf_congr fun t => iInf_congr fun _ => congrArg ENNReal.ofReal (congrFun h t)
  rw [hlen, hinf, mul_left_comm]

theorem weyl_affMet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c r : PosReal) (z : Space d) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) : weylMet (affMet c r z D) (w ∘ affE r z) = affMet c r z (weylMet D w) := by
  have hD' := affMet_isLocallyRegular hD c r z
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [weylMet_eq ((hw.comp (continuous_affE r z)).comp hD'.continuous_val) fun x => hpos _, weylMet_eq (hw.comp hD.continuous_val) hpos]
  change (affMet c r z D).weightedDistOn (w ∘ affE r z) univ (x, y) = ENNReal.ofReal c * D.weightedDistOn w univ (affE r z x, affE r z y)
  refine le_antisymm (weighted_affMet_le c r z D w x y) ?_
  have h := weighted_affMet_le c⁻¹ r⁻¹ (-((r⁻¹ : PosReal) : ℝ) • z) (affMet c r z D) (w ∘ affE r z) (affE r z x) (affE r z y)
  have h2 : ∀ x, affE r⁻¹ (-((r⁻¹ : PosReal) : ℝ) • z) (affE r z x) = x := fun x => by
    have hr : ((r⁻¹ : PosReal) : ℝ) * (r : ℝ) = 1 := by rw [← Positive.val_mul, inv_mul_cancel, Positive.val_one]
    rw [affE_apply, affE_apply, smul_add, smul_smul, hr]; simp
  have h3 : (w ∘ affE r z) ∘ affE r⁻¹ (-((r⁻¹ : PosReal) : ℝ) • z) = w := funext fun x => by
    have hr : (r : ℝ) * ((r⁻¹ : PosReal) : ℝ) = 1 := by rw [← Positive.val_mul, mul_inv_cancel, Positive.val_one]
    simp only [Function.comp_apply, affE_apply, smul_add, smul_smul, mul_neg, hr]
    simp
  rw [affMet_back, h2, h2, h3] at h
  refine (mul_le_mul' (le_refl (ENNReal.ofReal c)) h).trans ?_
  rw [← mul_assoc, ← Nor.ofReal_mul, mul_inv_cancel, Positive.val_one, ENNReal.ofReal_one, one_mul]

theorem continuous_expf (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) : Continuous fun x => Real.exp (ξ * f x) :=
  Real.continuous_exp.comp (continuous_const.mul hf)

theorem weyl_add {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (ξ : ℝ) {f g : Space d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    weylMet (weylMet D fun x => Real.exp (ξ * f x)) (fun x => Real.exp (ξ * g x)) = weylMet D fun x => Real.exp (ξ * (f x + g x)) := by
  rw [weylMet_weylMet hD (continuous_expf ξ hf) (fun _ => Real.exp_pos _) (continuous_expf ξ hg) fun _ => Real.exp_pos _]
  congr 1
  funext x
  rw [← Real.exp_add]; congr 1; ring

theorem weyl_add_const {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (ξ k : ℝ) {f : Space d → ℝ} (hf : Continuous f) :
    (weylMet D fun x => Real.exp (ξ * (f x + k))) = smulMet (expPos (ξ * k)) (weylMet D fun x => Real.exp (ξ * f x)) := by
  rw [← weyl_add hD ξ hf (continuous_const (y := k))]
  exact Nor.weylMet_const (weylMet_isLocallyRegular hD (continuous_expf ξ hf) fun _ => Real.exp_pos _) (expPos (ξ * k))

/-- The weight `e^{ξg}` in the coordinates `x ↦ z + r x`, if `f(z + r x) + g(x) = f'(z + r x) + k`. -/
theorem weyl_aff_exp {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c r : PosReal) (z : Space d) (ξ k : ℝ) {f f' g : Space d → ℝ}
    (hf : Continuous f) (hf' : Continuous f') (h : ∀ x, f (z + (r : ℝ) • x) + g x = f' (z + (r : ℝ) • x) + k) :
    weylMet (affMet c r z (weylMet D fun x => Real.exp (ξ * f x))) (fun x => Real.exp (ξ * g x)) =
      affMet (c * expPos (ξ * k)) r z (weylMet D fun x => Real.exp (ξ * f' x)) := by
  let g' : Space d → ℝ := fun y => f' y + k - f y
  have hg' : Continuous g' := (hf'.add continuous_const).sub hf
  have h1 : (fun x => Real.exp (ξ * g x)) = (fun y => Real.exp (ξ * g' y)) ∘ affE r z := funext fun x => by
    change _ = Real.exp (ξ * (f' (z + (r : ℝ) • x) + k - f (z + (r : ℝ) • x)))
    rw [← h x]; congr 2; ring
  rw [h1, weyl_affMet (weylMet_isLocallyRegular hD (continuous_expf ξ hf) fun _ => Real.exp_pos _) c r z (continuous_expf ξ hg') fun _ => Real.exp_pos _,
    weyl_add hD ξ hf hg']
  have h2 : (fun x => Real.exp (ξ * (f x + g' x))) = fun x => Real.exp (ξ * (f' x + k)) := funext fun x => by
    congr 2; change f x + (f' x + k - f x) = _; ring
  rw [h2, weyl_add_const hD ξ k hf', Nor.affMet_smulMet]

/-! ### Families in new coordinates -/

theorem polycube_isConnected (F : Polycube d) : IsConnected (F : Set (Space d)) := by
  refine F.2.2.subset_closure interior_subset ?_
  obtain ⟨T, hT⟩ := F.2.1
  intro x hx
  rw [hT] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
  have h1 := (convex_gridCube (q.1 : ℝ) q.2).closure_interior_eq_closure_of_nonempty_interior (interior_gridCube_nonempty _ _)
  have h2 : x ∈ closure (interior (gridCube (q.1 : ℝ) q.2)) := h1 ▸ subset_closure hxq
  refine closure_mono (interior_mono ?_) h2
  rw [hT]
  exact subset_iUnion₂ (s := fun (q : ℤ × Zd d) (_ : q ∈ T) => gridCube (q.1 : ℝ) q.2) q hq

variable {U : Set (Space d)}

/-- `(x,y) ↦ outD m (z + rF) (z + r x) (z + r y)` as an element of `LSC(F)`. -/
def pullF (r : PosReal) (z : Space d) (F : Polycube d) (m : Fam U) : LSCOn F.1 :=
  ⟨fun p => outD m (affE r z '' F) (affE r z p.1) (affE r z p.2), lsc_outD continuous_const (fun _ _ => isOpen_const)
    ((continuous_affE r z).comp (continuous_subtype_val.comp continuous_fst)) ((continuous_affE r z).comp (continuous_subtype_val.comp continuous_snd))⟩

theorem measurable_pullF (r : PosReal) (z : Space d) (F : Polycube d) : Measurable (pullF r z F : Fam U → LSCOn F.1) := by
  refine S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : LowerSemicontinuous fun q : Fam U × K => outD q.1 (affE r z '' F) (affE r z (q.2 : F.1 × F.1).1) (affE r z (q.2 : F.1 × F.1).2) :=
    lsc_outD continuous_fst (fun _ _ => isOpen_const) ((continuous_affE r z).comp (by fun_prop)) ((continuous_affE r z).comp (by fun_prop))
  have h2 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h1).measurable
  simp only [iInf_subtype']
  exact h2

/-- The family of `c D(z + r ·, z + r ·)`. -/
def affFam (r : PosReal) (z : Space d) (q : PosReal × Fam U) : FamU d := fun F => Nor.smulLSC q.1 (pullF r z F.1 q.2)

theorem measurable_affFam (r : PosReal) (z : Space d) : Measurable (affFam r z : PosReal × Fam U → FamU d) := by
  refine measurable_pi_iff.2 fun F => ?_
  exact (Nor.continuous_smulLSC F.1.1).measurable.comp (measurable_fst.prodMk ((measurable_pullF r z F.1).comp measurable_snd))

theorem famU_affMet (hU : IsOpen U) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (c r : PosReal) (z : Space d)
    (h : affE r z '' annU ⊆ U) : famU (affMet c r z D) = affFam r z (c, famO U D) := by
  funext F
  refine Appendix.EpigraphFun.ext fun p => ?_
  change (affMet c r z D).fam F.1 p = ENNReal.ofReal c * outD (famO U D) (affE r z '' F.1) (affE r z p.1) (affE r z p.2)
  rw [(affMet_isLocallyRegular hD c r z).fam_apply, affMet_intDist, outD_famO hU hD (F.1.isCompact.image (continuous_affE r z))
    ((polycube_isConnected F.1).image _ (continuous_affE r z).continuousOn) ((image_mono F.2).trans h)]

end NonposCharge.Proofs.Sys
