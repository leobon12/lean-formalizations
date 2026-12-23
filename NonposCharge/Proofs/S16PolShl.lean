import NonposCharge.Defs.S05
import NonposCharge.Defs.S16
import NonposCharge.Proofs.S14Tai
import NonposCharge.Proofs.S11FinA
import NonposCharge.Proofs.S02Ind

/-!
# Lemma 16.13 (`lem:polarcell`): the variable of the shell

`shellD D` is the distance of `∂C_1` and `∂C_2` for the internal metric of `D` on `C_2 \ C_1°`. The shell is compact, so `D ↦ shellD D` is lsc on lsc metrics; no polycubes are needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The distance of `∂C_1` and `∂C_2` in the closed shell between them. -/
def shellD (D : ExtMetric (Space d)) : ℝ≥0∞ := intSetDist D (cbox 0 2 \ obox 0 1) (lsph 0 1) (lsph 0 2)

theorem measurable_shellD : Measurable fun D : LSCMetric (Space d) => shellD D.toExtMetric := by
  have hU : IsCompact (cbox (0 : Space d) 2 \ obox 0 1) := (isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)
  have : CompactSpace (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2 : Set (Space d × Space d)) :=
    isCompact_iff_compactSpace.1 ((isCompact_lsph' _ _).prod (isCompact_lsph' _ _))
  have h := (Appendix.lowerSemicontinuous_iInf_compact_parameter ((lsc_internal_joint hU).comp
    (g := fun q : LSCMetric (Space d) × (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2 : Set (Space d × Space d)) => (q.1, q.2.1))
      (by fun_prop))).measurable
  convert h using 2 with D
  rw [shellD, intSetDist, iInf_subtype, iInf_prod]
  simp only [mem_prod, iInf_and]
  refine iInf_congr fun x => ?_
  rw [iInf_comm]
  rfl

theorem one_le_sep {x y : Space d} (hx : x ∈ lsph (0 : Space d) 1) (hy : y ∈ lsph (0 : Space d) 2) : y ∈ (obox x (1 / 4))ᶜ := fun h =>
  hy.2 fun i => by
    have h1 := hx.1 i
    have h2 := h i
    have h3 := abs_add_le (y i - x i) (x i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h3
    linarith

theorem shellD_pos (D : LSCMetric (Space d)) : 0 < shellD D.toExtMetric := by
  refine (iInf_compact_pos D ((isCompact_lsph' (0 : Space d) 1).prod (isCompact_lsph' (0 : Space d) 2)) fun p hp h => ?_).trans_le ?_
  · refine one_le_sep hp.1 hp.2 fun i => ?_
    rw [h, sub_self, abs_zero]; norm_num
  · exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le (α := ℝ≥0∞) (x, y) ⟨hx, hy⟩).trans (le_intDist D.toExtMetric _ x y)

theorem tail_le_shellD (D : ExtMetric (Space d)) : ⨅ x ∈ cbox (0 : Space d) 3, ⨅ y ∈ (obox x (1 / 4))ᶜ, D (x, y) ≤ shellD D :=
  le_iInf₂ fun x hx => le_iInf₂ fun y hy =>
    ((iInf₂_le x (cbox_mono _ (by norm_num) hx.1)).trans (iInf₂_le y (one_le_sep hx hy))).trans (le_intDist _ _ _ _)

/-- Scaling: the shell about `z` with radii `r`, `2r`. -/
theorem shellD_affMet_le (c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) :
    ENNReal.ofReal ((c : ℝ)⁻¹) * shellD (affMet c r z D) ≤ intSetDist D (cbox z (2 * r) \ obox z r) (lsph z r) (lsph z (2 * r)) := by
  have hr : (0 : ℝ) < r := r.2
  have hc : (0 : ℝ) < c := c.2
  have hcoord : ∀ (x : Space d) (i : Fin d), |affE r z x i - z i| = r * |x i - (0 : Space d) i| := fun x i => by
    rw [affE_coord, add_sub_cancel_left, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos hr]
  have hcb : ∀ (x : Space d) (ϱ : ℝ), affE r z x ∈ cbox z (ϱ * r) ↔ x ∈ cbox (0 : Space d) ϱ := fun x ϱ =>
    forall_congr' fun i => by rw [hcoord, mul_comm, mul_le_mul_iff_left₀ hr]
  have hob : ∀ (x : Space d) (ϱ : ℝ), affE r z x ∈ obox z (ϱ * r) ↔ x ∈ obox (0 : Space d) ϱ := fun x ϱ =>
    forall_congr' fun i => by rw [hcoord, mul_comm, mul_lt_mul_iff_left₀ hr]
  have hsp : ∀ (x : Space d) (ϱ : ℝ), affE r z x ∈ lsph z (ϱ * r) ↔ x ∈ lsph (0 : Space d) ϱ := fun x ϱ =>
    and_congr (hcb x ϱ) (not_congr (hob x ϱ))
  have hU : affE r z '' (cbox 0 2 \ obox 0 1) = cbox z (2 * r) \ obox z r := by
    ext w
    obtain ⟨x, rfl⟩ := (affE r z).surjective w
    rw [(affE r z).injective.mem_set_image]
    refine and_congr (hcb x 2).symm (not_congr ?_)
    rw [← hob x 1, one_mul]
  refine le_iInf₂ fun x' hx' => le_iInf₂ fun y' hy' => ?_
  obtain ⟨x, rfl⟩ := (affE r z).surjective x'
  obtain ⟨y, rfl⟩ := (affE r z).surjective y'
  have hx : x ∈ lsph (0 : Space d) 1 := (hsp x 1).1 (by rwa [one_mul])
  have hy : y ∈ lsph (0 : Space d) 2 := (hsp y 2).1 hy'
  calc ENNReal.ofReal ((c : ℝ)⁻¹) * shellD (affMet c r z D)
      ≤ ENNReal.ofReal ((c : ℝ)⁻¹) * intDist (affMet c r z D) (cbox 0 2 \ obox 0 1) x y := mul_le_mul' le_rfl ((iInf₂_le x hx).trans (iInf₂_le y hy))
    _ = _ := by
      rw [affMet_intDist, hU, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

variable [NeZero d] {K : NoiseKernel d}

/-- `H_{0,∞} - H_t` and `H_t` have orthogonal vectors. -/
theorem inner_fineVector_bandKer (K : NoiseKernel d) (b : Scale) {t : ℝ} (hb : b.1 ≤ (2 : ℝ) ^ (-t)) (φ : Test d) (x : Space d) :
    ⟪fineVector K b φ, bandKer K 0 t x⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_fineVector K b φ,
    HigherDimLFPP.coeFn_bandVec K.2 (Real.rpow_pos_of_pos two_pos (-t)) ((2 : ℝ) ^ (-(0 : ℝ))) x] with p e1 e2
  rw [e1, e2, KernelBand.wnsFn, HigherDimLFPP.bandKernel]
  by_cases hp : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_notMem (s := Ioo ((2 : ℝ) ^ (-t)) _) (fun h => lt_irrefl _ ((hp.2.trans_le hb).trans h.1)), inner_zero_right]; rfl
  · rw [indicator_of_notMem hp, inner_zero_left]; rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The fine field of the noise `W^{z,m}` is independent of `H_m`. -/
theorem zoom_indep (S : Setup K P) (z : Space d) (m : ℕ) {F : Ω → Distribution d}
    (hF : IsFineVersion P (fun v ω => S.W (noiseSim (m : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ F) :
    IndepFun (S.sharp m) F P := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h := S.whiteNoise.indepFun_of_ae_eq (fun x => bandKer K 0 m x)
    (fun j : ℕ × ℕ => noiseSim (m : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) (fineVector K ⟨1, zero_lt_one⟩ (distGen ⊤ j)))
    (fun x j => by
      rw [noiseSim, simL2_fineVector K _ z _ (b' := scaleOf m) (by rw [mul_one]; rfl), inner_smul_right, real_inner_comm,
        inner_fineVector_bandKer K _ le_rfl, mul_zero])
    (X := fun x => S.H 0 m x) (Y := fun j ω => F ω (distGen ⊤ j)) (fun x => (S.band_le hm0).ae_eq x) fun j => hF.ae_pairing _
  have h1 : MeasurableSpace.comap (S.sharp m) inferInstance ≤ MeasurableSpace.comap (fun ω x => S.H 0 m x ω) MeasurableSpace.pi := by
    refine Measurable.comap_le ?_
    let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω x => S.H 0 m x ω) MeasurableSpace.pi
    exact ContinuousMap.measurable_iff_eval.2 fun x => (measurable_pi_apply x).comp (comap_measurable _)
  have h2 : MeasurableSpace.comap F inferInstance ≤ MeasurableSpace.comap (fun ω j => F ω (distGen ⊤ j)) MeasurableSpace.pi := by
    rw [show (inferInstance : MeasurableSpace (Distribution d)) = _ from distOn_measurableSpace_eq_comap ⊤, MeasurableSpace.comap_comp]
    exact le_rfl
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h h2) h1

/-- `𝖳_{m,z} ≥ 2^{-ξqm} 𝖳'`, where `𝖳'` is the shell variable of the noise `W^{z,m}` (Lemma 14.2(b)). -/
theorem cellCross_ge (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) (S : Setup K P) (z : Space d) (m : ℕ) {F : Ω → Distribution d}
    (hF : IsFineVersion P (fun v ω => S.W (noiseSim (m : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ F) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (ξ * (-charge K ξ * (m * Real.log 2)))) * shellD (X (F ω)).toExtMetric ≤ S.cellCross ξ X m z ω := by
  filter_upwards [(axioms_structure hd K hξ hq hX S).2.1 z m F hF] with ω h
  rw [← h, zoomMet]
  have h1 := shellD_affMet_le (twoPow (m : ℝ) * (twoPow (chi K ξ * m))⁻¹) (twoPow (-(m : ℝ))) z
    (weylMet (S.barMet X ω) fun x => Real.exp (-ξ * S.H 0 m x ω))
  have e1 : ((twoPow (m : ℝ) * (twoPow (chi K ξ * m))⁻¹ : PosReal) : ℝ)⁻¹ = Real.exp (ξ * (-charge K ξ * (m * Real.log 2))) := by
    change ((2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (chi K ξ * m))⁻¹)⁻¹ = _
    rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_neg two_pos.le, Real.rpow_def_of_pos two_pos, chi]
    congr 1; ring
  have e2 : (2 : ℝ) * ((twoPow (-(m : ℝ)) : PosReal) : ℝ) = (2 : ℝ) ^ (1 - (m : ℝ)) := by
    change (2 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = _
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  rw [e1, e2] at h1
  exact h1

/-- The tail of `-log 𝖳'` at `0`, uniform in the setup, `z` and `m`. -/
theorem exists_shell_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (m : ℕ) (F : Ω → Distribution d),
        IsFineVersion P (fun v ω => S.W (noiseSim (m : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ F →
          ∀ v : ℝ, 0 ≤ v → P {ω | v < -Real.log (shellD (X (F ω)).toExtMetric).toReal} ≤
            ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  obtain ⟨c, C, hc, hC, h⟩ := axioms_inverse_tail hd K hξ hq hX
  refine ⟨c, C, hc, hC, fun {Ω} _ {P} S z m F hF v hv => ?_⟩
  obtain ⟨S₁, hS₁⟩ := Setup.exists_setup (S.whiteNoise.comp_linearIsometryEquiv (noiseSim (m : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)))) K
  have hF₁ : IsFineVersion P S₁.W K ⟨1, zero_lt_one⟩ F := by rw [hS₁]; exact hF
  refine (measure_mono_ae ?_).trans (h S₁ v hv)
  filter_upwards [S01.fineVersion_ae_eq S₁.fine hF₁] with ω h1 (h2 : v < _)
  refine (tail_le_shellD _).trans_lt ?_
  change shellD (X (S₁.Hfine ω)).toExtMetric < _
  rw [h1]
  set T := shellD (X (F ω)).toExtMetric with hT
  have h3 : Real.log T.toReal < -v := by linarith
  have h4 : T ≠ ∞ := fun h => by rw [h, ENNReal.toReal_top, Real.log_zero] at h3; linarith
  have h5 : 0 < T.toReal := ENNReal.toReal_pos (shellD_pos _).ne' h4
  rw [← ENNReal.ofReal_toReal h4]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 ((Real.log_lt_iff_lt_exp h5).1 h3)

end NonposCharge.Proofs
