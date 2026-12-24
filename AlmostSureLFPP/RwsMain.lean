import AlmostSureLFPP.RwsTop

/-!
# C7: rows form a scale family as soon as (S5), (S6) hold

`main`: C7 from C6. (S1) for the cutoffs is `IsSch.ratio`: `κ^E_j / κ^D_j ∈ [C^{-2}, C²]`, and `κ^D_j = 2^{χ_D j}` exactly.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Rws
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

section Sys
variable (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ)

theorem iter_law (j : ℕ) : ∀ (i : ℕ) (e : rowSet S θ ψ D o a ρ v), ((rowSys S θ ψ D o a ρ v).shift^[j] e).1.2.2 i = e.1.2.2 (i + j) := by
  induction j with
  | zero => exact fun i e => rfl
  | succ j ih => exact fun i e => by rw [Function.iterate_succ_apply, ih]; rfl

theorem iter_kap (k : ℕ → rowSet S θ ψ D o a ρ v → PosReal) (hk : k = (rowSys S θ ψ D o a ρ v).kD ∨ k = (rowSys S θ ψ D o a ρ v).kE) (h0 : ∀ e, k 0 e = 1) :
    ∀ (i j : ℕ) (e : rowSet S θ ψ D o a ρ v), k (i + j) e = k i e * k j ((rowSys S θ ψ D o a ρ v).shift^[i] e) := by
  have h1 : ∀ (j : ℕ) (e : rowSet S θ ψ D o a ρ v), k j ((rowSys S θ ψ D o a ρ v).shift e) = k (j + 1) e * (k 1 e)⁻¹ := by
    rcases hk with rfl | rfl <;> exact fun j e => rfl
  intro i
  induction i with
  | zero => intro j e; simp [h0]
  | succ i ih =>
    intro j e
    rw [Function.iterate_succ_apply]
    have e1 := ih j ((rowSys S θ ψ D o a ρ v).shift e)
    rw [h1, h1] at e1
    have e2 : k (i + 1 + j) e = k (i + j + 1) e := by rw [add_right_comm]
    rw [e2]
    calc k (i + j + 1) e = k (i + j + 1) e * (k 1 e)⁻¹ * k 1 e := by group
      _ = k (i + 1) e * (k 1 e)⁻¹ * k j ((rowSys S θ ψ D o a ρ v).shift^[i] ((rowSys S θ ψ D o a ρ v).shift e)) * k 1 e := by rw [e1]
      _ = _ := by rw [mul_right_comm, inv_mul_cancel_right]

/-- the ratios of `D` are exact -/
theorem kD_eq (j : ℕ) (e : rowSet S θ ψ D o a ρ v) : (rowSys S θ ψ D o a ρ v).kD j e = twoPow (chi K ψ * j) := by
  obtain ⟨m, t, -, -, -, -, h⟩ := e.2
  exact tendsto_nhds_unique ((((continuous_apply j).comp continuous_fst).tendsto e.1).comp h) tendsto_const_nhds

theorem kE_zero (e : rowSet S θ ψ D o a ρ v) : (rowSys S θ ψ D o a ρ v).kE 0 e = 1 := by
  obtain ⟨m, t, -, -, -, -, h⟩ := e.2
  refine tendsto_nhds_unique ((((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).tendsto e.1).comp h) (tendsto_const_nhds.congr fun n => ?_)
  change 1 = toPos (a (m n) (dep (t n - ((0 : ℕ) : ℝ≥0) : ℝ≥0))) * (toPos (a (m n) (dep (t n))))⁻¹
  rw [Nat.cast_zero, tsub_zero, mul_inv_cancel]

end Sys

theorem family [IsProbabilityMeasure P] (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) (hq : charge K ψ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (hD' : IsStrongExpMetric ψ (charge K ψ) D) (S : Setup K P) {θ : Bool}
    {B : Noise d → ExtMetric (Space d)} (hB : Sys14.IsBar S D B) {o : ℕ → Option (Mollifier d)} {a : ℕ → Scale → ℝ} {ρ v : ℕ → ℝ} (hdat : Dat S θ o a ρ)
    (hlo : ∀ e ∈ rowSet S θ ψ D o a ρ v, ∀ j, ∀ᵐ p ∂(e.2.2 j).toMeasure, LimO p.2.1 ∧ LimO p.2.2) {C : ℝ} (hC : 1 ≤ C)
    (hcmp : ∀ e ∈ rowSet S θ ψ D o a ρ v, ∀ j, ∀ᵐ p ∂(e.2.2 j).toMeasure, ∀ x, famMet p.2.2 x ≤ ENNReal.ofReal C * famMet p.2.1 x ∧ famMet p.2.1 x ≤ ENNReal.ofReal C * famMet p.2.2 x)
    (h5 : S5 K ψ (rowSys S θ ψ D o a ρ v)) (h6 : S6 K ψ (rowSys S θ ψ D o a ρ v)) : IsScaleFamily K ψ (rowSys S θ ψ D o a ρ v) := by
  have hC0 : 0 < C := by linarith
  have hsch : ∀ e : rowSet S θ ψ D o a ρ v, ∃ (E : ℕ → ℕ → Noise d → ExtMetric (Space d)) (k : ℕ → ℕ → PosReal), IsSch (setup₀ S) ψ (fun _ _ => B) E (fun _ j => twoPow (chi K ψ * j)) k e.1.1 e.1.2.1 e.1.2.2 :=
    fun e => sch_of_mem hd hψ hq hD' S hB hdat e.2 (hlo e.1 e.2)
  have hrat : ∀ (j : ℕ) (e : rowSet S θ ψ D o a ρ v), ((rowSys S θ ψ D o a ρ v).kE j e : ℝ) ≤ C ^ 2 * (2 : ℝ) ^ (chi K ψ * j) ∧ (2 : ℝ) ^ (chi K ψ * j) ≤ C ^ 2 * (rowSys S θ ψ D o a ρ v).kE j e := fun j e => by
    obtain ⟨E, k, H⟩ := hsch e
    have h1 := H.ratio hψ hC0 (hcmp e.1 e.2) (G := univ) .univ (by rw [measure_univ]; exact one_ne_zero) ((sch_fin hB.regular H (bar_fin hd hψ hD hD' S hB)).mono fun p hp _ => hp) j
    have h2 : e.1.1 j = twoPow (chi K ψ * j) := kD_eq S θ ψ D o a ρ v j e
    rw [h2] at h1
    exact h1
  refine ⟨fun e => ?_, fun e => ?_, fun k hk => ?_, fun e u => ?_, fun e V j z hz => ?_, fun e V R hR m U j hU hdis => ?_, h5, h6⟩
  · obtain ⟨E, k, H⟩ := hsch e; exact H.law_noise 0
  · obtain ⟨E, k, H⟩ := hsch e; exact H.law_reg 0
  · have h0 : ∀ e, k 0 e = 1 := fun e => by
      rcases hk with rfl | rfl
      · rw [kD_eq]; refine Subtype.ext ?_
        change (2 : ℝ) ^ (chi K ψ * ((0 : ℕ) : ℝ)) = 1
        rw [Nat.cast_zero, mul_zero, Real.rpow_zero]
      · exact kE_zero S θ ψ D o a ρ v e
    refine ⟨h0, iter_kap S θ ψ D o a ρ v k hk h0, fun δ hδ => ⟨C ^ 2, by positivity, fun j e => ?_⟩⟩
    have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have p0 : (0 : ℝ) < (2 : ℝ) ^ (chi K ψ * j) := Real.rpow_pos_of_pos two_pos _
    have p1 : (2 : ℝ) ^ ((chi K ψ - δ) * j) ≤ (2 : ℝ) ^ (chi K ψ * j) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have p2 : (2 : ℝ) ^ (chi K ψ * j) ≤ (2 : ℝ) ^ ((chi K ψ + δ) * j) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have key : (k j e : ℝ) ≤ C ^ 2 * (2 : ℝ) ^ (chi K ψ * j) ∧ (2 : ℝ) ^ (chi K ψ * j) ≤ C ^ 2 * k j e := by
      rcases hk with rfl | rfl
      · rw [kD_eq]
        exact ⟨le_mul_of_one_le_left p0.le hC2, le_mul_of_one_le_left p0.le hC2⟩
      · exact hrat j e
    refine ⟨?_, key.1.trans (mul_le_mul_of_nonneg_left p2 (by positivity))⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    exact p1.trans key.2
  · obtain ⟨E, k, H⟩ := hsch e; exact H.cam hψ u
  · obtain ⟨E, k, H⟩ := hsch e
    have h1 := H.scl hψ V.1 V.2 j z hz
    have h2 : (rowSys S θ ψ D o a ρ v).law ((rowSys S θ ψ D o a ρ v).shift^[j] e) = law (e.1.2.2 j) := by
      have h3 := iter_law S θ ψ D o a ρ v j 0 e
      rw [zero_add] at h3
      change law (((rowSys S θ ψ D o a ρ v).shift^[j] e).1.2.2 0) = _
      rw [h3]
    rw [h2]; exact h1
  · obtain ⟨E, k, H⟩ := hsch e; exact H.lcl hψ V.1 V.2 R hR m U j hU hdis

/-- **C7** from C6 -/
theorem main (d : ℕ) [NeZero d] (h6 : Rws.StC6 d) : Rws.StC7 d := by
  intro hd K
  obtain ⟨p₀, hp₀, h6⟩ := h6 hd K
  refine ⟨p₀, hp₀, fun ψ q D s hψ hc hq hD hs hs' hN Λ hΛ => ?_⟩
  obtain ⟨C, hC, h6⟩ := h6 ψ q D s hψ hc hq hD hs hs' hN Λ hΛ
  refine ⟨C, hC, fun {Ω} _ P _ S hS θ o ρ v hSeq => ?_⟩
  obtain ⟨hsub, hae⟩ := h6 P S hS θ o ρ v hSeq
  obtain ⟨hch, hX⟩ := strong_of hd hc hD K
  obtain ⟨B, hB⟩ := Sys14.exists_bar hd hψ hX S
  have hdat : Dat S θ o (fun n => (wld S hd hS θ).med (o n) ψ s) ρ := ⟨fun n => rad_of_adm S hd hS θ (hSeq.fam n).adm, fun n => (hSeq.fam n).nrm⟩
  have hlo := fun e he j => (hae e he j).mono fun p hp => (⟨⟨hp.1, hp.2.2.1, hp.2.2.2.2.1⟩, ⟨hp.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1⟩⟩ : LimO p.2.1 ∧ LimO p.2.2)
  obtain ⟨t1, t2, t3⟩ := top_rowSet S hψ.le hB θ o (fun n => (wld S hd hS θ).med (o n) ψ s) ρ v hsub
  obtain ⟨c1, c2⟩ := cont_rowSys S θ ψ D o (fun n => (wld S hd hS θ).med (o n) ψ s) ρ v
  exact ⟨t1, t2, t3, c1, c2, meas_law (rowSet_mem S hψ.le hB θ o _ ρ v) fun e he => hlo e he 0,
    fun h5 h6 => family hd hψ (hch.trans_le hq) hD hX S hB hdat hlo hC (fun e he j => (hae e he j).mono fun p hp => hp.2.2.2.2.2.2) h5 h6⟩

end AlmostSureLFPP.Rws
