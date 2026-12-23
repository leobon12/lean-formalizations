import NonposCharge.Proofs.S08MeanEnk

/-!
# Proposition 8.5 (`prop:conc`), part 13: the `L¹` bound and the band energy for one outcome

`lint_Mk_u`: `∫ 𝖬(u,f;σ,y) du ≤ ξ (∫K) σ`. `lint_Mk_sq`: `∫ 𝖬(u,f;σ,y)² dy ≤ ξ² (sup K)(∫K) T/σ`, if `θ_{G_ι}(C_{Rσ}(x)) ≤ T` for all `x`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} {K : NoiseKernel d}

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Setup K P} {ξ η : ℝ} {a : ℕ} {M : MarkData d} {G : ℕ → Set (Space d)} {k : ℕ}

/-- The passage from one graph to `𝖬`. -/
theorem lint_pick {X : Type*} [MeasurableSpace X] (μ : Measure X) (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) {F : X → Space d × (ℝ × Space d)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ l, ∫⁻ x, ENNReal.ofReal (gm K ξ a M.n (G l) (F x).1 f (F x).2) ∂μ = ENNReal.ofReal (lr ξ a M.n f (G l) * c)) :
    ∫⁻ x, ENNReal.ofReal (Mk S ξ η a M G k (F x).1 f (F x).2) ∂μ ≤ ENNReal.ofReal (ξ * c) := by
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, -, -, hp⟩ | ⟨-, hp⟩
  · have hJ := Jr_pos hξ hM (S := S) (η := η) (a := a) f (hG l)
    have h1 : 0 ≤ ξ * (Jr S ξ η a M f (G l))⁻¹ := by positivity
    simp only [Mk, hp, ← mul_assoc, ENNReal.ofReal_mul h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h l, ← ENNReal.ofReal_mul h1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    rw [inv_mul_le_iff₀ hJ]
    exact mul_le_mul_of_nonneg_right (lr_le_Jr hξ f (hG l)) hc
  · simp only [Mk, hp, ENNReal.ofReal_zero, lintegral_zero, zero_le]

theorem lint_Mk_u (hd : 3 ≤ d) (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) {q : ℝ × Space d} (hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1) :
    ∫⁻ u, ENNReal.ofReal (Mk S ξ η a M G k u f q) ≤ ENNReal.ofReal (ξ * Ki K * q.1) := by
  have h0 : 0 < q.1 := (scale_pos _).trans hq.1
  obtain ⟨B, -, hB⟩ := exists_bk_bound K M.n
  have hKi := Ki_nonneg K
  refine (lint_pick volume hξ hM hG f (F := fun u => (u, q)) (c := cs d q.1 * (q.1 ^ d * Ki K)) (mul_nonneg (cs_nonneg h0) (by positivity)) fun l => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · exact lint_graph volume ξ a M.n f (hG l) (κ := fun u z => bk K M.n (z + u) q) (measurable_bk_u q)
      (fun _ _ => bk_nonneg _ _ _ _) (fun _ _ => hB _ _) fun z => lint_bk_u z hq
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    rw [← mul_assoc, mul_comm (Ki K)]
    exact mul_le_mul_of_nonneg_right (cs_mul_le hd h0 hq.2.le) hKi

theorem lint_Mk_y (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (u : Space d) (f : Fld d) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1) :
    ∫⁻ y, ENNReal.ofReal (Mk S ξ η a M G k u f (σ, y)) ≤ ENNReal.ofReal (ξ * (cs d σ * (σ ^ d * Ki K))) := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  obtain ⟨B, -, hB⟩ := exists_bk_bound K M.n
  have hKi := Ki_nonneg K
  refine lint_pick volume hξ hM hG f (F := fun y => (u, (σ, y))) (mul_nonneg (cs_nonneg h0) (by positivity)) fun l => ?_
  exact lint_graph volume ξ a M.n f (hG l) (κ := fun y z => bk K M.n (z + u) (σ, y))
    (measurable_bk_y u σ)
    (fun _ _ => bk_nonneg _ _ _ _) (fun _ _ => hB _ _) fun z => lint_bk_y (z + u) hσ

/-- The pointwise bound by the mass of a cube. -/
theorem Mk_le_theta (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {R : ℝ} (hR : IsKernelRadius K R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B)
    (u : Space d) (f : Fld d) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ l ≤ k, f ∈ sel S ξ η a M G k l → ∀ x, S.theta ξ η a M (co f) (G l) (cbox x (R * σ)) ≤ ENNReal.ofReal T) (y : Space d) :
    Mk S ξ η a M G k u f (σ, y) ≤ ξ * (cs d σ * B * T) := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  have hc := cs_nonneg (d := d) h0
  rcases pick_cases (S := S) (ξ := ξ) (η := η) (a := a) (M := M) (G := G) (k := k) f with ⟨l, hl, hsel, hp⟩ | ⟨-, hp⟩
  · have hJ := Jr_pos hξ hM (S := S) (η := η) (a := a) f (hG l)
    rw [Mk, hp]
    refine mul_le_mul_of_nonneg_left ?_ hξ.le
    rw [inv_mul_le_iff₀ hJ]
    set E := cbox (y - u) (R * σ) with hE
    have hEm : MeasurableSet E := (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet
    have hAm := (measurableSet_graph (hG l)).measurableSet
    have h1 : graphLen ξ a (f M.n) (G l ∩ E) ≤ ENNReal.ofReal (T * Jr S ξ η a M f (G l)) := by
      have h2 := hT l hl hsel (y - u)
      have h3 := Jr_ne_top (S := S) (ξ := ξ) (η := η) (a := a) (M := M) f (hG l)
      rw [Setup.theta, ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl h3)] at h2
      rwa [ENNReal.ofReal_mul hT0, Jr, ENNReal.ofReal_toReal h3]
    have h4 : ∫ z in G l ∩ E, dens ξ a (f M.n) z ∂(H1 d) ≤ T * Jr S ξ η a M f (G l) := by
      rw [← lr_eq]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    calc gm K ξ a M.n (G l) u f (σ, y) ≤ ∫ z in G l, E.indicator (fun z => dens ξ a (f M.n) z * (cs d σ * B)) z ∂(H1 d) := by
          refine integral_mono (integrableOn_gm (hG l) u f _) (((integrableOn_dens ξ a (f M.n) (hG l)).mul_const _).indicator hEm) fun z => ?_
          by_cases hz : z ∈ E
          · rw [indicator_of_mem hz, bk_of_mem K M.n _ (q := (σ, y)) hσ]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) hc) (dens_nonneg _ _ _ _)
          · rw [indicator_of_notMem hz, bk_eq_zero hR, mul_zero]
            by_contra hlt
            refine hz fun i => ?_
            have h5 := PiLp.norm_apply_le (z + u - y) i
            rw [show z i - (y - u) i = (z + u - y) i by simp only [PiLp.sub_apply, PiLp.add_apply]; ring, ← Real.norm_eq_abs]
            exact h5.trans (not_lt.1 hlt)
      _ = (∫ z in G l ∩ E, dens ξ a (f M.n) z ∂(H1 d)) * (cs d σ * B) := by rw [setIntegral_indicator hEm, integral_mul_const]
      _ ≤ (T * Jr S ξ η a M f (G l)) * (cs d σ * B) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  · rw [Mk, hp]; positivity

/-- **The band energy.** -/
theorem lint_Mk_sq (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {R : ℝ} (hR : IsKernelRadius K R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B)
    (u : Space d) (f : Fld d) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ l ≤ k, f ∈ sel S ξ η a M G k l → ∀ x, S.theta ξ η a M (co f) (G l) (cbox x (R * σ)) ≤ ENNReal.ofReal T) :
    ∫⁻ y, ENNReal.ofReal (Mk S ξ η a M G k u f (σ, y) ^ 2) ≤ ENNReal.ofReal (ξ ^ 2 * (B * Ki K) * T / σ) := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  have hc := cs_nonneg (d := d) h0
  have h1 : 0 ≤ ξ * (cs d σ * B * T) := by positivity
  calc ∫⁻ y, ENNReal.ofReal (Mk S ξ η a M G k u f (σ, y) ^ 2) ≤ ∫⁻ y, ENNReal.ofReal (ξ * (cs d σ * B * T)) * ENNReal.ofReal (Mk S ξ η a M G k u f (σ, y)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul h1, sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Mk_le_theta hξ hM hG hR hB0 hB u f hσ hT0 hT y) (Mk_nonneg hξ _ _ _))
    _ ≤ ENNReal.ofReal (ξ * (cs d σ * B * T)) * ENNReal.ofReal (ξ * (cs d σ * (σ ^ d * Ki K))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right (lint_Mk_y hξ hM hG u f hσ) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul h1]
        congr 1
        rw [div_eq_mul_inv, ← cs_sq (d := d) h0]; ring

end NonposCharge.Proofs.Mean
