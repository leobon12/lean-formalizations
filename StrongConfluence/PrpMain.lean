import StrongConfluence.PrpDet
import StrongConfluence.PrpMom
import StrongConfluence.NoiZoom

/-!
# Two crossings of a shell have a short cut

* `route_le_W`: the cost of the lattice route is at most `s_1(0) W`.
* **`short_cut`**: for the setups of the white noise, every `z`, `r`; one null set for all crossings.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Chn
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (affineComp)
open AllChargeCovariance hiding intDist
open scoped ENNReal

namespace StrongConfluence.Prp

/-- the constant of `W` -/
def rA (d : ℕ) (ξ q M L' : ℝ) : ℝ := (2 * L' + 1) ^ d * M + d + |ξ * q| + 1

theorem route_le_W {d : ℕ} {ξ q M L' : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L') (k : ℕ) (v o : ℝ) :
    (2 * L' + 1) ^ d * 2 ^ (d * k) * ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * (v + o)) * M) ≤ Real.exp (ξ * v) * (rA d ξ q M L' * Real.exp (rA d ξ q M L' * k + ξ * o)) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl0 := Real.log_nonneg one_le_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ (2 * L' + 1) ^ d * M := by positivity
  have hA : (2 * L' + 1) ^ d * M ≤ rA d ξ q M L' := by unfold rA; linarith [abs_nonneg (ξ * q), Nat.cast_nonneg (α := ℝ) d]
  have h1 : (2 : ℝ) ^ (d * k) ≤ Real.exp (d * k) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]; push_cast
    exact Real.exp_le_exp.2 (mul_le_of_le_one_left (by positivity) hl1)
  have h2 : ((2⁻¹ : ℝ) ^ k) ^ (ξ * q) ≤ Real.exp (|ξ * q| * k) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    have h3 : k * -Real.log 2 * (ξ * q) = (k * Real.log 2) * -(ξ * q) := by ring
    rw [h3]
    calc (k * Real.log 2) * -(ξ * q) ≤ (k * Real.log 2) * |ξ * q| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      _ ≤ (k * 1) * |ξ * q| := by gcongr
      _ = _ := by ring
  calc (2 * L' + 1) ^ d * 2 ^ (d * k) * ((2⁻¹ ^ k) ^ (ξ * q) * Real.exp (ξ * (v + o)) * M)
      ≤ (2 * L' + 1) ^ d * Real.exp (d * k) * (Real.exp (|ξ * q| * k) * Real.exp (ξ * (v + o)) * M) := by gcongr
    _ = (2 * L' + 1) ^ d * M * Real.exp (ξ * v) * Real.exp ((d + |ξ * q|) * k + ξ * o) := by
        rw [mul_add ξ v o, Real.exp_add (ξ * v), Real.exp_add ((d + |ξ * q|) * k), add_mul, Real.exp_add (d * k : ℝ)]; ring
    _ ≤ rA d ξ q M L' * Real.exp (ξ * v) * Real.exp (rA d ξ q M L' * k + ξ * o) := by
        have h4 : (d : ℝ) + |ξ * q| ≤ rA d ξ q M L' := by unfold rA; linarith
        have h5 : 0 ≤ rA d ξ q M L' := h0.trans hA
        gcongr
    _ = _ := by ring

variable {d : ℕ} [NeZero d] {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- (ii) at `z = 0`, `r = 1` -/
theorem short_cut_unit (K : NoiseKernel d) (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ → ℝ, (∀ p, 0 < C p) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (a δ : ℝ), 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ → ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∀ p : ℝ, 0 ≤ p → ∫⁻ ω, ENNReal.ofReal (Y ω) ^ p ∂P ≤ ENNReal.ofReal (C p * δ ^ (-C p))) ∧
      ∀ᵐ ω ∂P, Short (nrm ξ ρ D (field S ω)).toExtMetric 0 1 a (a + δ) η (ENNReal.ofReal (Nrm.unit ξ q (field S ω) 1 0 * Y ω)) := by
  obtain ⟨R, M, -, hR, hM, -, h⟩ := chaining_all (ρ := ρ) K hd hξ hD
  have hσ : (0 : ℝ) < 1 / 4 := by norm_num
  set n : ℕ := ⌈b₀⌉₊ with hn
  obtain ⟨c₀, C₀, hc₀, hC₀, h₀⟩ := h (L := n) (L' := ((n + 1 : ℕ) : ℝ)) (σ := 1 / 4) n.cast_nonneg (by push_cast; linarith) hσ
  obtain ⟨B, hB, hlev⟩ := level R (by linarith) hσ (by norm_num) hη
  have hM0 : 0 ≤ M := by linarith
  set A : ℝ := rA d ξ q M ((n + 1 : ℕ) : ℝ) with hA
  have hA0 : 0 < A := by rw [hA]; unfold rA; positivity
  have hmom : ∀ p : ℝ, ∃ C : ℝ, 0 < C ∧ (0 ≤ p → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (M₀ : Ω → ℕ), Measurable M₀ →
      (∀ m : ℕ, P {ω | m < M₀ ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀ * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))) → ∀ m : ℕ,
        ∫⁻ ω, ENNReal.ofReal (W A ξ S ρ (n + 1) (max (M₀ ω) m) ω) ^ p ∂P ≤ ENNReal.ofReal (C * Real.exp (C * m))) := fun p => by
    by_cases hp : 0 ≤ p
    · obtain ⟨C, hC, h1⟩ := moment_random_level K ρ (n + 1) (p := p) hA0 hξ.le hp hc₀ hC₀
      exact ⟨C, hC, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose C₁ hC₁ hmom using hmom
  refine ⟨fun p => C₁ p * Real.exp (C₁ p * B) + C₁ p * B, fun p => by have := hC₁ p; positivity, fun {Ω _ P} S a δ ha hδ hδ1 hab => ?_⟩
  obtain ⟨M₀, m1, m2, m3⟩ := h₀ S
  obtain ⟨m, hm1, hm2⟩ := hlev δ hδ hδ1
  refine ⟨fun ω => W A ξ S ρ (n + 1) (max (M₀ ω) m) ω, measurable_W_level A ξ S ρ (n + 1) (m1.max measurable_const), fun ω => (W_pos hA0 _ _ _ _ _ _).le, fun p hp => ?_, ?_⟩
  · have hC := hC₁ p
    refine (hmom p hp S M₀ m1 m2 m).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := mul_le_mul_of_nonneg_left (exp_level hC.le hδ hm1) hC.le
    rw [← mul_assoc] at h1
    have h2 : 0 ≤ C₁ p * B := by positivity
    have h3 : 0 ≤ C₁ p * Real.exp (C₁ p * B) := by positivity
    exact h1.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (Real.rpow_nonneg hδ.le _) (by linarith))
  · filter_upwards [m3, ae_costAt hD hξ.le S, nrm_reg hD S] with ω h1 h2 h3
    have hk := hm2 (max (M₀ ω) m) (le_max_right _ _)
    refine (short_det hd h3 (by linarith) hM0 ha hδ (hab.trans (Nat.le_ceil b₀)) (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (by norm_num) (fun k hk => h1 k ((le_max_left _ _).trans hk)) (h2 _)
      (fun k hk => (hm2 k ((le_max_right _ _).trans hk)).1) hk.2.1 hk.2.2 (fun p hp => le_osc S ρ (max (M₀ ω) m) ω hp)).mono (ENNReal.ofReal_le_ofReal ?_)
    rw [unit_one]
    exact route_le_W hM0 (by positivity) _ _ _

/-- the metrics of `h` and of the field of the zoomed setup -/
theorem short_zoom {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) {ω : Ω} (h : ScalingAt ξ q ρ D z r (field S ω)) {a b η : ℝ} {y : ℝ}
    (hs : Short (nrm ξ ρ D (field (zoom S z hr) ω)).toExtMetric 0 1 a b η (ENNReal.ofReal (Nrm.unit ξ q (field (zoom S z hr) ω) 1 0 * y))) :
    Short (nrm ξ ρ D (field S ω)).toExtMetric z r a b η (ENNReal.ofReal (Nrm.unit ξ q (field S ω) r z * y)) := by
  have hu := unit_pos hr ξ q (field S ω) z
  have hu' := unit_pos one_pos ξ q (field (zoom S z hr) ω) 0
  have e : ∀ u v, (nrm ξ ρ D (field (zoom S z hr) ω)).toExtMetric ((0 : Space d) + (1 : ℝ) • u, (0 : Space d) + (1 : ℝ) • v) = ENNReal.ofReal (Nrm.unit ξ q (field (zoom S z hr) ω) 1 0) * (nrm ξ ρ D (loc (field S ω) r z)).toExtMetric (u, v) := fun u v => by
    rw [zero_add, zero_add, one_smul, one_smul]
    change nrm ξ ρ D (field (zoom S z hr) ω) (u, v) = _ * nrm ξ ρ D (loc (field S ω) r z) (u, v)
    rw [field_zoom, nrm_addC, nrm_affineComp, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, unit_one, avg_addC one_pos, avg_sim, mul_one, smul_zero, add_zero]
    congr 3; ring
  rw [ENNReal.ofReal_mul hu'.le] at hs
  rw [ENNReal.ofReal_mul hu.le]
  exact (short_scaling hu hr (fun u v => h u v) a b η _).2 ((short_scaling hu' one_pos e a b η _).1 hs)

/-- **The short cut**, for the setups of the white noise. The constants depend on `K`, the metric, `b₀`, `η` and `p` only. -/
theorem short_cut (K : NoiseKernel d) (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ → ℝ, (∀ p, 0 < C p) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (r a δ : ℝ), 0 < r → 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ → ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∀ p : ℝ, 0 ≤ p → ∫⁻ ω, ENNReal.ofReal (Y ω) ^ p ∂P ≤ ENNReal.ofReal (C p * δ ^ (-C p))) ∧
      ∀ᵐ ω ∂P, Short (nrm ξ ρ D (field S ω)).toExtMetric z r a (a + δ) η (ENNReal.ofReal (Nrm.unit ξ q (field S ω) r z * Y ω)) := by
  obtain ⟨C, hC, h⟩ := short_cut_unit (ρ := ρ) K hd hξ hD b₀ hη
  refine ⟨C, hC, fun {Ω _ P} S z r a δ hr ha hδ hδ1 hab => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨Y, h1, h2, h3, h4⟩ := h (zoom S z hr) a δ ha hδ hδ1 hab
  refine ⟨Y, h1, h2, h3, ?_⟩
  filter_upwards [h4, (as_scaling (by omega) hD z hr).field (inv_scalingAt hr z) P (field S) (isWholeSpaceField S)] with ω g1 g2
  exact short_zoom S z hr g2 g1

end StrongConfluence.Prp
