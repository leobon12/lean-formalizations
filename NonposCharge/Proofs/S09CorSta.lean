import NonposCharge.Proofs.S09Sta
import NonposCharge.Proofs.S09LocP
import NonposCharge.Proofs.S10NorA

/-!
# Corollary 9.12 (`cor:certapprox`), part 1: stability under a change of every level

`certified_perturb`: the functions `η_ℓ` may be changed by at most `M`, each level by another function. `certified_transfer`: the levels and the field of the metric are changed separately.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cor

variable {d : ℕ} {ξ q M : ℝ} {L L' : ℕ} {n : ℕ∞} {η η' : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}

theorem uFun_le (hξ : 0 < ξ) {l : ℕ} {x : Space d} (h : |η' l x - η l x| ≤ M) :
    uFun ξ q η' l x ≤ Real.exp (ξ * M) * uFun ξ q η l x := by
  have h1 := uFun_shift_le (ξ := ξ) (q := q) (η := η) (l := l) (g := fun x => η' l x - η l x) hξ h
  simpa only [uFun, add_sub_cancel] using h1

theorem gFun_le (hξ : 0 < ξ) {l : ℕ} {x : Space d} (h : ∀ i : ℕ, (i : ℕ∞) ≤ n → |η' i x - η i x| ≤ M) :
    gFun ξ q η n l x ≤ ENNReal.ofReal (Real.exp (ξ * M)) * gFun ξ q η' n l x := by
  rw [gFun, gFun, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs with hi
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (ξ * η i x) ≤ Real.exp (ξ * M) * Real.exp (ξ * η' i x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (h i hi.2)).1])
    calc _ ≤ (2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * (Real.exp (ξ * M) * Real.exp (ξ * η' i x)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = _ := by ring
  · simp

/-- The levels may be changed by different functions. -/
theorem certified_perturb (hξ : 0 < ξ) (hM : 0 ≤ M)
    (hL' : 1 * (1 : ℝ) ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1) ≤ L')
    (hb : ∀ i : ℕ, L' ≤ i → ∀ x ∈ annA, |η' i x| ≤ L' * i)
    (hη : ∀ i : ℕ, (i : ℕ∞) ≤ n → ∀ x ∈ annA, |η' i x - η i x| ≤ M)
    (h : Certified ξ q L n η D E) : Certified ξ q L' n η' D E := by
  have hK := stabConst hξ le_rfl hM h.one_le hL'
  have hB1 : 1 ≤ ENNReal.ofReal (1 * Real.exp (ξ * M)) := by
    rw [one_mul, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  have hB : ∀ e : ℝ≥0∞, e ≤ ENNReal.ofReal (1 * Real.exp (ξ * M)) * e := fun e => le_mul_of_one_le_left' hB1
  have hgs : ∀ l : ℕ, ∀ x ∈ annA, gFun ξ q η n l x ≤ ENNReal.ofReal (Real.exp (ξ * M)) * gFun ξ q η' n l x :=
    fun l x hx => gFun_le hξ fun i hi => hη i hi x hx
  refine ⟨hK.one_le.trans hK.le, hb, fun l hl hln X hX x hx y hy hxy => ?_, fun l hl hln T hT hTc hTA x hx y hy => ?_,
    fun l j hl hlj hjn r v hr hv x hx y hy => ?_, fun l hl hln T hT hTc hTA x hx y hy => ?_⟩
  · refine (hK.low (uFun_pos_all ξ q η l x) (uFun_le (q := q) hξ (hη l hln x hx))).trans
      (le_trans ?_ (h.lower l (hK.le.trans hl) hln X hX x hx y hy hxy))
    refine mul_le_of_le_one_left' ?_
    rw [← ENNReal.ofReal_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity)))
  · have hTA' := (Sta.sub_supNhd (T := T) (Sta.two_rpow_pos (-(l : ℝ) / 2)).le).trans hTA
    exact (hB _).trans (hK.up (hK.one_le.trans (hK.le.trans hl)) (hgs l x (hTA' hx)) (hgs l y (hTA' hy))
        (h.connect l (hK.le.trans hl) hln T hT hTc hTA x hx y hy))
  · have hrA : cbox v r ⊆ annA := (Sta.cbox_sub_cbox (by linarith [Sta.two_rpow_pos (-(l : ℝ) / 2)])).trans hv
    obtain ⟨x', hx', y', hy', h1, h2, h3⟩ := h.cubes l j (hK.le.trans hl) hlj hjn r v hr hv x hx y hy
    exact ⟨x', hx', y', hy', (hB _).trans ((mul_le_mul' le_rfl h1).trans (hK.g_le (hgs j x (hrA hx)))),
      (hB _).trans ((mul_le_mul' le_rfl h2).trans (hK.g_le (hgs j y (hrA hy)))),
      (hB _).trans (hK.up (hK.one_le.trans (hK.le.trans hl)) (hgs l x (hrA hx)) (hgs l y (hrA hy)) h3)⟩
  · exact (hB _).trans ((mul_le_mul' le_rfl (h.coarse l (hK.le.trans hl) hln T hT hTc hTA x hx y hy)).trans
      (hK.pow_le (hK.one_le.trans (hK.le.trans hl))))

/-- The new `Λ` of Lemma 9.6 for `a = 1`. -/
def lvl (ξ M : ℝ) (L : ℕ) : ℕ := ⌈1 * (1 : ℝ) ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1)⌉₊

theorem le_lvl (ξ M : ℝ) (L : ℕ) : 1 * (1 : ℝ) ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1) ≤ lvl ξ M L := Nat.le_ceil _

theorem add_le_lvl (hξ : 0 < ξ) (hM : 0 ≤ M) (L : ℕ) : (L : ℝ) + M + 1 ≤ lvl ξ M L := by
  refine le_trans ?_ (le_lvl ξ M L)
  rw [one_pow, one_mul, one_mul]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))

/-- If the levels and the field of the metric differ by at most `M` and `(C1)` is known for the new levels, the certificate survives. -/
theorem certified_transfer (hξ : 0 < ξ) (hM : 0 ≤ M) (c : PosReal) {f f' : C(Space d, ℝ)}
    (hf : ∀ x ∈ annA, |f' x - f x| ≤ M) (hη : ∀ i : ℕ, (i : ℕ∞) ≤ n → ∀ x ∈ annA, |η' i x - η i x| ≤ M)
    (hb : ∀ i : ℕ, L ≤ i → ∀ x ∈ annA, |η' i x| ≤ L * i + M)
    (h : Certified ξ q L n η (smulMet c (pathMet ξ f)) (smulMet c (pathMet ξ f))) :
    Certified ξ q (lvl ξ (2 * M) (lvl ξ M L)) n η' (smulMet c (pathMet ξ f')) (smulMet c (pathMet ξ f')) := by
  have hD := Nor.isLocallyRegular_smulMet (pathMet_isLocallyRegular ξ f) c
  have hone : (1 : ℝ) ∈ Icc (1 : ℝ)⁻¹ 1 := by simp
  have h1 := certified_shift (L' := lvl ξ M L) (g := fun x => (f' - f) x) hξ le_rfl hM (le_lvl ξ M L) hD hD (f' - f).continuous hone hone hf h
  have e : (weylMet (smulMet c (pathMet ξ f)) fun x => 1 * Real.exp (ξ * (f' - f) x)) = smulMet c (pathMet ξ f') := by
    simp only [one_mul]
    rw [Nor.weylMet_smulMet, ← pathMet_add, add_sub_cancel]
  rw [e] at h1
  have h2 := add_le_lvl hξ hM L
  have h3 := add_le_lvl hξ (mul_nonneg two_pos.le hM) (lvl ξ M L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast h.one_le
  refine certified_perturb hξ (mul_nonneg two_pos.le hM) (le_lvl _ _ _) (fun i hi x hx => ?_) (fun i hi x hx => ?_) h1
  · have hLi : (L : ℝ) ≤ i := (by linarith : (L : ℝ) ≤ lvl ξ (2 * M) (lvl ξ M L)).trans (Nat.cast_le.2 hi)
    refine (hb i (Nat.cast_le.1 hLi) x hx).trans ?_
    calc (L : ℝ) * i + M ≤ (L + M) * i := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg i)
  · have e2 : η' i x - (η i x + (f' - f) x) = (η' i x - η i x) - (f' x - f x) := by rw [ContinuousMap.sub_apply]; ring
    rw [e2]
    exact (abs_sub _ _).trans (by linarith [hη i hi x hx, hf x hx])

end NonposCharge.Proofs.Cor
