import SubcriticalLimit.SkelT1
import SubcriticalLimit.A04Skel
import SubcriticalLimit.A13Box
import PositiveQMetric.S03.RoutingBounds
import NonposCharge.Proofs.S11BindBasic

/-!
# `StA15`, preparations

* `exists_rep`: the representative `v_n(x)` exists as soon as `Jd` is not its default value.
* `tendsto_rep`: representatives converge to `x`.
* `exists_exponent`: with `r = κ V + V^{3/4}` the exponent `-c₋ V + C (1 + r)` of a link is at most `B - η W` for every `W ≤ V + V^{3/4}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd)
open HigherDimLQGMetric.DGZ (infCluster)
open SubcriticalLimit.Skel

namespace SubcriticalLimit.A15

/-! ### Numbers -/

/-- `2^i 2^{-(λ(n)+i)} ≤ e^{-n}` -/
theorem two_pow_mul_msh_le (n i : ℕ) : 2 ^ i * msh (lam n + i) ≤ Real.exp (-n) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 : msh (lam n) ≤ Real.exp (-n) := by
    rw [msh_eq_rpow, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
    have h := (div_le_iff₀ h2).1 (le_lam n)
    linarith
  refine le_trans (le_of_eq ?_) h0
  rw [msh, msh, pow_add, mul_comm, mul_assoc, ← mul_pow]
  norm_num

/-- a power `3/4` is small against the linear term -/
theorem rpow_le_linear {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) : ∃ B : ℝ, ∀ V : ℝ, 0 ≤ V → k * V ^ (3 / 4 : ℝ) ≤ δ * V + B := by
  have hq : 0 < k / δ := div_pos hk hδ
  refine ⟨k * ((k / δ) ^ (4 : ℝ)) ^ (3 / 4 : ℝ), fun V hV => ?_⟩
  have hB : 0 ≤ k * ((k / δ) ^ (4 : ℝ)) ^ (3 / 4 : ℝ) := by positivity
  rcases le_total V ((k / δ) ^ (4 : ℝ)) with h | h
  · have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV h (by norm_num : (0 : ℝ) ≤ 3 / 4)) hk.le
    have h2 := mul_nonneg hδ.le hV
    linarith
  · have hV' : 0 < V := (Real.rpow_pos_of_pos hq _).trans_le h
    have h1 : k / δ ≤ V ^ (1 / 4 : ℝ) := by
      have h3 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul hq.le, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h3
    have h2 : V ^ (1 / 4 : ℝ) * V ^ (3 / 4 : ℝ) = V := by
      rw [← Real.rpow_add hV']; norm_num
    have h4 : k ≤ δ * V ^ (1 / 4 : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hδ).1 h1
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hV (3 / 4 : ℝ))
    rw [mul_assoc, h2] at h5
    linarith

/-- **The exponent of a link.** -/
theorem exists_exponent {cm η C : ℝ} (hη : 0 < η) (hηc : η < cm) (hC : 0 < C) : ∃ κ B : ℝ, 0 < κ ∧ ∀ V W : ℝ, 0 ≤ V → W ≤ V + V ^ (3 / 4 : ℝ) →
    -(cm * V) + C * (1 + (κ * V + V ^ (3 / 4 : ℝ))) ≤ B + -(η * W) := by
  obtain ⟨B, hB⟩ := rpow_le_linear (show 0 < C + η by linarith) (show 0 < (cm - η) / 2 by linarith)
  refine ⟨(cm - η) / 2 / C, C + B, div_pos (by linarith) hC, fun V W hV hW => ?_⟩
  have h1 := hB V hV
  have h2 := mul_le_mul_of_nonneg_left hW hη.le
  have h3 : C * ((cm - η) / 2 / C * V) = (cm - η) / 2 * V := by field_simp
  linarith

/-! ### Boxes and representatives -/

theorem cbox_subset {d : ℕ} {x y : Space d} {r s t : ℝ} (hy : y ∈ cbox x s) (h : s + r ≤ t) : cbox y r ⊆ cbox x t :=
  fun z hz i => by
    have h1 := abs_sub_le (z i) (y i) (x i)
    have h2 := hz i
    have h3 := hy i
    linarith

theorem tendsto_rep {d : ℕ} {x : Space d} {v : ℕ → Space d} {m : ℕ} (h : ∀ n, m ≤ n → v n ∈ cbox x (Real.exp (-n) / 100)) : Tendsto v atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) / 100) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).div_const 100)
  have h1 : Tendsto (fun n => WithLp.ofLp (v n)) atTop (𝓝 (WithLp.ofLp x)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (eventually_atTop.2 ⟨m, fun n hn => h n hn i⟩) h0
  exact ((PiLp.continuous_toLp 2 _).tendsto (WithLp.ofLp x)).comp h1

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Setup K P} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} {A : ℝ}

/-- **The representative `v_n(x)` exists.** -/
theorem exists_rep (hd : 3 ≤ d) {n : ℕ} {x : Space d} {ω : Ω} (h : ∃ j, Jok S D Λ A n (near n x) j ω) : ∃ p, IsRep S D Λ A n x ω p := by
  have hj := jok_jd h
  unfold IsRep
  generalize Jd S D Λ A n (near n x) ω = J at hj ⊢
  have hs := msh_pos (lam n + J)
  obtain ⟨v, hv, hvx⟩ := exists_infCluster_near_point hd (A04.Tp_compl_finite (S := S) (D := D) (Λ := Λ) (A := A) (n := n) (z := near n x) (l := lam n + J) (ω := ω))
    (smallClusters_of_bad_diameter (A04.Tp_compl_finite _ _ _ _ _ _ _ _) (hj.2 J le_rfl)) hs x
  refine ⟨_, ⟨v, hv, rfl, fun i => (hvx i).le.trans ?_⟩⟩
  have h1 := two_pow_mul_msh_le n J
  have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ J := pow_le_pow_right₀ one_le_two hj.1
  have h3 := mul_le_mul_of_nonneg_right h2 hs.le
  have h4 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ J / 1000 by positivity)
  have h5 := mul_le_mul_of_nonneg_right h4.le hs.le
  norm_num at h3
  linarith

end SubcriticalLimit.A15
