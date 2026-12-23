import NonposCharge.Defs.S07
import PositiveQMetric.Prelim.E21SharpMoment

/-!
# Checks for the definitions of Section 7

* `exists_isFloorConst`: a constant `C''` with (7.1) exists, so the statements with `IsFloorConst` are not empty.
* `supDist_boundary`: the distance to `∂V⁺` in `Φ` is `8 - |x|_∞`.
* `mStar_le_iff`: `m_*` is the smallest integer with `2^{-m_*} ≤ 1/(64d)`.
* `mark_nonneg`, `mark_le`: `0 ≤ U^𝗐(G) ≤ K̂`, so `toReal` in `Target.mark` has no effect.
* `singleton_mem_ratSegGraphs`, `originTarget`: `𝔊` and the set of targets are not empty.
* `exists_valid`: for all `m_* ≤ m ≤ n` and `λ ≥ 1` there are targets with the conditions of Definition 7.4.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- (7.1) holds for some `C''`. -/
theorem exists_isFloorConst [NeZero d] (K : NoiseKernel d) : ∃ Cpp, IsFloorConst K Cpp := by
  obtain ⟨C, hC, h⟩ := sharp_field_exp_sup_abs K.2 (R := 8) (u := 1) (by norm_num) one_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * Real.log 2 + 1, by positivity, Real.exp C, Real.exp_pos _, fun {Ω} _ {P} S i => ?_⟩
  have := S.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using hC.le
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hB := S.band 0 i hi'
  rw [neg_zero, Real.rpow_zero] at hB
  have ha : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨hint, hle⟩ := h S.whiteNoise ha
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) hB 0
  set Y : Ω → ℝ := fun ω => ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 8, |S.H 0 i z ω|
  have hsub : {ω | ∃ x ∈ obox (0 : Space d) 8, S.H 0 i x ω < -(C * Real.log 2 + 1) * i} ⊆
      {ω | Real.exp ((C * Real.log 2 + 1) * i) ≤ Real.exp (1 * Y ω)} := by
    rintro ω ⟨x, hx, hlt⟩
    have hbox : IsCompact (HigherDimLFPP.Osc.box (0 : Space d) 8) := HigherDimLFPP.Osc.isCompact_box _ _
    have hbdd : BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) 8 => |S.H 0 i z ω|) := by
      have h1 := (hbox.image (S.continuous_H hi'.le ω).abs).bddAbove
      refine h1.mono ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    have hxm : x ∈ HigherDimLFPP.Osc.box (0 : Space d) 8 := fun j => (hx j).le
    have h2 : |S.H 0 i x ω| ≤ Y ω := le_ciSup hbdd ⟨x, hxm⟩
    have h3 := neg_abs_le (S.H 0 i x ω)
    refine Real.exp_le_exp.2 ?_
    linarith
  refine (measure_mono hsub).trans ?_
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos (1 * Y ω)).le) hint
    (Real.exp ((C * Real.log 2 + 1) * i))
  have hlog : Real.log (1 / (2 : ℝ) ^ (-(i : ℝ))) = i * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_rpow (by norm_num)]; ring
  rw [hlog] at hle
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := hm.trans hle
  rw [← Real.exp_add]
  have h5 := (le_div_iff₀' (Real.exp_pos _)).2 h4
  rw [← Real.exp_sub] at h5
  refine h5.trans (Real.exp_le_exp.2 ?_)
  nlinarith

/-- For `x ∈ V⁺` the `|·|_∞`-distance of `x` and `∂V⁺` is `8 - |x|_∞`. -/
theorem supDist_boundary [NeZero d] {x : Space d} (hx : x ∈ obox (0 : Space d) 8) :
    Metric.infDist (WithLp.ofLp x) (WithLp.ofLp '' (lsph (0 : Space d) 8)) = 8 - ‖WithLp.ofLp x‖ := by
  have hx' : ∀ i, |x i| < 8 := fun i => by simpa using hx i
  obtain ⟨i, hi⟩ : ∃ i, ‖WithLp.ofLp x‖ = |x i| := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
    refine ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j (Finset.mem_univ _)) ?_⟩
    exact norm_le_pi_norm (WithLp.ofLp x) i
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, |s| = 8 ∧ |x i - s| = 8 - |x i| := by
    rcases le_total 0 (x i) with h | h
    · refine ⟨8, by norm_num, ?_⟩
      rw [abs_of_nonneg h, abs_sub_comm, abs_of_nonneg]
      linarith [hx' i, le_abs_self (x i)]
    · refine ⟨-8, by norm_num, ?_⟩
      rw [abs_of_nonpos h, abs_of_nonneg]
      · ring
      · linarith [hx' i, neg_abs_le (x i)]
  set y : Space d := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i s) with hy
  have hyi : y i = s := by simp [hy]
  have hyj : ∀ j, j ≠ i → y j = x j := fun j hj => by simp [hy, hj]
  have hmem : y ∈ lsph (0 : Space d) 8 := by
    refine ⟨fun j => ?_, fun h => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp [hyi, hs]
      · simpa [hyj j hj] using (hx' j).le
    · have := h i
      simp [hyi, hs] at this
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hmem)).trans ?_
    refine (dist_pi_le_iff (by rw [hi]; linarith [hx' i])).2 fun j => ?_
    by_cases hj : j = i
    · subst hj; rw [hi, Real.dist_eq, hyi, hsx]
    · rw [hyj j hj, dist_self, hi]; linarith [hx' i]
  · refine (Metric.le_infDist ⟨_, mem_image_of_mem _ hmem⟩).2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have h8 : 8 ≤ ‖WithLp.ofLp z‖ := by
      by_contra hlt
      refine hz.2 fun j => ?_
      have := norm_le_pi_norm (WithLp.ofLp z) j
      simpa using this.trans_lt (not_le.1 hlt)
    rw [dist_comm, dist_eq_norm]
    linarith [norm_sub_norm_le (WithLp.ofLp z) (WithLp.ofLp x)]

/-- `m_*` is the smallest integer `m` with `2^{-m} ≤ 1/(64d)`. -/
theorem mStar_le_iff (hd : 0 < d) (m : ℕ) : mStar d ≤ m ↔ (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 / (64 * d) := by
  rw [mStar, Nat.clog_le_iff_le_pow (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div,
    one_div_le_one_div (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

namespace Target

variable {m : ℕ} (w : Target d m)

theorem hi_sub_lo : w.hi - w.lo = (2 : ℝ) ^ (-(m : ℝ)) / 2 := by
  unfold hi lo; split_ifs <;> ring

theorem lo_lt_hi : w.lo < w.hi := by
  have := w.hi_sub_lo
  have h : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

theorem barrier_nonneg (α : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (x : Space d) : 0 ≤ w.barrier α f n x :=
  (le_max_left _ _).trans (Finset.le_sup' (fun l => max 0 (f (m + l) x - f m w.center - α * l * Real.log 2))
    (Finset.mem_range.2 (Nat.succ_pos (n - m))))

theorem mark_nonneg (α κ : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) : 0 ≤ w.mark α κ f n G :=
  div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 w.lo_lt_hi.le)

/-- `U^𝗐(G) ≤ K̂`. -/
theorem mark_le (α : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) : w.mark α κ f n G ≤ κ := by
  have hpos := sub_pos.2 w.lo_lt_hi
  rw [mark, div_le_iff₀ hpos]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hκ hpos.le) ?_
  calc _ ≤ ∫⁻ _ in Icc w.lo w.hi, ENNReal.ofReal κ := lintegral_mono fun τ => ENNReal.ofReal_le_ofReal <|
        csInf_le ⟨0, by
          rintro _ (rfl | ⟨x, -, rfl⟩)
          · exact hκ
          · exact w.barrier_nonneg _ _ _ _⟩ (mem_insert _ _)
    _ = ENNReal.ofReal (κ * (w.hi - w.lo)) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hκ]

end Target

/-- The target with `z = 0`. -/
def originTarget (m : ℕ) (i : Fin d) : Target d m where
  site := 0
  dir := i
  right := true
  site_mem j := by simp [HigherDimLFPP.DGZ.latPt_apply]; norm_num

/-- A point with rational coordinates is a graph. -/
theorem singleton_mem_ratSegGraphs : {(0 : Space d)} ∈ ratSegGraphs d := by
  refine ⟨isConnected_singleton, ?_, {(0, 0)}, ?_, by simp⟩
  · rintro _ rfl i; simp
  · intro e he i
    obtain rfl := Finset.mem_singleton.1 he
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

theorem ratSegGraphs_subset : ratSegGraphs d ⊆ segGraphs d := fun _ ⟨h1, h2, F, _, h3⟩ => ⟨h1, h2, F, h3⟩

/-- The conditions of Definition 7.4 can be satisfied for all `m_* ≤ m ≤ n`, `λ ≥ 1`: take `z₀ = 0` and `z₁ = 2e_i`. -/
theorem exists_valid (i : Fin d) {n m : ℕ} {lam : ℝ} (hm : mStar d ≤ m) (hmn : m ≤ n) (hl : 1 ≤ lam) :
    ∃ M : MarkData d, M.n = n ∧ M.m = m ∧ M.lam = lam ∧ M.Valid := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Fin.pos i)
  have h2 : (2 : ℝ) ^ (-(m : ℝ)) / 8 * ((2 ^ m * 16 : ℤ) : ℝ) = 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; push_cast; field_simp; norm_num
  have hz : latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) (Pi.single i (2 ^ m * 16)) = EuclideanSpace.single i (2 : ℝ) := by
    ext j
    rw [HigherDimLFPP.DGZ.latPt_apply]
    by_cases hj : j = i
    · subst hj; simpa using h2
    · simp [hj]
  let w : Target d m := ⟨Pi.single i (2 ^ m * 16), i, true, fun j => by
    rw [hz]
    by_cases hj : j = i
    · subst hj; norm_num
    · simp [hj]; norm_num⟩
  refine ⟨⟨n, m, lam, originTarget m i, w⟩, rfl, rfl, rfl, hm, hmn, hl, ?_⟩
  have h0 : (originTarget m i).center = 0 := by ext j; simp [Target.center, originTarget, HigherDimLFPP.DGZ.latPt_apply]
  have h1 : w.center = EuclideanSpace.single i (2 : ℝ) := hz
  show 1 / 4 ≤ ‖(originTarget m i).center - w.center‖ ∧ ‖(originTarget m i).center - w.center‖ ≤ 1 / 2 * ellZero d
  rw [h0, h1, zero_sub, norm_neg, PiLp.norm_single, ellZero]
  norm_num
  linarith

end NonposCharge
