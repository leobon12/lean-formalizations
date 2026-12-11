import PositiveQMetric.S18.O1DensWin

/-!
# O1-Dens: Lemma 2.9's relaxed density of successful annuli — `O1Pers4DensInput` PROVED

`o1pers4Dens_holds : O1Pers4DensInput p D E c` for every canonical PreStrong rule `E` with a rescaling profile `c` and
`0 < Q p` (any `D`; the bits depend only on `E`).

Route (O1-Ann's proof re-run one level up, as proposed in O1-Pers Round 3). Fix the anchor pattern `E0`.
`o1dens_win_tail` fixes `(a, C₀, H)` and the concentration constants `(C_w, a_w)` of Lemma 2.9 for the labels read one
level up, so that the covered point is within `ρ/32` of the annulus centre. Given `η_c`, choose `n₀ ≥ 2` with
`|C_w| e^{-a_w(n₀+1)} / (1 − e^{-2a_w}) ≤ η_c`. The menu is the locally finite grid of every level `u ≤ 0`
(`o1densMenu`, `o1dens_locFin`) and the floor is `o1densPhi n₀`. At every `(J, w)`: if every window `(t, 2t + n₀)` is
good, the relaxed density holds deterministically (`o1dens_of_win`); the window `(t, 2t + n₀)` fails with probability
`≤ C_w e^{-a_w(2t + n₀ + 1)}`; the union bound over `t` is a geometric series.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Lemma 2.9's density of successful annuli for the unit configurations at the relaxed geometry**, with a radius
floor, on a locally finite rational menu (`O1Pers4DensInput`, the last input of `o1n47cReg_holds_dens`). -/
theorem o1pers4Dens_holds (p : Parameters) (hQ : 0 < Q p) (D E : Rule p) (hE : Canonical p E)
    (hEpre : PreStrong p E) (c : ℝ → ℝ) (hc : I11RescalingProfile p E c) : O1Pers4DensInput p D E c := by
  intro E0 _hne hE0
  have hd0 : 0 < p.d := by have := i11_two_le_dim p; omega
  obtain ⟨a, C₀, H, ha, hC₀, hH, Cw, aw, haw, htail⟩ := o1dens_win_tail p hQ D hE hEpre c hc E0 hE0
  refine ⟨a, C₀, H, ha, hC₀, hH, fun ηc hηc => ?_⟩
  set r : ℝ := Real.exp (-2 * aw) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨n₀, hn₀2, hn₀q⟩ : ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      |Cw| / (1 - r) * Real.exp (-aw * ((n₀ : ℝ) + 1)) ≤ ηc :=
    ((eventually_ge_atTop 2).and (o1ann_eventually_exp (Cw := |Cw| / (1 - r)) haw hηc)).exists
  refine ⟨o1densMenu p.d, o1densPhi n₀, o1dens_locFin hd0, o1dens_phi_pos n₀, fun J w => ?_⟩
  set A : ℝ := |Cw| * Real.exp (-aw * ((n₀ : ℝ) + 1)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hsum : Summable fun t : ℕ => A * r ^ t := (summable_geometric_of_lt_one hr0 hr1).mul_left A
  -- the union over the windows
  have hsub : {h | ¬ O1Pers3Dens (o1densMenu p.d) (o1densPhi n₀)
        (o1cfgAt p D E c (o1persMenuAnn (o1densMenu p.d)) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit} ⊆
      ⋃ t : ℕ, {h | ¬ o1densWin (o1densMenu p.d)
        (o1cfgAt p D E c (o1persMenuAnn (o1densMenu p.d)) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit t (2 * t + n₀)} := by
    intro h hh
    by_contra hno
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hno
    exact hh (o1dens_of_win (p := p) _ _ n₀ hno)
  -- each window
  have hwin : ∀ t : ℕ, i11Law p {h | ¬ o1densWin (o1densMenu p.d)
        (o1cfgAt p D E c (o1persMenuAnn (o1densMenu p.d)) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit t (2 * t + n₀)} ≤
      ENNReal.ofReal (A * r ^ t) := by
    intro t
    refine (htail t (2 * t + n₀) (by omega) (by omega) J w).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : Real.exp (-aw * (((2 * t + n₀ : ℕ) : ℝ) + 1)) = Real.exp (-aw * ((n₀ : ℝ) + 1)) * r ^ t := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e, hA, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self Cw) (by positivity)
  calc _ ≤ i11Law p (⋃ t : ℕ, {h | ¬ o1densWin (o1densMenu p.d)
          (o1cfgAt p D E c (o1persMenuAnn (o1densMenu p.d)) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit t
            (2 * t + n₀)}) := measure_mono hsub
    _ ≤ ∑' t : ℕ, i11Law p {h | ¬ o1densWin (o1densMenu p.d)
          (o1cfgAt p D E c (o1persMenuAnn (o1densMenu p.d)) E0 a C₀ H ((64 : ℝ) ^ J) w h).bit t
            (2 * t + n₀)} := measure_iUnion_le _
    _ ≤ ∑' t : ℕ, ENNReal.ofReal (A * r ^ t) := ENNReal.tsum_le_tsum hwin
    _ = ENNReal.ofReal (∑' t : ℕ, A * r ^ t) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hsum).symm
    _ ≤ ENNReal.ofReal ηc := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        have e : A * (1 - r)⁻¹ = |Cw| / (1 - r) * Real.exp (-aw * ((n₀ : ℝ) + 1)) := by
          rw [hA]; ring
        rw [e]
        exact hn₀q

end PositiveQMetric

#print axioms PositiveQMetric.o1pers4Dens_holds
