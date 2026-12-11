import PositiveQMetric.S06.Inputs
import PositiveQMetric.S04.AnnularLimit
import PositiveQMetric.S04.PointEnvelope
import PositiveQMetric.S06.MomentLower
import HigherDimLFPP.Exist.Quantile

/-!
# Numerical point-exponent squeeze and fractional-cutoff extension

This is the scalar argument in SV-06.17, paper lines 1478–1485. The equality
of crossing and upper point exponents is the output of SV-06.16. The named
upstream inputs record exactly the still-outstanding §§4–5 estimates; this
module does not assert their production for the field reference quantiles.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace PositiveQMetric

/-- SV-06.17's integer squeeze: the crossing lower bound and the defining
upper limsup give the full point limit once SV-06.16 identifies `Qa = Qp`.
There is no extra condition at cutoff zero. -/
theorem s06_pointLimit_of_exponent_eq
    {b c : ℕ → ℝ} {ξ Qa Qp : ℝ}
    (hb : ∀ n : ℕ, 0 < b n) (hc : ∀ n : ℕ, 0 < c n)
    (hpoint : S04PointLimsupInput b ξ Qp)
    (hcross : S04CrossingLimitInput c ξ Qa)
    (hcompare : S05PointCrossingComparisonInput b c)
    (hQ : Qa = Qp) :
    Tendsto (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 (-(1 - ξ * Qp))) := by
  obtain ⟨J, hJ, hcompare⟩ := hcompare
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hJzero : Tendsto (fun n : ℕ => Real.log J / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [div_div] using
      tendsto_const_div_atTop_nhds_zero_nat (Real.log J / Real.log 2)
  have hlower : Tendsto
      (fun n : ℕ => (Real.log (c n) - Real.log J) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 (-(1 - ξ * Qp))) := by
    simpa only [sub_div, sub_zero, hQ] using hcross.sub hJzero
  have hle : ∀ᶠ n : ℕ in atTop,
      (Real.log (c n) - Real.log J) / (Real.log 2 * (n : ℝ)) ≤
        Real.log (b n) / (Real.log 2 * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply div_le_div_of_nonneg_right _ (mul_pos hlog2 hnpos).le
    have hlog := Real.log_le_log (hc n) (hcompare n)
    rw [Real.log_mul hJ.ne' (hb n).ne'] at hlog
    linarith
  have hbelow := hlower.isBoundedUnder_ge.mono_ge hle
  have hliminf : -(1 - ξ * Qp) ≤
      liminf (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ))) atTop := by
    rw [← hlower.liminf_eq]
    exact liminf_le_liminf hle hlower.isBoundedUnder_ge
      hpoint.1.isCobounded_flip
  exact tendsto_of_le_liminf_of_limsup_le hliminf hpoint.2.le hpoint.1 hbelow

private theorem fractional_normalized_log_error
    {a an L C : ℝ} {n : ℕ} {u : ℝ}
    (hn : 0 < n) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hC : 0 ≤ C)
    (herror : |a - an| ≤ C * Real.sqrt ((n : ℝ) + 1)) :
    |a / (Real.log 2 * ((n : ℝ) + u)) - L| ≤
      C / Real.log 2 * (Real.sqrt ((n : ℝ) + 1) / n) +
        |an / (Real.log 2 * (n : ℝ)) - L| + |L| / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hnu : 0 < (n : ℝ) + u := by positivity
  have hfirst : |(a - an) / (Real.log 2 * ((n : ℝ) + u))| ≤
      C / Real.log 2 * (Real.sqrt ((n : ℝ) + 1) / n) := by
    rw [abs_div, abs_of_pos (mul_pos hlog hnu)]
    calc
      _ ≤ (C * Real.sqrt ((n : ℝ) + 1)) /
          (Real.log 2 * ((n : ℝ) + u)) :=
        div_le_div_of_nonneg_right herror (mul_pos hlog hnu).le
      _ ≤ (C * Real.sqrt ((n : ℝ) + 1)) /
          (Real.log 2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hlog hnpos)
          (mul_le_mul_of_nonneg_left (by linarith) hlog.le)
      _ = _ := by ring
  have hratio : |(n : ℝ) / ((n : ℝ) + u)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hnpos.le hnu.le), div_le_one hnu]
    linarith
  have hsecond : |(an / (Real.log 2 * (n : ℝ)) - L) *
        ((n : ℝ) / ((n : ℝ) + u))| ≤
      |an / (Real.log 2 * (n : ℝ)) - L| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hratio (abs_nonneg _)).trans_eq (mul_one _)
  have hfrac : |u / ((n : ℝ) + u)| ≤ 1 / (n : ℝ) := by
    rw [abs_of_nonneg (div_nonneg hu hnu.le)]
    exact (div_le_div_of_nonneg_right hu1 hnu.le).trans
      (one_div_le_one_div_of_le hnpos (by linarith))
  have hthird : |-L * (u / ((n : ℝ) + u))| ≤ |L| / n := by
    rw [abs_mul, abs_neg]
    calc
      _ ≤ |L| * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = _ := by ring
  have hdecomp : a / (Real.log 2 * ((n : ℝ) + u)) - L =
      (a - an) / (Real.log 2 * ((n : ℝ) + u)) +
        (an / (Real.log 2 * (n : ℝ)) - L) * ((n : ℝ) / ((n : ℝ) + u)) +
          -L * (u / ((n : ℝ) + u)) := by
    field_simp
    ring
  rw [hdecomp]
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hthird

/-- SV-06.17's fractional-cutoff extension, uniform for `0 ≤ u ≤ 1`.
The denominator is the actual real cutoff `n + u`, rather than `n`.
Only the integer limit and the exact estimate (4.7) are used. -/
theorem s06_pointLimit_uniform_fractional
    {b : ℕ → ℝ} {breal : ℝ → ℝ} {L : ℝ}
    (hnat : Tendsto (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 L))
    (hfrac : S04FractionalCutoffInput b breal) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |Real.log (breal ((n : ℝ) + u)) /
          (Real.log 2 * ((n : ℝ) + u)) - L| < ε := by
  obtain ⟨C, hC, hfrac⟩ := hfrac
  have hsmall := sqrt_nat_add_one_div_nat_tendsto_zero.const_mul (C / Real.log 2)
  have herr := (hnat.sub_const L).abs
  have hlast := tendsto_const_div_atTop_nhds_zero_nat |L|
  have hall : Tendsto (fun n : ℕ =>
      C / Real.log 2 * (Real.sqrt ((n : ℝ) + 1) / n) +
        |Real.log (b n) / (Real.log 2 * (n : ℝ)) - L| + |L| / n)
      atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self, abs_zero, zero_add, add_zero] using
      (hsmall.add herr).add hlast
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hall.eventually (gt_mem_nhds hε))
  refine ⟨max N 1, fun n hn u hu hu1 => ?_⟩
  exact (fractional_normalized_log_error
    (show 0 < n by omega) hu hu1 hC (hfrac n u hu hu1)).trans_lt
      (hN n (le_trans (le_max_left _ _) hn))

/-- The real-cutoff point limit obtained from the uniform fractional bound.
The proof evaluates the real-cutoff function only at positive depths. -/
theorem s06_realPointLimit_of_integerLimit
    {b : ℕ → ℝ} {breal : ℝ → ℝ} {L : ℝ}
    (hnat : Tendsto (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 L))
    (hfrac : S04FractionalCutoffInput b breal) :
    Tendsto (fun t : ℝ => Real.log (breal t) / (Real.log 2 * t))
      atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := s06_pointLimit_uniform_fractional hnat hfrac ε hε
  refine ⟨(N : ℝ) + 1, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hn : N ≤ ⌊t⌋₊ := Nat.le_floor (by linarith)
  have hu : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le ht0)
  have hu1 : t - (⌊t⌋₊ : ℝ) ≤ 1 := by
    have := Nat.lt_floor_add_one t
    linarith
  have h := hN ⌊t⌋₊ hn (t - (⌊t⌋₊ : ℝ)) hu hu1
  simpa only [add_sub_cancel, Real.dist_eq] using h

/-- The numerical squeeze used in SV-06.19. Its lower comparison is to a
positive quantile sequence with a proved full limit; its upper comparisons
are precisely the arbitrary positive slack bounds in (4.10). -/
theorem s06_limit_of_quantile_and_moment_bounds
    {A b : ℕ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hA : ∀ n : ℕ, 0 < A n) (hb : ∀ n : ℕ, 0 < b n)
    (hbL : Tendsto (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 L))
    (hlower : ∀ n : ℕ, c * b n ≤ A n)
    (hupper : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      A n ≤ C * (2 : ℝ) ^ ((L + δ) * n)) :
    Tendsto (fun n : ℕ => Real.log (A n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 L) := by
  have hparameter : -(1 - (1 : ℝ) * (L + 1)) = L := by ring
  have hbL' : Tendsto (fun n : ℕ => Real.log (b n) / Real.log 2 / n)
      atTop (𝓝 L) := by simpa only [div_div] using hbL
  have hlimsup := normalizedLog2_limsup_of_quantile_and_moment_bounds
    A b c L hc hA hb hbL'.isBoundedUnder_le hbL'.isBoundedUnder_ge
    hbL'.limsup_eq hlower hupper
  have hpoint : S04PointLimsupInput A 1 (L + 1) := by
    constructor
    · obtain ⟨C, hC, hAC⟩ := hupper 1 (by norm_num)
      have hCzero := tendsto_const_div_atTop_nhds_zero_nat (Real.log C / Real.log 2)
      have hu := hCzero.add_const (L + 1)
      apply hu.isBoundedUnder_le.mono_le
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      simpa only [div_div] using
        normalizedLog2_le_of_exponentialBound (hA n) hC hn (hAC n)
    · simpa only [div_div, hparameter] using hlimsup
  have hcross : S04CrossingLimitInput b 1 (L + 1) := by
    simpa only [S04CrossingLimitInput, hparameter] using hbL
  have hcompare : S05PointCrossingComparisonInput A b := by
    refine ⟨c⁻¹, inv_pos.mpr hc, fun n => ?_⟩
    exact (le_inv_mul_iff₀ hc).mpr (hlower n)
  simpa only [hparameter] using
    s06_pointLimit_of_exponent_eq hA hb hpoint hcross hcompare rfl

/-- A `C√(n+1)` bound for `n ≥ 1` extends to all `n` with the constant `max C |f 0|`. -/
theorem s06_sqrt_bound_all_of_pos {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 1 ≤ n → |f n| ≤ C * Real.sqrt ((n : ℝ) + 1)) :
    ∀ n : ℕ, |f n| ≤ max C |f 0| * Real.sqrt ((n : ℝ) + 1) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (h n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- SV-06.19's point-moment argument for actual random distances. Here `G`
indexes a fixed compact family of separated buffered point geometries.
The positive moment root is the literal integral formula even when `p < 1`.
The outstanding upper bound and logarithmic quantile comparison are the
named, exact §§4/2 predecessors, and the reference limit is SV-06.17. -/
theorem s06_pointMoment_limits_of_pointLimit
    {G Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℕ → G → Ω → ℝ} {b : ℕ → ℝ} {p q ξ Q : ℝ}
    (hp : 0 < p) (_hpQ : p < 2 * Q / ξ) (hq0 : 0 < q) (hq1 : q < 1)
    (hD : ∀ (n : ℕ) (g : G), AEMeasurable (D n g) P)
    (hDpos : ∀ (n : ℕ) (g : G), ∀ᵐ ω ∂P, 0 < D n g ω)
    (hbL : Tendsto (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 (-(1 - ξ * Q))))
    (hupper : S04PointMomentUpperInput P D p ξ Q)
    (hcompare : S02PointQuantileComparisonInput P D q b) :
    (∀ g : G, Tendsto
      (fun n : ℕ => Real.log ((∫ ω, (D n g ω) ^ p ∂P) ^ (1 / p)) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - ξ * Q)))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (g : G),
      (∫ ω, (D n g ω) ^ p ∂P) ^ (1 / p) ≤
        C * (2 : ℝ) ^ ((-(1 - ξ * Q) + δ) * n)) := by
  refine ⟨fun g => ?_, hupper.2⟩
  let v : ℕ → ℝ := fun n =>
    LQGMetric.lowerQuantile (P.map (D n g)) (ENNReal.ofReal q)
  have hv : ∀ n : ℕ, 0 < v n := fun n =>
    HigherDimLFPP.Conc.lowerQuantile_map_pos (hD n g) (hDpos n g)
      (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  obtain ⟨C, hC, hcompare⟩ := hcompare
  have hvL : Tendsto (fun n : ℕ => Real.log (v n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 (-(1 - ξ * Q))) := by
    have hbL' : Tendsto (fun n : ℕ => Real.log (b n) / Real.log 2 / n)
        atTop (𝓝 (-(1 - ξ * Q))) := by simpa only [div_div] using hbL
    simpa only [div_div] using normalized_limit_of_sqrt_log_error
      (s06_sqrt_bound_all_of_pos hC (fun n hn => hcompare n g hn)) hbL'
  have hc : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  have hlower : ∀ n : ℕ, (1 - q) ^ (1 / p) * v n ≤
      (∫ ω, (D n g ω) ^ p ∂P) ^ (1 / p) := fun n =>
    s06_momentRoot_ge_lowerQuantile (hD n g)
      ((hDpos n g).mono fun _ h => h.le) hp hq0 hq1 (hv n) rfl (hupper.1 n g)
  apply s06_limit_of_quantile_and_moment_bounds hc
    (fun n => (mul_pos hc (hv n)).trans_le (hlower n)) hv hvL hlower
  intro δ hδ
  obtain ⟨Cδ, hCδ, hbound⟩ := hupper.2 δ hδ
  exact ⟨Cδ, hCδ, fun n => hbound n g⟩

/-- The point-only envelope (4.11) has the full exponent in SV-06.19.
Its argument is the actual finite maximum of positive moment roots, and
the finite family contains the reference geometry `g₀`. This is the §4
point envelope, not the envelope introduced in §7. -/
theorem s06_pointMomentEnvelope_limit_of_pointLimit
    {G Ω : Type*} [Fintype G] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℕ → G → Ω → ℝ} {b : ℕ → ℝ} {p q ξ Q η : ℝ}
    (g₀ : G) (hp : 0 < p) (_hpQ : p < 2 * Q / ξ)
    (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η)
    (hD : ∀ (n : ℕ) (g : G), AEMeasurable (D n g) P)
    (hDpos : ∀ (n : ℕ) (g : G), ∀ᵐ ω ∂P, 0 < D n g ω)
    (href : ∀ n : ℕ,
      b n = LQGMetric.lowerQuantile (P.map (D n g₀)) (ENNReal.ofReal q))
    (hbL : Tendsto (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ)))
      atTop (𝓝 (-(1 - ξ * Q))))
    (hupper : S04PointMomentUpperInput P D p ξ Q) :
    let A : ℕ → ℝ := fun n => (Finset.univ : Finset G).sup'
      ⟨g₀, Finset.mem_univ g₀⟩ (fun g => (∫ ω, (D n g ω) ^ p ∂P) ^ (1 / p))
    Tendsto (fun n : ℕ => Real.log (pointMomentEnvelope A (1 - ξ * Q) η n) /
      (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - ξ * Q))) := by
  let A : ℕ → ℝ := fun n => (Finset.univ : Finset G).sup'
    ⟨g₀, Finset.mem_univ g₀⟩ (fun g => (∫ ω, (D n g ω) ^ p ∂P) ^ (1 / p))
  change Tendsto (fun n : ℕ => Real.log (pointMomentEnvelope A (1 - ξ * Q) η n) /
    (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - ξ * Q)))
  have hb : ∀ n : ℕ, 0 < b n := by
    intro n
    rw [href n]
    exact HigherDimLFPP.Conc.lowerQuantile_map_pos (hD n g₀) (hDpos n g₀)
      (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  have hc : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  have hlower : ∀ n : ℕ, (1 - q) ^ (1 / p) * b n ≤ A n := by
    intro n
    have hmoment := s06_momentRoot_ge_lowerQuantile (hD n g₀)
      ((hDpos n g₀).mono fun _ h => h.le) hp hq0 hq1 (hb n) (href n) (hupper.1 n g₀)
    exact hmoment.trans (Finset.le_sup'
      (fun g => (∫ ω, (D n g ω) ^ p ∂P) ^ (1 / p)) (Finset.mem_univ g₀))
  have hA : ∀ n : ℕ, 0 < A n := fun n =>
    (mul_pos hc (hb n)).trans_le (hlower n)
  apply s06_limit_of_quantile_and_moment_bounds hc
    (pointMomentEnvelope_pos A (1 - ξ * Q) η hA) hb hbL
    (fun n => (hlower n).trans (le_pointMomentEnvelope A (1 - ξ * Q) η n))
  intro δ hδ
  obtain ⟨C, hC, hbound⟩ := hupper.2 δ hδ
  refine ⟨C, hC, pointMomentEnvelope_exponentialBound A (1 - ξ * Q) η δ C hC.le
    (by linarith) ?_⟩
  intro j
  exact Finset.sup'_le _ _ (fun g _ => hbound j g)

end PositiveQMetric

#print axioms PositiveQMetric.s06_pointLimit_of_exponent_eq
#print axioms PositiveQMetric.s06_pointLimit_uniform_fractional
#print axioms PositiveQMetric.s06_realPointLimit_of_integerLimit
#print axioms PositiveQMetric.s06_limit_of_quantile_and_moment_bounds
#print axioms PositiveQMetric.s06_pointMoment_limits_of_pointLimit
#print axioms PositiveQMetric.s06_pointMomentEnvelope_limit_of_pointLimit
