import PositiveQMetric.S21.T21R7WCov
import PositiveQMetric.S21.UnitWindow
import LQGMetric.Gaussian.SupTailBorell

/-!
# T21-R7W (2/3): level ingredients of the unit-ratio window in every dimension

* `t21r7w_sum_geom`: `∑_{k ∈ W} 8^{−|j−k|} ≤ 9/7` for every finite `W ⊆ ℤ`;
* `t21r7w_level_cov`: for chain radii `r_j ∈ [64^j, 256·64^j]` and sites in the cells
  `‖z − c‖_∞ < 9/16·64^j`, `|Cov(Y_j(z), Y_k(z'))| ≤ K_d 8^{−|j−k|}` where
  `Y_j(z) = h_{r_j}(c) − h_{64^j}(z)` (from `t21r7w_cov_le`);
* `t21r7w_level_sup`: `E sup_{n} (Y_j(e_n))⁺ 1{e_n ∈ cell} ≤ m`, uniformly in `j`, `c`, `r_j`
  (layer cake on the library's compact-block Gaussian tail `l2a_exists_dyadic_block_tail`);
* `t21r7w_fail_dense`: a unit-ratio failure at level `j` gives a point `e_n` of a dense sequence in
  the cell with `Y_j(e_n) > 2A` (continuity of sphere averages);
* `t21r7w_isGaussianProcess_sum`: finite linear combinations of the `Y_j(e_n)` form a Gaussian
  process.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- `∑_{k ∈ W} 8^{−|j−k|} ≤ 9/7`. -/
theorem t21r7w_sum_geom (W : Finset ℤ) (j : ℤ) :
    ∑ k ∈ W, (1 / 8 : ℝ) ^ (j - k).natAbs ≤ 9 / 7 := by
  set f : ℤ → ℝ := fun m => (1 / 8 : ℝ) ^ m.natAbs with hf
  have hg := hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  have h1 : HasSum (fun n : ℕ => f n) (1 - 1 / 8)⁻¹ := by
    refine hg.congr_fun fun n => ?_
    simp [hf]
  have h2 : HasSum (fun n : ℕ => f (-(n + 1))) (1 / 8 * (1 - 1 / 8)⁻¹) := by
    refine (hg.mul_left (1 / 8)).congr_fun fun n => ?_
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by
      rw [Int.natAbs_neg]; exact Int.natAbs_natCast (n + 1)
    simp only [hf, hn, pow_succ]
    ring
  have hs := h1.of_nat_of_neg_add_one h2
  have hval : (1 - 1 / 8 : ℝ)⁻¹ + 1 / 8 * (1 - 1 / 8)⁻¹ = 9 / 7 := by norm_num
  rw [hval] at hs
  have himg : ∑ k ∈ W, (1 / 8 : ℝ) ^ (j - k).natAbs = ∑ m ∈ W.image (fun k => j - k), f m := by
    rw [Finset.sum_image fun a _ b _ h => by simpa using h]
  rw [himg]
  exact sum_le_hasSum _ (fun m _ => by positivity) hs

/-- `√(B·64^k/64^j) = √B · 8^{−(j−k)}` for `k ≤ j`. -/
theorem t21r7w_sqrt_ratio {j k : ℤ} (hkj : k ≤ j) {B : ℝ} (hB : 0 ≤ B) :
    Real.sqrt (B * (64 : ℝ) ^ k / (64 : ℝ) ^ j) = Real.sqrt B * (1 / 8 : ℝ) ^ (j - k).natAbs := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = k + n := ⟨(j - k).toNat, by omega⟩
  have hnat : (j - k).natAbs = n := by
    rw [show j - k = (n : ℤ) by omega]; exact Int.natAbs_natCast n
  rw [hnat, hn, zpow_add₀ (by norm_num), zpow_natCast]
  have h64 : 0 < (64 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hsq : ((1 / 8 : ℝ) ^ n) ^ 2 = ((64 : ℝ) ^ n)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]; norm_num
  have e : B * (64 : ℝ) ^ k / ((64 : ℝ) ^ k * (64 : ℝ) ^ n) = B * ((1 / 8 : ℝ) ^ n) ^ 2 := by
    rw [hsq]; field_simp
  rw [e, Real.sqrt_mul hB, Real.sqrt_sq (by positivity)]

/-- The level covariance constant `K_d = 4 (1 + 2·2^d) √(256 + √d)`. -/
def t21r7wK (d : ℕ) : ℝ := 4 * (1 + 2 * 2 ^ d) * Real.sqrt (256 + Real.sqrt d)

theorem t21r7wK_pos (d : ℕ) : 0 < t21r7wK d := by
  unfold t21r7wK
  have : 0 < Real.sqrt (256 + Real.sqrt d) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem t21r7w_level_cov_le (p : Parameters) {j k : ℤ} (hkj : k ≤ j) {c z z' : Space p.d}
    {rj rk : ℝ} (hrj : (64 : ℝ) ^ j ≤ rj) (hrk : 0 < rk) (hrk' : rk ≤ 256 * (64 : ℝ) ^ k)
    (hz' : cubicalRadius (z' - c) < 9 / 16 * (64 : ℝ) ^ k) :
    |cov[fun g : Distribution p.d => sphereAvg g rj c - sphereAvg g ((64 : ℝ) ^ j) z,
      fun g => sphereAvg g rk c - sphereAvg g ((64 : ℝ) ^ k) z'; normLGFLaw p.d]| ≤
      t21r7wK p.d * (1 / 8 : ℝ) ^ (j - k).natAbs := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨-, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have h64j : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have h64k : 0 < (64 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hsd : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have hS₂ : ‖z' - c‖ + (64 : ℝ) ^ k ≤ (256 + Real.sqrt p.d) * (64 : ℝ) ^ k := by
    have h1 := norm_le_sqrt_mul_cubicalRadius (z' - c)
    have h2 : Real.sqrt p.d * cubicalRadius (z' - c) ≤ Real.sqrt p.d * (9 / 16 * (64 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hz'.le hsd
    nlinarith
  have hS₁ : ‖c - c‖ + rk ≤ (256 + Real.sqrt p.d) * (64 : ℝ) ^ k := by
    rw [sub_self, norm_zero, zero_add]; nlinarith
  have hc := t21r7w_cov_le hd2 hnorm.1 h64j hrj le_rfl hrk h64k c z c z' c hS₁ hS₂
  refine hc.trans (le_of_eq ?_)
  rw [t21r7w_sqrt_ratio hkj (by positivity), t21r7wK]
  ring

/-- **Level covariances decay geometrically** across levels. -/
theorem t21r7w_level_cov (p : Parameters) {j k : ℤ} {c z z' : Space p.d} {rj rk : ℝ}
    (hrj : (64 : ℝ) ^ j ≤ rj) (hrj' : rj ≤ 256 * (64 : ℝ) ^ j) (hrk : (64 : ℝ) ^ k ≤ rk)
    (hrk' : rk ≤ 256 * (64 : ℝ) ^ k) (hz : cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j)
    (hz' : cubicalRadius (z' - c) < 9 / 16 * (64 : ℝ) ^ k) :
    |cov[fun g : Distribution p.d => sphereAvg g rj c - sphereAvg g ((64 : ℝ) ^ j) z,
      fun g => sphereAvg g rk c - sphereAvg g ((64 : ℝ) ^ k) z'; normLGFLaw p.d]| ≤
      t21r7wK p.d * (1 / 8 : ℝ) ^ (j - k).natAbs := by
  rcases le_total k j with hkj | hjk
  · exact t21r7w_level_cov_le p hkj hrj ((zpow_pos (by norm_num) k).trans_le hrk) hrk' hz'
  · rw [covariance_comm, show (j - k).natAbs = (k - j).natAbs by
      rw [← Int.natAbs_neg, neg_sub]]
    exact t21r7w_level_cov_le p hjk hrk ((zpow_pos (by norm_num) j).trans_le hrj) hrj' hz

/-- The positive part of the level variable at the `n`-th point of a sequence, kept only when the
point lies in the level cell `‖z − c‖_∞ < 9/16·64^j`. -/
def t21r7wPhi (p : Parameters) (j : ℤ) (c : Space p.d) (r : ℝ) (e : ℕ → Space p.d) (n : ℕ)
    (g : Distribution p.d) : ℝ :=
  if cubicalRadius (e n - c) < 9 / 16 * (64 : ℝ) ^ j then
    max (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) (e n)) 0 else 0

theorem t21r7wPhi_nonneg (p : Parameters) (j : ℤ) (c : Space p.d) (r : ℝ) (e : ℕ → Space p.d)
    (n : ℕ) (g : Distribution p.d) : 0 ≤ t21r7wPhi p j c r e n g := by
  unfold t21r7wPhi
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- **Expected level supremum**: `E sup_n t21r7wPhi ≤ m`, uniformly in the level, the centre and
the chain radius `r ∈ [64^j, 256·64^j]`. -/
theorem t21r7w_level_sup (p : Parameters) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ (j : ℤ) (c : Space p.d) (r : ℝ), (64 : ℝ) ^ j ≤ r →
      r ≤ 256 * (64 : ℝ) ^ j → ∀ e : ℕ → Space p.d,
        Integrable (fun g => ⨆ n, t21r7wPhi p j c r e n g) (normLGFLaw p.d) ∧
        ∫ g, (⨆ n, t21r7wPhi p j c r e n g) ∂normLGFLaw p.d ≤ m := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set L : Set (ℝ × Space p.d) := Icc (1 : ℝ) 256 ×ˢ Metric.closedBall 0 (Real.sqrt p.d) with hL
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hL0 : ∀ q ∈ L, 0 < q.1 := fun q hq => lt_of_lt_of_le one_pos hq.1.1
  obtain ⟨c₀, C₀, hc₀, hC₀, htail⟩ := l2a_exists_dyadic_block_tail hd2 hLc hL0
  set b := c₀ / 4 with hb
  have hb0 : 0 < b := by positivity
  refine ⟨C₀ * (Real.sqrt (Real.pi / b) / 2), by positivity, fun j c r hr1 hr256 e => ?_⟩
  set μ := normLGFLaw p.d
  have hpos64 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hr : 0 < r := hpos64.trans_le hr1
  have h64 : (2 : ℝ) ^ (6 * j) = (64 : ℝ) ^ j := by rw [zpow_mul]; norm_num
  set S : Distribution p.d → ℝ := fun g => ⨆ n, t21r7wPhi p j c r e n g with hS
  have hS0 : ∀ g, 0 ≤ S g := fun g => Real.iSup_nonneg fun n => t21r7wPhi_nonneg p j c r e n g
  have hφm : ∀ n, AEMeasurable (t21r7wPhi p j c r e n) μ := by
    intro n
    have hY := (hnorm.1.hasGaussianLaw_sphereAvg_sub hd2 hr hpos64 c (e n)).1.aemeasurable
    by_cases hcell : cubicalRadius (e n - c) < 9 / 16 * (64 : ℝ) ^ j
    · have : t21r7wPhi p j c r e n =
          fun g => max (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) (e n)) 0 := by
        funext g; simp [t21r7wPhi, hcell]
      rw [this]
      exact hY.max aemeasurable_const
    · have : t21r7wPhi p j c r e n = fun _ => 0 := by
        funext g; simp [t21r7wPhi, hcell]
      rw [this]
      exact aemeasurable_const
  have hSm : AEMeasurable S μ := AEMeasurable.iSup hφm
  -- the tail of `S`
  have htailS : ∀ a : ℝ, 0 < a → μ {g | a < S g} ≤ ENNReal.ofReal (C₀ * Real.exp (-b * a ^ 2)) := by
    intro a ha
    have hT := htail (6 * j) c hnorm.1 (a / 2) (by positivity)
    rw [h64] at hT
    have hexp : C₀ * Real.exp (-c₀ * (a / 2) ^ 2) = C₀ * Real.exp (-b * a ^ 2) := by
      rw [hb]; ring_nf
    rw [hexp] at hT
    refine (measure_mono_ae ?_).trans hT
    filter_upwards [hnorm.1.ae_continuousOn_sphereAvg hd2] with g hg
    intro hgS
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show a < ⨆ n, t21r7wPhi p j c r e n g from hgS)
    simp only [t21r7wPhi] at hn
    split_ifs at hn with hcell
    swap
    · exact absurd hn (not_lt.2 ha.le)
    set z := e n
    have hY : a < sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z := by
      rcases le_total (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z) 0 with h | h
      · rw [max_eq_right h] at hn; linarith
      · rwa [max_eq_left h] at hn
    set f : ℝ × Space p.d → ℝ := fun q => |sphereAvg g ((64 : ℝ) ^ j * q.1)
      ((64 : ℝ) ^ j • q.2 + c) - sphereAvg g ((64 : ℝ) ^ j) c| with hf
    have hcs : ContinuousOn (fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) (Ioi 0 ×ˢ univ) := hg.2
    have hcont : ContinuousOn f L := by
      have hφ : Continuous fun q : ℝ × Space p.d =>
          ((64 : ℝ) ^ j * q.1, (64 : ℝ) ^ j • q.2 + c) := by fun_prop
      have h1 := hcs.comp hφ.continuousOn (fun q hq => ⟨mul_pos hpos64 (hL0 q hq), mem_univ _⟩)
      exact (h1.sub continuousOn_const).abs
    have hbdd : BddAbove (range fun q : L => f q) := by
      rw [← Set.image_eq_range]; exact hLc.bddAbove_image hcont
    have hmemA : ((r / (64 : ℝ) ^ j, (0 : Space p.d)) : ℝ × Space p.d) ∈ L := by
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · rw [le_div_iff₀ hpos64]; linarith
      · rw [div_le_iff₀ hpos64]; linarith
    have hmemB : ((1 : ℝ), ((64 : ℝ) ^ j)⁻¹ • (z - c)) ∈ L := by
      refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos64)]
      have hn' := norm_le_sqrt_mul_cubicalRadius (z - c)
      rw [inv_mul_le_iff₀ hpos64]
      nlinarith [Real.sqrt_nonneg (p.d : ℝ)]
    have hfA : f (r / (64 : ℝ) ^ j, 0) = |sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c| := by
      simp only [hf, smul_zero, zero_add, mul_div_cancel₀ _ hpos64.ne']
    have hfB : f (1, ((64 : ℝ) ^ j)⁻¹ • (z - c)) =
        |sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c| := by
      simp only [hf, mul_one, smul_smul, mul_inv_cancel₀ hpos64.ne', one_smul, sub_add_cancel]
    have hsplit : a < |sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c| +
        |sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c| := by
      have := abs_sub (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c)
        (sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c)
      have h4 : sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z ≤
          |(sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c) -
            (sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c)| := by
        refine le_trans (le_of_eq ?_) (le_abs_self _); ring
      linarith
    show a / 2 ≤ ⨆ q : L, f q
    rcases le_or_gt (|sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c|)
        (|sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c|) with hab | hab
    · refine le_ciSup_of_le hbdd ⟨_, hmemA⟩ ?_
      show a / 2 ≤ f (r / (64 : ℝ) ^ j, 0)
      rw [hfA]; linarith
    · refine le_ciSup_of_le hbdd ⟨_, hmemB⟩ ?_
      show a / 2 ≤ f (1, ((64 : ℝ) ^ j)⁻¹ • (z - c))
      rw [hfB]; linarith
  -- layer cake
  have hlint : ∫⁻ g, ENNReal.ofReal (S g) ∂μ ≤
      ENNReal.ofReal (C₀ * (Real.sqrt (Real.pi / b) / 2)) := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hS0) hSm]
    have hint : Integrable (fun t : ℝ => C₀ * Real.exp (-b * t ^ 2)) (volume.restrict (Ioi 0)) :=
      ((integrable_exp_neg_mul_sq hb0).integrableOn).const_mul C₀
    calc ∫⁻ t in Ioi 0, μ {g | t < S g}
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (C₀ * Real.exp (-b * t ^ 2)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => htailS t ht
      _ = ENNReal.ofReal (∫ t in Ioi 0, C₀ * Real.exp (-b * t ^ 2)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity)]
      _ = ENNReal.ofReal (C₀ * (Real.sqrt (Real.pi / b) / 2)) := by
          rw [integral_const_mul, integral_gaussian_Ioi]
  refine ⟨⟨hSm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hS0)).2
    (hlint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hS0) hSm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- **A failing level has a dense witness**: if the unit ratio fails at level `j` and the sphere
averages are continuous, some point `e_n` of a dense sequence lies in the cell and has
`h_r(c) − h_{64^j}(e_n) > 2A`, where `ξQ log 256 + 2ξA ≤ log Λ`. -/
theorem t21r7w_fail_dense (p : Parameters) (hQ : 0 ≤ Q p) {e : ℕ → Space p.d} (he : DenseRange e)
    {g : Distribution p.d}
    (hg : ContinuousOn (fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) (Ioi 0 ×ˢ univ))
    {j : ℤ} {c : Space p.d} {r Λ A : ℝ} (hr : 0 < r) (hr256 : r ≤ 256 * (64 : ℝ) ^ j)
    (hΛ : 0 < Λ) (hA : p.ξ.1 * Q p * Real.log 256 + 2 * p.ξ.1 * A ≤ Real.log Λ)
    (hfail : ¬ ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
      s21Unit p r c g ≤ Λ * s21Unit p ((64 : ℝ) ^ j) z g) :
    ∃ n, cubicalRadius (e n - c) < 9 / 16 * (64 : ℝ) ^ j ∧
      2 * A < sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) (e n) := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hpos64 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  push Not at hfail
  obtain ⟨z, hz, hlt⟩ := hfail
  have hdiff : 2 * A < sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z := by
    simp only [s21Unit, abs_of_pos hr, abs_of_pos hpos64] at hlt
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_mul hΛ.ne' (mul_pos (Real.rpow_pos_of_pos hpos64 _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hpos64 _).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hr _).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_exp, Real.log_rpow hpos64, Real.log_rpow hr] at hlog
    have hlr : Real.log r ≤ Real.log 256 + Real.log ((64 : ℝ) ^ j) := by
      rw [← Real.log_mul (by norm_num) hpos64.ne']
      exact Real.log_le_log hr hr256
    have hξQ : 0 ≤ p.ξ.1 * Q p := mul_nonneg hξ.le hQ
    have hlr' := mul_le_mul_of_nonneg_left hlr hξQ
    have e1 : p.ξ.1 * (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z) =
        p.ξ.1 * sphereAvg g r c - p.ξ.1 * sphereAvg g ((64 : ℝ) ^ j) z := by ring
    have e2 : p.ξ.1 * Q p * (Real.log 256 + Real.log ((64 : ℝ) ^ j)) =
        p.ξ.1 * Q p * Real.log 256 + p.ξ.1 * Q p * Real.log ((64 : ℝ) ^ j) := by ring
    have e3 : p.ξ.1 * (2 * A) = 2 * p.ξ.1 * A := by ring
    have h3 : p.ξ.1 * (2 * A) < p.ξ.1 * (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z) := by
      rw [e1, e3]; linarith
    exact lt_of_mul_lt_mul_left h3 hξ.le
  have h1 : Continuous ((fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) ∘
      fun z' : Space p.d => ((64 : ℝ) ^ j, z')) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z' => ⟨mem_Ioi.2 hpos64, mem_univ _⟩)
  have hcY : Continuous fun z' : Space p.d => sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z' :=
    continuous_const.sub h1
  have hcr : Continuous fun z' : Space p.d => cubicalRadius (z' - c) :=
    continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
  have hU1 : IsOpen {z' : Space p.d | cubicalRadius (z' - c) < 9 / 16 * (64 : ℝ) ^ j} :=
    isOpen_lt hcr continuous_const
  have hU2 : IsOpen {z' : Space p.d | 2 * A < sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z'} :=
    isOpen_lt continuous_const hcY
  obtain ⟨n, hn1, hn2⟩ := he.exists_mem_open (hU1.inter hU2) ⟨z, hz, hdiff⟩
  exact ⟨n, hn1, hn2⟩

/-- **Finite linear combinations of level variables form a Gaussian process.** -/
theorem t21r7w_isGaussianProcess_sum (p : Parameters) {ι : Type*} [Fintype ι] (lev : ι → ℤ)
    (rad : ℤ → ℝ) (hrad : ∀ j, 0 < rad j) (c : Space p.d) (e : ℕ → Space p.d) (T : Type*)
    (coef : T → ι → ℝ) (pt : T → ι → ℕ) :
    IsGaussianProcess (fun (τ : T) (g : Distribution p.d) => ∑ i, coef τ i *
      (sphereAvg g (rad (lev i)) c - sphereAvg g ((64 : ℝ) ^ (lev i)) (e (pt τ i))))
      (normLGFLaw p.d) := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨-, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have hG := (hnorm.1.isGaussianProcess_sphereAvg_sub hd2).comp_right
    (fun q : ι × ℕ => (Sum.inl (⟨((rad (lev q.1), c), ((64 : ℝ) ^ (lev q.1), e q.2)),
      hrad _, zpow_pos (by norm_num) _⟩ : SphPair p.d) : SphPair p.d ⊕ TestRd0 p.d))
  have hB : IsGaussianProcess (fun (q : ι × ℕ) (g : Distribution p.d) =>
      sphereAvg g (rad (lev q.1)) c - sphereAvg g ((64 : ℝ) ^ (lev q.1)) (e q.2))
      (normLGFLaw p.d) :=
    hG.congr fun q => ae_of_all _ fun g => rfl
  refine hB.of_isGaussianProcess fun τ => ?_
  set I : Finset (ι × ℕ) := Finset.univ.image (fun i => (i, pt τ i)) with hI
  have hmem : ∀ i, (i, pt τ i) ∈ I := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨I, ∑ i, coef τ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ)
    (⟨(i, pt τ i), hmem i⟩ : I), fun g => ?_⟩
  simp [Finset.restrict]

end PositiveQMetric

#print axioms PositiveQMetric.t21r7w_sum_geom
#print axioms PositiveQMetric.t21r7w_level_cov
#print axioms PositiveQMetric.t21r7w_level_sup
#print axioms PositiveQMetric.t21r7w_fail_dense
#print axioms PositiveQMetric.t21r7w_isGaussianProcess_sum
