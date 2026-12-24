import ChargeContinuity.SepTaylor
import ChargeContinuity.SepEngine
import PositiveQMetric.Field.AnnularExtension
import HigherDimLQGMetric.Markov.Covariance

/-!
# Separated windows (the two arrangements of Lemma 1.2)

`WindowsSep U K`: the covariance form of the whole-space field modulo constants on the windows `U i` is at most `K` times its block diagonal. This is a statement about sets in `ℝ^d` only.

* `windowsSep_annuli`: annuli `a r i < |x - z i| < b r i` with `|z i - x| ≤ κ r i` and radii which decrease at least by the factor `A` from level to level. The levels are arbitrary different integers (small and large radii at once, gaps allowed).
* `windowsSep_balls`: `N` balls of radius `r` whose centers have distances at least `A r`, `A ≥ C √N`.

In both, `K > 1` is arbitrary; the paper uses `K = 2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace ChargeContinuity.Sep

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- For test functions `φ i` of integral zero with support in `U i`: `Var (h, ∑ φ i) ≤ K ∑ Var (h, φ i)`. -/
def WindowsSep (U : ι → Set (Rd d)) (K : ℝ) : Prop :=
  ∀ φ : ι → TestRd0 d, (∀ i, tsupport (φ i).1 ⊆ U i) → ∑ i, ∑ j, logCovRd (φ i).1 (φ j).1 ≤ K * ∑ i, logCovRd (φ i).1 (φ i).1

theorem WindowsSep.mono {U V : ι → Set (Rd d)} {K : ℝ} (h : WindowsSep V K) (hUV : ∀ i, U i ⊆ V i) : WindowsSep U K :=
  fun φ hφ => h φ fun i => (hφ i).trans (hUV i)

theorem logNorm_sq (hd : 1 ≤ d) (φ : TestRd0 d) : logNorm φ.1 ^ 2 = logCovRd φ.1 φ.1 := by
  obtain ⟨κ, hκ, h⟩ := logCovRd_eq_fourier hd
  rw [logNorm, Real.sq_sqrt]
  rw [h φ]; exact mul_nonneg hκ.le (integral_nonneg fun ζ => by positivity)

/-- Small correlations: the sum in each row is at most `K - 1`. -/
theorem windowsSep_of_corr (hd : 1 ≤ d) {U : ι → Set (Rd d)} {K : ℝ} (c : ι → ι → ℝ) (hc0 : ∀ i j, 0 ≤ c i j) (hcs : ∀ i j, c i j = c j i) [DecidableEq ι]
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ K - 1)
    (hcorr : ∀ i j, i ≠ j → ∀ φ ψ : TestRd0 d, tsupport φ.1 ⊆ U i → tsupport ψ.1 ⊆ U j → |logCovRd φ.1 ψ.1| ≤ c i j * (logNorm φ.1 * logNorm ψ.1)) :
    WindowsSep U K := by
  intro φ hφ
  let n : ι → ℝ := fun i => logNorm (φ i).1
  have hn : ∀ i, logCovRd (φ i).1 (φ i).1 = n i ^ 2 := fun i => (logNorm_sq hd (φ i)).symm
  have h1 : ∀ i, ∑ j, logCovRd (φ i).1 (φ j).1 ≤ n i ^ 2 + ∑ j ∈ Finset.univ.erase i, c i j * ((n i ^ 2 + n j ^ 2) / 2) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hn i]
    refine add_le_add_right (Finset.sum_le_sum fun j hj => ?_) _
    refine (le_abs_self _).trans ((hcorr i j (Finset.ne_of_mem_erase hj).symm _ _ (hφ i) (hφ j)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (n i - n j)]) (hc0 i j)
  have hsym : ∑ i, ∑ j ∈ Finset.univ.erase i, c i j * n j ^ 2 = ∑ i, ∑ j ∈ Finset.univ.erase i, c i j * n i ^ 2 := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.erase j) (by intro x y; simp [eq_comm])]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcs]
  calc _ ≤ ∑ i, (n i ^ 2 + ∑ j ∈ Finset.univ.erase i, c i j * ((n i ^ 2 + n j ^ 2) / 2)) := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ i, n i ^ 2 + (∑ i, ∑ j ∈ Finset.univ.erase i, c i j * n i ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, c i j * n j ^ 2) / 2 := by
      simp only [add_div, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
    _ = ∑ i, n i ^ 2 + ∑ i, (∑ j ∈ Finset.univ.erase i, c i j) * n i ^ 2 := by
      rw [hsym, add_self_div_two]
      simp only [Finset.sum_mul]
    _ ≤ ∑ i, n i ^ 2 + ∑ i, (K - 1) * n i ^ 2 := by
      gcongr with i _
      exact hrow i
    _ = K * ∑ i, logCovRd (φ i).1 (φ i).1 := by
      simp only [hn, ← Finset.mul_sum]; ring

/-- **The second arrangement**: `N` balls of radius `r`, distances of the centers at least `A r`, `A ≥ C √N`. -/
theorem windowsSep_balls (hd : 1 ≤ d) {K : ℝ} (hK : 1 < K) : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (r A : ℝ) (z : ι → Rd d), 0 < r →
    C * √(Fintype.card ι) ≤ A → (∀ i j, i ≠ j → A * r ≤ ‖z i - z j‖) → WindowsSep (fun i => Metric.closedBall (z i) r) K := by
  classical
  obtain ⟨C, hC, h⟩ := cov_balls hd
  have hK' : 0 < K - 1 := by linarith
  refine ⟨max 4 √(C / (K - 1)), by positivity, ?_⟩
  intro ι _ r A z hr hA hz
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro φ _; simp
  have hN : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hN1 : 1 ≤ √(Fintype.card ι : ℝ) := Real.one_le_sqrt.2 hN
  have hA4 : 4 ≤ A := by
    refine le_trans ?_ hA
    calc (4 : ℝ) = 4 * 1 := by ring
      _ ≤ _ := mul_le_mul (le_max_left _ _) hN1 zero_le_one (by positivity)
  have hA2 : C * Fintype.card ι ≤ (K - 1) * A ^ 2 := by
    have h1 : √(C / (K - 1)) * √(Fintype.card ι : ℝ) ≤ A := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hA
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hK'] at h2
    linarith
  refine windowsSep_of_corr hd (fun _ _ => C / A ^ 2) (fun _ _ => by positivity) (fun _ _ => rfl) (fun i => ?_) fun i j hij φ ψ hφ hψ => ?_
  · rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ _
    nlinarith
  · exact h r A hr hA4 (z i) (z j) (hz j i hij.symm) φ ψ hφ hψ

omit [Fintype ι] in
theorem sum_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (s : Finset ι) (g : ι → ℕ) (hg : Set.InjOn g s) (hg1 : ∀ i ∈ s, 1 ≤ g i) : ∑ i ∈ s, q ^ g i ≤ q / (1 - q) := by
  classical
  have h1 : ∀ i ∈ s, q ^ g i = q * q ^ (g i - 1) := fun i hi => by rw [← pow_succ']; congr 1; have := hg1 i hi; omega
  have hinj : Set.InjOn (fun i => g i - 1) s := fun i hi j hj hij => hg hi hj (by
    have := hg1 i hi; have := hg1 j hj; simp only at hij; omega)
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.sum_image (f := fun k => q ^ k) hinj, div_eq_mul_inv, ← tsum_geometric_of_lt_one hq0 hq1]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun _ _ => pow_nonneg hq0 _) hq0

/-- `logCov_decay` around an arbitrary center -/
theorem cov_annuli (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (x : Rd d) (r r' : ℝ), 0 < r' → r' ≤ ε₀ * r →
    ∀ φ ψ : TestRd0 d, tsupport φ.1 ⊆ ann x (a * r) (b * r) → tsupport ψ.1 ⊆ ann x (a * r') (b * r') → |logCovRd φ.1 ψ.1| ≤ C * (r' / r) * (logNorm φ.1 * logNorm ψ.1) := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := logCov_decay hd ha hab
  refine ⟨C, ε₀, hC, hε, fun x r r' hr' hrr φ ψ hφ hψ => ?_⟩
  have hs : ∀ (χ : TestRd0 d) (s t : ℝ), tsupport χ.1 ⊆ ann x s t → tsupport (testAffinePull0 1 (-x) χ).1 ⊆ ann 0 s t := by
    intro χ s t hχ
    have e : (((testAffinePull0 1 (-x) χ).1 : TestRd d) : Rd d → ℝ) = χ.1 ∘ fun y => y + x := by
      funext y
      rw [testAffinePull0_val, testAffinePull_one_apply, sub_neg_eq_add]; rfl
    rw [e]
    intro y hy
    have h1 := hχ (tsupport_comp_subset_preimage _ (continuous_id.add continuous_const) hy)
    simpa [ann] using h1
  have h1 := h r r' hr' hrr _ _ (hs φ _ _ hφ) (hs ψ _ _ hψ)
  have hcov : ∀ χ θ : TestRd0 d, logCovRd (testAffinePull0 1 (-x) χ).1 (testAffinePull0 1 (-x) θ).1 = logCovRd χ.1 θ.1 := fun χ θ => by
    rw [testAffinePull0_val, testAffinePull0_val, logCovRd_testAffinePull χ.1 θ.1 θ.2 one_pos (-x), one_pow, one_mul]
  have hnorm : ∀ χ : TestRd0 d, logNorm (testAffinePull0 1 (-x) χ).1 = logNorm χ.1 := fun χ => by rw [logNorm, hcov, logNorm]
  rwa [hcov, hnorm, hnorm] at h1

/-- **The first arrangement**: hollow windows about a point, the radii `r i` decrease at least by the factor `A` from one level `m i ∈ ℤ` to the next; the centers `z i` may have errors `κ r i`. For example `r i = A^{-m i}`. -/
theorem windowsSep_annuli (hd : 1 ≤ d) {a b K : ℝ} (ha : 0 < a) (_hab : a < b) (hK : 1 < K) :
    ∃ κ A₀ : ℝ, 0 < κ ∧ 1 < A₀ ∧ ∀ {ι : Type*} [Fintype ι] (A : ℝ) (x : Rd d) (z : ι → Rd d) (r : ι → ℝ) (m : ι → ℤ), A₀ ≤ A → (∀ i, 0 < r i) → Function.Injective m →
      (∀ i j, m i < m j → r j * A ^ (m j - m i) ≤ r i) → (∀ i, ‖z i - x‖ ≤ κ * r i) → WindowsSep (fun i => ann (z i) (a * r i) (b * r i)) K := by
  classical
  have hA' : 0 < min (a / 2) (1 / 2 : ℝ) := by positivity
  have hAB : min (a / 2) (1 / 2 : ℝ) < max (2 * b) 2 := ((min_le_right _ _).trans_lt (by norm_num)).trans_le (le_max_right _ _)
  obtain ⟨C, ε₀, hC, hε, h⟩ := cov_annuli hd hA' hAB
  have hK' : 0 < K - 1 := by linarith
  refine ⟨a / 2, max (1 + 2 * C / (K - 1)) (max 2 ε₀⁻¹), by positivity, lt_of_lt_of_le (by norm_num) ((le_max_left 2 _).trans (le_max_right _ _)), ?_⟩
  intro ι _ A x z r m hA hr hm hrad hz
  have hA2 : 2 ≤ A := ((le_max_left 2 _).trans (le_max_right _ _)).trans hA
  have hAε : ε₀⁻¹ ≤ A := ((le_max_right 2 _).trans (le_max_right _ _)).trans hA
  have hAK : 2 * C / (K - 1) ≤ A - 1 := by have := (le_max_left _ _).trans hA; linarith
  have hA0 : 0 < A := by linarith
  have hq0 : 0 ≤ A⁻¹ := inv_nonneg.2 hA0.le
  have hq1 : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hratio : ∀ i j, m i < m j → r j / r i ≤ A⁻¹ ^ (m i - m j).natAbs := by
    intro i j hij
    have h1 := hrad i j hij
    have e : A ^ (m j - m i) = A ^ (m i - m j).natAbs := by rw [← zpow_natCast]; congr 1; omega
    rw [e] at h1
    rw [inv_pow, div_le_iff₀ (hr i), inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h1
  have hsmall : ∀ i j, m i < m j → r j ≤ ε₀ * r i := by
    intro i j hij
    have h1 := hratio i j hij
    have h2 : A⁻¹ ^ (m i - m j).natAbs ≤ A⁻¹ := pow_le_of_le_one hq0 hq1.le (by omega)
    have h3 : A⁻¹ ≤ ε₀ := inv_le_of_inv_le₀ hε hAε
    exact (div_le_iff₀ (hr i)).1 (h1.trans (h2.trans h3))
  refine (windowsSep_of_corr hd (U := fun i => ann x (min (a / 2) (1 / 2) * r i) (max (2 * b) 2 * r i)) (fun i j => C * A⁻¹ ^ (m i - m j).natAbs) (fun _ _ => by positivity)
    (fun i j => by rw [← Int.natAbs_neg, neg_sub]) (fun i => ?_) fun i j hij φ ψ hφ hψ => ?_).mono fun i => PositiveQMetric.shifted_annulus_subset (hr i) (hz i)
  · rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun j => m i < m j)]
    have h1 : ∑ j ∈ (Finset.univ.erase i).filter (fun j => m i < m j), A⁻¹ ^ (m i - m j).natAbs ≤ A⁻¹ / (1 - A⁻¹) := by
      refine sum_geom_le hq0 hq1 _ _ (fun j hj k hk hjk => hm ?_) fun j hj => ?_
      · have h1 := (Finset.mem_filter.1 hj).2; have h2 := (Finset.mem_filter.1 hk).2; omega
      · have h1 := (Finset.mem_filter.1 hj).2; omega
    have h2 : ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ m i < m j), A⁻¹ ^ (m i - m j).natAbs ≤ A⁻¹ / (1 - A⁻¹) := by
      have hne : ∀ j ∈ (Finset.univ.erase i).filter (fun j => ¬ m i < m j), m j < m i := fun j hj => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
        exact lt_of_le_of_ne (not_lt.1 h2) fun h => (Finset.ne_of_mem_erase h1) (hm h)
      refine sum_geom_le hq0 hq1 _ _ (fun j hj k hk hjk => hm ?_) fun j hj => ?_
      · have h1 := hne j hj; have h2 := hne k hk; omega
      · have h1 := hne j hj; omega
    have h3 : A⁻¹ / (1 - A⁻¹) = 1 / (A - 1) := by
      have : A - 1 ≠ 0 := by linarith
      field_simp
    rw [h3] at h1 h2
    have hA1 : 0 < A - 1 := by linarith
    rw [div_le_iff₀ hK'] at hAK
    calc _ ≤ C * (1 / (A - 1) + 1 / (A - 1)) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le
      _ = 2 * C / (A - 1) := by ring
      _ ≤ K - 1 := by rw [div_le_iff₀ hA1]; linarith
  · have hN : 0 ≤ logNorm φ.1 * logNorm ψ.1 := mul_nonneg (logNorm_nonneg _) (logNorm_nonneg _)
    rcases lt_or_gt_of_ne (hm.ne hij) with hlt | hgt
    · exact (h x (r i) (r j) (hr j) (hsmall i j hlt) φ ψ hφ hψ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hratio i j hlt) hC.le) hN)
    · have h1 := h x (r j) (r i) (hr i) (hsmall j i hgt) ψ φ hψ hφ
      have h2 := hratio j i hgt
      rw [← Int.natAbs_neg, neg_sub] at h2
      have hsym : logCovRd ψ.1 φ.1 = logCovRd φ.1 ψ.1 := markov_logCovRd_comm hd _ _
      rw [hsym, mul_comm (logNorm ψ.1)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) hN)

end ChargeContinuity.Sep
