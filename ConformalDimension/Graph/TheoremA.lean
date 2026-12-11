import ConformalDimension.Graph.BoundaryQS
import ConformalDimension.Graph.BoundaryProduct
import ConformalDimension.Frozen.MetricOnInstBorelSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Theorem A: the deterministic covering argument (blueprint A §A9.1; packet PA-5)

Standing hypotheses (SH) `D.IsLength`, `[ProperSpace D.Space]`; parameters (PA) `ParamsA α ζ η`; scale `R₀ = 1`
(`r_n = α^n`, `u_n = α^{n−1+ζ}`); `v_j = vWeight D α ζ η 1 1 j` (PA-2's weights at `b = 1`, `R₀ = 1`; blueprint A
§A9.6 (I3) refers to exactly these). For a Borel measure `μ` on `ℝ^d` and exponents `p ≥ 0`, `q₀`:

* **(H1)** `BallMassLower D μ q₀`: for every compact `K` there are `c, r₀ > 0` with `μ(B_r(x)) ≥ c r^{q₀}` for all
  `x ∈ K`, `0 < r < r₀` (`D`-balls);
* **(H2)** `ProductDecay D μ α ζ η q₀ p`: for every compact `K`,
  `α^{−q₀ n} ∫⁻_K (∏_{j=1}^n v_j(x))^p dμ(x) → 0` as `n → ∞`.

**Theorem A** (`theoremA`): under (SH), (PA), (H1), (H2), the boundary metric `δ = N.bdryMetric` of ANY net system `N`
(scale `R₀ = 1`) satisfies `IsQuasisymmetric δ.pt` and `μH[p](univ : Set δ.Space) = 0`;
`exists_metricOn_of_theoremA` is the existence form `∃ δ : MetricOn D.Space, IsQuasisymmetric δ.pt ∧ μH[p] univ = 0`,
in the exact shape of the second conjunct of the frozen `theorem12`.

Proof (blueprint A §A9.1): it suffices that `μH[p](K) = 0` for the closed `D`-balls `K = B̄_R(o)` (countable union).
For `n ∈ ℕ` let `I_n = {x ∈ A_n : D(o, x) ≤ R + 1}` (finite). The closed balls `B̄_{r_n}(x)`, `x ∈ I_n`, cover `K`
(covering property, `r_n ≤ 1`) and have `δ`-diameter `≤ C₈ π(x, n) ≤ C₈ (1 − η)^n → 0` (P8). The balls
`B_{r_n/3}(x)`, `x ∈ I_n`, are disjoint (separation) and lie in `K₂ = B̄_{R+2}(o)`; on each, P9 gives
`π(x, n)^p ≤ (∏_{j ≤ n} v_j)^p`, and (H1) on `K₁ = B̄_{R+1}(o)` gives `μ(B_{r_n/3}(x)) ≥ c (r_n/3)^{q₀}`. Summing,
`(c/3^{q₀}) Σ_{x ∈ I_n} π(x, n)^p ≤ α^{−q₀ n} ∫⁻_{K₂} (∏ v_j)^p dμ → 0` by (H2); Mathlib's
`hausdorffMeasure_le_liminf_sum` concludes. All in `ℝ≥0∞`; no finiteness of `μ` is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ}

/-- **(H1)** Uniform lower ball mass on compacts: for every compact `K` there are `c, r₀ > 0` with
`μ(B_r(x)) ≥ c r^{q₀}` for `x ∈ K` and `0 < r < r₀` (`B_r(x)` the open `D`-ball). -/
def BallMassLower (D : ContMetric d) (μ : Measure (Rd d)) (q₀ : ℝ) : Prop :=
  ∀ K : Set (Rd d), IsCompact K → ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
    ENNReal.ofReal (c * r ^ q₀) ≤ μ {y | D.1 (x, y) < r}

/-- **(H2)** Decay of the weighted product integrals: for every compact `K`,
`α^{−q₀ n} ∫⁻_K (∏_{j=1}^n v_j(x))^p dμ(x) → 0`, with `v_j = vWeight D α ζ η 1 1 j` (PA-2, `b = 1`, `R₀ = 1`). -/
def ProductDecay (D : ContMetric d) (μ : Measure (Rd d)) (α ζ η q₀ p : ℝ) : Prop :=
  ∀ K : Set (Rd d), IsCompact K →
    Tendsto (fun n : ℕ => ENNReal.ofReal (α ^ (-(q₀ * n))) *
      ∫⁻ x in K, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η 1 1 (j : ℤ) x) ^ p) ∂μ) atTop (𝓝 0)

/-- `α^{−q₀ n} · c (r_n/3)^{q₀} = c / 3^{q₀}` for `r_n = α^n` (`R₀ = 1`). -/
theorem rpow_neg_mul_rScale {α : ℝ} (hα : 0 < α) (c q₀ : ℝ) (n : ℕ) :
    α ^ (-(q₀ * n)) * (c * (rScale α 1 n / 3) ^ q₀) = c / 3 ^ q₀ := by
  have hr : rScale α 1 n = α ^ (n : ℝ) := by simp [rScale]
  rw [hr, Real.div_rpow (Real.rpow_nonneg hα.le _) (by norm_num), ← Real.rpow_mul hα.le, mul_comm (n : ℝ) q₀]
  have h1 : α ^ (-(q₀ * n)) * α ^ (q₀ * (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hα, show -(q₀ * n) + q₀ * (n : ℝ) = 0 by ring, Real.rpow_zero]
  calc α ^ (-(q₀ * n)) * (c * (α ^ (q₀ * (n : ℝ)) / 3 ^ q₀))
      = c * (α ^ (-(q₀ * n)) * α ^ (q₀ * (n : ℝ))) / 3 ^ q₀ := by ring
    _ = c / 3 ^ q₀ := by rw [h1, mul_one]

variable {D : ContMetric d} {α ζ η : ℝ}

/-- **Theorem A, the covering step**: under (SH), (PA), (H1), (H2), every closed `D`-ball `B̄_R(o)` is
`μH[p]`-null for the boundary metric `δ` of any net system `N` (scale `R₀ = 1`). -/
theorem hausdorffMeasure_closedBallD_eq_zero (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η)
    {p q₀ : ℝ} (hp : 0 ≤ p) {μ : Measure (Rd d)} (hH1 : BallMassLower D μ q₀)
    (hH2 : ProductDecay D μ α ζ η q₀ p) (N : NetSystem D α ζ η 1) (o : Rd d) (R : ℝ) :
    μH[p] ({y | D.1 (o, y) ≤ R} : Set (N.bdryMetric hL hP one_pos).Space) = 0 := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hα0 := hP.alpha_pos
  -- the constants
  set C₈ : ℝ := 2 * ((2 + 4 / η) / η ^ 2) with hC₈
  have hC₈0 : 0 ≤ C₈ := by positivity
  obtain ⟨c, hc, r₀, hr₀, hball⟩ := hH1 _ (isCompact_closedBallD D o (R + 1))
  have hdecay := hH2 _ (isCompact_closedBallD D o (R + 2))
  set c' : ℝ := c / 3 ^ q₀ with hc'
  have hc'0 : 0 < c' := div_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  -- the net points near the ball
  have hrpos : ∀ n : ℕ, 0 < rScale α 1 n := fun n => hP.r_pos one_pos n
  have hr1 : ∀ n : ℕ, rScale α 1 n ≤ 1 := fun n => hP.rScale_natCast_le zero_le_one n
  set I : ℕ → Finset (Rd d) := fun n => (N.finite_inter_closedBall (hrpos n) o (R + 1)).toFinset with hI
  have hmemI : ∀ n x, x ∈ I n ↔ x ∈ N.A n ∧ D.1 (o, x) ≤ R + 1 := fun n x => Set.Finite.mem_toFinset _
  -- the covering sets
  set t : ∀ n : ℕ, ↥(I n) → Set (N.bdryMetric hL hP one_pos).Space :=
    fun n i => {y | D.1 (i.1, y) ≤ rScale α 1 n} with ht
  -- weights of the net points
  have hpi : ∀ n : ℕ, ∀ x ∈ I n, 0 < N.piNat n x ∧ N.piNat n x ≤ (1 - η) ^ n := by
    intro n x hx
    have hxA := ((hmemI n x).1 hx).1
    have e : (⟨n, x, hxA⟩ : Vtx N).pi = N.piNat n x := Vtx.pi_eq_piNat rfl
    refine ⟨e ▸ Vtx.pi_pos hP _, ?_⟩
    rw [← e]
    exact Vtx.pi_le_pow_of_le hP one_pos (K := n) le_rfl
  -- (P8) the diameters
  have hdiam : ∀ n : ℕ, ∀ i : ↥(I n), Metric.ediam (t n i) ≤ ENNReal.ofReal (C₈ * N.piNat n i.1) := by
    intro n i
    have hxA := ((hmemI n i.1).1 i.2).1
    have h := N.ediam_le_pi hL hP one_pos (⟨n, i.1, hxA⟩ : Vtx N)
    rwa [Vtx.pi_eq_piNat (n := n) rfl] at h
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (C₈ * (1 - η) ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - η)
      (by linarith : 1 - η < 1)).const_mul C₈
    rwa [mul_zero] at h
  have ht_diam : ∀ᶠ n in atTop, ∀ i : ↥(I n), Metric.ediam (t n i) ≤ ENNReal.ofReal (C₈ * (1 - η) ^ n) :=
    Eventually.of_forall fun n i => (hdiam n i).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpi n i.1 i.2).2 hC₈0))
  -- the covering
  have hcover : ∀ᶠ n in atTop,
      ({y | D.1 (o, y) ≤ R} : Set (N.bdryMetric hL hP one_pos).Space) ⊆ ⋃ i, t n i := by
    refine Eventually.of_forall fun n y hy => ?_
    obtain ⟨x, hx, hxy⟩ := N.cover n y
    have hy' : D.1 (o, y) ≤ R := hy
    have hox : D.1 (o, x) ≤ R + 1 := (D.apply_triangle o y x).trans (by linarith [hr1 n])
    refine Set.mem_iUnion.2 ⟨⟨x, (hmemI n x).2 ⟨hx, hox⟩⟩, ?_⟩
    have e := D.apply_comm y x
    show D.1 (x, y) ≤ rScale α 1 n
    linarith
  have hH := Measure.hausdorffMeasure_le_liminf_sum (ι := fun n => ↥(I n)) p _ _ hr t ht_diam hcover
  -- the bound of the covering sums
  set S : ℕ → ℝ≥0∞ := fun n => ∑ x ∈ I n, ENNReal.ofReal (N.piNat n x ^ p) with hS
  set H : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (α ^ (-(q₀ * n))) *
    ∫⁻ x in {y | D.1 (o, y) ≤ R + 2}, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η 1 1 (j : ℤ) x) ^ p) ∂μ
    with hH'
  have hsum1 : ∀ n : ℕ, ∑ i : ↥(I n), Metric.ediam (t n i) ^ p ≤ ENNReal.ofReal (C₈ ^ p) * S n := by
    intro n
    rw [hS, Finset.mul_sum, ← Finset.sum_coe_sort (I n)]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := (hpi n i.1 i.2).1
    calc Metric.ediam (t n i) ^ p ≤ ENNReal.ofReal (C₈ * N.piNat n i.1) ^ p := ENNReal.rpow_le_rpow (hdiam n i) hp
      _ = ENNReal.ofReal (C₈ ^ p) * ENNReal.ofReal (N.piNat n i.1 ^ p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₈0 h0.le) hp, Real.mul_rpow hC₈0 h0.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hC₈0 _)]
  have hsmall : ∀ᶠ n : ℕ in atTop, rScale α 1 n < 3 * r₀ :=
    (hP.tendsto_rScale (R₀ := 1)).eventually (gt_mem_nhds (by positivity))
  have hsum2 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c' * S n ≤ H n := by
    filter_upwards [hsmall] with n hn
    set B : Rd d → Set (Rd d) := fun x => {z | D.1 (x, z) < rScale α 1 n / 3} with hB
    have hBm : ∀ x, MeasurableSet (B x) := fun x =>
      (isOpen_lt (continuous_metric_left D x) continuous_const).measurableSet
    have hrn := hrpos n
    -- one ball
    have hone : ∀ x ∈ I n, ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * ENNReal.ofReal (N.piNat n x ^ p) ≤
        ∫⁻ z in B x, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ := by
      intro x hx
      have hxA := ((hmemI n x).1 hx)
      have hmass := hball x hxA.2 (rScale α 1 n / 3) (by positivity) (by linarith)
      have h0 := (hpi n x hx).1
      calc ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * ENNReal.ofReal (N.piNat n x ^ p)
          ≤ μ (B x) * ENNReal.ofReal (N.piNat n x ^ p) := mul_le_mul_left hmass _
        _ = ∫⁻ _ in B x, ENNReal.ofReal (N.piNat n x ^ p) ∂μ := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ z in B x, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ := by
          refine setLIntegral_mono' (hBm x) fun z hz => ENNReal.ofReal_le_ofReal ?_
          have hz' : D.1 (x, z) ≤ rScale α 1 n / 3 := le_of_lt hz
          have h9 := Vtx.pi_le_prod_vWeight hL hP one_pos (v := (⟨n, x, hxA.1⟩ : Vtx N)) rfl hz'
          rw [Vtx.pi_eq_piNat (n := n) rfl] at h9
          exact Real.rpow_le_rpow h0.le h9 hp
    -- disjointness and containment
    have hdisj : Set.PairwiseDisjoint (↑(I n) : Set (Rd d)) B := by
      intro x hx x' hx' hne
      refine Set.disjoint_left.2 fun z hz hz' => ?_
      have hsep := N.sep n x ((hmemI n x).1 hx).1 x' ((hmemI n x').1 hx').1 hne
      have hz1 : D.1 (x, z) < rScale α 1 n / 3 := hz
      have hz2 : D.1 (x', z) < rScale α 1 n / 3 := hz'
      have t1 := D.apply_triangle x z x'
      rw [D.apply_comm z x'] at t1
      linarith
    have hsub : (⋃ x ∈ I n, B x) ⊆ {y | D.1 (o, y) ≤ R + 2} := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
      have hz1 : D.1 (x, z) < rScale α 1 n / 3 := hzx
      have hox := ((hmemI n x).1 hx).2
      have t1 := D.apply_triangle o x z
      show D.1 (o, z) ≤ R + 2
      linarith [hr1 n]
    have hsumB : ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * S n ≤
        ∫⁻ x in {y | D.1 (o, y) ≤ R + 2},
          ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η 1 1 (j : ℤ) x) ^ p) ∂μ := by
      rw [hS, Finset.mul_sum]
      calc ∑ x ∈ I n, ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * ENNReal.ofReal (N.piNat n x ^ p)
          ≤ ∑ x ∈ I n, ∫⁻ z in B x,
              ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ :=
            Finset.sum_le_sum hone
        _ = ∫⁻ z in ⋃ x ∈ I n, B x,
              ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ :=
            (lintegral_biUnion_finset hdisj (fun x _ => hBm x) _).symm
        _ ≤ _ := lintegral_mono_set hsub
    have hid : ENNReal.ofReal c' = ENNReal.ofReal (α ^ (-(q₀ * n))) * ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hα0.le _), rpow_neg_mul_rScale hα0]
    rw [hid, mul_assoc, hH']
    exact mul_le_mul_right hsumB _
  -- conclusion
  have hc'ne : ENNReal.ofReal c' ≠ 0 := (ENNReal.ofReal_pos.2 hc'0).ne'
  have hbound : ∀ᶠ n : ℕ in atTop, ∑ i : ↥(I n), Metric.ediam (t n i) ^ p ≤
      ENNReal.ofReal (C₈ ^ p) * ((ENNReal.ofReal c')⁻¹ * H n) := by
    filter_upwards [hsum2] with n hn
    refine (hsum1 n).trans (mul_le_mul_right ?_ _)
    exact (ENNReal.mul_le_iff_le_inv hc'ne ENNReal.ofReal_ne_top).1 hn
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C₈ ^ p) * ((ENNReal.ofReal c')⁻¹ * H n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (ENNReal.ofReal c')⁻¹ * H n) atTop (𝓝 ((ENNReal.ofReal c')⁻¹ * 0)) :=
      ENNReal.Tendsto.const_mul hdecay (Or.inr (ENNReal.inv_ne_top.2 hc'ne))
    rw [mul_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (C₈ ^ p))
    rwa [mul_zero] at h2
  refine le_antisymm (hH.trans ?_) zero_le
  calc liminf (fun n => ∑ i : ↥(I n), Metric.ediam (t n i) ^ p) atTop
      ≤ liminf (fun n : ℕ => ENNReal.ofReal (C₈ ^ p) * ((ENNReal.ofReal c')⁻¹ * H n)) atTop :=
        liminf_le_liminf hbound
    _ = 0 := hlim.liminf_eq

/-- **Theorem A** (blueprint A §A9.1): under (SH), (PA), (H1) and (H2), the boundary metric `δ` of any net system
(scale `R₀ = 1`) makes the identity `(ℝ^d, D) → (ℝ^d, δ)` quasisymmetric and has `H^p_δ(ℝ^d) = 0`. -/
theorem theoremA (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) {p q₀ : ℝ} (hp : 0 ≤ p)
    {μ : Measure (Rd d)} (hH1 : BallMassLower D μ q₀) (hH2 : ProductDecay D μ α ζ η q₀ p)
    (N : NetSystem D α ζ η 1) :
    IsQuasisymmetric (N.bdryMetric hL hP one_pos).pt ∧
      μH[p] (univ : Set (N.bdryMetric hL hP one_pos).Space) = 0 := by
  refine ⟨N.isQuasisymmetric_bdryMetric hL hP one_pos, ?_⟩
  have hU : (univ : Set (N.bdryMetric hL hP one_pos).Space) =
      ⋃ n : ℕ, ({y | D.1 (0, y) ≤ n} : Set (N.bdryMetric hL hP one_pos).Space) := by
    refine (Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge (D.1 (0, y))
    exact ⟨n, hn⟩
  rw [hU]
  exact measure_iUnion_null fun n => hausdorffMeasure_closedBallD_eq_zero hL hP hp hH1 hH2 N 0 n

/-- **Theorem A, existence form** (the shape of the second conjunct of the frozen `theorem12`):
`∃ δ : MetricOn D.Space, IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0`. -/
theorem exists_metricOn_of_theoremA (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η) {p q₀ : ℝ}
    (hp : 0 ≤ p) {μ : Measure (Rd d)} (hH1 : BallMassLower D μ q₀) (hH2 : ProductDecay D μ α ζ η q₀ p) :
    ∃ δ : MetricOn D.Space, IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
  ⟨_, theoremA hL hP hp hH1 hH2 (NetSystem.some D ζ η hP.alpha_pos zero_le_one)⟩

end ConformalDimension.Graph
