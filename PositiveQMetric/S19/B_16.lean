import QuantumZipper.Proofs.Zipper.UnifSWGaussRatio
import PositiveQMetric.S19.B_15Local
import SupercriticalLQGUniqueness.Uniqueness.Objects.BoundaryUnionRate.SubadditiveSum
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic
import PositiveQMetric.S13.B_Inputs
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Sphere.Avg

/-!
# SV-19.16: shell costs with epsilon-independent moment and growth exponents

Lemma 13.36, paper pp. 87–88, text lines 4623–4656. The deterministic
network budget is the sum constructed in SV-19.15. Gaussian scale factors
and normalized canonical costs may be dependent: their moments are
separated by Hölder, never by independence.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open SupercriticalLQGUniqueness.Uniqueness.Objects.BoundaryUnionRate

namespace PositiveQMetric.S19

theorem exists_shell_moment_order {m : ℝ} (hm : 0 < m) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ 4 * p ≤ m := by
  refine ⟨min 1 (m / 4), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  have hh := min_le_right (1 : ℝ) (m / 4)
  linarith

/-- Hölder separates a local unit ratio from a canonical cost at order
`2p`, without any independence premise. -/
theorem product_moment_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V : Ω → ℝ≥0∞) (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    {p : ℝ} (hp : 0 ≤ p) {KU KV : ℝ≥0∞}
    (hKU : (∫⁻ ω, U ω ^ (2 * p) ∂μ) ≤ KU)
    (hKV : (∫⁻ ω, V ω ^ (2 * p) ∂μ) ≤ KV) :
    (∫⁻ ω, (U ω * V ω) ^ p ∂μ) ≤ KU ^ (1 / 2 : ℝ) * KV ^ (1 / 2 : ℝ) := by
  have hh := ENNReal.lintegral_mul_norm_pow_le
    (hU.pow_const (2 * p)) (hV.pow_const (2 * p))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have heq (ω : Ω) : (U ω * V ω) ^ p =
      (U ω ^ (2 * p)) ^ (1 / 2 : ℝ) * (V ω ^ (2 * p)) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hp]
    congr 1 <;> congr 1 <;> ring
  simp_rw [← heq] at hh
  apply hh.trans
  gcongr

theorem finite_network_moment_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (nodes : Finset ι) (U V : ι → Ω → ℝ≥0∞)
    (hU : ∀ i ∈ nodes, AEMeasurable (U i) μ)
    (hV : ∀ i ∈ nodes, AEMeasurable (V i) μ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {KU KV : ℝ≥0∞}
    (hKU : ∀ i ∈ nodes, (∫⁻ ω, U i ω ^ (2 * p) ∂μ) ≤ KU)
    (hKV : ∀ i ∈ nodes, (∫⁻ ω, V i ω ^ (2 * p) ∂μ) ≤ KV) :
    (∫⁻ ω, (2 * ∑ i ∈ nodes, U i ω * V i ω) ^ p ∂μ) ≤
      (2 : ℝ≥0∞) ^ p * nodes.card * (KU ^ (1 / 2 : ℝ) * KV ^ (1 / 2 : ℝ)) := by
  classical
  have hsum (ω : Ω) : (∑ i ∈ nodes, U i ω * V i ω) ^ p ≤
      ∑ i ∈ nodes, (U i ω * V i ω) ^ p := by
    rw [← Finset.sum_coe_sort nodes (fun i => U i ω * V i ω),
      ← Finset.sum_coe_sort nodes (fun i => (U i ω * V i ω) ^ p)]
    simpa only [tsum_fintype] using
      rpow_tsum_le_tsum_rpow (fun i : nodes => U i ω * V i ω) hp hp1
  calc
    _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ p * ∑ i ∈ nodes, (U i ω * V i ω) ^ p ∂μ :=
      lintegral_mono fun ω => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        gcongr
        exact hsum ω
    _ = (2 : ℝ≥0∞) ^ p * ∑ i ∈ nodes, ∫⁻ ω, (U i ω * V i ω) ^ p ∂μ := by
      rw [lintegral_const_mul' _ _ (by finiteness),
        lintegral_finsetSum' nodes (f := fun i ω => (U i ω * V i ω) ^ p)
          (fun i hi => ((hU i hi).mul (hV i hi)).pow_const p)]
    _ ≤ (2 : ℝ≥0∞) ^ p * ∑ _i ∈ nodes, KU ^ (1 / 2 : ℝ) * KV ^ (1 / 2 : ℝ) := by
      gcongr with i hi
      exact product_moment_bound μ _ _ (hU i hi)
        (hV i hi) hp.le (hKU i hi) (hKV i hi)
    _ = _ := by simp [mul_assoc]

/-- Exact scaling contributes a deterministic power and a Gaussian
average increment. A bounded relative patch scale and a variance linear
in `j` give the required exponential `2p` moment. -/
theorem gaussian_unit_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {G : Ω → ℝ} (hG : HasGaussianLaw G μ) (hmean : ∫ ω, G ω ∂μ = 0)
    {δ R α ξ K p : ℝ} {j : ℕ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hα : 0 ≤ α) (hp : 0 < p)
    (hvar : Var[G; μ] ≤ K * ((j : ℝ) + 1)) :
    (∫⁻ ω, (ENNReal.ofReal (δ ^ α) * ENNReal.ofReal (Real.exp (ξ * G ω))) ^ (2 * p) ∂μ) ≤
      (ENNReal.ofReal (R ^ α)) ^ (2 * p) *
        ENNReal.ofReal (Real.exp (K * (2 * p * ξ) ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp ((K * (2 * p * ξ) ^ 2 / 2) * (j : ℝ))) := by
  have heq (ω : Ω) : (ENNReal.ofReal (Real.exp (ξ * G ω))) ^ (2 * p) =
      ENNReal.ofReal (Real.exp ((2 * p * ξ) * G ω)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    ring
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 2 * p by positivity), heq]
  rw [lintegral_const_mul'' _ (((hG.aemeasurable.const_mul (2 * p * ξ)).exp).ennreal_ofReal),
    QuantumZipper.RegUnif.swg_lintegral_exp_gauss hG hmean]
  calc
    _ ≤ (ENNReal.ofReal (R ^ α)) ^ (2 * p) *
        ENNReal.ofReal (Real.exp (K * ((j : ℝ) + 1) * (2 * p * ξ) ^ 2 / 2)) := by
      apply mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow hδ.le hδR hα)) (by positivity))
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvar (sq_nonneg _)) (by norm_num)
    _ = _ := by
      have he : K * ((j : ℝ) + 1) * (2 * p * ξ) ^ 2 / 2 =
          K * (2 * p * ξ) ^ 2 / 2 + (K * (2 * p * ξ) ^ 2 / 2) * (j : ℝ) := by ring
      rw [he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ac_rfl

/-- Summing an exponentially growing number of correlated normalized
costs adds only the mesh-count rate to the Gaussian moment rate. -/
theorem network_exponential_moment {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (nodes : ℕ → Finset ι) (U V : ℕ → ι → Ω → ℝ≥0∞)
    (H : ℕ → Ω → ℝ≥0∞)
    (hformula : ∀ j ω, H j ω = 2 * ∑ i ∈ nodes j, U j i ω * V j i ω)
    (hU : ∀ j i, i ∈ nodes j → AEMeasurable (U j i) μ)
    (hV : ∀ j i, i ∈ nodes j → AEMeasurable (V j i) μ)
    {p count Bunit Bcount : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hcount : 0 ≤ count)
    (hcard : ∀ j, ((nodes j).card : ℝ) ≤ count * Real.exp (Bcount * (j : ℝ)))
    {KU KV : ℝ≥0∞}
    (hKU : ∀ j i, i ∈ nodes j → (∫⁻ ω, U j i ω ^ (2 * p) ∂μ) ≤
      KU * ENNReal.ofReal (Real.exp (Bunit * (j : ℝ))))
    (hKV : ∀ j i, i ∈ nodes j → (∫⁻ ω, V j i ω ^ (2 * p) ∂μ) ≤ KV) :
    ∀ j : ℕ, (∫⁻ ω, H j ω ^ p ∂μ) ≤
      ((2 : ℝ≥0∞) ^ p * ENNReal.ofReal count *
        (KU ^ (1 / 2 : ℝ) * KV ^ (1 / 2 : ℝ))) *
        ENNReal.ofReal (Real.exp ((Bunit / 2 + Bcount) * (j : ℝ))) := by
  intro j
  have hc : ((nodes j).card : ℝ≥0∞) ≤
      ENNReal.ofReal count * ENNReal.ofReal (Real.exp (Bcount * (j : ℝ))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hcount]
    exact ENNReal.ofReal_le_ofReal (hcard j)
  have hexp : ENNReal.ofReal (Real.exp (Bcount * (j : ℝ))) *
      (ENNReal.ofReal (Real.exp (Bunit * (j : ℝ)))) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.exp ((Bunit / 2 + Bcount) * (j : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hformula j]
  calc
    _ ≤ (2 : ℝ≥0∞) ^ p * (nodes j).card *
        ((KU * ENNReal.ofReal (Real.exp (Bunit * (j : ℝ)))) ^ (1 / 2 : ℝ) *
          KV ^ (1 / 2 : ℝ)) :=
      finite_network_moment_bound μ (nodes j) (U j) (V j)
        (hU j) (hV j) hp hp1 (hKU j) (hKV j)
    _ ≤ (2 : ℝ≥0∞) ^ p *
        (ENNReal.ofReal count * ENNReal.ofReal (Real.exp (Bcount * (j : ℝ)))) *
        ((KU * ENNReal.ofReal (Real.exp (Bunit * (j : ℝ)))) ^ (1 / 2 : ℝ) *
          KV ^ (1 / 2 : ℝ)) := by gcongr
    _ = ((2 : ℝ≥0∞) ^ p * ENNReal.ofReal count *
        (KU ^ (1 / 2 : ℝ) * KV ^ (1 / 2 : ℝ))) *
        (ENNReal.ofReal (Real.exp (Bcount * (j : ℝ))) *
          (ENNReal.ofReal (Real.exp (Bunit * (j : ℝ)))) ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    _ = _ := by rw [hexp]

/-- SV-19.16, Lemma 13.36: moment order and exponential growth rate are
chosen before the arm coefficient. The only assumptions about the network
are the explicit earlier-step construction and moment inputs. -/
theorem thin_shell_cost_moment {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (nodes : ℕ → Finset ι) (δ : ℕ → ι → ℝ) (G : ℕ → ι → Ω → ℝ)
    (ratio : ℕ → ι → Ω → ℝ≥0∞) (cost : ℝ → ℕ → ι → Ω → ℝ≥0∞)
    (H : ℝ → ℕ → Ω → ℝ≥0∞) {d : ℕ} (_hd : 3 ≤ d)
    {ξ Q lo hi count K m : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q)
    (hmesh : SV19_13MeshQuantitiesInput nodes δ d lo hi count)
    (hcost : SV19_14BudgetMomentsInput μ nodes cost m)
    (hG : U5ShellGaussianIncrementsInput μ nodes G K)
    (hratio : SV19_5UnitRatiosInput nodes δ G ratio ξ Q)
    (hbudget : SV19_15ShellBudgetInput μ nodes ratio cost H) :
    ∃ p B : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
      ∃ Kε : ℝ≥0∞, Kε < ∞ ∧ ∀ j : ℕ,
        (∫⁻ ω, H ε j ω ^ p ∂μ) ≤ Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ))) := by
  obtain ⟨p, hp, hp1, hp4⟩ := exists_shell_moment_order hcost.1
  rcases hmesh with ⟨hlo, hhi, hcount, hmesh⟩
  let Bunit := K * (2 * p * ξ) ^ 2 / 2
  let Bcount := ((d - 1 : ℕ) : ℝ) * Real.log 2
  let KU : ℝ≥0∞ := ENNReal.ofReal (hi ^ (ξ * Q)) ^ (2 * p) *
    ENNReal.ofReal (Real.exp Bunit)
  have hBunit : 0 ≤ Bunit := div_nonneg (mul_nonneg hG.1 (sq_nonneg _)) (by norm_num)
  have hBcount : 0 ≤ Bcount := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hcard (j : ℕ) : ((nodes j).card : ℝ) ≤ count * Real.exp (Bcount * (j : ℝ)) := by
    have he : (2 : ℝ) ^ ((d - 1) * j) = Real.exp (Bcount * (j : ℝ)) := by
      calc
        _ = (Real.exp (Real.log 2)) ^ ((d - 1) * j) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ = Real.exp ((((d - 1) * j : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
        _ = _ := by congr 1; dsimp [Bcount]; push_cast; ring
    simpa only [he] using (hmesh j).1
  have hratio_meas (j : ℕ) (i : ι) (hin : i ∈ nodes j) : AEMeasurable (ratio j i) μ := by
    have heq : ratio j i = fun ω => ENNReal.ofReal (δ j i ^ (ξ * Q)) *
        ENNReal.ofReal (Real.exp (ξ * G j i ω)) := funext (hratio j i hin)
    rw [heq]
    exact (((((hG.2 j i hin).1.aemeasurable).const_mul ξ).exp).ennreal_ofReal).const_mul _
  have hratio_mom (j : ℕ) (i : ι) (hin : i ∈ nodes j) :
      (∫⁻ ω, ratio j i ω ^ (2 * p) ∂μ) ≤ KU *
        ENNReal.ofReal (Real.exp (Bunit * (j : ℝ))) := by
    have hδpos : 0 < δ j i := (mul_pos hlo (Real.rpow_pos_of_pos (by norm_num) _)).trans_le
      ((hmesh j).2 i hin).1
    have hδhi : δ j i ≤ hi := by
      have hpow : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j))
      exact ((hmesh j).2 i hin).2.trans (by nlinarith)
    simp_rw [hratio j i hin]
    exact gaussian_unit_moment μ (hG.2 j i hin).1 (hG.2 j i hin).2.1
      hδpos hδhi (mul_nonneg hξ.le hQ.le) hp (hG.2 j i hin).2.2
  refine ⟨p, Bunit / 2 + Bcount, hp, hp1, add_nonneg (by positivity) hBcount, ?_⟩
  intro ε hε
  obtain ⟨KV, hKV, hVmom⟩ := hcost.2 ε hε
  let Kε : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * ENNReal.ofReal count *
    (KU ^ (1 / 2 : ℝ) * (1 + KV) ^ (1 / 2 : ℝ))
  have hKε : Kε < ∞ := by dsimp [Kε, KU]; finiteness
  refine ⟨Kε, hKε, ?_⟩
  apply network_exponential_moment μ nodes ratio (cost ε) (H ε)
    (fun j ω => (hbudget ε hε j).2.2 ω) hratio_meas
    (fun j i hin => (hbudget ε hε j).2.1 i hin) hp hp1 hcount hcard hratio_mom
  intro j i hin
  exact lower_moment_bound μ (cost ε j i) (show 0 ≤ 2 * p by positivity)
    (by linarith) (hVmom j i hin)

/-- Each individual shell cost is finite a.s.; the positive moment order
and its growth rate remain shared by all arm coefficients. -/
theorem shell_cost_ae_finite_of_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ≥0∞) (hH : AEMeasurable H μ)
    {p C : ℝ} {Kε : ℝ≥0∞} (hp : 0 < p) (hKε : Kε < ∞)
    (hm : (∫⁻ ω, H ω ^ p ∂μ) ≤ Kε * ENNReal.ofReal (Real.exp C)) :
    ∀ᵐ ω ∂μ, H ω < ∞ := by
  have hfin : (∫⁻ ω, H ω ^ p ∂μ) < ∞ := hm.trans_lt
    (ENNReal.mul_lt_top hKε ENNReal.ofReal_lt_top)
  filter_upwards [ae_lt_top' (hH.pow_const p) hfin.ne] with ω hω
  by_contra hbad
  have ht : H ω = ∞ := top_unique (not_lt.mp hbad)
  rw [ht, ENNReal.top_rpow_of_pos hp] at hω
  exact lt_irrefl _ hω

#print axioms gaussian_unit_moment
#print axioms network_exponential_moment
#print axioms thin_shell_cost_moment
#print axioms shell_cost_ae_finite_of_moment


def unitRatio {d : ℕ} (ξ Q : ℝ) (h : Distribution d) (ρ δ : ℝ) (x z : Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (δ ^ (ξ * Q)) *
    ENNReal.ofReal (Real.exp (ξ * (HigherDimLQGMetric.sphereAvg h (ρ * δ) x -
      HigherDimLQGMetric.sphereAvg h ρ z)))

theorem unitRatio_eq_div {d : ℕ} (ξ Q : ℝ) (h : Distribution d) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (x z : Space d) :
    unitRatio ξ Q h ρ δ x z =
      ENNReal.ofReal (S13.crossingUnit ξ Q h ⟨ρ * δ, mul_pos hρ hδ⟩ x) /
        ENNReal.ofReal (S13.crossingUnit ξ Q h ⟨ρ, hρ⟩ z) := by
  unfold unitRatio S13.crossingUnit
  rw [← ENNReal.ofReal_div_of_pos (mul_pos (Real.rpow_pos_of_pos hρ _) (Real.exp_pos _)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
  congr 1
  rw [Real.mul_rpow hρ.le hδ.le, mul_sub, Real.exp_sub]
  have h1 : 0 < ρ ^ (ξ * Q) := Real.rpow_pos_of_pos hρ _
  have h2 := Real.exp_pos (ξ * HigherDimLQGMetric.sphereAvg h ρ z)
  field_simp

theorem shellGaussianIncrements_of_field {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    {ι : Type*} (nodes : ℕ → Finset ι) (δ : ℕ → ι → ℝ) (x : ℕ → ι → Space d) (z : Space d)
    {ρ lo hi L : ℝ} (hρ : 0 < ρ) (hlo : 0 < lo)
    (hδ : ∀ j : ℕ, ∀ i ∈ nodes j, lo * (2 : ℝ) ^ (-(j : ℝ)) ≤ δ j i ∧ δ j i ≤ hi)
    (hx : SV19_13MeshCentersInput nodes x z ρ L) :
    ∃ K : ℝ, U5ShellGaussianIncrementsInput P nodes
      (fun j i ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ * δ j i) (x j i) -
        HigherDimLQGMetric.sphereAvg (h ω) ρ z) K := by
  obtain ⟨hL, hx⟩ := hx
  obtain ⟨K0, hK0⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le hd L
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨|K0| + |Real.log lo| + |Real.log hi| + Real.log 2, by positivity, ?_⟩
  intro j i hi'
  obtain ⟨hlow, hup⟩ := hδ j i hi'
  have h2pos : 0 < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hδpos : 0 < δ j i := (mul_pos hlo h2pos).trans_le hlow
  obtain ⟨hG, hmean⟩ := hh.hasGaussianLaw_sphereAvg_sub hd (mul_pos hρ hδpos) hρ (x j i) z
  refine ⟨hG, hmean, ?_⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hKj : 0 ≤ (|K0| + |Real.log lo| + |Real.log hi|) * (j : ℝ) := by positivity
  rcases le_or_gt (δ j i) 1 with hle | hgt
  · have hv := hK0 hh (mul_pos hρ hδpos) (by nlinarith) (x j i) z (hx j i hi')
    have hlogeq : Real.log (ρ / (ρ * δ j i)) = -Real.log (δ j i) := by
      rw [div_mul_eq_div_div, div_self hρ.ne', one_div, Real.log_inv]
    have hlogδ : -Real.log (δ j i) ≤ -Real.log lo + j * Real.log 2 := by
      have := Real.log_le_log (mul_pos hlo h2pos) hlow
      rw [Real.log_mul hlo.ne' h2pos.ne', Real.log_rpow (by norm_num)] at this
      linarith
    rw [hlogeq] at hv
    have hv2 := (abs_le.mp hv).2
    have := neg_abs_le (Real.log lo)
    have := le_abs_self K0
    have := abs_nonneg (Real.log hi)
    nlinarith
  · have hv := hK0 hh hρ (by nlinarith : ρ ≤ ρ * δ j i) z (x j i)
      (by rw [norm_sub_rev]; exact (hx j i hi').trans (mul_le_mul_of_nonneg_left (by nlinarith) hL))
    have hvar_eq : Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) (ρ * δ j i) (x j i) -
        HigherDimLQGMetric.sphereAvg (h ω) ρ z; P] =
        Var[fun ω => HigherDimLQGMetric.sphereAvg (h ω) ρ z -
          HigherDimLQGMetric.sphereAvg (h ω) (ρ * δ j i) (x j i); P] := by
      rw [← variance_fun_neg]
      congr 1
      funext ω
      ring
    have hlogeq : Real.log (ρ * δ j i / ρ) = Real.log (δ j i) := by
      rw [mul_div_cancel_left₀ _ hρ.ne']
    have hlogδ : Real.log (δ j i) ≤ |Real.log hi| :=
      (Real.log_le_log hδpos hup).trans (le_abs_self _)
    rw [hlogeq] at hv
    beta_reduce
    rw [hvar_eq]
    have hv2 := (abs_le.mp hv).2
    have := le_abs_self K0
    have := abs_nonneg (Real.log lo)
    nlinarith

theorem thin_shell_cost_moment_field {d : ℕ} (hd : 3 ≤ d) {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d}
    (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (nodes : ℕ → Finset ι) (δ : ℕ → ι → ℝ) (x : ℕ → ι → Space d) (z : Space d)
    {ρ : ℝ} (hρ : 0 < ρ) (cost : ℝ → ℕ → ι → Ω → ℝ≥0∞) (H : ℝ → ℕ → Ω → ℝ≥0∞)
    {ξ Q lo hi count L m : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q)
    (hmesh : SV19_13MeshQuantitiesInput nodes δ d lo hi count)
    (hcenters : SV19_13MeshCentersInput nodes x z ρ L)
    (hcost : SV19_14BudgetMomentsInput P nodes cost m)
    (hbudget : SV19_15ShellBudgetInput P nodes
      (fun j i ω => unitRatio ξ Q (h ω) ρ (δ j i) (x j i) z) cost H) :
    ∃ p B : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
      ∃ Kε : ℝ≥0∞, Kε < ∞ ∧ ∀ j : ℕ,
        (∫⁻ ω, H ε j ω ^ p ∂P) ≤ Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ))) := by
  have hδ : ∀ j : ℕ, ∀ i ∈ nodes j, lo * (2 : ℝ) ^ (-(j : ℝ)) ≤ δ j i ∧ δ j i ≤ hi := by
    intro j i hi'
    have hpow : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg j))
    obtain ⟨h1, h2⟩ := (hmesh.2.2.2 j).2 i hi'
    exact ⟨h1, h2.trans (by nlinarith [hmesh.2.1])⟩
  obtain ⟨K, hK⟩ := shellGaussianIncrements_of_field (by omega) hh nodes δ x z hρ hmesh.1 hδ
    hcenters
  exact thin_shell_cost_moment P nodes δ _ _ cost H hd hξ hQ hmesh hcost hK
    (fun _ _ _ _ => rfl) hbudget

#print axioms thin_shell_cost_moment_field

/-! ### Assembly of SV-19.14, SV-19.15 and SV-19.16 -/

/-- The literal local unit `r^(ξQ) exp(ξ h_r(x))` of §13 (`S13.crossingUnit`
without the positivity subtype on the radius). -/
def fieldUnit {d : ℕ} (ξ Q : ℝ) (h : Distribution d) (r : ℝ) (x : Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (ξ * Q) * Real.exp (ξ * HigherDimLQGMetric.sphereAvg h r x))

theorem fieldUnit_eq_crossingUnit {d : ℕ} (ξ Q : ℝ) (h : Distribution d) {r : ℝ}
    (hr : 0 < r) (x : Space d) :
    fieldUnit ξ Q h r x = ENNReal.ofReal (S13.crossingUnit ξ Q h ⟨r, hr⟩ x) := rfl

theorem fieldUnit_pos {d : ℕ} (ξ Q : ℝ) (h : Distribution d) {r : ℝ} (hr : 0 < r)
    (x : Space d) : 0 < fieldUnit ξ Q h r x :=
  ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _))

theorem fieldUnit_div {d : ℕ} (ξ Q : ℝ) (h : Distribution d) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (x z : Space d) :
    fieldUnit ξ Q h (ρ * δ) x / fieldUnit ξ Q h ρ z = unitRatio ξ Q h ρ δ x z := by
  rw [unitRatio_eq_div ξ Q h hρ hδ x z]
  rfl

theorem moment_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) (hFG : ∀ᵐ ω ∂P, F ω ≤ G ω) :
    (∫⁻ ω, F ω ^ p ∂P) ≤ ∫⁻ ω, G ω ^ p ∂P :=
  lintegral_mono_ae (hFG.mono fun _ h => ENNReal.rpow_le_rpow h hp)

/-- A fixed-order moment of `F + 1` from one of `F`, for order at most one. -/
theorem moment_add_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) {m : ℝ} (hm : 0 < m)
    (hm1 : m ≤ 1) {K : ℝ≥0∞} (hK : (∫⁻ ω, F ω ^ m ∂P) ≤ K) :
    (∫⁻ ω, (F ω + 1) ^ m ∂P) ≤ K + 1 := by
  calc (∫⁻ ω, (F ω + 1) ^ m ∂P) ≤ ∫⁻ ω, F ω ^ m + 1 ∂P := lintegral_mono fun ω => by
        simpa only [ENNReal.one_rpow] using ENNReal.rpow_add_le_add_rpow (F ω) 1 hm.le hm1
    _ = (∫⁻ ω, F ω ^ m ∂P) + 1 := by
        rw [lintegral_add_left' (hF.pow_const m)]; simp
    _ ≤ K + 1 := by gcongr

/-- **Lemma 13.36 (SV-19.14–SV-19.16) on the actual field, except the
completed-local measurability of the shell costs.** The shell cost
`H ε j = (2/s) (Σ_v s_v (M_v + 1) + Σ_e s_e (I_e / s_e + 1))` uses SV-19.14's
intrinsic excess `M_v` at arm coefficient `θ = ε/(2C)`, the canonical
buffered internal distance `I_e` of every mesh edge and the literal units
`s = ρ^(ξQ) e^{ξ h_ρ(z)}`, `s_i = (ρδ_i)^(ξQ) e^{ξ h_{ρδ_i}(x_i)}`. Conclusions:
`p ∈ (0,1]` and `B ≥ 0` chosen before `ε`; for each `ε` the connectors (13.33)
on one full-probability event for all shells and all pairs of finite `D`-arms,
and `E[H_{j,ε}^p] ≤ C_ε e^{Bj}`.

Inputs: the SV-19.13 mesh geometry and quantities (`hsub`, `hbuf`, `hEd`,
`hconn`, `hbox`, `hgeo`, `hmesh`, `hcenters`, `harm`); U8 (`hED`); U4 item 2,
(13.1) with all core moments (`h131`, `hY`); U4 item 3, the positive moment of
normalized deterministic-point distances at the reference pairs and along the
mesh edges (`hZ`, `hI`). The Gaussian increments (U5) and the unit ratios are
proved here from the field (`hh`). -/
theorem lemma13_36_moments_and_connectors {d : ℕ} (hd : 3 ≤ d) {Ω κ : Type*}
    [MeasurableSpace Ω] [DecidableEq κ] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hC : 0 < C)
    (hED : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    -- SV-19.13: shells, arms, patches, anchors, buffers, the anchor graph and edge boxes
    (S : ℕ → Set (Space d)) (IsArm : ℕ → (ℝ → Space d) → ℝ → ℝ → Prop)
    (harm : ∀ j A a b, IsArm j A a b → A a ≠ A b)
    (V : ℕ → Finset κ) (u u' : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d))
    (hbuf : ∀ j, ∀ v ∈ V j, buf j v ⊆ S j)
    (PatchArm : ℕ → κ → (ℝ → Space d) → ℝ → ℝ → Prop)
    (hsub : ∀ j A a b, IsArm j A a b → ∃ v ∈ V j, ∃ a' b' : ℝ,
      a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ PatchArm j v A a' b')
    (hgeo : ∀ j, ∀ v ∈ V j, ∀ ω (γ : ℝ → Space d) (c₀ c₁ : ℝ), (E ω).IsCurve γ c₀ c₁ →
      γ c₀ = u j v →
      γ c₁ = u' j v → MapsTo γ (Icc c₀ c₁) (buf j v) →
      ∃ c₀' c₁' : ℝ, c₀ ≤ c₀' ∧ c₀' ≤ c₁' ∧ c₁' ≤ c₁ ∧ PatchArm j v γ c₀' c₁')
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set (Space d))
    (hEd : ∀ j v w, (G j).Adj v w → s(v, w) ∈ Ed j)
    (hconn : ∀ j, ∀ v ∈ V j, ∀ w ∈ V j, (G j).Reachable v w)
    (hbox : ∀ j v w, (G j).Adj v w →
      box j s(v, w) ⊆ S j ∧ u j v ∈ box j s(v, w) ∧ u j w ∈ box j s(v, w))
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (hδ : ∀ j i, 0 < δ j i) (xc : ℕ → κ ⊕ Sym2 κ → Space d)
    {lo hi count L : ℝ}
    (hmesh : SV19_13MeshQuantitiesInput (fun j => (V j).disjSum (Ed j)) δ d lo hi count)
    (hcenters : SV19_13MeshCentersInput (fun j => (V j).disjSum (Ed j)) xc z ρ L)
    -- U4 item 2: (13.1) on every vertex patch, with all core moments
    (Y : ℕ × κ → ℝ → Ω → ℝ≥0∞)
    (h131 : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ × κ, k.2 ∈ V k.1 → ∀ᵐ ω ∂P, ∀ (A₁ : ℝ → Space d) (a₁ b₁ : ℝ)
      (A₂ : ℝ → Space d) (a₂ b₂ : ℝ), PatchArm k.1 k.2 A₁ a₁ b₁ → PatchArm k.1 k.2 A₂ a₂ b₂ →
      (E ω).IsCurve A₁ a₁ b₁ → (E ω).IsCurve A₂ a₂ b₂ → (E ω).len A₁ a₁ b₁ < ∞ →
      (E ω).len A₂ a₂ b₂ < ∞ →
      curvesInternal (E ω) (buf k.1 k.2) A₁ a₁ b₁ A₂ a₂ b₂ ≤
        ENNReal.ofReal θ * ((E ω).len A₁ a₁ b₁ + (E ω).len A₂ a₂ b₂) +
          fieldUnit ξ Q (h ω) (ρ * δ k.1 (Sum.inl k.2)) (xc k.1 (Sum.inl k.2)) * Y k θ ω)
    (hY : ∀ θ : ℝ, 0 < θ → ∀ q : ℝ, 0 < q → ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ k : ℕ × κ, k.2 ∈ V k.1 →
      AEMeasurable (Y k θ) P ∧ (∫⁻ ω, Y k θ ω ^ q ∂P) ≤ K)
    -- U4 item 3: normalized deterministic-point distances have a fixed positive moment
    {q₀ : ℝ} (hq₀ : 0 < q₀) {KZ : ℝ≥0∞} (hKZ : KZ < ∞)
    (hZ : ∀ k : ℕ × κ, k.2 ∈ V k.1 → AEMeasurable (fun ω => pairInternal (E ω) (buf k.1 k.2) (u k.1 k.2)
        (u' k.1 k.2) / fieldUnit ξ Q (h ω) (ρ * δ k.1 (Sum.inl k.2)) (xc k.1 (Sum.inl k.2))) P ∧
      (∫⁻ ω, (pairInternal (E ω) (buf k.1 k.2) (u k.1 k.2) (u' k.1 k.2) /
        fieldUnit ξ Q (h ω) (ρ * δ k.1 (Sum.inl k.2)) (xc k.1 (Sum.inl k.2))) ^ q₀ ∂P) ≤ KZ)
    (hI : ∀ j, ∀ e ∈ Ed j, AEMeasurable (fun ω => edgeInternal (E ω) (box j) (u j) e /
        fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e))) P ∧
      (∫⁻ ω, (edgeInternal (E ω) (box j) (u j) e /
        fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e))) ^ q₀ ∂P) ≤ KZ) :
    ∃ p B : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
      let θ := ε / (2 * C)
      let H : ℕ → Ω → ℝ≥0∞ := fun j ω => shellBudget ((V j).disjSum (Ed j))
        (fieldUnit ξ Q (h ω) ρ z)
        (fun i => fieldUnit ξ Q (h ω) (ρ * δ j i) (xc j i))
        (Sum.elim
          (fun v => anchoredExcess (E ω) (buf j v) (PatchArm j v) (u j v) θ
            (fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) + 1)
          (fun e => edgeInternal (E ω) (box j) (u j) e /
            fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)) + 1))
      (∃ Kε : ℝ≥0∞, Kε < ∞ ∧ ∀ j : ℕ,
        (∫⁻ ω, H j ω ^ p ∂P) ≤ Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ)))) ∧
      ∀ᵐ ω ∂P, ∀ (j : ℕ) (Am Ap : ℝ → Space d) (am bm ap bp : ℝ), IsArm j Am am bm →
        IsArm j Ap ap bp → (D ω).IsCurve Am am bm → (D ω).IsCurve Ap ap bp →
        (D ω).len Am am bm < ∞ → (D ω).len Ap ap bp < ∞ →
        ∃ tm ∈ Icc am bm, ∃ tp ∈ Icc ap bp, ∃ (γ : ℝ → Space d) (c₀ c₁ : ℝ),
          (E ω).IsCurve γ c₀ c₁ ∧ γ c₀ = Am tm ∧ γ c₁ = Ap tp ∧ MapsTo γ (Icc c₀ c₁) (S j) ∧
          (E ω).len γ c₀ c₁ ≤ ENNReal.ofReal ε * ((D ω).len Am am bm + (D ω).len Ap ap bp) +
            fieldUnit ξ Q (h ω) ρ z * H j ω := by
  classical
  set s : Ω → ℝ≥0∞ := fun ω => fieldUnit ξ Q (h ω) ρ z with hs_def
  set su : ℕ → κ ⊕ Sym2 κ → Ω → ℝ≥0∞ :=
    fun j i ω => fieldUnit ξ Q (h ω) (ρ * δ j i) (xc j i) with hsu_def
  have hs : ∀ ω, s ω ≠ 0 ∧ s ω ≠ ∞ :=
    fun ω => ⟨(fieldUnit_pos ξ Q (h ω) hρ z).ne', ENNReal.ofReal_ne_top⟩
  have hsu : ∀ j i ω, 0 < su j i ω ∧ su j i ω ≠ ∞ :=
    fun j i ω => ⟨fieldUnit_pos _ _ _ (mul_pos hρ (hδ j i)) _, ENNReal.ofReal_ne_top⟩
  -- SV-19.14 on every vertex patch
  let Pch := {k : ℕ × κ // k.2 ∈ V k.1}
  obtain ⟨mP, _, _, hpatch⟩ := patch_excess P E (fun k : Pch => buf k.1.1 k.1.2)
    (fun k : Pch => PatchArm k.1.1 k.1.2) (fun k : Pch => u k.1.1 k.1.2)
    (fun k : Pch => u' k.1.1 k.1.2) (fun k ω => su k.1.1 (Sum.inl k.1.2) ω)
    (fun k ω => ⟨(hsu _ _ ω).1.ne', (hsu _ _ ω).2⟩) (fun k : Pch => Y k.1)
    (fun θ hθ k => h131 θ hθ k.1 k.2)
    (fun θ hθ q hq => by
      obtain ⟨K, hK, hYk⟩ := hY θ hθ q hq
      exact ⟨K, hK, fun k => hYk k.1 k.2⟩)
    ⟨q₀, hq₀, KZ, hKZ, fun k => hZ k.1 k.2⟩
    (fun k ω γ c₀ c₁ hγ h0 h1 hU => hgeo k.1.1 k.1.2 k.2 ω γ c₀ c₁ hγ h0 h1 hU)
  -- the measurable dominating budget
  set m₀ := min q₀ 1 with hm₀_def
  have hm₀ : 0 < m₀ := lt_min hq₀ one_pos
  have hm₀1 : m₀ ≤ 1 := min_le_right _ _
  have hm₀q : m₀ ≤ q₀ := min_le_left _ _
  let Zv : ℕ → κ → Ω → ℝ≥0∞ := fun j v ω =>
    pairInternal (E ω) (buf j v) (u j v) (u' j v) / su j (Sum.inl v) ω
  let Ie : ℕ → Sym2 κ → Ω → ℝ≥0∞ := fun j e ω => edgeInternal (E ω) (box j) (u j) e / su j (Sum.inr e) ω
  let costT : ℝ → ℕ → κ ⊕ Sym2 κ → Ω → ℝ≥0∞ := fun ε j i ω =>
    Sum.elim (fun v => Y (j, v) (ε / (2 * C)) ω +
        (1 + ENNReal.ofReal (ε / (2 * C))) * (Zv j v ω + 1) + 1)
      (fun e => Ie j e ω + 1) i
  let ratio : ℕ → κ ⊕ Sym2 κ → Ω → ℝ≥0∞ :=
    fun j i ω => unitRatio ξ Q (h ω) ρ (δ j i) (xc j i) z
  let HT : ℝ → ℕ → Ω → ℝ≥0∞ := fun ε j ω =>
    2 * ∑ i ∈ (V j).disjSum (Ed j), ratio j i ω * costT ε j i ω
  have hratio_meas : ∀ j i, AEMeasurable (ratio j i) P := by
    intro j i
    have hG := (hh.hasGaussianLaw_sphereAvg_sub (by omega) (mul_pos hρ (hδ j i)) hρ
      (xc j i) z).1.aemeasurable
    exact (((hG.const_mul ξ).exp).ennreal_ofReal).const_mul _
  have hcost_meas : ∀ ε : ℝ, 0 < ε → ∀ j, ∀ i ∈ (V j).disjSum (Ed j),
      AEMeasurable (costT ε j i) P := by
    intro ε hε j i hi
    have hθ : 0 < ε / (2 * C) := div_pos hε (mul_pos two_pos hC)
    rcases i with v | e
    · have hv : v ∈ V j := Finset.inl_mem_disjSum.mp hi
      obtain ⟨_, _, hYk⟩ := hY _ hθ 1 one_pos
      exact (((hYk (j, v) hv).1.add (((hZ (j, v) hv).1.add aemeasurable_const).const_mul _)).add
        aemeasurable_const)
    · exact (hI j e (Finset.inr_mem_disjSum.mp hi)).1.add aemeasurable_const
  have hcost : SV19_14BudgetMomentsInput P (fun j => (V j).disjSum (Ed j)) costT m₀ := by
    refine ⟨hm₀, fun ε hε => ?_⟩
    have hθ : 0 < ε / (2 * C) := div_pos hε (mul_pos two_pos hC)
    obtain ⟨KY, hKY, hYk⟩ := hY _ hθ m₀ hm₀
    set c := 1 + ENNReal.ofReal (ε / (2 * C))
    refine ⟨(KY + c ^ m₀ * ((1 + KZ) + 1) + 1) + ((1 + KZ) + 1), ?_, fun j i hi => ?_⟩
    · have : c ^ m₀ < ∞ := ENNReal.rpow_lt_top_of_nonneg hm₀.le (by simp [c])
      have h1 : KY + c ^ m₀ * ((1 + KZ) + 1) + 1 < ∞ := by
        refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hKY, ?_⟩, ENNReal.one_lt_top⟩
        exact ENNReal.mul_lt_top this (by finiteness)
      exact ENNReal.add_lt_top.mpr ⟨h1, by finiteness⟩
    rcases i with v | e
    · have hv : v ∈ V j := Finset.inl_mem_disjSum.mp hi
      refine le_trans ?_ le_self_add
      have hYm := (hYk (j, v) hv).1
      have hZm := (hZ (j, v) hv).1
      have hinner := anchoredExcess_moment P
        (fun ω => Y (j, v) (ε / (2 * C)) ω + c * (Zv j v ω + 1)) _ _ hYm hZm hm₀ hm₀1 hm₀q
        (hYk (j, v) hv).2 (hZ (j, v) hv).2 (ae_of_all _ fun ω => le_rfl)
      exact moment_add_one_le (hYm.add ((hZm.add aemeasurable_const).const_mul c)) hm₀ hm₀1
        hinner
    · have he : e ∈ Ed j := Finset.inr_mem_disjSum.mp hi
      refine le_trans ?_ le_add_self
      exact moment_add_one_le (hI j e he).1 hm₀ hm₀1
        (lower_moment_bound P _ hm₀.le hm₀q (hI j e he).2)
  have hbudget : SV19_15ShellBudgetInput P (fun j => (V j).disjSum (Ed j))
      (fun j i ω => unitRatio ξ Q (h ω) ρ (δ j i) (xc j i) z) costT HT := by
    intro ε hε j
    refine ⟨?_, fun i hi => hcost_meas ε hε j i hi, fun ω => rfl⟩
    exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i hi =>
      (hratio_meas j i).mul (hcost_meas ε hε j i hi))
  obtain ⟨p, B, hp, hp1, hB, hmom⟩ := thin_shell_cost_moment_field hd P hh
    (fun j => (V j).disjSum (Ed j)) δ xc z hρ costT HT hξ hQ hmesh hcenters hcost hbudget
  refine ⟨p, B, hp, hp1, hB, fun ε hε => ?_⟩
  intro θ H
  have hθ : 0 < θ := div_pos hε (mul_pos two_pos hC)
  obtain ⟨Kε, hKε, hbound⟩ := hmom ε hε
  obtain ⟨KP, _, hk⟩ := hpatch θ hθ
  refine ⟨⟨Kε, hKε, fun j => ?_⟩, ?_⟩
  · refine le_trans (moment_le_of_ae_le hp.le ?_) (hbound j)
    have hdomall : ∀ᵐ ω ∂P, ∀ v ∈ V j,
        anchoredExcess (E ω) (buf j v) (PatchArm j v) (u j v) θ (su j (Sum.inl v) ω) ≤
          Y (j, v) θ ω + (1 + ENNReal.ofReal θ) * (Zv j v ω + 1) := by
      rw [Filter.eventually_all_finset]
      exact fun v hv => (hk ⟨(j, v), hv⟩).2.1
    filter_upwards [hdomall] with ω hω
    show shellBudget _ _ _ _ ≤ 2 * ∑ i ∈ (V j).disjSum (Ed j), ratio j i ω * costT ε j i ω
    unfold shellBudget
    gcongr with i hi
    · rw [fieldUnit_div ξ Q (h ω) hρ (hδ j i)]
    rcases i with v | e
    · simp only [Sum.elim_inl, costT]
      gcongr
      exact hω v (Finset.inl_mem_disjSum.mp hi)
    · rfl
  · -- the connectors (13.33)
    have hanchor : ∀ᵐ ω ∂P, ∀ j, ∀ v ∈ V j, ∀ (A : ℝ → Space d) (a b : ℝ),
        PatchArm j v A a b → (E ω).IsCurve A a b → (E ω).len A a b < ∞ →
        ∃ t ∈ Icc a b, ∃ (γ : ℝ → Space d) (c₀ c₁ : ℝ), (E ω).IsCurve γ c₀ c₁ ∧ γ c₀ = A t ∧
          γ c₁ = u j v ∧ MapsTo γ (Icc c₀ c₁) (buf j v) ∧
          (E ω).len γ c₀ c₁ ≤ ENNReal.ofReal θ * (E ω).len A a b +
            su j (Sum.inl v) ω * (anchoredExcess (E ω) (buf j v) (PatchArm j v) (u j v) θ
              (su j (Sum.inl v) ω) + 1) := by
      rw [ae_all_iff]
      intro j
      rw [Filter.eventually_all_finset]
      intro v hv
      filter_upwards [(hk ⟨(j, v), hv⟩).2.2] with ω hω
      exact hω.2
    have hfin : ∀ᵐ ω ∂P, ∀ j, (∀ v ∈ V j, anchoredExcess (E ω) (buf j v) (PatchArm j v)
        (u j v) θ (su j (Sum.inl v) ω) < ∞) ∧
        ∀ e ∈ Ed j, edgeInternal (E ω) (box j) (u j) e < ∞ := by
      rw [ae_all_iff]
      intro j
      have h1 : ∀ᵐ ω ∂P, ∀ v ∈ V j, anchoredExcess (E ω) (buf j v) (PatchArm j v)
          (u j v) θ (su j (Sum.inl v) ω) < ∞ := by
        rw [Filter.eventually_all_finset]
        intro v hv
        filter_upwards [(hk ⟨(j, v), hv⟩).2.2] with ω hω
        exact hω.1
      have h2 : ∀ᵐ ω ∂P, ∀ e ∈ Ed j, edgeInternal (E ω) (box j) (u j) e < ∞ := by
        rw [Filter.eventually_all_finset]
        intro e he
        filter_upwards [ae_lt_top_of_moment (hI j e he).1 hq₀ hKZ (hI j e he).2] with ω hω
        have h := ENNReal.mul_lt_top (hsu j (Sum.inr e) ω).2.lt_top hω
        rwa [ENNReal.mul_div_cancel (hsu j (Sum.inr e) ω).1.ne' (hsu j (Sum.inr e) ω).2] at h
      filter_upwards [h1, h2] with ω h1 h2
      exact ⟨h1, h2⟩
    have hθC : 2 * (θ * C) ≤ ε := by
      have : 2 * (θ * C) = ε := by
        simp only [θ]; field_simp
      exact this.le
    filter_upwards [ae_shell_connectors P D E hC hθ.le hε hθC hED S IsArm harm V u buf hbuf
      PatchArm hsub G Ed box hEd hconn hbox s hs (fun j v ω => su j (Sum.inl v) ω)
      (fun j v ω => (hsu j _ ω).2) (fun j e ω => su j (Sum.inr e) ω)
      (fun j e ω => hsu j _ ω)
      (fun j v ω => anchoredExcess (E ω) (buf j v) (PatchArm j v) (u j v) θ
        (su j (Sum.inl v) ω)) hanchor hfin] with ω hω
    intro j Am Ap am bm ap bp hAm hAp hDm hDp hLm hLp
    obtain ⟨tm, htm, tp, htp, γ, c₀, c₁, hγ, h0, h1, hS, hlen⟩ :=
      hω j Am Ap am bm ap bp hAm hAp hDm hDp hLm hLp
    refine ⟨tm, htm, tp, htp, γ, c₀, c₁, hγ, h0, h1, hS, hlen.trans_eq ?_⟩
    have hunits : (Sum.elim (fun v => su j (Sum.inl v) ω) (fun e => su j (Sum.inr e) ω)) =
        fun i => su j i ω := by
      funext i; rcases i with v | e <;> rfl
    rw [hunits]

/-- **SV-19.15, completed-local measurability of the shell cost `H_{j,ε}`.** With
the canonical metric a jointly lower semicontinuous function `R` of a measurable
local coordinate `loc` (U3), compact patch buffers and edge boxes (SV-19.13),
code-defined patch arms with a Borel code set, and the literal field units, the
shell cost of `lemma13_36_moments_and_connectors` is a.e.-measurable: each
vertex excess is measurable for the completion of the local law
(`anchoredExcess_local_aemeasurable`), each edge cost is Borel
(`measurable_pairInternal_compact`), and the units are Borel in the field. -/
theorem shellCost_aemeasurable {d : ℕ} {Ω κ L : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    [TopologicalSpace L] [PolishSpace L] [MeasurableSpace L] [BorelSpace L]
    (P : Measure Ω) [IsFiniteMeasure P] {h : Ω → Distribution d} (hhm : Measurable h)
    (loc : Ω → L) (hloc : Measurable loc) (R : L → ExtMetric (Space d))
    (hR : LowerSemicontinuous (fun p : L × (Space d × Space d) => R p.1 p.2))
    (E : Ω → ExtMetric (Space d)) (hE : ∀ ω, E ω = R (loc ω))
    (ξ Q : ℝ) (z : Space d) (ρ : ℝ) (V : ℕ → Finset κ) (Ed : ℕ → Finset (Sym2 κ))
    (u : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d)) (j : ℕ)
    (hbufK : ∀ v ∈ V j, IsCompact (buf j v))
    (AC : ℕ → κ → Set C(unitInterval, Space d)) (hAC : ∀ v ∈ V j, MeasurableSet (AC j v))
    (box : ℕ → Sym2 κ → Set (Space d)) (hboxK : ∀ e ∈ Ed j, IsCompact (box j e))
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (xc : ℕ → κ ⊕ Sym2 κ → Space d) (θ : ℝ) :
    AEMeasurable (fun ω => shellBudget ((V j).disjSum (Ed j)) (fieldUnit ξ Q (h ω) ρ z)
        (fun i => fieldUnit ξ Q (h ω) (ρ * δ j i) (xc j i))
        (Sum.elim
          (fun v => anchoredExcess (E ω) (buf j v) (codeArm (AC j v)) (u j v) θ
            (fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) + 1)
          (fun e => edgeInternal (E ω) (box j) (u j) e /
            fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)) + 1))) P := by
  have hfu : ∀ r x, Measurable (fun ω => fieldUnit ξ Q (h ω) r x) := fun r x =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((HigherDimLQGMetric.Measurable.sphereAvg hhm r x).const_mul ξ).exp)
  refine shellBudget_aemeasurable (P := P) (s := fun ω => fieldUnit ξ Q (h ω) ρ z)
    (unit := fun i ω => fieldUnit ξ Q (h ω) (ρ * δ j i) (xc j i))
    (cost := fun i ω => Sum.elim
      (fun v => anchoredExcess (E ω) (buf j v) (codeArm (AC j v)) (u j v) θ
        (fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) + 1)
      (fun e => edgeInternal (E ω) (box j) (u j) e /
        fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)) + 1) i)
    _ (hfu ρ z).aemeasurable (fun i _ => (hfu _ _).aemeasurable) fun i hi => ?_
  rcases i with v | e
  · have hv : v ∈ V j := Finset.inl_mem_disjSum.mp hi
    simp only [Sum.elim_inl]
    simp_rw [anchoredExcess_div _ _ _ _ θ (fieldUnit _ _ _ _ _), div_eq_mul_inv]
    have hloc' := anchoredExcess_local_aemeasurable P loc hloc R hR E hE (hbufK v hv) (AC j v)
      (hAC v hv) (u j v) θ (fun _ => 1) measurable_const
    exact (hloc'.mul (hfu _ _).aemeasurable.inv).add aemeasurable_const
  · have he : e ∈ Ed j := Finset.inr_mem_disjSum.mp hi
    simp only [Sum.elim_inr]
    simp_rw [div_eq_mul_inv]
    refine ((Measurable.aemeasurable ?_).mul (hfu _ _).aemeasurable.inv).add aemeasurable_const
    have key : ∀ e' : Sym2 κ, IsCompact (box j e') →
        Measurable (fun ω => edgeInternal (E ω) (box j) (u j) e') := by
      intro e'
      induction e' using Sym2.ind with
      | h v w =>
        intro hK
        simp only [edgeInternal_mk, hE]
        exact (measurable_pairInternal_compact R hR hK _ _).comp hloc
    exact key e (hboxK e he)

/-- U1 from Appendix A.2: an `E`-curve with values in a compact set is Euclidean
continuous when `E` is lower semicontinuous on `X × X` (compact separation). -/
theorem continuousOn_of_isCurve_compact {d : ℕ} (D : ExtMetric (Space d))
    (hD : LowerSemicontinuous (fun p : Space d × Space d => D p)) {K : Set (Space d)}
    (hK : IsCompact K) {γ : ℝ → Space d} {c₀ c₁ : ℝ} (hγ : D.IsCurve γ c₀ c₁)
    (hmaps : MapsTo γ (Icc c₀ c₁) K) : ContinuousOn γ (Icc c₀ c₁) := by
  rcases eq_or_lt_of_le hγ.1 with heq | hlt
  · subst heq; simp only [Icc_self]; exact continuousOn_singleton _ _
  set φ : unitInterval → ℝ := fun t => c₀ + (t : ℝ) * (c₁ - c₀)
  have hφ : ∀ t, φ t ∈ Icc c₀ c₁ := fun t => ⟨by nlinarith [t.2.1, t.2.2],
    by nlinarith [t.2.1, t.2.2]⟩
  let f : unitInterval → Appendix.TestedMetricSpace (emOf D) := fun t => γ (φ t)
  have hf : Continuous f := by
    have h1 : Continuous (D.pt ∘ γ ∘ φ) :=
      hγ.2.comp_continuous (by fun_prop) hφ
    exact h1
  have hamb := Appendix.continuous_ambient_of_compact_range (emOf D) hD hK
    (f := f) (fun t => hmaps (hφ t)) hf
  have hψ : Continuous (fun s : ℝ => projIcc (0 : ℝ) 1 zero_le_one ((s - c₀) / (c₁ - c₀))) :=
    continuous_projIcc.comp (by fun_prop)
  refine (hamb.comp hψ).continuousOn.congr fun s hs => ?_
  have hv : (s - c₀) / (c₁ - c₀) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hs.1])
      (by linarith), (div_le_one (by linarith)).mpr (by linarith [hs.2])⟩
  simp only [Function.comp_apply, projIcc_of_mem _ hv, f, φ, Appendix.ambientPoint]
  congr 1
  field_simp
  ring

/-- **Lemma 13.36 (SV-19.14–SV-19.16) from the named inputs.** The same
conclusions as `lemma13_36_moments_and_connectors`, with the SV-19.13 geometry,
U8, (13.1) and the deterministic-point moments as named inputs, and with the
ambient continuity of `E`-curves in the compact buffers (U1) derived from the
lower semicontinuity of the canonical metric (A.2). -/
theorem lemma13_36_of_inputs {d : ℕ} (hd : 3 ≤ d) {Ω κ : Type*}
    [MeasurableSpace Ω] [DecidableEq κ] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hU8 : U8ComparisonInput P D E C)
    (hElsc : ∀ ω, LowerSemicontinuous (fun p : Space d × Space d => E ω p))
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (S : ℕ → Set (Space d)) (IsArm : ℕ → (ℝ → Space d) → ℝ → ℝ → Prop)
    (V : ℕ → Finset κ) (u u' : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d))
    (PatchArm : ℕ → κ → (ℝ → Space d) → ℝ → ℝ → Prop)
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set (Space d))
    (hgeom : SV19_13ShellGeometryInput S IsArm V u u' buf PatchArm G Ed box)
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (hδ : ∀ j i, 0 < δ j i) (xc : ℕ → κ ⊕ Sym2 κ → Space d)
    {lo hi count L : ℝ}
    (hmesh : SV19_13MeshQuantitiesInput (fun j => (V j).disjSum (Ed j)) δ d lo hi count)
    (hcenters : SV19_13MeshCentersInput (fun j => (V j).disjSum (Ed j)) xc z ρ L)
    (Y : ℕ × κ → ℝ → Ω → ℝ≥0∞)
    (hcore : SV13_2CoreConnectionInput P E V buf PatchArm
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) Y)
    (hpt : SV13_3PointMomentInput P E V Ed buf u u' box
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v)))
      (fun j e ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)))) :
    ∃ p B : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
      let θ := ε / (2 * C)
      let H : ℕ → Ω → ℝ≥0∞ := fun j ω => shellBudget ((V j).disjSum (Ed j))
        (fieldUnit ξ Q (h ω) ρ z)
        (fun i => fieldUnit ξ Q (h ω) (ρ * δ j i) (xc j i))
        (Sum.elim
          (fun v => anchoredExcess (E ω) (buf j v) (PatchArm j v) (u j v) θ
            (fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) + 1)
          (fun e => edgeInternal (E ω) (box j) (u j) e /
            fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)) + 1))
      (∃ Kε : ℝ≥0∞, Kε < ∞ ∧ ∀ j : ℕ,
        (∫⁻ ω, H j ω ^ p ∂P) ≤ Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ)))) ∧
      ∀ᵐ ω ∂P, ∀ (j : ℕ) (Am Ap : ℝ → Space d) (am bm ap bp : ℝ), IsArm j Am am bm →
        IsArm j Ap ap bp → (D ω).IsCurve Am am bm → (D ω).IsCurve Ap ap bp →
        (D ω).len Am am bm < ∞ → (D ω).len Ap ap bp < ∞ →
        ∃ tm ∈ Icc am bm, ∃ tp ∈ Icc ap bp, ∃ (γ : ℝ → Space d) (c₀ c₁ : ℝ),
          (E ω).IsCurve γ c₀ c₁ ∧ γ c₀ = Am tm ∧ γ c₁ = Ap tp ∧ MapsTo γ (Icc c₀ c₁) (S j) ∧
          (E ω).len γ c₀ c₁ ≤ ENNReal.ofReal ε * ((D ω).len Am am bm + (D ω).len Ap ap bp) +
            fieldUnit ξ Q (h ω) ρ z * H j ω := by
  obtain ⟨harm, hbuf, hsub, hgeo, hEd, hconn, hbox, -⟩ := hgeom
  obtain ⟨q₀, hq₀, KZ, hKZ, hZ, hI⟩ := hpt
  refine lemma13_36_moments_and_connectors hd P hh D E hU8.1 hU8.2 hξ hQ z hρ S IsArm harm V u
    u' buf (fun j v hv => (hbuf j v hv).1) PatchArm hsub ?_ G Ed box hEd hconn hbox δ hδ xc
    hmesh hcenters Y hcore.1 hcore.2 hq₀ hKZ (fun k hk => hZ k.1 k.2 hk) hI
  intro j v hv ω γ c₀ c₁ hγ h0 h1 hU
  exact hgeo j v hv γ c₀ c₁ hγ.1
    (continuousOn_of_isCurve_compact (E ω) (hElsc ω) (hbuf j v hv).2 hγ hU) h0 h1 hU

/-- **Lemma 13.36 in full (SV-19.14–SV-19.16).** For code-defined patch arms
(Borel code sets) and the canonical metric given by the local reconstruction
(U3): `p ∈ (0,1]` and `B ≥ 0` are fixed before the arm charge `ε`; for every
`ε > 0` each shell cost `H_{j,ε}` is a.e.-measurable (measurable for the
completion of the local law, `shellCost_aemeasurable`), satisfies
`E[H_{j,ε}^p] ≤ C_ε e^{Bj}`, and on one full-probability event gives the
connectors (13.33) for all shells and all pairs of finite `D`-arms. -/
theorem lemma13_36_full {d : ℕ} (hd : 3 ≤ d) {Ω κ L : Type*}
    [MeasurableSpace Ω] [DecidableEq κ] [TopologicalSpace L] [PolishSpace L]
    [MeasurableSpace L] [BorelSpace L] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Distribution d} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P)
    (D E : Ω → ExtMetric (Space d)) {C : ℝ} (hU8 : U8ComparisonInput P D E C)
    (loc : Ω → L) (R : L → ExtMetric (Space d)) (hU3 : U3LocalReconstructionInput loc R E)
    {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (z : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (S : ℕ → Set (Space d)) (IsArm : ℕ → (ℝ → Space d) → ℝ → ℝ → Prop)
    (V : ℕ → Finset κ) (u u' : ℕ → κ → Space d) (buf : ℕ → κ → Set (Space d))
    (AC : ℕ → κ → Set C(unitInterval, Space d)) (hAC : ∀ j, ∀ v ∈ V j, MeasurableSet (AC j v))
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set (Space d))
    (hgeom : SV19_13ShellGeometryInput S IsArm V u u' buf (fun j v => codeArm (AC j v)) G Ed box)
    (δ : ℕ → κ ⊕ Sym2 κ → ℝ) (hδ : ∀ j i, 0 < δ j i) (xc : ℕ → κ ⊕ Sym2 κ → Space d)
    {lo hi count L' : ℝ}
    (hmesh : SV19_13MeshQuantitiesInput (fun j => (V j).disjSum (Ed j)) δ d lo hi count)
    (hcenters : SV19_13MeshCentersInput (fun j => (V j).disjSum (Ed j)) xc z ρ L')
    (Y : ℕ × κ → ℝ → Ω → ℝ≥0∞)
    (hcore : SV13_2CoreConnectionInput P E V buf (fun j v => codeArm (AC j v))
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) Y)
    (hpt : SV13_3PointMomentInput P E V Ed buf u u' box
      (fun j v ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v)))
      (fun j e ω => fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)))) :
    ∃ p B : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
      let θ := ε / (2 * C)
      let H : ℕ → Ω → ℝ≥0∞ := fun j ω => shellBudget ((V j).disjSum (Ed j))
        (fieldUnit ξ Q (h ω) ρ z)
        (fun i => fieldUnit ξ Q (h ω) (ρ * δ j i) (xc j i))
        (Sum.elim
          (fun v => anchoredExcess (E ω) (buf j v) (codeArm (AC j v)) (u j v) θ
            (fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inl v)) (xc j (Sum.inl v))) + 1)
          (fun e => edgeInternal (E ω) (box j) (u j) e /
            fieldUnit ξ Q (h ω) (ρ * δ j (Sum.inr e)) (xc j (Sum.inr e)) + 1))
      (∀ j, AEMeasurable (H j) P) ∧
      (∃ Kε : ℝ≥0∞, Kε < ∞ ∧ ∀ j : ℕ,
        (∫⁻ ω, H j ω ^ p ∂P) ≤ Kε * ENNReal.ofReal (Real.exp (B * (j : ℝ)))) ∧
      ∀ᵐ ω ∂P, ∀ (j : ℕ) (Am Ap : ℝ → Space d) (am bm ap bp : ℝ), IsArm j Am am bm →
        IsArm j Ap ap bp → (D ω).IsCurve Am am bm → (D ω).IsCurve Ap ap bp →
        (D ω).len Am am bm < ∞ → (D ω).len Ap ap bp < ∞ →
        ∃ tm ∈ Icc am bm, ∃ tp ∈ Icc ap bp, ∃ (γ : ℝ → Space d) (c₀ c₁ : ℝ),
          (E ω).IsCurve γ c₀ c₁ ∧ γ c₀ = Am tm ∧ γ c₁ = Ap tp ∧ MapsTo γ (Icc c₀ c₁) (S j) ∧
          (E ω).len γ c₀ c₁ ≤ ENNReal.ofReal ε * ((D ω).len Am am bm + (D ω).len Ap ap bp) +
            fieldUnit ξ Q (h ω) ρ z * H j ω := by
  obtain ⟨hloc, hR, hE⟩ := hU3
  have hElsc : ∀ ω, LowerSemicontinuous (fun p : Space d × Space d => E ω p) := by
    intro ω
    rw [hE ω]
    exact hR.comp (continuous_const.prodMk continuous_id)
  obtain ⟨p, B, hp, hp1, hB, hmain⟩ := lemma13_36_of_inputs hd P hh D E hU8 hElsc hξ hQ z hρ S
    IsArm V u u' buf (fun j v => codeArm (AC j v)) G Ed box hgeom δ hδ xc hmesh hcenters Y
    hcore hpt
  refine ⟨p, B, hp, hp1, hB, fun ε hε => ?_⟩
  obtain ⟨hmom, hconn⟩ := hmain ε hε
  refine ⟨fun j => ?_, hmom, hconn⟩
  obtain ⟨-, hbuf, -, -, -, -, -, hboxK⟩ := hgeom
  exact shellCost_aemeasurable P hh.measurable loc hloc R hR E hE ξ Q z ρ V Ed u buf j
    (fun v hv => (hbuf j v hv).2) AC (hAC j) box (hboxK j) δ xc _

end PositiveQMetric.S19

#print axioms PositiveQMetric.S19.lemma13_36_moments_and_connectors
#print axioms PositiveQMetric.S19.shellCost_aemeasurable
#print axioms PositiveQMetric.S19.lemma13_36_of_inputs
#print axioms PositiveQMetric.S19.lemma13_36_full
