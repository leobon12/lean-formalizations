import NonposCharge.Proofs.S16EspA
import NonposCharge.Proofs.S16Esc
import NonposCharge.Proofs.S12Glo

/-!
# Proposition 16.25 (`prop:escpoints`): a summable chain of points

For each time the points are chosen by the averages of Lemma 16.24. For one outcome in the good events for infinitely many times, a subsequence of the points and of the internal metrics converges, and the limit of the metrics is in `𝒦(𝖣)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S16Esp
open S10Loc S10Lim Glo12

variable {d : ℕ} [NeZero d]

/-- **The limit of the points** for one outcome. -/
theorem limit_chain {D : ℕ → ExtMetric (Space d)} {M : FamLSC d} {E : ExtMetric (Space d)} (hreg : ∀ n, IsLocallyRegular (D n))
    (hlim : Tendsto (fun n => (D n).fam) atTop (𝓝 M)) (hM : M ∈ sandwichSet E) {R : ℕ → ℝ≥0∞} (hR : ∀ k, R k < ∞)
    (h : ∀ n, ∃ x : ℕ → Space d, (∀ k, x k ∈ escQ k) ∧ ∀ k, intDist (D n) (escF k) (x k) (x (k + 1)) ≤ R k) :
    ∃ x : ℕ → Space d, (∀ k, x k ∈ escQ k) ∧ ∀ k, intDist E (escF k) (x k) (x (k + 1)) ≤ R k := by
  choose x hx hxR using h
  obtain ⟨y, hy, φ, hφ, hxy⟩ := (isCompact_univ_pi fun k => isCompact_escQ (d := d) k).tendsto_subseq (x := x) fun n => mem_univ_pi.2 (hx n)
  have hxy' := tendsto_pi_nhds.1 hxy
  refine ⟨y, mem_univ_pi.1 hy, fun k => ?_⟩
  have h1 : ev M (escPoly d k) (y k) (y (k + 1)) ≤ R k :=
    ev_le_of_filter (D := fun n => D (φ n)) (fun n => hreg _) (tendsto_pi_nhds.1 (hlim.comp hφ.tendsto_atTop)) le_rfl (hxy' k) (hxy' (k + 1)) (hR k)
      fun c hc => Eventually.of_forall fun n => (hxR (φ n) k).trans hc.le
  obtain ⟨h2, h3⟩ := ev_mem (h1.trans_lt (hR k))
  refine le_trans ?_ h1
  have h4 := hM.1 (escPoly d k) (⟨y k, h2⟩, ⟨y (k + 1), h3⟩)
  rwa [← ev_eq M (F := escPoly d k) (⟨y k, h2⟩, ⟨y (k + 1), h3⟩)] at h4

variable {K : NoiseKernel d} {ξ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_ht (S : Setup K P) (t : ℝ≥0) : Measurable (S.ht t) := (S.measurable_sharp t).add (measurable_G S)

/-- The costs are measurable. -/
theorem measurable_cost (hξ : 0 < ξ) (S : Setup K P) (t : ℝ≥0) (k : ℕ) (x y : Space d) :
    Measurable fun ω => intDist (S.dTilde ξ t ω) (escF k) x y := by
  by_cases h : x ∈ (escF k : Set (Space d)) ∧ y ∈ (escF k : Set (Space d))
  · have h1 : Measurable fun ω => (S.dTilde ξ t ω).fam (escPoly d k) := by
      simp only [dTilde_eq]
      exact (measurable_pi_apply (escPoly d k)).comp (measurable_weyl_fam hξ S t (measurable_G S))
    have h2 : Measurable fun m : LSCOn (escPoly d k).1 => m (⟨x, h.1⟩, ⟨y, h.2⟩) :=
      ((Appendix.epigraph_topology ((escPoly d k).1 × (escPoly d k).1)).2.2.1.comp (Continuous.prodMk_left _)).measurable
    refine (congrArg Measurable (funext fun ω => ?_)).mp (h2.comp h1)
    exact (Cnf12.dTilde_isLocallyRegular S ξ t ω).fam_apply (escPoly d k) (⟨x, h.1⟩, ⟨y, h.2⟩)
  · refine (congrArg Measurable (funext fun ω => ?_)).mp (measurable_const (a := (∞ : ℝ≥0∞)))
    by_contra hn
    exact h (intDist_mem (lt_top_iff_ne_top.2 (Ne.symm hn)))

/-- The tilted grid measure. -/
def gridT (S : Setup K P) (ξ : ℝ) (n k : ℕ) (ω : Ω) : Measure (Space d) := (gridNu k n).tilted fun u => -betaPar d ξ * S.ht n ω u

theorem gridNu_supp (k n : ℕ) : gridNu (d := d) k n ((S16Esc.finite_grid (d := d) k n).toFinset : Set (Space d))ᶜ = 0 := by
  rw [(S16Esc.finite_grid k n).coe_toFinset]
  exact (uniformOn_eq_zero_iff (S16Esc.finite_grid k n)).2 (inter_compl_self _)

/-- The weighted sum of the average costs. -/
def avg (S : Setup K P) (ξ r : ℝ) (θ : ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k, ∫⁻ x, ∫⁻ y, (θ ^ k)⁻¹ * intDist (S.dTilde ξ n ω) (escF k) x y ^ r ∂gridT S ξ n (k + 1) ω ∂gridT S ξ n k ω

theorem measurable_term (hξ : 0 < ξ) (S : Setup K P) (r : ℝ) (θ : ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Measurable fun ω => ∫⁻ x, ∫⁻ y, (θ ^ k)⁻¹ * intDist (S.dTilde ξ n ω) (escF k) x y ^ r ∂gridT S ξ n (k + 1) ω ∂gridT S ξ n k ω := by
  have := (S16Esc.isSpread_gridNu (d := d) k hn).isProbabilityMeasure
  have := (S16Esc.isSpread_gridNu (d := d) (k + 1) hn).isProbabilityMeasure
  exact measurable_average (gridNu_supp k n) (gridNu_supp (k + 1) n) (betaPar d ξ) (measurable_ht S n)
    fun x y => ((measurable_cost hξ S n k x y).pow_const r).const_mul _

/-- Points for one outcome and one time. -/
theorem exists_points (S : Setup K P) {r : ℝ} (hr : 0 < r) {θ : ℝ≥0∞} (hθ : θ ≠ 0) (hθ' : θ ≠ ∞) {n : ℕ} (hn : 2 ≤ n) {ω : Ω} {B : ℝ≥0∞}
    (h : avg S ξ r θ n ω ≤ B) :
    ∃ x : ℕ → Space d, (∀ k, x k ∈ escQ k) ∧ ∀ k, intDist (S.dTilde ξ n ω) (escF k) (x k) (x (k + 1)) ≤ B ^ r⁻¹ * (θ ^ r⁻¹) ^ k := by
  have hp : ∀ k, IsProbabilityMeasure (gridT S ξ n k ω) := fun k => by
    have := (S16Esc.isSpread_gridNu (d := d) k hn).isProbabilityMeasure
    exact isProbabilityMeasure_tilted (integrable_exp_finsupp (gridNu_supp k n) (betaPar d ξ) (S.ht n ω))
  obtain ⟨x, hx, hx'⟩ := exists_chain (fun k => gridT S ξ n k ω) (F := fun k => (S16Esc.finite_grid (d := d) k n).toFinset)
    (fun k => tilted_absolutelyContinuous _ _ (gridNu_supp k n)) (fun k x y => (θ ^ k)⁻¹ * intDist (S.dTilde ξ n ω) (escF k) x y ^ r) h
  refine ⟨x, fun k => (((S16Esc.finite_grid (d := d) k n).mem_toFinset).1 (hx k)).1, fun k => ?_⟩
  have h1 := (ENNReal.le_tsum k).trans hx'
  have h2 : intDist (S.dTilde ξ n ω) (escF k) (x k) (x (k + 1)) ^ r ≤ B * θ ^ k := by
    rw [mul_comm, ← div_eq_mul_inv] at h1
    exact (ENNReal.div_le_iff (pow_ne_zero k hθ) (ENNReal.pow_ne_top hθ')).1 h1
  have h3 := ENNReal.rpow_le_rpow h2 (inv_pos.2 hr).le
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.2 hr).le,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (k : ℝ), ENNReal.rpow_mul, ENNReal.rpow_natCast] at h3

/-- The expectation of the average. -/
theorem lintegral_avg_le (hξ : 0 < ξ) (S : Setup K P) {r c C : ℝ} (hr : 0 < r) (hC : 0 < C) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ k : ℕ, ∫⁻ ω, ∫⁻ x, ∫⁻ y, intDist (S.dTilde ξ n ω) (interior (escF k)) x y ^ r ∂gridT S ξ n (k + 1) ω ∂gridT S ξ n k ω ∂P ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(c * k)))) :
    ∫⁻ ω, avg S ξ r (ENNReal.ofReal ((2 : ℝ) ^ (-(c / 2)))) n ω ∂P ≤ ENNReal.ofReal C * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(c / 2))))⁻¹ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(c / 2)) := Real.rpow_pos_of_pos two_pos _
  set θ := ENNReal.ofReal ((2 : ℝ) ^ (-(c / 2))) with hθ
  have hθ0 : θ ≠ 0 := (ENNReal.ofReal_pos.2 h2).ne'
  have hθ1 : θ ≠ ∞ := ENNReal.ofReal_ne_top
  unfold avg
  rw [lintegral_tsum fun k => (measurable_term hξ S r θ hn k).aemeasurable, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hi : (θ ^ k)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (pow_ne_zero k hθ0)
  simp only [lintegral_const_mul' _ _ hi]
  have e : ENNReal.ofReal (C * (2 : ℝ) ^ (-(c * k))) = ENNReal.ofReal C * (θ ^ k * θ ^ k) := by
    have e1 : (2 : ℝ) ^ (-(c * k)) = ((2 : ℝ) ^ (-(c / 2))) ^ k * ((2 : ℝ) ^ (-(c / 2))) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1; ring
    rw [e1, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h2.le]
  refine (mul_le_mul' le_rfl ((lintegral_mono fun ω => lintegral_mono fun x => lintegral_mono fun y =>
    ENNReal.rpow_le_rpow (Bind.intDist_anti _ interior_subset x y) hr.le).trans (h k))).trans (le_of_eq ?_)
  rw [e, mul_left_comm, ← mul_assoc (θ ^ k)⁻¹, ENNReal.inv_mul_cancel (pow_ne_zero k hθ0) (ENNReal.pow_ne_top hθ1), one_mul]

end S16Esp

open S16Esp Glo12 in
/-- **Proposition 16.25** (`prop:escpoints`), a summable chain of points. -/
theorem escape_points {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ < 0)
    {Dinf : Noise d → ExtMetric (Space d)} (hDinf : IsLocalLimitMetric K ξ Dinf) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᵐ ω ∂P, ∃ x : ℕ → Space d, (∀ k, 1 ≤ k → x k ∈ escQ k) ∧
      ∑' k : ℕ, intDist (S.metD ξ Dinf ω) (escF (k + 1)) (x (k + 1)) (x (k + 2)) < ∞ := by
  obtain ⟨r, hr, c, C, hc, hC, hmom⟩ := escape_moment hd hξ hq
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(c / 2)) := Real.rpow_pos_of_pos two_pos _
  have havg := fun n (hn : 2 ≤ n) => lintegral_avg_le hξ S (c := c) hr.1 hC hn fun k => hmom S n k hn
  set θ := ENNReal.ofReal ((2 : ℝ) ^ (-(c / 2))) with hθ
  have hθ0 : θ ≠ 0 := (ENNReal.ofReal_pos.2 h2).ne'
  have hθ1 : θ < 1 := by
    rw [hθ, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set C' := ENNReal.ofReal C * (1 - θ)⁻¹ with hC'
  have hC'1 : C' ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hθ1).ne')
  -- the times
  let s : ℕ → ℝ≥0 := fun n => ((n + 2 : ℕ) : ℝ≥0)
  have hs : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  obtain ⟨φ, hφ, hcl⟩ := exists_limit_subseq hd hξ hq.le hDinf S hs
  have ht : Tendsto (fun n => s (φ n)) atTop atTop := hs.comp hφ.tendsto_atTop
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  have hδ : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.2 hε
  have hδ2 := ENNReal.half_pos hδ.ne'
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2 with hδdef
  have hδ' : δ ≠ ∞ := (ENNReal.half_lt_self hδ.ne' ENNReal.coe_ne_top).ne_top
  obtain ⟨G, hG, hgood⟩ := exists_good_events hd hξ hq.le S ht hδ2
  set B : ℝ≥0∞ := (C' + 1) / δ with hB
  have hB1 : B ≠ ∞ := ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hC'1, ENNReal.one_ne_top⟩) hδ2.ne'
  have hB0 : B ≠ 0 := (ENNReal.div_pos (by simp) hδ').ne'
  have hA : ∀ n, P (G n ∩ {ω | avg S ξ r θ (φ n + 2) ω ≤ B})ᶜ ≤ ε := fun n => by
    rw [compl_inter, ← ENNReal.add_halves (ε : ℝ≥0∞)]
    refine (measure_union_le _ _).trans (add_le_add (hG n) ?_)
    have hm : Measurable (avg S ξ r θ (φ n + 2)) := Measurable.tsum fun k => measurable_term hξ S r θ (by omega) k
    have h3 : {ω | avg S ξ r θ (φ n + 2) ω ≤ B}ᶜ ⊆ {ω | B ≤ avg S ξ r θ (φ n + 2) ω} := fun ω hω => (not_le.1 (show ¬ avg S ξ r θ (φ n + 2) ω ≤ B from hω)).le
    refine (measure_mono h3).trans ((meas_ge_le_lintegral_div hm.aemeasurable hB0 hB1).trans ?_)
    have h4 : δ * B = C' + 1 := ENNReal.mul_div_cancel hδ2.ne' hδ'
    refine ENNReal.div_le_of_le_mul ((havg _ (by omega)).trans ?_)
    rw [← hδdef, h4]
    exact le_self_add
  refine le_trans (measure_mono_ae ?_) (measure_eventually_le hA)
  filter_upwards [hcl] with ω hω hnot hfr
  refine hnot ?_
  obtain ⟨χ, hχ, hχA⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ψ, -, M, hM, hlim⟩ := exists_weyl_limit (hgood ω χ hχ fun n => (hχA n).1) (hDinf.regular fun v => S.W v ω)
    (fun χ' M hχ' hM => hω (fun n => χ (χ' n)) M (hχ.comp hχ') hM) (ξ • S.G ω)
  have hlim' : Tendsto (fun n => (S.dTilde ξ (s (φ (χ (ψ n)))) ω).fam) atTop (𝓝 M) := by
    simp only [dTilde_eq]; exact hlim
  have hri := inv_pos.2 hr.1
  have hBr : B ^ r⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hri.le hB1
  have hθr : θ ^ r⁻¹ < 1 := ENNReal.rpow_lt_one hθ1 hri
  obtain ⟨x, hx, hxR⟩ := limit_chain (E := S.metD ξ Dinf ω) (R := fun k => B ^ r⁻¹ * (θ ^ r⁻¹) ^ k)
    (fun n => Cnf12.dTilde_isLocallyRegular S ξ _ ω) hlim' hM
    (fun k => ENNReal.mul_lt_top hBr.lt_top (ENNReal.pow_lt_top (hθr.trans ENNReal.one_lt_top)))
    fun n => exists_points S hr.1 hθ0 ENNReal.ofReal_ne_top (by omega) (hχA (ψ n)).2
  refine ⟨x, fun k _ => hx k, ?_⟩
  calc ∑' k : ℕ, intDist (S.metD ξ Dinf ω) (escF (k + 1)) (x (k + 1)) (x (k + 2))
      ≤ ∑' k : ℕ, B ^ r⁻¹ * (θ ^ r⁻¹) ^ (k + 1) := ENNReal.tsum_le_tsum fun k => hxR (k + 1)
    _ ≤ ∑' k : ℕ, B ^ r⁻¹ * (θ ^ r⁻¹) ^ k := ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hθr.le (Nat.le_succ k))
    _ = B ^ r⁻¹ * (1 - θ ^ r⁻¹)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ∞ := ENNReal.mul_lt_top hBr.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hθr))

end NonposCharge.Proofs
