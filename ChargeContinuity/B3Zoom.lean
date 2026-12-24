import ChargeContinuity.B3Det
import AllChargeCovariance.GluScale

/-!
# `StB3`, part 3: the site `(k,i)` in the coordinates `z + 2^{-k}·`, `z` its centre

`openSite_zoom`: for `S' = Noi.zoom S (sctr k i) 2^{-k}`, almost surely `(k,i)` is open for `S` if and only if `(0,0)` is open for `S'`.
* `ae_chaosK_zoom_level`: the chaos at the depth `k + l` is, up to a constant factor, the image of the chaos of `S'` at the depth `l`; so the normalized measures are images of each other (`smeas_zoom`).
* `ae_ecost_zoom`: the costs are the same, by the clause `similarity`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist affMet)
open NonposCharge.Proofs (affE affMet_intDist)
open HigherDimLFPP.DGZ (latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B3
open Skel

variable {d : ℕ}

/-- `x ↦ z + r x` -/
def aff (z : Space d) {r : ℝ} (hr : 0 < r) : Space d ≃ₜ Space d := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z)

theorem aff_apply (z : Space d) {r : ℝ} (hr : 0 < r) (x : Space d) : aff z hr x = z + r • x := rfl

theorem aff_mem_closedBall (z : Space d) {r : ℝ} (hr : 0 < r) (x y : Space d) (s : ℝ) : aff z hr x ∈ Metric.closedBall (aff z hr y) (r * s) ↔ x ∈ Metric.closedBall y s := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, aff_apply, aff_apply, dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le, mul_le_mul_iff_right₀ hr]

theorem msh_add (k l : ℕ) : msh (k + l) = msh k * msh l := pow_add _ _ _

theorem msh_eq_rpow (k : ℕ) : msh k = (2 : ℝ) ^ (-(k : ℝ)) := A2.half_pow k

theorem sctr_zero (k : ℕ) : sctr k (0 : Zd d) = 0 := HigherDimLFPP.DGZ.latPt_zero _

variable [NeZero d]

/-- the other ends of the edges in the coordinates of the site -/
theorem sctr_nb (k : ℕ) (i : Zd d) (e : Dir d) : ∃ l : ℕ, (nb k i e).1 = k + l ∧ (nb 0 (0 : Zd d) e).1 = l ∧ sctr (k + l) (nb k i e).2 = aff (sctr k i) (msh_pos k) (sctr l (nb 0 0 e).2) := by
  rcases e with _ | j
  · refine ⟨1, rfl, rfl, ?_⟩
    ext a
    change 8 * msh (k + 1) * (((2 : ℤ) • i + e1 : Zd d) a : ℝ) = 8 * msh k * (i a : ℝ) + msh k * (8 * msh 1 * (((2 : ℤ) • (0 : Zd d) + e1 : Zd d) a : ℝ))
    rw [msh_add, smul_zero, zero_add, Pi.add_apply, Pi.smul_apply]
    have : msh 1 = 1 / 2 := by norm_num [msh]
    push_cast; rw [this]; simp only [smul_eq_mul]; push_cast; ring
  · refine ⟨0, rfl, rfl, ?_⟩
    ext a
    change 8 * msh (k + 0) * ((i + j.1 : Zd d) a : ℝ) = 8 * msh k * (i a : ℝ) + msh k * (8 * msh 0 * ((0 + j.1 : Zd d) a : ℝ))
    rw [add_zero, zero_add, Pi.add_apply, msh_zero]; push_cast; ring

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The chaos -/

/-- **The chaos at the depth `k + l`** is a multiple of the image of the chaos of the zoomed noise at the depth `l`. -/
theorem ae_chaosK_zoom_level (S : Setup K P) (β : ℝ) (k l : ℕ) (z : Space d) :
    ∀ᵐ ω ∂P, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ chaosK S β (k + l) ω = c • (chaosK (Noi.zoom S z (msh_pos k)) β l ω).map (aff z (msh_pos k)) := by
  set S₁ := Noi.zoom S z (msh_pos k)
  obtain ⟨S₂, -, h2⟩ := CanHi.exists_zoom S₁ (l : ℝ) 0
  have hlev : Noi.lev (msh k) = k := A2.lev_half_pow k
  have e : (2 : ℝ) ^ (-((k + l : ℕ) : ℝ)) = msh k * (2 : ℝ) ^ (-(l : ℝ)) := by rw [← msh_eq_rpow, ← msh_eq_rpow, msh_add]
  have h1 : ∀ᵐ ω ∂P, ∀ (n : ℕ) (v : Space d), S.H ((k + l : ℕ) : ℝ) ((k + l : ℕ) + n) (z + (2 : ℝ) ^ (-((k + l : ℕ) : ℝ)) • v) ω = S₂.H 0 n v ω := by
    filter_upwards [h2] with ω h n v
    rw [← h n v]
    change _ = S.H (l + Noi.lev (msh k)) (l + n + Noi.lev (msh k)) (z + msh k • (0 + (2 : ℝ) ^ (-(l : ℝ)) • v)) ω
    rw [hlev, zero_add, smul_smul, e]; congr 1 <;> push_cast <;> ring
  filter_upwards [CanHi.ae_chaosK_zoom S S₂ β _ z h1, CanHi.ae_chaosK_zoom S₁ S₂ β _ 0 h2] with ω a1 a2
  have p1 : (0 : ℝ) < ((2 : ℝ) ^ (-((k + l : ℕ) : ℝ))) ^ d := by positivity
  have p2 : (0 : ℝ) < ((2 : ℝ) ^ (-(l : ℝ))) ^ d := by positivity
  set c1 := ENNReal.ofReal (((2 : ℝ) ^ (-((k + l : ℕ) : ℝ))) ^ d)
  set c2 := ENNReal.ofReal (((2 : ℝ) ^ (-(l : ℝ))) ^ d)
  have q1 : c1 ≠ 0 := (ENNReal.ofReal_pos.2 p1).ne'
  have q2 : c2 ≠ 0 := (ENNReal.ofReal_pos.2 p2).ne'
  have r1 : c1 ≠ ∞ := ENNReal.ofReal_ne_top
  have r2 : c2 ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨c1 * c2⁻¹, mul_ne_zero q1 (ENNReal.inv_ne_zero.2 r2), ENNReal.mul_ne_top r1 (ENNReal.inv_ne_top.2 q2), ?_⟩
  change CanHi.chaosK S β ((k + l : ℕ) : ℝ) ω = _ • (CanHi.chaosK S₁ β (l : ℝ) ω).map _
  have hm : Measurable fun v : Space d => (0 : Space d) + (2 : ℝ) ^ (-(l : ℝ)) • v := by fun_prop
  rw [a1, a2, Measure.map_smul, smul_smul, mul_assoc, ENNReal.inv_mul_cancel q2 r2, mul_one, Measure.map_map (aff z (msh_pos k)).continuous.measurable hm]
  congr 2; funext v
  change _ = z + msh k • (0 + (2 : ℝ) ^ (-(l : ℝ)) • v)
  rw [zero_add, smul_smul, e]
  exact (aff z (msh_pos k)).continuous.measurable.aemeasurable

omit [NeZero d] in
/-- normalized restrictions of an image -/
theorem cond_smul_map {μ : Measure (Space d)} {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (T : Space d ≃ₜ Space d) {A B : Set (Space d)} (hA : MeasurableSet A) (h : T ⁻¹' A = B) :
    (c • μ.map T)[|A] = (μ[|B]).map T := by
  have hT : Measurable T := T.continuous.measurable
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.smul_apply, Measure.map_apply hT hA, h, Measure.restrict_smul, Measure.restrict_map hT hA, h, Measure.map_smul, smul_smul, smul_eq_mul]
  · congr 1
    rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hc hc', one_mul]
  · exact hT.aemeasurable

theorem smeas_zoom (S : Setup K P) (β : ℝ) (k l : ℕ) (z : Space d) : ∀ᵐ ω ∂P, ∀ i' j : Zd d, sctr (k + l) i' = aff z (msh_pos k) (sctr l j) →
    smeas S β (k + l) i' ω = (smeas (Noi.zoom S z (msh_pos k)) β l j ω).map (aff z (msh_pos k)) := by
  filter_upwards [ae_chaosK_zoom_level S β k l z] with ω ⟨c, h1, h2, h3⟩ i' j hij
  rw [smeas, h3]
  refine cond_smul_map h1 h2 _ Metric.isClosed_closedBall.measurableSet ?_
  ext x
  rw [mem_preimage, sball, sball, hij, msh_add, mul_div_assoc]
  exact aff_mem_closedBall z (msh_pos k) x _ _

/-! ### The costs -/

theorem ae_ecost_zoom {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {T : Set ℝ} (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (k : ℕ) (i : Zd d) (L : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ T, ∀ x y : Space d, ecost S χ D L t k i (aff (sctr k i) (msh_pos k) x) (aff (sctr k i) (msh_pos k) y) ω = ecost (Noi.zoom S (sctr k i) (msh_pos k)) χ D L t 0 0 x y ω := by
  have := S.isProbabilityMeasure
  have hr := msh_pos k
  set z := sctr k i with hz
  refine (ae_ball_iff hT).2 fun t ht => ?_
  filter_upwards [(hD t (hT0 t ht)).similarity P (Xk S k) (A2.isAdmissible_Xk S k) z (msh k) hr (LinearIsometryEquiv.refl ℝ _)] with ω h x y
  have e0 : similarO hr (LinearIsometryEquiv.refl ℝ (Space d)) z (Xk S k ω) = Xk (Noi.zoom S z hr) 0 ω := by
    rw [A2.similarO_refl, Skel.Xk_zero, Can.similar_eq (NeZero.pos d), Skel.Xk_eq]; rfl
  have hp : 0 < msh k ^ χ t := Real.rpow_pos_of_pos hr _
  have e1 : affMet 1 ⟨msh k, hr⟩ z (D t (Xk S k ω)).toExtMetric = (D t (Xk (Noi.zoom S z hr) 0 ω)).toExtMetric.scale _ hp := ExtMetric.ext fun p => by
    rw [← e0]
    refine Eq.trans ?_ (h p.1 p.2)
    change ENNReal.ofReal ((1 : NonposCharge.PosReal) : ℝ) * _ = _
    rw [Positive.val_one, ENNReal.ofReal_one, one_mul]; rfl
  have e2 := congrArg (fun E => intDist E (Metric.closedBall (sctr 0 0) (L * msh 0)) x y) e1
  simp only [affMet_intDist, Positive.val_one, ENNReal.ofReal_one, one_mul] at e2
  have e3 : intDist ((D t (Xk (Noi.zoom S z hr) 0 ω)).toExtMetric.scale _ hp) (Metric.closedBall (sctr 0 0) (L * msh 0)) x y = _ := AllChargeCovariance.Glu.intDist_scale _ hp _ x y
  rw [e3] at e2
  have e4 : affE ⟨msh k, hr⟩ z '' Metric.closedBall (sctr 0 0) (L * msh 0) = Metric.closedBall z (L * msh k) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := (aff_mem_closedBall z hr x _ _).2 hx
      rw [sctr_zero, aff_apply _ _ 0, smul_zero, add_zero, msh_zero, mul_one, mul_comm] at h1
      exact h1
    · intro hy
      obtain ⟨x, rfl⟩ := (aff z hr).surjective y
      refine ⟨x, (aff_mem_closedBall z hr x _ _).1 ?_, rfl⟩
      rwa [sctr_zero, aff_apply _ _ 0, smul_zero, add_zero, msh_zero, mul_one, mul_comm]
  rw [e4] at e2
  unfold ecost
  rw [Nat.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  change _ * intDist _ _ (affE ⟨msh k, hr⟩ z x) (affE ⟨msh k, hr⟩ z y) = _
  rw [← hz, e2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have e5 : (2 : ℝ) ^ (k * χ t) * msh k ^ χ t = 1 := by
    rw [msh_eq_rpow, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, neg_mul, add_neg_cancel, Real.rpow_zero]
  rw [e5, ENNReal.ofReal_one, one_mul]; rfl

/-! ### Open sites -/

theorem openSite_zoom {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (β : ℝ) {T : Set ℝ} (hT : T.Countable) (hT0 : ∀ t ∈ T, 0 < t) (R : ℝ) (k : ℕ) (i : Zd d) :
    ∀ᵐ ω ∂P, OpenSite S χ D β T R k i ω ↔ OpenSite (Noi.zoom S (sctr k i) (msh_pos k)) χ D β T R 0 0 ω := by
  filter_upwards [ae_ecost_zoom hD S hT hT0 k i (L0 d), ae_all_iff.2 fun l => smeas_zoom S β k l (sctr k i)] with ω hc hm
  set Θ := aff (sctr k i) (msh_pos k) with hΘ
  set S' := Noi.zoom S (sctr k i) (msh_pos k)
  have h00 : sctr k i = Θ (sctr 0 0) := by rw [sctr_zero, hΘ, aff_apply, smul_zero, add_zero]
  have m0 : smeas S β k i ω = (smeas S' β 0 0 ω).map Θ := hm 0 i 0 h00
  have mE : ∀ e : Dir d, smeas S β (nb k i e).1 (nb k i e).2 ω = (smeas S' β (nb 0 0 e).1 (nb 0 0 e).2 ω).map Θ := fun e => by
    obtain ⟨l, h1, h2, h3⟩ := sctr_nb k i e
    rw [h1, h2]; exact hm l _ _ h3
  have hd : ∀ x y, (Θ x, Θ y) ∈ dear S χ D T R k i ω ↔ (x, y) ∈ dear S' χ D T R 0 0 ω := fun x y => exists_congr fun t => and_congr_right fun ht => by rw [hc t ht x y]
  have hb : ∀ x, Θ x ∈ sball k i ↔ x ∈ sball 0 (0 : Zd d) := fun x => by
    have h1 := aff_mem_closedBall (sctr k i) (msh_pos k) x (sctr 0 0) (msh 0 / 32)
    rw [← hΘ, ← h00, msh_zero, mul_one_div] at h1
    rw [sball, sball, msh_zero]; exact h1
  have map_apply : ∀ (μ : Measure (Space d)) (A : Set (Space d)), μ.map Θ A = μ (Θ ⁻¹' A) := fun μ A => Θ.toMeasurableEquiv.map_apply A
  have hg : ∀ x, GoodPt S χ D β T R k i ω (Θ x) ↔ GoodPt S' χ D β T R 0 0 ω x := fun x => by
    refine and_congr (hb x) ?_
    rw [forall_edge_iff (p := fun k' i' => smeas S β k' i' ω {z' | (Θ x, z') ∈ dear S χ D T R k i ω} ≤ 1 / 10), forall_edge_iff (p := fun k' i' => smeas S' β k' i' ω {z' | (x, z') ∈ dear S' χ D T R 0 0 ω} ≤ 1 / 10)]
    refine forall_congr' fun e => ?_
    rw [mE, map_apply]
    have : Θ ⁻¹' {z' | (Θ x, z') ∈ dear S χ D T R k i ω} = {z' | (x, z') ∈ dear S' χ D T R 0 0 ω} := ext fun y => hd x y
    rw [this]
  have hP : ∀ μ : Measure (Space d), IsProbabilityMeasure (μ.map Θ) ↔ IsProbabilityMeasure μ := fun μ => Measure.isProbabilityMeasure_map_iff Θ.continuous.measurable.aemeasurable
  refine and_congr (by rw [m0, hP]) (and_congr ?_ ?_)
  · rw [forall_edge_iff (p := fun k' i' => IsProbabilityMeasure (smeas S β k' i' ω)), forall_edge_iff (p := fun k' i' => IsProbabilityMeasure (smeas S' β k' i' ω))]
    exact forall_congr' fun e => by rw [mE, hP]
  · rw [m0, map_apply]
    have : Θ ⁻¹' {z | ¬ GoodPt S χ D β T R k i ω z} = {z | ¬ GoodPt S' χ D β T R 0 0 ω z} := ext fun x => not_congr (hg x)
    rw [this]

end ChargeContinuity.B3
