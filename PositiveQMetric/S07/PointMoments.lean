import PositiveQMetric.S07.BoundedGaps
import PositiveQMetric.S07.Envelopes
import PositiveQMetric.S06.MomentLower
import PositiveQMetric.S03.Quantile
import PositiveQMetric.S03.Summability
import PositiveQMetric.S04.Inputs
import PositiveQMetric.S04.RandomCore

/-!
# Small point moments and their deterministic coefficients

SV-07.7, Lemma 7.2 / (7.4), paper §7, text lines 1548–1563
(PDF p. 29). This module first records the literal Markov bound on the
high reference quantile and the strict decay needed at orders `p,2p,4p`.
The complete point-moment theorem also requires the macroscopic raw
starting core of Lemma 4.5, separately identified in `S07.Inputs`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace PositiveQMetric

/-- The integrated decay exponent in SV-07.7, retaining the Gaussian
variance coefficient `1/2` from (4.13). -/
def pointMomentDecay (ξ Q δ u : ℝ) : ℝ := u * (ξ * Q - δ) - u^2 * ξ^2 / 2

/-- One ratio slack works for every moment order through `4p`. -/
theorem pointMomentDecay_pos {ξ Q δ p u : ℝ}
    (hδ : δ < ξ * Q - 2 * p * ξ^2) (hu : 0 < u) (hu4p : u ≤ 4*p) :
    0 < pointMomentDecay ξ Q δ u := by
  have h := mul_pos hu (sub_pos.mpr hδ)
  have horder := mul_le_mul_of_nonneg_right hu4p (sq_nonneg ξ)
  have hprod := mul_nonneg hu.le (sub_nonneg.mpr horder)
  dsimp [pointMomentDecay]
  nlinarith

/-- All three orders in (7.4) are positive and below one. -/
theorem point_moment_orders {p u : ℝ} (hp : 0 < p) (hp8 : p < 1/8)
    (hu : u = p ∨ u = 2*p ∨ u = 4*p) : 0 < u ∧ u < 1 ∧ u ≤ 4*p := by
  rcases hu with rfl | rfl | rfl <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- The endpoint majorant is summable at every requested moment order. -/
theorem summable_normalized_point_endpoint {ξ Q δ p u b : ℝ}
    (hδ : δ < ξ * Q - 2 * p * ξ^2) (hu : 0 < u) (hu4p : u ≤ 4*p)
    (hb : 0 ≤ b) :
    Summable (fun k : ℕ => (1 + (k : ℝ)) ^ b *
      pow2 (-pointMomentDecay ξ Q δ u * (k : ℝ))) := by
  simpa only [pow2, sub_zero, neg_mul, one_mul] using
    (summable_surface_connection (ξ := 1) (Q := pointMomentDecay ξ Q δ u)
      (a := 0) zero_lt_one (pointMomentDecay_pos hδ hu hu4p) hb)

/-- The high lower quantile is bounded by a fixed multiple of the new
combined envelope. This is the actual reference LFPP distance, and the
cube joinability and positivity come from the existing §3 API. -/
theorem pointQuantile_le_combinedEnvelope
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    {ξ p Q q : ℝ} (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    {C : ℕ → ℝ} (hC : ∀ n, 0 < C n) (n : ℕ) :
    pointQuantile P X ξ q n ≤ ((1-q) ^ (1/p))⁻¹ *
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n := by
  have hfinite : Integrable (fun ω => (pointDistance ξ X n ω)^p) P := by
    simpa only [pointDistance, HigherDimLFPP.lfppDistance_eq_lfppDistOn] using hMoment.1 n
  have hmarkov := s06_momentRoot_ge_lowerQuantile
    (measurable_pointDistance ξ X hX n).aemeasurable
    (Filter.Eventually.of_forall fun ω => (pointDistance_pos hd ξ X n ω).le)
    hp hq0 hq1 (point_quantile_pos hd P X hX ξ q hq0 hq1 n) rfl hfinite
  have hfac : 0 < (1-q) ^ (1/p) := Real.rpow_pos_of_pos (sub_pos.mpr hq1) _
  have hA : (1-q) ^ (1/p) * pointQuantile P X ξ q n ≤
      referencePointMoment P ξ p (fun n x ω => X n ω x) n := by
    simpa only [referencePointMoment, pointDistance,
      HigherDimLFPP.lfppDistance_eq_lfppDistOn] using hmarkov
  have hbound := hA.trans (pointMoment_le_combinedEnvelope hC n)
  have hdiv : pointQuantile P X ξ q n ≤
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => X n ω x)) C n /
        (1-q) ^ (1/p) :=
    (le_div_iff₀ hfac).mpr (by nlinarith [hbound])
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

/-- The mesh radius in the existing §3 vocabulary is exactly `2⁻ᵏ`. -/
theorem rscale_eq_pow2_neg (k : ℕ) : rscale k = pow2 (-(k : ℝ)) := by
  simp only [rscale, pow2, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast, inv_pow]

/-- Dividing a raw fine-edge coefficient by the combined envelope uses
only the deterministic upper ratio, preserving the relative scale `k`.
This local helper is used before integration in SV-07.7–8. -/
theorem normalized_raw_chain_coefficient
    {b B : ℕ → ℝ} {ξ Q δ C K : ℝ}
    (hB : ∀ n, 0 < B n) (hC : 0 ≤ C)
    (hb : ∀ n, b n ≤ C * B n)
    (hratio : ∀ t k : ℕ, B t / B (t+k) ≤ K * pow2 ((1-ξ*Q+δ)*k))
    {n k : ℕ} (hkn : k ≤ n) :
    rscale k * b (n-k) / B n ≤ C*K*pow2 (-(ξ*Q-δ)*k) := by
  have hr := hratio (n-k) k
  rw [Nat.sub_add_cancel hkn] at hr
  have hscaled := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hb (n-k)) (hB n).le) (rscale_pos k).le
  calc
    _ ≤ rscale k * (C * (B (n-k) / B n)) := by
      simpa only [mul_div_assoc, div_mul_eq_mul_div] using hscaled
    _ ≤ rscale k * (C * (K * pow2 ((1-ξ*Q+δ)*k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hC) (rscale_pos k).le
    _ = _ := by
      rw [rscale_eq_pow2_neg]
      have hpow : pow2 (-(k : ℝ)) * pow2 ((1-ξ*Q+δ)*k) =
          pow2 (-(ξ*Q-δ)*k) := by
        rw [← pow2_add]
        congr 1
        ring
      calc
        _ = C*K*(pow2 (-(k : ℝ)) * pow2 ((1-ξ*Q+δ)*k)) := by ring
        _ = _ := by rw [hpow]

/-- The selected-core Cauchy–Schwarz majorant is summable even after
any exponential-in-depth coarse moment loss. This is the precise tail
arithmetic used after the raw core is constructed in Lemma 4.5. -/
theorem summable_exp_linear_sub_quadratic_log (A : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun r : ℕ => Real.exp (A*(r:ℝ) - c*(r:ℝ)^2 / Real.log (r+2))) := by
  exact summable_goodDepth_weight hc

private theorem endpoint_summand_rpow_le {L a rate ξ u s : ℝ}
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hu : 0 < u) (hu1 : u ≤ 1) (k : ℕ) :
    (L * (1+(k:ℝ))^a * pow2 (-rate*k) * Real.exp (ξ*s))^u ≤
      L * (1+(k:ℝ))^a * pow2 (-u*rate*k) * Real.exp (u*ξ*s) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hk1 : (1:ℝ) ≤ 1+(k:ℝ) := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hpoly1 : (1:ℝ) ≤ (1+(k:ℝ))^a := Real.one_le_rpow hk1 ha
  have hLu : L^u ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL hu1
  have hpolyu : ((1+(k:ℝ))^a)^u ≤ (1+(k:ℝ))^a :=
    by simpa using Real.rpow_le_rpow_of_exponent_le hpoly1 hu1
  have hpower : (pow2 (-rate*(k:ℝ)))^u = pow2 (-u*rate*k) := by
    rw [pow2, pow2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [Real.mul_rpow (by (try dsimp [pow2]); positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by (try dsimp [pow2]); positivity) (pow2_pos _).le,
    Real.mul_rpow (by linarith) (by (try dsimp [pow2]); positivity), hpower, ← Real.exp_mul]
  have he : ξ*s*u = u*ξ*s := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hLu hpolyu
      (by positivity) (by positivity)) (pow2_pos _).le) (Real.exp_pos _).le

private theorem endpoint_majorant_identity {L a b C ξ Q δ u : ℝ}
    (k : ℕ) :
    (L * (1+(k:ℝ))^a * pow2 (-u*(ξ*Q-δ)*k)) *
      (C * (1+(k:ℝ))^b * pow2 ((u*ξ)^2*k/2)) =
        L*C*(1+(k:ℝ))^(a+b)*pow2 (-pointMomentDecay ξ Q δ u*k) := by
  have hp : (1+(k:ℝ))^a * (1+(k:ℝ))^b = (1+(k:ℝ))^(a+b) := by
    rw [Real.rpow_add (by (try dsimp [pow2]); positivity)]
  have he : pow2 (-u*(ξ*Q-δ)*k) * pow2 ((u*ξ)^2*k/2) =
      pow2 (-pointMomentDecay ξ Q δ u*k) := by
    rw [← pow2_add]
    congr 1
    dsimp [pointMomentDecay]
    ring
  calc
    _ = L*C*((1+(k:ℝ))^a*(1+(k:ℝ))^b)*
        (pow2 (-u*(ξ*Q-δ)*k)*pow2 ((u*ξ)^2*k/2)) := by ring
    _ = _ := by rw [hp, he]

/-- The literal normalized endpoint-chain expression: sharp fields pay
all levels below the cutoff, and the actual field `Xₙ` pays the final
cutoff segment. This keeps the stationary-convolution residual intact. -/
def s07_endpointBudget {d : ℕ} {Ω : Type*}
    (H X : ℕ → Ω → C(Space d, ℝ)) (ξ rate L A a : ℝ)
    (n : ℕ) (x : Space d) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, L*(1+(k:ℝ))^a*pow2 (-rate*k)*
    Real.exp (ξ*s07_localSup (H k ω) x A a k)) +
    L*(1+(n:ℝ))^a*pow2 (-rate*n)*Real.exp (ξ*s07_localSup (X n ω) x A a n)

/-- Uniform quasi-moments of the two actual endpoint chains in SV-07.7.
This proves the probabilistic endpoint summation from the earlier tilted
local supremum estimate; no point-distance moment is assumed. -/
theorem normalized_endpoint_budget_moment
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H X : ℕ → Ω → C(Space d, ℝ))
    (hLocal : E21LocalSupMomentInput P
      (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    {ξ Q δ p u L A a : ℝ} (hξ : 0 < ξ)
    (hδ : δ < ξ*Q-2*p*ξ^2) (hu : 0 < u) (hu1 : u ≤ 1) (hu4p : u ≤ 4*p)
    (hL : 1 ≤ L) (hA : 0 < A) (ha : 0 ≤ a)
    {V : Set (Space d)} (hV : Bornology.IsBounded V) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ x ∈ V,
      Integrable (fun ω => (s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω)^u) P ∧
      (∫ ω, (s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω)^u ∂P) ≤ B := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨C,b,hC,hb,hlocal⟩ := hLocal (u*ξ) (mul_pos hu hξ) A hA a ha V hV
  let w : ℕ → ℝ := fun k => (1+(k:ℝ))^(a+b)*pow2 (-pointMomentDecay ξ Q δ u*k)
  have hw0 : ∀ k, 0 ≤ w k := fun k => by dsimp [w, pow2]; positivity
  have hws : Summable w := summable_normalized_point_endpoint hδ hu hu4p (by linarith)
  have hsumpos : 0 < ∑' k, w k := by
    have h0 := hws.le_tsum 0 (fun k _ => hw0 k)
    have hwzero : w 0 = 1 := by simp [w]
    rw [hwzero] at h0
    linarith
  refine ⟨2*L*C*(∑' k,w k), by positivity, ?_⟩
  intro n x hx
  let Z : ℕ → Ω → ℝ := fun k ω =>
    L*(1+(k:ℝ))^a*pow2 (-u*(ξ*Q-δ)*k)*
      Real.exp (u*ξ*s07_localSup (H k ω) x A a k)
  let Zt : Ω → ℝ := fun ω =>
    L*(1+(n:ℝ))^a*pow2 (-u*(ξ*Q-δ)*n)*
      Real.exp (u*ξ*s07_localSup (X n ω) x A a n)
  have hlocals (k : ℕ) :
      (Integrable (fun ω => Real.exp (u*ξ*s07_localSup (H k ω) x A a k)) P ∧
        (∫ ω, Real.exp (u*ξ*s07_localSup (H k ω) x A a k) ∂P) ≤
          C*(1+(k:ℝ))^b*pow2 ((u*ξ)^2*k/2)) ∧
      (Integrable (fun ω => Real.exp (u*ξ*s07_localSup (X k ω) x A a k)) P ∧
        (∫ ω, Real.exp (u*ξ*s07_localSup (X k ω) x A a k) ∂P) ≤
          C*(1+(k:ℝ))^b*pow2 ((u*ξ)^2*k/2)) := by
    dsimp only [s07_localSup]
    rw [rscale_eq_pow2_neg]
    dsimp only [pow2]
    exact hlocal k x hx
  have hZi : ∀ k, Integrable (Z k) P := fun k => (hlocals k).1.1.const_mul _
  have hZti : Integrable Zt P := (hlocals n).2.1.const_mul _
  have hZb : ∀ k, (∫ ω,Z k ω ∂P) ≤ L*C*w k := by
    intro k
    rw [show (fun ω => Z k ω) = fun ω =>
      (L*(1+(k:ℝ))^a*pow2 (-u*(ξ*Q-δ)*k))*
        Real.exp (u*ξ*s07_localSup (H k ω) x A a k) from rfl, integral_const_mul]
    calc
      _ ≤ (L*(1+(k:ℝ))^a*pow2 (-u*(ξ*Q-δ)*k))*
          (C*(1+(k:ℝ))^b*pow2 ((u*ξ)^2*k/2)) :=
        mul_le_mul_of_nonneg_left (hlocals k).1.2 (by (try dsimp [pow2]); positivity)
      _ = _ := by simpa only [w, mul_assoc] using
        (endpoint_majorant_identity (L:=L) (a:=a) (b:=b) (C:=C) (ξ:=ξ) (Q:=Q) (δ:=δ) (u:=u) k)
  have hZtb : (∫ ω,Zt ω ∂P) ≤ L*C*w n := by
    rw [show Zt = fun ω =>
      (L*(1+(n:ℝ))^a*pow2 (-u*(ξ*Q-δ)*n))*
        Real.exp (u*ξ*s07_localSup (X n ω) x A a n) from rfl, integral_const_mul]
    calc
      _ ≤ (L*(1+(n:ℝ))^a*pow2 (-u*(ξ*Q-δ)*n))*
          (C*(1+(n:ℝ))^b*pow2 ((u*ξ)^2*n/2)) :=
        mul_le_mul_of_nonneg_left (hlocals n).2.2 (by (try dsimp [pow2]); positivity)
      _ = _ := by simpa only [w, mul_assoc] using
        (endpoint_majorant_identity (L:=L) (a:=a) (b:=b) (C:=C) (ξ:=ξ) (Q:=Q) (δ:=δ) (u:=u) n)
  have hbudget (ω : Ω) : (s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω)^u ≤
      (∑ k ∈ Finset.range n, Z k ω) + Zt ω := by
    dsimp [s07_endpointBudget]
    apply (Real.rpow_add_le_add_rpow (by (try dsimp [pow2]); positivity) (by (try dsimp [pow2]); positivity) hu.le hu1).trans
    apply add_le_add
    · refine (s07_real_finsetSum_rpow_le _ (fun k _ => by (try dsimp [pow2]); positivity) hu hu1).trans ?_
      exact Finset.sum_le_sum fun k hk => endpoint_summand_rpow_le hL ha hu hu1 k
    · exact endpoint_summand_rpow_le hL ha hu hu1 n
  have hbudget0 : ∀ ω, 0 ≤ s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω :=
    fun ω => by dsimp [s07_endpointBudget, pow2]; positivity
  have hbudgetM : AEStronglyMeasurable
      (fun ω => (s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω)^u) P := by
    have hExpM (k : ℕ) := (hlocals k).1.1.aestronglyMeasurable
    have hExpMt := (hlocals n).2.1.aestronglyMeasurable
    have hrexp (s : ℝ) : Real.exp (ξ*s) = (Real.exp (u*ξ*s))^(1/u) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    have hm (k : ℕ) : AEStronglyMeasurable
        (fun ω => Real.exp (ξ*s07_localSup (H k ω) x A a k)) P := by
      simpa only [hrexp] using ((hExpM k).aemeasurable.pow_const (1/u)).aestronglyMeasurable
    have hmt : AEStronglyMeasurable
        (fun ω => Real.exp (ξ*s07_localSup (X n ω) x A a n)) P := by
      simpa only [hrexp] using (hExpMt.aemeasurable.pow_const (1/u)).aestronglyMeasurable
    exact (((Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hm k).const_mul _).add
      (hmt.const_mul _)).aemeasurable.pow_const u).aestronglyMeasurable
  have hmajorantI : Integrable (fun ω => (∑ k ∈ Finset.range n,Z k ω)+Zt ω) P :=
    (integrable_finsetSum _ fun k _ => hZi k).add hZti
  have hbudgetI : Integrable
      (fun ω => (s07_endpointBudget H X ξ (ξ*Q-δ) L A a n x ω)^u) P :=
    hmajorantI.mono' hbudgetM (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hbudget0 ω) _)]
      exact hbudget ω)
  refine ⟨hbudgetI, ?_⟩
  calc
    _ ≤ ∫ ω,(∑ k ∈ Finset.range n,Z k ω)+Zt ω ∂P :=
      integral_mono hbudgetI hmajorantI hbudget
    _ = (∑ k ∈ Finset.range n, ∫ ω,Z k ω ∂P) + ∫ ω,Zt ω ∂P := by
      rw [integral_add (integrable_finsetSum _ fun k _ => hZi k) hZti,
        integral_finsetSum _ fun k _ => hZi k]
    _ ≤ (∑ k ∈ Finset.range n,L*C*w k)+L*C*w n :=
      add_le_add (Finset.sum_le_sum fun k _ => hZb k) hZtb
    _ ≤ 2*L*C*(∑' k,w k) := by
      rw [← Finset.mul_sum]
      have hs := hws.sum_le_tsum (Finset.range n) (fun k _ => hw0 k)
      have hn := hws.le_tsum n (fun k _ => hw0 k)
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ L*C by positivity),
        mul_le_mul_of_nonneg_left hn (show 0 ≤ L*C by positivity)]

/-- A first-depth tail above a fixed initial depth yields an all-index
Gaussian-in-depth bound on each selection event, with fixed constants.
This is the adapter needed by the proved §4 selected-core integrator. -/
theorem depth_mass_bound_of_tail {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (j0 : ℕ) :
    ∃ D b : ℝ, 0 < D ∧ 0 < b ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (T : Ω → ℕ),
        (∀ r : ℕ, j0 ≤ r → P.real {ω | r < T ω} ≤
          C*Real.exp (-c*(r:ℝ)^2/Real.log (r+2))) →
        ∀ r : ℕ, P {ω | T ω=r} ≤ ENNReal.ofReal
          (D*Real.exp (-b*(r:ℝ)^2/Real.log (r+2))) := by
  let R : ℕ := j0+2
  let b : ℝ := c/4
  let D : ℝ := max C (Real.exp (b*(R:ℝ)^2/Real.log 2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨D,b,lt_of_lt_of_le hC (le_max_left _ _),hb,?_⟩
  intro Ω _ P _ T htail r
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hlogr : 0 < Real.log ((r:ℝ)+2) := Real.log_pos (by linarith)
  have hlog2r : Real.log 2 ≤ Real.log ((r:ℝ)+2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hreal : P.real {ω | T ω=r} ≤ D*Real.exp (-b*(r:ℝ)^2/Real.log (r+2)) := by
    by_cases hrR : r < R
    · have hrR' : (r:ℝ) ≤ R := by exact_mod_cast hrR.le
      have hfrac : b*(r:ℝ)^2/Real.log (r+2) ≤ b*(R:ℝ)^2/Real.log 2 := by
        calc
          _ ≤ b*(r:ℝ)^2/Real.log 2 :=
            div_le_div_of_nonneg_left (by (try dsimp [pow2]); positivity) hlog2 hlog2r
          _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by nlinarith : (r:ℝ)^2 ≤ (R:ℝ)^2) hb.le) hlog2.le
      have hone : 1 ≤ Real.exp (b*(R:ℝ)^2/Real.log 2)*
          Real.exp (-b*(r:ℝ)^2/Real.log (r+2)) := by
        rw [← Real.exp_add]
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ) ≤
          b*(R:ℝ)^2/Real.log 2 + -b*(r:ℝ)^2/Real.log (r+2) by
            convert sub_nonneg.mpr hfrac using 1 <;> ring)
      exact (measureReal_le_one).trans (hone.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    · have hr2 : 2 ≤ r := by dsimp [R] at hrR; omega
      have hr2' : (2:ℝ) ≤ r := by exact_mod_cast hr2
      have hrt : j0 ≤ r-1 := by dsimp [R] at hrR; omega
      have hselect : P.real {ω | T ω=r} ≤ P.real {ω | r-1<T ω} :=
        measureReal_mono (fun ω hω => by dsimp at hω ⊢; omega)
      have ht := htail (r-1) hrt
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at ht
      have hlogold : 0 < Real.log ((r:ℝ)-1+2) := Real.log_pos (by linarith)
      have hlogcompare : Real.log ((r:ℝ)-1+2) ≤ Real.log ((r:ℝ)+2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hnum : b*(r:ℝ)^2 ≤ c*((r:ℝ)-1)^2 := by
        dsimp [b]
        nlinarith [mul_nonneg hc.le (sq_nonneg ((r:ℝ)-2))]
      have hfrac : b*(r:ℝ)^2/Real.log (r+2) ≤ c*((r:ℝ)-1)^2/Real.log ((r:ℝ)-1+2) := by
        calc
          _ ≤ c*((r:ℝ)-1)^2/Real.log (r+2) :=
            div_le_div_of_nonneg_right hnum hlogr.le
          _ ≤ _ := div_le_div_of_nonneg_left (by (try dsimp [pow2]); positivity) hlogold hlogcompare
      have hExp : Real.exp (-c*((r:ℝ)-1)^2/Real.log ((r:ℝ)-1+2)) ≤
          Real.exp (-b*(r:ℝ)^2/Real.log (r+2)) := by
        apply Real.exp_le_exp.mpr
        simpa only [neg_mul, neg_div] using neg_le_neg hfrac
      exact hselect.trans (ht.trans (mul_le_mul (le_max_left _ _) hExp
        (Real.exp_pos _).le (by dsimp [D]; positivity)))
  calc
    _ = ENNReal.ofReal (P.real {ω | T ω=r}) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- Real-valued specialization of the proved §4 selected-core
integrator. Only the depth-tail conversion is new; the Cauchy–Schwarz
sum itself is reused verbatim. -/
theorem selected_depth_uniform_moment {C c A u : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hu : 0 < u) (j0 : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ)
      (T : Ω → ℕ) (Z : ℕ → Ω → ℝ),
      Measurable T → (∀ ω, T ω ≤ N) → (∀ r, Measurable (Z r)) →
      (∀ r ω, 0 ≤ Z r ω) →
      (∀ r, Integrable (fun ω => (Z r ω)^(2*u)) P) →
      (∀ r, (∫ ω,(Z r ω)^(2*u) ∂P) ≤ Real.exp (A*((r:ℝ)+1))) →
      (∀ r, j0 ≤ r → P.real {ω | r<T ω} ≤
        C*Real.exp (-c*(r:ℝ)^2/Real.log (r+2))) →
      Integrable (fun ω => (Z (T ω) ω)^u) P ∧
        (∫ ω,(Z (T ω) ω)^u ∂P) ≤ B := by
  obtain ⟨D,b,hD,hb,hmass⟩ := depth_mass_bound_of_tail hC hc j0
  obtain ⟨B,hB,hbound⟩ := exists_selected_core_moment_bound (A:=A) hD.le hb
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ N T Z hT hTN hZm hZ0 hZi hZb htail
  let Ze : ℕ → Ω → ℝ≥0∞ := fun r ω => ENNReal.ofReal (Z r ω)
  have hZe : ∀ r, AEMeasurable (Ze r) P := fun r => (hZm r).ennreal_ofReal.aemeasurable
  have hZeBound : ∀ r, (∫⁻ ω,(Ze r ω)^(2*u) ∂P) ≤
      ENNReal.ofReal (Real.exp (A*((r:ℝ)+1))) := by
    intro r
    calc
      _ = ∫⁻ ω,ENNReal.ofReal ((Z r ω)^(2*u)) ∂P := by
        apply lintegral_congr
        intro ω
        exact ENNReal.ofReal_rpow_of_nonneg (hZ0 r ω) (show 0 ≤ 2*u by positivity)
      _ = ENNReal.ofReal (∫ ω,(Z r ω)^(2*u) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hZi r)
          (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hZ0 r ω) _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hZb r)
  have hENN := hbound P hT hZe u (hmass P T htail) hZeBound
  have hpow : (fun ω => (Ze (T ω) ω)^u) =
      fun ω => ENNReal.ofReal ((Z (T ω) ω)^u) := by
    funext ω
    exact ENNReal.ofReal_rpow_of_nonneg (hZ0 (T ω) ω) hu.le
  rw [hpow] at hENN
  have hselected0 : ∀ᵐ ω ∂P, 0 ≤ (Z (T ω) ω)^u :=
    Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hZ0 (T ω) ω) _
  have hdecomp : (fun ω => (Z (T ω) ω)^u) = fun ω =>
      ∑ r ∈ Finset.range (N+1), {ω | T ω=r}.indicator (fun ω => (Z r ω)^u) ω := by
    funext ω
    symm
    rw [Finset.sum_eq_single (T ω)]
    · simp
    · intro r hr hrT
      simp [Ne.symm hrT]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by have := hTN ω; omega)))
  have hselectedM : Measurable (fun ω => (Z (T ω) ω)^u) := by
    rw [hdecomp]
    exact Finset.measurable_fun_sum _ fun r _ =>
      ((hZm r).pow_const u).indicator (measurableSet_eq_fun hT measurable_const)
  have hselectedI : Integrable (fun ω => (Z (T ω) ω)^u) P :=
    ⟨hselectedM.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hselected0).mpr (hENN.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hselectedI,?_⟩
  have hOrd : ENNReal.ofReal (∫ ω,(Z (T ω) ω)^u ∂P) ≤ ENNReal.ofReal B := by
    rwa [ofReal_integral_eq_lintegral_ofReal hselectedI hselected0]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hOrd
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hselected0),
    ENNReal.toReal_ofReal hB.le] using hreal

/-- The terminal straight piece has the same normalized dyadic
coefficient as a fine edge, with `1/B₀` retained explicitly. -/
theorem normalized_terminal_chain_coefficient {B : ℕ → ℝ} {ξ Q δ K : ℝ}
    (hB : ∀ n, 0 < B n)
    (hratio : ∀ t k : ℕ, B t/B (t+k) ≤ K*pow2 ((1-ξ*Q+δ)*k)) (n : ℕ) :
    rscale n/B n ≤ (K/B 0)*pow2 (-(ξ*Q-δ)*n) := by
  have hr := hratio 0 n
  rw [Nat.zero_add] at hr
  calc
    _ = (rscale n/B 0)*(B 0/B n) := by field_simp [(hB 0).ne', (hB n).ne']
    _ ≤ (rscale n/B 0)*(K*pow2 ((1-ξ*Q+δ)*n)) :=
      mul_le_mul_of_nonneg_left hr (div_nonneg (rscale_pos n).le (hB 0).le)
    _ = _ := by
      rw [rscale_eq_pow2_neg]
      have hp : pow2 (-(n:ℝ))*pow2 ((1-ξ*Q+δ)*n) = pow2 (-(ξ*Q-δ)*n) := by
        rw [← pow2_add]
        congr 1
        ring
      calc
        _ = (K/B 0)*(pow2 (-(n:ℝ))*pow2 ((1-ξ*Q+δ)*n)) := by ring
        _ = _ := by rw [hp]

/-- Coarse core coefficients lose no extra exponential factor when
`ξQ-δ>0`; this is used before the selected-depth moment bound. -/
theorem pow2_negative_rate_le_one {rate : ℝ} (hrate : 0 ≤ rate) (n : ℕ) :
    pow2 (-rate*(n:ℝ)) ≤ 1 := by
  simpa using pow2_mono (neg_nonpos.mpr (mul_nonneg hrate (Nat.cast_nonneg n)))

/-- The selected scalar budget used in SV-07.7. Up to the cutoff it
is the macroscopic starting core; above the cutoff it is the prescribed
polygon fallback. The cutoff branch uses `Xₙ` literally. -/
def s07_selectedCoreBudget {d : ℕ} {Ω : Type*}
    (H X : ℕ → Ω → C(Space d, ℝ)) (ξ C L Lf R Rf : ℝ)
    (n r : ℕ) (ω : Ω) : ℝ :=
  if r ≤ n then L*Real.exp (C*(r:ℝ))*Real.exp
    (ξ*s07_globalSup (if r<n then H r ω else X r ω) R)
  else Lf*Real.exp (Real.log 2*(n:ℝ))*Real.exp (ξ*s07_globalSup (X n ω) Rf)

end PositiveQMetric

#print axioms PositiveQMetric.normalized_endpoint_budget_moment
#print axioms PositiveQMetric.selected_depth_uniform_moment
#print axioms PositiveQMetric.depth_mass_bound_of_tail
