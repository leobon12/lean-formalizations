import NonposCharge.Proofs.S14SysB
import NonposCharge.Proofs.S09StaA
import NonposCharge.Proofs.S09ApxTail
import NonposCharge.Proofs.S09ApxLow

/-!
# Proposition 14.4 (`prop:axsystem`), fifth part: the lower bound in (S6) for `D̄`

* `lower_det`: at one outcome, the lower bound `u_ℓ ≤ D̂^{0,b}` follows from the oscillation bound in (9.6) and from the escape bounds for the scaled metrics at the vertices of `2^{-b-ℓ}ℤ^d`.
* `tail_noise`: these escape bounds hold for all `ℓ ≥ J` outside an event of probability at most `C 2^{-K'J}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sys14
open S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ}

/-- `inf {D(x,y) : x ∈ C_3, |x-y|_∞ ≥ 1/4}` -/
def esc (D : ExtMetric (Space d)) : ℝ≥0∞ := ⨅ x ∈ cbox (0 : Space d) 3, ⨅ y ∈ (obox x (1 / 4))ᶜ, D (x, y)

/-- The escape bounds at level `ℓ` of the label `(0,b)`. -/
def EscAt (ξ χ : ℝ) (f : ℕ → C(Space d, ℝ)) (D : ExtMetric (Space d)) (b l : ℕ) : Prop :=
  ∀ n ∈ boxF (0 : Zd d) (17 * 2 ^ l), ENNReal.ofReal (Real.exp (-(Real.log 2 / 100 * l))) ≤
    esc (zoomMet ξ (twoPow (χ * ((b + l : ℕ) : ℝ))) (f (b + l)) (latPt ((2 : ℝ) ^ (-((b + l : ℕ) : ℝ))) n) (b + l) D)

/-- The nearest vertex to a point of `C_{16·2^{-b}}` is in the box. -/
theorem mem_box_of_near {b l : ℕ} {x : Space d} (hx : x ∈ cbox (0 : Space d) 16) {n : Zd d}
    (hn : (2 : ℝ) ^ (-(b : ℝ)) • x ∈ cbox (latPt ((2 : ℝ) ^ (-((b + l : ℕ) : ℝ))) n) ((2 : ℝ) ^ (-((b + l : ℕ) : ℝ)) / 2)) : n ∈ boxF (0 : Zd d) (17 * 2 ^ l) := by
  refine mem_boxF.2 fun i => ?_
  have h1 := abs_le.1 (hn i)
  have h2 := abs_le.1 (hx i)
  rw [PiLp.zero_apply, sub_zero] at h2
  rw [PiLp.smul_apply, smul_eq_mul, HigherDimLFPP.DGZ.latPt_apply] at h1
  have hr : 0 < (2 : ℝ) ^ (-((b + l : ℕ) : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have e : (2 : ℝ) ^ (-(b : ℝ)) = (2 : ℝ) ^ (-((b + l : ℕ) : ℝ)) * 2 ^ l := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
  rw [e] at h1
  set r := (2 : ℝ) ^ (-((b + l : ℕ) : ℝ))
  have hp : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ one_le_two
  have h3 : 2 ^ l * x i - n i ≤ 1 / 2 := by
    refine le_of_mul_le_mul_left ?_ hr; linarith [h1.2]
  have h4 : -(1 / 2) ≤ 2 ^ l * x i - n i := by
    refine le_of_mul_le_mul_left ?_ hr; linarith [h1.1]
  have h5 : 2 ^ l * x i ≤ 2 ^ l * 16 := mul_le_mul_of_nonneg_left h2.2 (by positivity)
  have h6 : 2 ^ l * (-16) ≤ 2 ^ l * x i := mul_le_mul_of_nonneg_left h2.1 (by positivity)
  have h7 : |((n i : ℤ) : ℝ)| ≤ ((17 * 2 ^ l : ℕ) : ℝ) := by
    push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
  simp only [Pi.zero_apply, sub_zero]
  exact_mod_cast h7

/-- The lower bound at one outcome. -/
theorem lower_det {ξ q χ : ℝ} (hξ : 0 < ξ) (hχ : χ = 1 - ξ * q) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (f : ℕ → C(Space d, ℝ)) {b l : ℕ}
    (hreg : ∀ x ∈ cbox (0 : Space d) 17, ∀ y ∈ cbox (0 : Space d) 17, y ∈ cbox x ((2 : ℝ) ^ (-(l : ℝ))) →
      |labelEta (fun i => (f i : Space d → ℝ)) 0 b l x - labelEta (fun i => (f i : Space d → ℝ)) 0 b l y| ≤ Real.log 2 / (400 * (1 + ξ)) * l)
    (hesc : EscAt ξ χ f D b l) {x y : Space d} (hx : x ∈ cbox (0 : Space d) 16) (hy : y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ)))) :
    ENNReal.ofReal (uFun ξ q (labelEta (fun i => (f i : Space d → ℝ)) 0 b) l x) ≤
      labelMet ξ (fun j => twoPow (χ * j)) (fun i => (f i : Space d → ℝ)) D 0 b (x, y) := by
  set δ : ℝ := Real.log 2 / (400 * (1 + ξ)) * l with hδ
  set s : ℝ := (2 : ℝ) ^ (-(b : ℝ)) with hs
  set r : ℝ := (2 : ℝ) ^ (-((b + l : ℕ) : ℝ)) with hr
  set j : ℕ := b + l with hj
  have hs0 : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hl0 : 0 < (2 : ℝ) ^ (-(l : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hl1 : (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 l.cast_nonneg)
  have hrs : r = s * (2 : ℝ) ^ (-(l : ℝ)) := by
    rw [hr, hs, ← Real.rpow_add two_pos]; congr 1; push_cast [hj]; ring
  have hη : ∀ z, labelEta (fun i => (f i : Space d → ℝ)) 0 b l z = f j (s • z) - f b 0 := fun z => by
    simp only [labelEta, zero_add]; rfl
  set g : C(Space d, ℝ) := (-ξ) • f j with hg
  set N : ExtMetric (Space d) := weylMet D (ew g) with hN
  have hNr : IsLocallyRegular N := weylMet_isLocallyRegular hD (ew_cont g) (ew_pos g)
  have hNe : N = weylMet D fun u => Real.exp (-ξ * f j u) := rfl
  -- the bound for `N` from the vertex
  have hc : ∀ u, u ∉ obox (s • x) r → ENNReal.ofReal (r * twoPow (χ * (j : ℝ)) * Real.exp (-(Real.log 2 / 100 * l))) ≤ N (s • x, u) := by
    intro u hu
    obtain ⟨n, hn⟩ := Apx.exists_nearest hr0 (s • x)
    have h1 := hesc n (mem_box_of_near hx hn)
    set z := latPt r n
    have e : ∀ v : Space d, z + r • (r⁻¹ • (v - z)) = v := fun v => by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
    have hx3 : r⁻¹ • (s • x - z) ∈ cbox (0 : Space d) 3 := fun i => by
      have := hn i
      rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr0), PiLp.sub_apply, inv_mul_le_iff₀ hr0]
      linarith
    have hu4 : r⁻¹ • (u - z) ∈ (obox (r⁻¹ • (s • x - z)) (1 / 4))ᶜ := fun h => hu fun i => by
      have h2 := h i
      have e2 : (r⁻¹ • (u - z)) i - (r⁻¹ • (s • x - z)) i = r⁻¹ * (u i - (s • x) i) := by
        rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.sub_apply, smul_eq_mul, smul_eq_mul]; ring
      rw [e2, abs_mul, abs_of_pos (inv_pos.2 hr0), inv_mul_lt_iff₀ hr0] at h2
      linarith
    have h2 := h1.trans ((iInf₂_le _ hx3).trans (iInf₂_le _ hu4))
    have h3 : zoomMet ξ (twoPow (χ * (j : ℝ))) (f j) z j D (r⁻¹ • (s • x - z), r⁻¹ • (u - z)) =
        ENNReal.ofReal ((twoPow (j : ℝ) * (twoPow (χ * (j : ℝ)))⁻¹ : PosReal) : ℝ) * N (z + r • (r⁻¹ • (s • x - z)), z + r • (r⁻¹ • (u - z))) := rfl
    rw [h3, e, e] at h2
    have hκ := (twoPow (χ * (j : ℝ))).2
    have h4 : (r * twoPow (χ * (j : ℝ))) * ((twoPow (j : ℝ) * (twoPow (χ * (j : ℝ)))⁻¹ : PosReal) : ℝ) = 1 := by
      have e5 : ((twoPow (j : ℝ) * (twoPow (χ * (j : ℝ)))⁻¹ : PosReal) : ℝ) = (2 : ℝ) ^ (j : ℝ) * ((twoPow (χ * (j : ℝ)) : PosReal) : ℝ)⁻¹ := rfl
      have e6 : r * (2 : ℝ) ^ (j : ℝ) = 1 := by rw [hr, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      have hκ' : ((twoPow (χ * (j : ℝ)) : PosReal) : ℝ) ≠ 0 := ne_of_gt hκ
      rw [e5]
      calc _ = (r * (2 : ℝ) ^ (j : ℝ)) * (((twoPow (χ * (j : ℝ)) : PosReal) : ℝ) * ((twoPow (χ * (j : ℝ)) : PosReal) : ℝ)⁻¹) := by ring
        _ = 1 := by rw [e6, mul_inv_cancel₀ hκ', one_mul]
    have hpos : 0 ≤ r * twoPow (χ * (j : ℝ)) := (mul_pos hr0 hκ).le
    calc _ = ENNReal.ofReal (r * twoPow (χ * (j : ℝ))) * ENNReal.ofReal (Real.exp (-(Real.log 2 / 100 * l))) := ENNReal.ofReal_mul hpos
      _ ≤ ENNReal.ofReal (r * twoPow (χ * (j : ℝ))) * _ := mul_le_mul' le_rfl h2
      _ = N (s • x, u) := by rw [← mul_assoc, ← ENNReal.ofReal_mul hpos, h4, ENNReal.ofReal_one, one_mul]
  -- the field near `x`
  have hm : ∀ z ∈ cbox (s • x) r, Real.exp (ξ * (f j (s • x) - δ)) ≤ ew (-g) z := by
    intro z hz
    have hz' : s • (s⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    have h1 : s⁻¹ • z ∈ cbox x ((2 : ℝ) ^ (-(l : ℝ))) := fun i => by
      have h2 := hz i
      have e4 : (s • s⁻¹ • z) i - (s • x) i = s * ((s⁻¹ • z) i - x i) := (mul_sub _ _ _).symm
      rw [← hz', e4, abs_mul, abs_of_pos hs0, hrs] at h2
      exact le_of_mul_le_mul_left h2 hs0
    have h2 : s⁻¹ • z ∈ cbox (0 : Space d) 17 := fun i => by
      have h3 := abs_le.1 (h1 i)
      have h4 := abs_le.1 (hx i)
      rw [PiLp.zero_apply, sub_zero] at h4 ⊢
      exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have h3 := (abs_le.1 (hreg x (fun i => (hx i).trans (by norm_num)) _ h2 h1)).2
    rw [hη, hη, hz'] at h3
    refine Real.exp_le_exp.2 ?_
    have e : (-g) z = ξ * f j z := by simp [hg]
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hξ.le
  have hy' : s • y ∉ obox (s • x) r := fun h => hy fun i => by
    have h1 := h i
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hs0, hrs] at h1
    have h2 := lt_of_mul_lt_mul_left h1 hs0.le
    refine h2.trans ?_
    have h3 : (2 : ℝ) ^ (2 - (l : ℝ)) = 4 * (2 : ℝ) ^ (-(l : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos]; norm_num
    rw [h3]; linarith
  have key := weylMet_exit hNr (ew_cont (-g)) (ew_pos (-g)) hr0 hm hc hy'
  rw [hN, weyl_ew_neg hD, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at key
  rw [labelMet_apply]
  simp only [zero_add]
  have hκb := (twoPow (χ * (b : ℝ))).2
  have hfac : 0 ≤ ((2 : ℝ) ^ (-(b : ℝ)) * twoPow (χ * (b : ℝ)) * Real.exp (ξ * f b 0))⁻¹ := inv_nonneg.2 (mul_nonneg (mul_nonneg hs0.le (le_of_lt hκb)) (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul' le_rfl key)
  rw [← ENNReal.ofReal_mul hfac]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : ∀ t : ℝ, (2 : ℝ) ^ t = Real.exp (Real.log 2 * t) := fun t => Real.rpow_def_of_pos two_pos t
  have e3 : ∀ t : ℝ, ((twoPow t : PosReal) : ℝ) = Real.exp (Real.log 2 * t) := fun t => e2 t
  rw [uFun, hη, hr, e2, e2, e2, e3, e3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ξ * δ ≤ Real.log 2 / 400 * l := by
    have : ξ * (Real.log 2 / (400 * (1 + ξ))) ≤ Real.log 2 / 400 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc ξ * δ = ξ * (Real.log 2 / (400 * (1 + ξ))) * l := by rw [hδ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this l.cast_nonneg
  have h2 : 0 ≤ Real.log 2 * (l : ℝ) := by positivity
  have h3 : (j : ℝ) = b + l := by push_cast [hj]; ring
  rw [h3, hχ]
  ring_nf at h1 h2 ⊢
  linarith

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {B : Noise d → ExtMetric (Space d)}

/-- The escape bound for the scaled metric at one vertex. -/
theorem tail_point (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hB : IsBar S X B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (z : Space d) (j : ℕ) (v : ℝ), 0 ≤ v →
      noiseLaw S {w | esc (zoomMet ξ (twoPow (chi K ξ * j)) (lev S w j) z j (B w)) < ENNReal.ofReal (Real.exp (-v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  obtain ⟨c, C, hc, hC, h⟩ := axioms_inverse_tail hd K hξ hq hX
  refine ⟨c, C, hc, hC, fun z j v hv => ?_⟩
  have h1 : noiseLaw S {w | esc (B w) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
    refine (measure_mono_ae ?_).trans (h (setup₀ S) v hv)
    filter_upwards [hB.ae_eq] with w hw hlt
    have hlt' : esc (B w) < _ := hlt
    rw [hw] at hlt'
    exact hlt'
  rw [← noiseLaw_sim S z j] at h1
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply (measurable_noiseR _).aemeasurable _).trans h1)
  filter_upwards [bar_zoom hd hξ hq hX hB z j] with w hw hlt
  have hlt' : esc (zoomMet ξ (twoPow (chi K ξ * j)) (lev S w j) z j (B w)) < _ := hlt
  rw [hw] at hlt'
  exact hlt'

/-- The escape bounds for all `ℓ ≥ J`. -/
theorem tail_noise (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hB : IsBar S X B) {K' : ℝ} (hK' : 0 ≤ K') :
    ∃ C : ℝ, 0 < C ∧ ∀ b J : ℕ, noiseLaw S {w | ¬ ∀ l : ℕ, J ≤ l → EscAt ξ (chi K ξ) (lev S w) (B w) b l} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨c, C, hc, hC, h⟩ := tail_point hd hξ hq hX hB
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set a : ℝ := Real.log 2 / 100 with ha
  have ha0 : 0 < a := by positivity
  have hc' : 0 < c * a ^ 2 := by positivity
  obtain ⟨C₁, hC₁, h1⟩ := S05Mta.absorb hc' (C := 35 ^ d * C) (q := d * Real.log 2) (by positivity) (by positivity)
  obtain ⟨C₂, hC₂, h2⟩ := Apx.union_tail (half_pos hc') hC₁
  obtain ⟨C₃, hC₃, h3⟩ := Apx.tl_le_pow (half_pos (half_pos hc')) hK'
  refine ⟨C₂ * C₃, by positivity, fun b J => (h2 (fun l w => EscAt ξ (chi K ξ) (lev S w) (B w) b l) J fun l _ => ?_).trans
    (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h3 J) hC₂.le))⟩
  have hv : 0 ≤ a * l := by positivity
  have e : {w | ¬ EscAt ξ (chi K ξ) (lev S w) (B w) b l} ⊆ ⋃ n ∈ boxF (0 : Zd d) (17 * 2 ^ l),
      {w | esc (zoomMet ξ (twoPow (chi K ξ * ((b + l : ℕ) : ℝ))) (lev S w (b + l)) (latPt ((2 : ℝ) ^ (-((b + l : ℕ) : ℝ))) n) (b + l) (B w)) < ENNReal.ofReal (Real.exp (-(a * l)))} := by
    intro w hw
    by_contra hno
    exact hw fun n hn => not_lt.1 fun hlt => hno (mem_iUnion₂.2 ⟨n, hn, hlt⟩)
  refine (measure_mono e).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun n _ => h _ (b + l) _ hv).trans ?_))
  rw [card_boxF, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h1 l))
  have hcard : (((2 * (17 * 2 ^ l) + 1) ^ d : ℕ) : ℝ) ≤ 35 ^ d * Real.exp (d * Real.log 2 * l) := by
    have h4 : (2 * (17 * 2 ^ l) + 1) ^ d ≤ (35 * 2 ^ l) ^ d := Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := l); omega) d
    have h5 : ((2 : ℝ) ^ l) ^ d = Real.exp (d * Real.log 2 * l) := by
      rw [← pow_mul, ← Real.exp_log (pow_pos two_pos (l * d)), Real.log_pow]; congr 1; push_cast; ring
    rw [← h5, ← mul_pow]
    exact_mod_cast h4
  have hexp : Real.exp (-c * (a * l) ^ 2 / Real.log (a * l + 2)) ≤ Real.exp (-(c * a ^ 2) * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2)) := by
    refine Real.exp_le_exp.2 ?_
    have h6 : 0 < Real.log (a * l + 2) := Real.log_pos (by linarith)
    have h7 : Real.log (a * l + 2) ≤ Real.log (l + 2) := by
      refine Real.log_le_log (by linarith) ?_
      have : a * l ≤ 1 * l := mul_le_mul_of_nonneg_right (by rw [ha]; linarith) l.cast_nonneg
      linarith
    have h8 : c * a ^ 2 * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2) ≤ c * a ^ 2 * (l : ℝ) ^ 2 / Real.log (a * l + 2) := div_le_div_of_nonneg_left (by positivity) h6 h7
    have e1 : -c * (a * l) ^ 2 / Real.log (a * l + 2) = -(c * a ^ 2 * (l : ℝ) ^ 2 / Real.log (a * l + 2)) := by ring
    have e2 : -(c * a ^ 2) * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2) = -(c * a ^ 2 * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2)) := by ring
    rw [e1, e2]; exact neg_le_neg h8
  calc _ ≤ (35 ^ d * Real.exp (d * Real.log 2 * l)) * (C * Real.exp (-(c * a ^ 2) * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2))) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left hexp hC.le) (by positivity) (by positivity)
    _ = _ := by ring

end NonposCharge.Proofs.Sys14
