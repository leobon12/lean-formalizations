import ConformalDimension.Field.Env
import HigherDimLFPP.Field.Version
import HigherDimLFPP.Field.BandFacts

/-!
# The band field `H_t(x) = H_{e^{-t},1}(x)` (blueprint C §C.6.1.1 (a)–(c), packet PC1 item 1)

Kernel `K = κ₀` (ruling C11), white noise `W` on `L²(ℝ × ℝ^d)` (any probability space). The band field between the
scales `e^{-t}` and `1` is `H_t(x) = W(bandT t x)` with `bandT t x = k_{e^{-t},1,x}` (HigherDimLFPP's `bandVec`); for
`t ≤ 0` the band is empty and `bandT t x = 0`.

* Gram kernel: `⟪bandT t x, bandT s y⟫ = bandG (min t s) (x − y)`, `bandG t w = ∫_{(e^{-t},1)} k(w/r) dr/r`
  (`inner_bandT`), so `‖bandT t x‖² = t` (`t ≥ 0`), `‖bandT t x − bandT s x‖² = t − s` (`0 ≤ s ≤ t`), and the
  increment bound (b): `‖bandT t x − bandT t' y‖² ≤ 2(t − t') + 2 L e^{2t'} ‖x − y‖²` (`0 ≤ t' ≤ t`,
  `norm_bandT_sub_le`), `L = bandL d` the constant of `HigherDimLFPP.exists_norm_bandVec_sub_sq_le`.
* (c) A version continuous in `(t, x)` jointly for every `ω` (`IsBandField`, `exists_isBandField`): Kolmogorov–Čentsov in
  the `d + 1` coordinates `(t, x)` (`LQGMetric.WhiteNoise.exists_meas_continuous_modification_N`, moments of order
  `2(d + 2)`, exponent `d + 2 > d + 1`). The canonical choice `bandField P W` is `0` for `t ≤ 0` for every `ω`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec)
open HigherDimLQGMetric (kappa0)

namespace ConformalDimension.Chaos

open ConformalDimension.Field

variable {d : ℕ}

/-! ## The vectors `bandT t x` -/

/-- The white-noise vector of the band field `H_t(x) = H_{e^{-t},1}(x) = W(k_{e^{-t},1,x})` (the paper's "scales
between `e^{-t}` and `1`"); it is `0` for `t ≤ 0`. -/
def bandT (t : ℝ) (x : Rd d) : WN d := bandVec (kappa0 d) (Real.exp (-t)) 1 x

theorem bandT_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : Rd d) : bandT t x = 0 :=
  bandVec_eq_zero_of_le (Real.exp_pos _) (Real.one_le_exp (by linarith)) x

theorem bandT_zero (x : Rd d) : bandT 0 x = 0 := bandT_of_nonpos le_rfl x

theorem bandT_max_zero (t : ℝ) (x : Rd d) : bandT (max t 0) x = bandT t x := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, bandT_zero, bandT_of_nonpos h]
  · rw [max_eq_left h]

/-- `G_t(w) = ∫_{(e^{-t},1)} k(w/r) dr/r`: the covariance kernel of the band field (`0` for `t ≤ 0`). -/
def bandG (t : ℝ) (w : Rd d) : ℝ := ∫ r in Ioo (Real.exp (-t)) 1, kk d (r⁻¹ • w) / r

theorem exp_neg_max (t s : ℝ) : max (Real.exp (-t)) (Real.exp (-s)) = Real.exp (-min t s) := by
  rw [← Real.exp_monotone.map_max, max_neg_neg]

/-- **Gram kernel** (paper (6.1)): `⟪bandT t x, bandT s y⟫ = G_{min(t,s)}(x − y)` for all real `s, t`. -/
theorem inner_bandT (t s : ℝ) (x y : Rd d) : ⟪bandT t x, bandT s y⟫ = bandG (min t s) (x - y) := by
  rw [bandT, bandT, HigherDimLFPP.inner_bandVec isLFPPKernel_kappa0 (Real.exp_pos _) (Real.exp_pos _), min_self,
    exp_neg_max, bandG]

/-- The variance `‖bandT t x‖² = t` (`t ≥ 0`). -/
theorem norm_bandT_sq {t : ℝ} (ht : 0 ≤ t) (x : Rd d) : ‖bandT t x‖ ^ 2 = t := by
  rw [bandT, HigherDimLFPP.norm_bandVec_sq isLFPPKernel_kappa0 (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by linarith)) x, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

theorem bandG_self {t : ℝ} (ht : 0 ≤ t) : bandG t (0 : Rd d) = t := by
  have h := inner_bandT t t (0 : Rd d) 0
  rw [real_inner_self_eq_norm_sq, norm_bandT_sq ht, min_self, sub_self] at h
  exact h.symm

theorem bandG_of_nonpos {t : ℝ} (ht : t ≤ 0) (w : Rd d) : bandG t w = 0 := by
  rw [bandG, Ioo_eq_empty (not_lt.2 (Real.one_le_exp (by linarith))), Measure.restrict_empty, integral_zero_measure]

theorem bandG_nonneg (t : ℝ) (w : Rd d) : 0 ≤ bandG t w := by
  refine setIntegral_nonneg measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr.1
  exact div_nonneg (kk_nonneg _) hr0.le

/-- **Band additivity in `t`**: `bandT t x − bandT s x = k_{e^{-t},e^{-s},x}` for `0 ≤ s ≤ t`. -/
theorem bandT_sub_bandT {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Rd d) :
    bandT t x - bandT s x = bandVec (kappa0 d) (Real.exp (-t)) (Real.exp (-s)) x := by
  rw [bandT, bandT, ← HigherDimLFPP.bandVec_add (b := Real.exp (-s)) isLFPPKernel_kappa0 (Real.exp_pos _)
    (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_one_iff.2 (by linarith)) x, add_sub_cancel_right]

/-- Independent increments in `t`: `‖bandT t x − bandT s x‖² = t − s` (`0 ≤ s ≤ t`). -/
theorem norm_bandT_sub_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Rd d) :
    ‖bandT t x - bandT s x‖ ^ 2 = t - s := by
  rw [bandT_sub_bandT hs hst, HigherDimLFPP.norm_bandVec_sq isLFPPKernel_kappa0 (Real.exp_pos _)
    (Real.exp_le_exp.2 (by linarith)) x, ← Real.exp_sub, Real.log_exp]
  ring

/-- Increments in `t` are orthogonal to the earlier band field: `⟪bandT t x − bandT s x, bandT u y⟫ = 0` for
`0 ≤ s ≤ t`, `u ≤ s`. -/
theorem inner_bandT_sub_bandT_eq_zero {s t u : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hus : u ≤ s) (x y : Rd d) :
    ⟪bandT t x - bandT s x, bandT u y⟫ = 0 := by
  rw [bandT_sub_bandT hs hst, bandT]
  refine HigherDimLFPP.inner_bandVec_eq_zero_of_le isLFPPKernel_kappa0 (Real.exp_pos _) (Real.exp_pos _) ?_ x y
  exact (min_le_left _ _).trans ((Real.exp_le_exp.2 (by linarith)).trans (le_max_right _ _))

/-! ## The spatial increment constant and the increment bound (b) -/

theorem exists_bandL : ∃ L : ℝ, 0 ≤ L ∧ ∀ (a : ℝ), 0 < a → ∀ (b : ℝ) (z w : Rd d),
    ‖bandVec (kappa0 d) a b z - bandVec (kappa0 d) a b w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 :=
  HigherDimLFPP.exists_norm_bandVec_sub_sq_le isLFPPKernel_kappa0

/-- The constant `L` of the spatial increment bound `‖k_{a,b,z} − k_{a,b,w}‖² ≤ L ‖z − w‖²/a²` for `κ₀`. -/
def bandL (d : ℕ) : ℝ := Classical.choose (exists_bandL (d := d))

theorem bandL_nonneg : 0 ≤ bandL d := (Classical.choose_spec (exists_bandL (d := d))).1

theorem norm_bandVec_sub_le {a : ℝ} (ha : 0 < a) (b : ℝ) (z w : Rd d) :
    ‖bandVec (kappa0 d) a b z - bandVec (kappa0 d) a b w‖ ^ 2 ≤ bandL d * ‖z - w‖ ^ 2 / a ^ 2 :=
  (Classical.choose_spec (exists_bandL (d := d))).2 a ha b z w

/-- Spatial increments at a fixed level: `‖bandT t x − bandT t y‖² ≤ L e^{2t} ‖x − y‖²`. -/
theorem norm_bandT_sub_bandT_le_space (t : ℝ) (x y : Rd d) :
    ‖bandT t x - bandT t y‖ ^ 2 ≤ bandL d * Real.exp (2 * t) * ‖x - y‖ ^ 2 := by
  have h := norm_bandVec_sub_le (d := d) (Real.exp_pos (-t)) 1 x y
  have e : Real.exp (-t) ^ 2 = (Real.exp (2 * t))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [e, div_inv_eq_mul] at h
  calc ‖bandT t x - bandT t y‖ ^ 2 ≤ bandL d * ‖x - y‖ ^ 2 * Real.exp (2 * t) := h
    _ = bandL d * Real.exp (2 * t) * ‖x - y‖ ^ 2 := by ring

theorem norm_add_sq_le_two_mul (u v : WN d) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_add_le u v
  have h0 := norm_nonneg (u + v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]

/-- **Increment bound** (blueprint C.6.1.1 (b)): for `0 ≤ t' ≤ t`,
`‖bandT t x − bandT t' y‖² ≤ 2(t − t') + 2 L e^{2t'} ‖x − y‖²`. -/
theorem norm_bandT_sub_le {t t' : ℝ} (ht' : 0 ≤ t') (htt : t' ≤ t) (x y : Rd d) :
    ‖bandT t x - bandT t' y‖ ^ 2 ≤ 2 * (t - t') + 2 * bandL d * Real.exp (2 * t') * ‖x - y‖ ^ 2 := by
  have e : bandT t x - bandT t' y = (bandT t x - bandT t' x) + (bandT t' x - bandT t' y) := by abel
  rw [e]
  refine (norm_add_sq_le_two_mul _ _).trans ?_
  rw [norm_bandT_sub_sq ht' htt]
  have := norm_bandT_sub_bandT_le_space (d := d) t' x y
  nlinarith

/-- The increment bound for real times below `R ≥ 0`: `‖bandT t x − bandT t' y‖² ≤ 2|t − t'| + 2 L e^{2R} ‖x − y‖²`. -/
theorem norm_bandT_sub_le_of_le {t t' R : ℝ} (hR : 0 ≤ R) (htR : t ≤ R) (htR' : t' ≤ R) (x y : Rd d) :
    ‖bandT t x - bandT t' y‖ ^ 2 ≤ 2 * |t - t'| + 2 * bandL d * Real.exp (2 * R) * ‖x - y‖ ^ 2 := by
  have hL := bandL_nonneg (d := d)
  have key : ∀ a b : ℝ, b ≤ a → a ≤ R → b ≤ R → ∀ u v : Rd d,
      ‖bandT a u - bandT b v‖ ^ 2 ≤ 2 * |a - b| + 2 * bandL d * Real.exp (2 * R) * ‖u - v‖ ^ 2 := by
    intro a b hba ha hb u v
    rw [← bandT_max_zero a u, ← bandT_max_zero b v]
    have h1 := norm_bandT_sub_le (d := d) (le_max_right b 0) (max_le_max_right 0 hba) u v
    have h2 : max a 0 - max b 0 ≤ |a - b| :=
      (le_abs_self _).trans (abs_max_sub_max_le_abs a b 0)
    have h3 : Real.exp (2 * max b 0) ≤ Real.exp (2 * R) :=
      Real.exp_le_exp.2 (by have := max_le hb hR; linarith)
    have h4 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
    have h5 : bandL d * Real.exp (2 * max b 0) * ‖u - v‖ ^ 2 ≤
        bandL d * Real.exp (2 * R) * ‖u - v‖ ^ 2 := by gcongr
    linarith
  rcases le_total t' t with h | h
  · exact key t t' h htR htR' x y
  · rw [norm_sub_rev, abs_sub_comm, norm_sub_rev x y]
    exact key t' t h htR' htR y x

/-! ## Continuous versions -/

section Version

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `H` is a version of the band field `(t, x) ↦ H_t(x) = W(bandT t x)` that is continuous in `(t, x)` jointly for
every `ω` and measurable at every point. -/
structure IsBandField (P : Measure Ω) (W : WN d → Ω → ℝ) (H : ℝ → Rd d → Ω → ℝ) : Prop where
  continuous : ∀ ω, Continuous fun p : ℝ × Rd d => H p.1 p.2 ω
  measurable : ∀ t x, Measurable (H t x)
  ae_eq : ∀ t x, H t x =ᵐ[P] W (bandT t x)

/-- The white-noise vector at the coordinate point `q = (t, x) ∈ ℝ^{1+d}`. -/
def bandQ (q : Fin (d + 1) → ℝ) : WN d := bandT (q 0) (WithLp.toLp 2 (Fin.tail q))

theorem norm_tail_sub_le (q q' : Fin (d + 1) → ℝ) : ‖Fin.tail q - Fin.tail q'‖ ≤ ‖q - q'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have h := norm_le_pi_norm (q - q') i.succ
  simpa only [Pi.sub_apply, Fin.tail] using h

theorem abs_sub_zero_le (q q' : Fin (d + 1) → ℝ) : |q 0 - q' 0| ≤ ‖q - q'‖ := by
  have h := norm_le_pi_norm (q - q') 0
  rwa [Pi.sub_apply, Real.norm_eq_abs] at h

theorem norm_le_of_mem_boxD {R : ℕ} {q : Fin (d + 1) → ℝ} (hq : q ∈ QuantumZipper.KolmD.boxD R) :
    ‖q‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 fun i => by
    rw [Real.norm_eq_abs]; exact hq i

/-- On the box `[-R, R]^{1+d}`: `‖bandQ q − bandQ q'‖² ≤ (2 + 4 L d R e^{2R}) ‖q − q'‖`. -/
theorem norm_bandQ_sub_le {R : ℕ} {q q' : Fin (d + 1) → ℝ} (hq : q ∈ QuantumZipper.KolmD.boxD R)
    (hq' : q' ∈ QuantumZipper.KolmD.boxD R) :
    ‖bandQ q - bandQ q'‖ ^ 2 ≤ (2 + 4 * bandL d * d * R * Real.exp (2 * R)) * ‖q - q'‖ := by
  have hL := bandL_nonneg (d := d)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hn := norm_le_of_mem_boxD hq
  have hn' := norm_le_of_mem_boxD hq'
  have h0 : q 0 ≤ R := (le_abs_self _).trans (hq 0)
  have h0' : q' 0 ≤ R := (le_abs_self _).trans (hq' 0)
  have h1 := norm_bandT_sub_le_of_le (d := d) hR0 h0 h0' (WithLp.toLp 2 (Fin.tail q))
    (WithLp.toLp 2 (Fin.tail q'))
  have h2 : ‖(WithLp.toLp 2 (Fin.tail q) : Rd d) - WithLp.toLp 2 (Fin.tail q')‖ ^ 2 ≤
      d * ‖q - q'‖ ^ 2 := by
    rw [← WithLp.toLp_sub]
    refine (HigherDimLFPP.norm_toLp_sq_le_dim_mul _).trans ?_
    gcongr
    exact norm_tail_sub_le q q'
  have h3 : ‖q - q'‖ ≤ 2 * R := (norm_sub_le q q').trans (by linarith)
  have h4 : ‖q - q'‖ ^ 2 ≤ 2 * R * ‖q - q'‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have h5 := abs_sub_zero_le q q'
  have hE := Real.exp_pos (2 * (R : ℝ))
  calc ‖bandQ q - bandQ q'‖ ^ 2
      ≤ 2 * |q 0 - q' 0| + 2 * bandL d * Real.exp (2 * R) *
          ‖(WithLp.toLp 2 (Fin.tail q) : Rd d) - WithLp.toLp 2 (Fin.tail q')‖ ^ 2 := h1
    _ ≤ 2 * ‖q - q'‖ + 2 * bandL d * Real.exp (2 * R) * (d * (2 * R * ‖q - q'‖)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg d))
    _ = (2 + 4 * bandL d * d * R * Real.exp (2 * R)) * ‖q - q'‖ := by ring

/-- **Continuous versions** (blueprint C.6.1.1 (c)): the band field has a version continuous in `(t, x) ∈ ℝ × ℝ^d`
jointly for every `ω`, measurable at every point, and equal to `0` for `t ≤ 0` (for every `ω`). -/
theorem exists_isBandField (hW : IsWhiteNoise P W) :
    ∃ H : ℝ → Rd d → Ω → ℝ, IsBandField P W H ∧ ∀ t, t ≤ 0 → ∀ x ω, H t x ω = 0 := by
  set Z : (Fin (d + 1) → ℝ) → Ω → ℝ := fun q => W (bandQ q) with hZ
  have hZm : ∀ q, Measurable (Z q) := fun q => hW.measurable _
  set M : ℝ := QuantumZipper.gaussianAbsMoment (2 * (d + 2)) with hM
  have hM0 : 0 ≤ M := QuantumZipper.gaussianAbsMoment_nonneg _
  have hmom : ∀ R : ℕ, ∃ K, 0 ≤ K ∧
      QuantumZipper.KolmG.MomentBoundG Z P (2 * (d + 2)) ((d + 2 : ℕ) : ℝ) K R := by
    intro R
    set c : ℝ := 2 + 4 * bandL d * d * R * Real.exp (2 * R) with hc
    have hc0 : 0 ≤ c := by have := bandL_nonneg (d := d); positivity
    refine ⟨c ^ (d + 2) * M, by positivity, fun q hq q' hq' => ?_⟩
    have hlaw := hW.hasLaw_sub (bandQ q) (bandQ q')
    have hE := QuantumZipper.KolmG.lintegral_pow_two_mul_of_map_eq (P := P)
      ((hW.measurable _).sub (hW.measurable _)) (d + 2) hlaw.map_eq
    simp only [Pi.sub_apply] at hE
    simp only [hZ]
    rw [hE]
    refine ENNReal.ofReal_le_ofReal ?_
    set v : ℝ := ‖bandQ q - bandQ q'‖ ^ 2 with hv
    have hv0 : 0 ≤ v := sq_nonneg _
    have hvc : v ≤ c * ‖q - q'‖ := norm_bandQ_sub_le hq hq'
    have hcoe : ((v.toNNReal : NNReal) : ℝ) = v := Real.coe_toNNReal _ hv0
    rw [hcoe, Real.rpow_natCast]
    calc v ^ (d + 2) * M ≤ (c * ‖q - q'‖) ^ (d + 2) * M := by gcongr
      _ = c ^ (d + 2) * M * ‖q - q'‖ ^ (d + 2) := by rw [mul_pow]; ring
  have hpos : ((d + 1 : ℕ) : ℝ) < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨Y, hYc, hYm, hYZ⟩ := LQGMetric.WhiteNoise.exists_meas_continuous_modification_N
    (P := P) (Z := Z) hZm (p := 2 * (d + 2)) (by omega) hpos hmom
  set H₀ : ℝ → Rd d → Ω → ℝ := fun t x ω => Y (Fin.cons t (WithLp.ofLp x)) ω with hH₀
  have hcons : Continuous fun p : ℝ × Rd d => (Fin.cons p.1 (WithLp.ofLp p.2) : Fin (d + 1) → ℝ) :=
    Continuous.finCons continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hH₀c : ∀ ω, Continuous fun p : ℝ × Rd d => H₀ p.1 p.2 ω := fun ω => (hYc ω).comp hcons
  have hH₀ae : ∀ t x, H₀ t x =ᵐ[P] W (bandT t x) := by
    intro t x
    have h := hYZ (Fin.cons t (WithLp.ofLp x))
    simp only [hZ, bandQ, Fin.cons_zero, Fin.tail_cons, WithLp.toLp_ofLp] at h
    exact h
  refine ⟨fun t x ω => H₀ (max t 0) x ω - H₀ 0 x ω, ⟨fun ω => ?_, fun t x => ?_, fun t x => ?_⟩, ?_⟩
  · have h1 : Continuous fun p : ℝ × Rd d => H₀ (max p.1 0) p.2 ω :=
      (hH₀c ω).comp ((continuous_fst.max continuous_const).prodMk continuous_snd)
    have h2 : Continuous fun p : ℝ × Rd d => H₀ 0 p.2 ω :=
      (hH₀c ω).comp (continuous_const.prodMk continuous_snd)
    exact h1.sub h2
  · exact (hYm _).sub (hYm _)
  · filter_upwards [hH₀ae (max t 0) x, hH₀ae 0 x, wn_ae_zero hW] with ω h1 h2 h3
    rw [h1, h2, bandT_max_zero, bandT_zero, h3, Pi.zero_apply, sub_zero]
  · intro t ht x ω
    simp only [max_eq_right ht, sub_self]

/-- **The band field** `H_t(x) = H_{e^{-t},1}(x)`: a fixed continuous version (`0` if `W` is not a white noise). -/
def bandField (P : Measure Ω) (W : WN d → Ω → ℝ) : ℝ → Rd d → Ω → ℝ := by
  classical
  exact if hW : IsWhiteNoise P W then Classical.choose (exists_isBandField hW) else fun _ _ _ => 0

theorem isBandField_bandField (hW : IsWhiteNoise P W) : IsBandField P W (bandField P W) := by
  rw [bandField, dite_eq_left hW]
  exact (Classical.choose_spec (exists_isBandField hW)).1

/-- `H_t(x) = 0` for `t ≤ 0`, for every `ω` (the band `(e^{-t}, 1)` is empty). -/
theorem bandField_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : Rd d) (ω : Ω) : bandField P W t x ω = 0 := by
  by_cases hW : IsWhiteNoise P W
  · rw [bandField, dite_eq_left hW]
    exact (Classical.choose_spec (exists_isBandField hW)).2 t ht x ω
  · rw [bandField, dite_eq_right hW]

/-! ## Properties of versions -/

namespace IsBandField

variable {H : ℝ → Rd d → Ω → ℝ}

theorem continuous_time (hH : IsBandField P W H) (x : Rd d) (ω : Ω) : Continuous fun t => H t x ω :=
  (hH.continuous ω).comp (continuous_id.prodMk continuous_const)

theorem continuous_space (hH : IsBandField P W H) (t : ℝ) (ω : Ω) : Continuous fun x => H t x ω :=
  (hH.continuous ω).comp (continuous_const.prodMk continuous_id)

/-- At a fixed level `t`, `x ↦ H_t(x)` is a continuous version of HigherDimLFPP's band field `H_{e^{-t},1}`. -/
theorem isBandVersion (hH : IsBandField P W H) (t : ℝ) :
    HigherDimLFPP.IsBandVersion P W (kappa0 d) (Real.exp (-t)) 1 (H t) :=
  ⟨hH.continuous_space t, hH.measurable t, hH.ae_eq t⟩

/-- Joint measurability in `((t, x), ω)` (continuous in the parameter, measurable in `ω`). -/
theorem measurable_uncurry (hH : IsBandField P W H) :
    Measurable fun q : (ℝ × Rd d) × Ω => H q.1.1 q.1.2 q.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (p : ℝ × Rd d) (ω : Ω) => H p.1 p.2 ω)
    (fun ω => hH.continuous ω) fun p => hH.measurable p.1 p.2

/-- `H_t(x) ~ N(0, t)` for `t ≥ 0`. -/
theorem hasLaw (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    HasLaw (H t x) (gaussianReal 0 t.toNNReal) P := by
  have h := (hW.hasLaw_single (bandT t x)).congr (hH.ae_eq t x)
  rwa [norm_bandT_sq ht] at h

theorem memLp (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (t : ℝ) (x : Rd d) (p : ENNReal)
    (hp : p ≠ ⊤) : MemLp (H t x) p P :=
  (hW.memLp _ p hp).ae_eq (hH.ae_eq t x).symm

theorem integrable (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (t : ℝ) (x : Rd d) :
    Integrable (H t x) P := by
  have := hW.isProbabilityMeasure
  exact (hH.memLp hW t x 1 ENNReal.one_ne_top).integrable le_rfl

theorem integral_eq_zero (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (t : ℝ) (x : Rd d) :
    ∫ ω, H t x ω ∂P = 0 := by
  rw [integral_congr_ae (hH.ae_eq t x)]
  exact hW.integral_eq_zero _

/-- The band field is a centred Gaussian process in `(t, x)`. -/
theorem isGaussianProcess (hH : IsBandField P W H) (hW : IsWhiteNoise P W) :
    IsGaussianProcess (fun p : ℝ × Rd d => H p.1 p.2) P :=
  (hW.isGaussianProcess_comp fun p : ℝ × Rd d => bandT p.1 p.2).congr fun p => (hH.ae_eq p.1 p.2).symm

/-- `(t, x) ↦ H_t(x) − H_{t₀}(x₀)` (over any index map) is a Gaussian process. -/
theorem isGaussianProcess_sub (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {T : Type*}
    (p : T → ℝ × Rd d) (t₀ : ℝ) (x₀ : Rd d) :
    IsGaussianProcess (fun i ω => H (p i).1 (p i).2 ω - H t₀ x₀ ω) P := by
  refine (hW.isGaussianProcess_comp fun i => bandT (p i).1 (p i).2 - bandT t₀ x₀).congr fun i => ?_
  filter_upwards [hW.sub_ae (bandT (p i).1 (p i).2) (bandT t₀ x₀), hH.ae_eq (p i).1 (p i).2, hH.ae_eq t₀ x₀]
    with ω h1 h2 h3
  rw [h1, h2, h3]

/-- **Covariance** (paper (6.1)): `Cov(H_t(x), H_s(y)) = G_{min(t,s)}(x − y) = ∫_{(e^{-min(t,s)},1)} k((x−y)/r) dr/r`. -/
theorem covariance_eq (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (t s : ℝ) (x y : Rd d) :
    cov[H t x, H s y; P] = bandG (min t s) (x - y) := by
  rw [HigherDimLFPP.covariance_congr_ae (hH.ae_eq t x) (hH.ae_eq s y), hW.cov_eq, inner_bandT]

/-- `E (H_t(x) − H_{t'}(y))² = ‖bandT t x − bandT t' y‖²`. -/
theorem integral_sub_sq (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (t t' : ℝ) (x y : Rd d) :
    ∫ ω, (H t x ω - H t' y ω) ^ 2 ∂P = ‖bandT t x - bandT t' y‖ ^ 2 := by
  have hlaw := (hW.hasLaw_sub (bandT t x) (bandT t' y)).congr (Y := fun ω => H t x ω - H t' y ω)
    (by filter_upwards [hH.ae_eq t x, hH.ae_eq t' y] with ω h1 h2; rw [h1, h2])
  have h0 : ∫ ω, (H t x ω - H t' y ω) ∂P = 0 := by
    rw [integral_sub (hH.integrable hW t x) (hH.integrable hW t' y), hH.integral_eq_zero hW,
      hH.integral_eq_zero hW, sub_zero]
  rw [← variance_of_integral_eq_zero hlaw.aemeasurable h0, hlaw.variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]

/-- `Var(H_t(x) − H_{t'}(y)) = ‖bandT t x − bandT t' y‖²`. -/
theorem variance_sub (hH : IsBandField P W H) (hW : IsWhiteNoise P W) (t t' : ℝ) (x y : Rd d) :
    Var[fun ω => H t x ω - H t' y ω; P] = ‖bandT t x - bandT t' y‖ ^ 2 := by
  have hlaw := (hW.hasLaw_sub (bandT t x) (bandT t' y)).congr (Y := fun ω => H t x ω - H t' y ω)
    (by filter_upwards [hH.ae_eq t x, hH.ae_eq t' y] with ω h1 h2; rw [h1, h2])
  rw [hlaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]

/-- **Independent increments in `t`**: for `0 ≤ s ≤ t`, the increment `H_t(x) − H_s(x)` is independent of every
countable family of earlier values `H_u(y)`, `u ≤ s` (all `y`). -/
theorem indepFun_sub (hH : IsBandField P W H) (hW : IsWhiteNoise P W) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Rd d) {ι : Type*} [Countable ι] (p : ι → ℝ × Rd d) (hp : ∀ i, (p i).1 ≤ s) :
    IndepFun (fun ω => H t x ω - H s x ω) (fun ω i => H (p i).1 (p i).2 ω) P := by
  have h := hW.indepFun_of_inner_eq_zero (fun _ : Unit => bandT t x - bandT s x)
    (fun i => bandT (p i).1 (p i).2) fun _ i => inner_bandT_sub_bandT_eq_zero hs hst (hp i) x (p i).2
  have hφ : Measurable fun f : Unit → ℝ => f () := by fun_prop
  have h' := h.comp (φ := fun f : Unit → ℝ => f ()) (ψ := id) hφ measurable_id
  refine h'.congr ?_ ?_
  · filter_upwards [hW.sub_ae (bandT t x) (bandT s x), hH.ae_eq t x, hH.ae_eq s x] with ω h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, h2, h3]
  · have hall : ∀ᵐ ω ∂P, ∀ i, H (p i).1 (p i).2 ω = W (bandT (p i).1 (p i).2) ω :=
      ae_all_iff.2 fun i => hH.ae_eq (p i).1 (p i).2
    filter_upwards [hall] with ω hω
    funext i
    simp only [Function.comp_apply, id]
    exact (hω i).symm

end IsBandField

/-! ## The inward process: relation to the radial Brownian motion (`B_{-t} = H_t(0)`) -/

/-- Translating the noise translates the band vectors: `wnShift x k_{a,b,0} = k_{a,b,x}`. -/
theorem wnShift_bandVec {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Rd d) :
    wnShift x (bandVec (kappa0 d) a b 0) = bandVec (kappa0 d) a b x := by
  refine Lp.ext ?_
  have hmp := measurePreserving_shift (d := d) x
  have h1 := Lp.coeFn_compMeasurePreserving (bandVec (kappa0 d) a b 0) hmp
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
    (HigherDimLFPP.coeFn_bandVec isLFPPKernel_kappa0 ha b (0 : Rd d))
  filter_upwards [h1, h2, HigherDimLFPP.coeFn_bandVec isLFPPKernel_kappa0 ha b x] with p hp1 hp2 hp3
  rw [show (wnShift x (bandVec (kappa0 d) a b 0) : ℝ × Rd d → ℝ) p = _ from hp1, hp2, hp3]
  simp only [Function.comp_apply, HigherDimLFPP.bandKernel, Prod.fst_add, Prod.snd_add, add_zero]
  congr 2
  funext r
  congr 1
  abel

omit [MeasurableSpace Ω] in
theorem wnTranslate_bandT (x : Rd d) (t : ℝ) :
    wnTranslate W x (bandVec (kappa0 d) (Real.exp (-t)) 1 0) = W (bandT t x) := by
  simp only [wnTranslate, bandT, wnShift_bandVec (Real.exp_pos _)]

/-- **The inward process at `x` is the radial Brownian motion of the translated noise**: a.s., for all `t ≥ 0`,
`H_t(x) = B^x_{-t}` with `B^x = radialBM P W^x` (a standard two-sided Brownian motion, PB5 `isBMPath_radialBM`). -/
theorem IsBandField.ae_eq_radialBM {H : ℝ → Rd d → Ω → ℝ} (hH : IsBandField P W H) (hW : IsWhiteNoise P W)
    (x : Rd d) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → H t x ω = radialBM P (wnTranslate W x) ω (-t) := by
  have hWx := isWhiteNoise_wnTranslate hW x
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, H (max (q : ℝ) 0) x ω = radialBM P (wnTranslate W x) ω (-max (q : ℝ) 0) := by
    intro q
    filter_upwards [hH.ae_eq (max (q : ℝ) 0) x, radialBM_neg_ae hWx (le_max_right (q : ℝ) 0)] with ω h1 h2
    rw [h1, h2, wnTranslate_bandT]
  filter_upwards [ae_all_iff.2 hq] with ω hω t ht
  have hf : Continuous fun s : ℝ => H (max s 0) x ω :=
    (hH.continuous_time x ω).comp (continuous_id.max continuous_const)
  have hg : Continuous fun s : ℝ => radialBM P (wnTranslate W x) ω (-max s 0) :=
    (radialBM P (wnTranslate W x) ω).continuous.comp (continuous_id.max continuous_const).neg
  have heq := Continuous.ext_on Rat.denseRange_cast hf hg (by rintro _ ⟨q, rfl⟩; exact hω q)
  have := congr_fun heq t
  simpa only [max_eq_left ht] using this

omit [MeasurableSpace Ω] in
theorem wnTranslate_zero (W : WN d → Ω → ℝ) : wnTranslate W 0 = W := by
  funext f
  simp only [wnTranslate]
  congr 1
  refine Lp.ext ?_
  filter_upwards [coeFn_wnShift (0 : Rd d) f] with p hp
  rw [hp, sub_zero]

/-- **`B_{-t} = H_t(0)`** (blueprint C, requirement B-i): a.s., for all `t ≥ 0`, `H_t(0) = radialBM P W (−t)`. -/
theorem IsBandField.ae_eq_radialBM_zero {H : ℝ → Rd d → Ω → ℝ} (hH : IsBandField P W H)
    (hW : IsWhiteNoise P W) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → H t 0 ω = radialBM P W ω (-t) := by
  have h := hH.ae_eq_radialBM hW 0
  rwa [wnTranslate_zero] at h

end Version

end ConformalDimension.Chaos
