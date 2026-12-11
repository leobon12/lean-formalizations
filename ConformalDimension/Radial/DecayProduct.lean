import ConformalDimension.Radial.FreshStartTransfer

/-!
# Proposition B3.5 (corrected (3.10)): the decay estimate for products of durations

Blueprint B, §B3, Proposition B3.5: for `0 < p' < p` there is `C_*` such that for deterministic pairwise disjoint
intervals `[b_i, c_i]` of length `≥ 1`,
`E_* exp(−p Σ_i [t(c_i) − t(b_i)]) ≤ ∏_i C_* e^{−λ_a(p') (c_i − b_i)}` (`decay_product`).

Proof (blueprint): Palm shifts at the interval starts and ends, with the weights `y^{ν'}`, `ν' = λ_a(p')/ξ`:
the interval step is PB3's `lintegral_uShift_decay_le` (B3.3(iii)), the gap step PB3's `lintegral_uShift_lyapunov_le`
(B3.4), the base case the stationarity of `Y` and Lemma B2.4.

The weights `Π_{k−1} = ∏_{i<k} e^{−p Δ_i}` must be written as `X(pastMap(Ψ_{u₀} ω))` with `X` measurable on the
environment space. We read the past durations off the **line extension of the past** (`pastExt`): the past path is
extended by `t ↦ w(0) + a t` after time `0`; for a good environment this extension is good and has the same clock on
`(−∞, 0]` (`tClock_pastExt_pastMap`), so `pastDur` (measurable) recovers `Σ_i [t(c_i) − t(b_i)]` at the shifted
environment (`pastDur_pastMap_uShift`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

variable {d : ℕ} {a ξ : ℝ}

/-! ### The line extension of the past -/

/-- The line extension `t ↦ w(min t 0) + a · max t 0` of the past of a path `w`. -/
def lineExt (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => w (min t 0) + a * max t 0, by fun_prop⟩

@[simp] theorem lineExt_apply (a : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) : lineExt a w t = w (min t 0) + a * max t 0 := rfl

theorem measurable_lineExt (a : ℝ) : Measurable (lineExt a) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (continuous_eval_const (min t 0)).measurable.add measurable_const

/-- The environment with the path replaced by its line extension after time `0`. -/
def pastExt (a : ℝ) (η : envSpace d) : envSpace d := (lineExt a η.1, η.2)

theorem measurable_pastExt (a : ℝ) : Measurable (pastExt (d := d) a) :=
  ((measurable_lineExt a).comp measurable_fst).prodMk measurable_snd

/-- The line extension of the past of a good environment is good. -/
theorem pastExt_pastMap_mem_goodSet {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    pastExt a (pastMap ω) ∈ goodSet d a := by
  refine ⟨?_, fun ε hε => ?_⟩
  · show ω.1 (min (min 0 0) 0) + a * max 0 0 = 0
    simp [hω.1]
  · obtain ⟨C, hC⟩ := hω.2 ε hε
    refine ⟨C, fun t => ?_⟩
    have e : driftAdd (-a) (pastExt a (pastMap ω)).1 t = driftAdd (-a) ω.1 (min t 0) := by
      show ω.1 (min (min t 0) 0) + a * max t 0 + -a * t = ω.1 (min t 0) + -a * min t 0
      rw [min_eq_left (min_le_right t 0)]
      have hm : max t 0 + min t 0 = t + 0 := max_add_min t 0
      linear_combination a * hm
    rw [e]
    refine (hC (min t 0)).trans ?_
    have h1 : |min t 0| ≤ |t| := by
      rcases le_total t 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_zero]; exact abs_nonneg t
    have := mul_le_mul_of_nonneg_left h1 hε.le
    linarith

/-- On `(−∞, 0]` the line extension of the past has the same `J`. -/
theorem jInt_pastExt_pastMap (ξ : ℝ) (ω : envSpace d) {t : ℝ} (ht : t ≤ 0) :
    jInt ξ (pastExt a (pastMap ω)) t = jInt ξ ω t := by
  unfold jInt
  refine setIntegral_congr_fun measurableSet_Iic fun v hv => ?_
  have hv0 : v ≤ 0 := le_trans hv ht
  show Real.exp (ξ * (ω.1 (min (min v 0) 0) + a * max v 0)) = Real.exp (ξ * ω.1 v)
  rw [min_eq_left (min_le_right v 0), min_eq_left hv0, max_eq_right hv0, mul_zero, add_zero]

/-- On `(−∞, 0]` (in `u`-time) the line extension of the past of a good environment has the same clock `t(·)`. -/
theorem tClock_pastExt_pastMap (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) {v : ℝ}
    (hv : v ≤ 0) : tClock ξ a (pastExt a (pastMap ω)) v = tClock ξ a ω v := by
  set t₀ := tClock ξ a ω v with ht₀def
  have ht₀ : t₀ ≤ 0 := (tClock_le_iff hξ ha ω).2 (by rw [uClock_zero]; exact hv)
  have hu : uClock ξ a (pastExt a (pastMap ω)) t₀ = uClock ξ a ω t₀ := by
    rw [uClock_of_mem (pastExt_pastMap_mem_goodSet hω), uClock_of_mem hω,
      jInt_pastExt_pastMap ξ ω ht₀, jInt_pastExt_pastMap ξ ω le_rfl]
  have h2 : uClock ξ a ω t₀ = v := uClock_tClock hξ ha ω v
  have h3 := tClock_uClock hξ ha (pastExt a (pastMap ω)) t₀
  rwa [hu, h2] at h3

/-- `t(v)(Ψ_{u₀} ω) = t(u₀ + v)(ω) − t(u₀)(ω)` on `Ω_good`. -/
theorem tClock_uShift (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) (u₀ v : ℝ) :
    tClock ξ a (uShift ξ a u₀ ω) v = tClock ξ a ω (u₀ + v) - tClock ξ a ω u₀ := by
  rw [uShift, tClock_envFlow hξ ha hω, uClock_tClock hξ ha]

/-! ### Past durations -/

/-- `Σ_{i∈S} [t(c_i − u₀) − t(b_i − u₀)]` read off the line extension of the past data `η`. At
`η = pastMap (Ψ_{u₀} ω)` it equals `Σ_{i∈S} [t(c_i) − t(b_i)](ω)` when all `b_i, c_i ≤ u₀`
(`pastDur_pastMap_uShift`). -/
noncomputable def pastDur {ι : Type*} (ξ a : ℝ) (S : Finset ι) (b c : ι → ℝ) (u₀ : ℝ) (η : envSpace d) : ℝ :=
  ∑ i ∈ S, (tClock ξ a (pastExt a η) (c i - u₀) - tClock ξ a (pastExt a η) (b i - u₀))

theorem measurable_tClock_pastExt (hξ : 0 < ξ) (ha : 0 < a) (v : ℝ) :
    Measurable fun η : envSpace d => tClock ξ a (pastExt a η) v :=
  (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk (measurable_pastExt a))

theorem measurable_pastDur (hξ : 0 < ξ) (ha : 0 < a) {ι : Type*} (S : Finset ι) (b c : ι → ℝ) (u₀ : ℝ) :
    Measurable (pastDur (d := d) ξ a S b c u₀) :=
  Finset.measurable_sum S fun _ _ =>
    (measurable_tClock_pastExt hξ ha _).sub (measurable_tClock_pastExt hξ ha _)

theorem pastDur_pastMap_uShift (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) {ι : Type*}
    {S : Finset ι} {b c : ι → ℝ} {u₀ : ℝ} (hb : ∀ i ∈ S, b i ≤ u₀) (hc : ∀ i ∈ S, c i ≤ u₀) :
    pastDur ξ a S b c u₀ (pastMap (uShift ξ a u₀ ω)) =
      ∑ i ∈ S, (tClock ξ a ω (c i) - tClock ξ a ω (b i)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hη := uShift_mem_goodSet (ξ := ξ) hω u₀
  rw [tClock_pastExt_pastMap hξ ha hη (by linarith [hc i hi]),
    tClock_pastExt_pastMap hξ ha hη (by linarith [hb i hi]), tClock_uShift hξ ha hω, tClock_uShift hξ ha hω]
  ring_nf

/-! ### The interval and gap steps for finite families -/

section Steps

variable {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]

/-- The total duration `Σ_{i∈S} [t(c_i) − t(b_i)]`. -/
noncomputable def durSum {ι : Type*} (ξ a : ℝ) (S : Finset ι) (b c : ι → ℝ) (ω : envSpace d) : ℝ :=
  ∑ i ∈ S, (tClock ξ a ω (c i) - tClock ξ a ω (b i))

theorem measurable_durSum (hξ : 0 < ξ) (ha : 0 < a) {ι : Type*} (S : Finset ι) (b c : ι → ℝ) :
    Measurable (durSum (d := d) ξ a S b c) := by
  have h : ∀ v : ℝ, Measurable fun ω : envSpace d => tClock ξ a ω v := fun v =>
    (measurable_tClock_uncurry hξ ha).comp (measurable_const.prodMk measurable_id)
  exact Finset.measurable_sum S fun _ _ => (h _).sub (h _)

/-- **Gap step**: if all `b_i, c_i ≤ v ≤ u` and `E Y_g^κ ≤ K(1 + y^κ)` for the fresh start, then
`E_*[e^{−p Δ_S} Y_u^κ] ≤ K E_*[e^{−p Δ_S} (1 + Y_v^κ)]`. -/
theorem lintegral_durSum_gap_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (p : ℝ) {κ K : ℝ}
    (hK0 : 0 ≤ K)
    (hK : ∀ y : ℝ, 0 < y → ∀ g : ℝ, 0 ≤ g →
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ κ) ∂(driftBMLaw a 0) ≤ ENNReal.ofReal (K * (1 + y ^ κ)))
    {ι : Type*} (S : Finset ι) (b c : ι → ℝ) {v u : ℝ} (hb : ∀ i ∈ S, b i ≤ v) (hc : ∀ i ∈ S, c i ≤ v)
    (hvu : v ≤ u) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) * ENNReal.ofReal (yProc ξ a ω u ^ κ)
        ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) *
        ENNReal.ofReal (1 + yProc ξ a ω v ^ κ) ∂(palmLaw d a ξ μG) := by
  set X : envSpace d → ℝ≥0∞ := fun η => ENNReal.ofReal (Real.exp (-p * pastDur ξ a S b c v η))
  have hX : Measurable X :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_pastDur hξ ha S b c v)))
  have hXeq : ∀ ω ∈ goodSet d a, X (pastMap (uShift ξ a v ω)) =
      ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) := fun ω hω => by
    simp only [X, durSum, pastDur_pastMap_uShift hξ ha hω hb hc]
  have h := lintegral_uShift_lyapunov_le hξ ha hG v (sub_nonneg.2 hvu) hK0 hK hX
  rw [add_sub_cancel] at h
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) * ENNReal.ofReal (yProc ξ a ω u ^ κ)
        ∂(palmLaw d a ξ μG)
      = ∫⁻ ω, X (pastMap (uShift ξ a v ω)) * ENNReal.ofReal (yProc ξ a ω u ^ κ) ∂(palmLaw d a ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_goodSet_palmLaw] with ω hω
        rw [hXeq ω hω]
    _ ≤ ENNReal.ofReal K * ∫⁻ ω, X (pastMap (uShift ξ a v ω)) * ENNReal.ofReal (1 + yProc ξ a ω v ^ κ)
          ∂(palmLaw d a ξ μG) := h
    _ = ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) *
          ENNReal.ofReal (1 + yProc ξ a ω v ^ κ) ∂(palmLaw d a ξ μG) := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_goodSet_palmLaw] with ω hω
        rw [hXeq ω hω]

/-- **Interval step**: for `i₀ ∉ S` with `c_i ≤ b_{i₀}` (`i ∈ S`) and `c_{i₀} − b_{i₀} ≥ 1`,
`E_*[e^{−p Δ_{S ∪ {i₀}}} (1 + Y_{c_{i₀}}^{ν'})] ≤ K₁ e^{−λ'(c_{i₀} − b_{i₀})} E_*[e^{−p Δ_S} Y_{b_{i₀}}^{ν'}]`. -/
theorem lintegral_durSum_interval_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) {p p' : ℝ}
    (hp' : 0 < p') (hpp : p' < p) {ι : Type*} [DecidableEq ι] {S : Finset ι} {b c : ι → ℝ} {i₀ : ι}
    (hi₀ : i₀ ∉ S) (hlen : b i₀ + 1 ≤ c i₀) (hbS : ∀ i ∈ S, b i ≤ c i) (hcS : ∀ i ∈ S, c i ≤ b i₀) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a (insert i₀ S) b c ω)) *
        ENNReal.ofReal (1 + yProc ξ a ω (c i₀) ^ (lamA a p' / ξ)) ∂(palmLaw d a ξ μG) ≤
      ENNReal.ofReal (decayK1 a ξ p p' * Real.exp (-(lamA a p' * (c i₀ - b i₀)))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) *
          ENNReal.ofReal (yProc ξ a ω (b i₀) ^ (lamA a p' / ξ)) ∂(palmLaw d a ξ μG) := by
  set ν := lamA a p' / ξ
  set u₀ := b i₀
  set ℓ := c i₀ - b i₀
  have hℓ : 1 ≤ ℓ := by simp only [ℓ]; linarith
  have hu₀ℓ : u₀ + ℓ = c i₀ := by simp only [u₀, ℓ]; ring
  set X : envSpace d → ℝ≥0∞ := fun η => ENNReal.ofReal (Real.exp (-p * pastDur ξ a S b c u₀ η))
  have hX : Measurable X :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (measurable_pastDur hξ ha S b c u₀)))
  have hb' : ∀ i ∈ S, b i ≤ u₀ := fun i hi => (hbS i hi).trans (hcS i hi)
  have hXeq : ∀ ω ∈ goodSet d a, X (pastMap (uShift ξ a u₀ ω)) =
      ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) := fun ω hω => by
    simp only [X, durSum, pastDur_pastMap_uShift hξ ha hω hb' hcS]
  have h := lintegral_uShift_decay_le hξ ha hG u₀ hℓ hp' hpp hX
  rw [hu₀ℓ] at h
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a (insert i₀ S) b c ω)) *
        ENNReal.ofReal (1 + yProc ξ a ω (c i₀) ^ ν) ∂(palmLaw d a ξ μG)
      = ∫⁻ ω, X (pastMap (uShift ξ a u₀ ω)) *
          ENNReal.ofReal (Real.exp (-p * (tClock ξ a ω (c i₀) - tClock ξ a ω u₀)) *
            (1 + yProc ξ a ω (c i₀) ^ ν)) ∂(palmLaw d a ξ μG) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_goodSet_palmLaw] with ω hω
        have e1 : -p * durSum ξ a (insert i₀ S) b c ω =
            -p * durSum ξ a S b c ω + -p * (tClock ξ a ω (c i₀) - tClock ξ a ω u₀) := by
          simp only [durSum, Finset.sum_insert hi₀, u₀]; ring
        rw [hXeq ω hω, e1, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    _ ≤ _ := h
    _ = _ := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_goodSet_palmLaw] with ω hω
        rw [hXeq ω hω]

end Steps

/-! ### Proposition B3.5 -/

section Product

variable {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]

theorem decayK1_nonneg (ha : 0 < a) (hξ : 0 < ξ) {p p' : ℝ} (hp' : 0 < p') (hpp : p' < p) :
    0 ≤ decayK1 a ξ p p' := by
  unfold decayK1
  have := decayK0_nonneg ha.le hξ hp' hpp
  have h1 : 0 ≤ ξ ^ (2 * (lamA a p' / ξ)) := Real.rpow_nonneg hξ.le _
  have h2 : 0 ≤ (1 - Real.exp (-ξ)) ^ (-(lamA a p' / ξ)) := by
    refine Real.rpow_nonneg ?_ _
    have : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

/-- Stationarity of `Y` under `P_*`: `E_* φ(Y_u) = E_* φ(Y₀)`. -/
theorem lintegral_yProc_eq_zero (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) (u : ℝ)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (yProc ξ a ω u) ∂(palmLaw d a ξ μG) = ∫⁻ ω, φ (yProc ξ a ω 0) ∂(palmLaw d a ξ μG) := by
  have h := lintegral_past_yProc_zero_eq hξ ha hG u (X := fun _ => 1) measurable_const hφ
  simp only [one_mul] at h
  exact h.symm

/-- **The weighted invariant of Proposition B3.5**: for pairwise disjoint intervals `[b_i, c_i]` (`i ∈ S`) of length
`≥ 1` and `u ≥ c_i` (all `i`), `E_*[e^{−p Δ_S} Y_u^{ν'}] ≤ E_*[Y₀^{ν'}] ∏_{i∈S} K₂ K₁ e^{−λ'(c_i − b_i)}`, where
`Δ_S = Σ_{i∈S} [t(c_i) − t(b_i)]`, `ν' = λ'/ξ`, `λ' = λ_a(p')`, `K₁ = decayK1`, `K₂` a Lyapunov constant (B3.4). -/
theorem lintegral_durSum_mul_yProc_le (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) {p p' : ℝ}
    (hp' : 0 < p') (hpp : p' < p) {K₂ : ℝ} (hK₂0 : 0 ≤ K₂)
    (hK₂ : ∀ y : ℝ, 0 < y → ∀ g : ℝ, 0 ≤ g →
      ∫⁻ V, ENNReal.ofReal (fwdY ξ y V g ^ (lamA a p' / ξ)) ∂(driftBMLaw a 0) ≤
        ENNReal.ofReal (K₂ * (1 + y ^ (lamA a p' / ξ))))
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (b c : ι → ℝ) (hlen : ∀ i ∈ S, b i + 1 ≤ c i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) (u : ℝ) (hu : ∀ i ∈ S, c i ≤ u) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) *
        ENNReal.ofReal (yProc ξ a ω u ^ (lamA a p' / ξ)) ∂(palmLaw d a ξ μG) ≤
      (∫⁻ ω, ENNReal.ofReal (yProc ξ a ω 0 ^ (lamA a p' / ξ)) ∂(palmLaw d a ξ μG)) *
        ∏ i ∈ S, ENNReal.ofReal (K₂ * (decayK1 a ξ p p' * Real.exp (-(lamA a p' * (c i - b i))))) := by
  set ν := lamA a p' / ξ
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal (y ^ ν) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const ν)
  have hK₁ := decayK1_nonneg ha hξ hp' hpp
  revert hlen hdisj u
  refine Finset.induction_on_max_value b S ?_ ?_
  · intro _ _ u _
    simp only [durSum, Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      Finset.prod_empty, mul_one]
    exact (lintegral_yProc_eq_zero hξ ha hG u hφ).le
  · intro i₀ S hi₀ hmax ih hlen hdisj u hu
    have hlen₀ : b i₀ + 1 ≤ c i₀ := hlen i₀ (Finset.mem_insert_self _ _)
    have hcS : ∀ i ∈ S, c i ≤ b i₀ := fun i hi => by
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      rcases hdisj i (Finset.mem_insert_of_mem hi) i₀ (Finset.mem_insert_self _ _) hne with h | h
      · exact h
      · have := hmax i hi
        linarith
    have hbS : ∀ i ∈ S, b i ≤ c i := fun i hi => by
      have := hlen i (Finset.mem_insert_of_mem hi); linarith
    have hb' : ∀ i ∈ insert i₀ S, b i ≤ c i₀ := fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · linarith
      · have := hbS i hi; have := hcS i hi; linarith
    have hc' : ∀ i ∈ insert i₀ S, c i ≤ c i₀ := fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · have := hcS i hi; linarith
    have hgap := lintegral_durSum_gap_le hξ ha hG p hK₂0 hK₂ (insert i₀ S) b c hb' hc'
      (hu i₀ (Finset.mem_insert_self _ _)) (μG := μG)
    have hint := lintegral_durSum_interval_le hξ ha hG hp' hpp hi₀ hlen₀ hbS hcS (μG := μG)
    have hih := ih (fun i hi => hlen i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (b i₀) hcS
    refine hgap.trans ((mul_le_mul' le_rfl hint).trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hih)).trans
      (le_of_eq ?_)))
    rw [Finset.prod_insert hi₀, ENNReal.ofReal_mul hK₂0]
    ring

/-- **Proposition B3.5 (decay estimate; corrected (3.10))**: for `0 < p' < p` there is `C_* ≥ 0` such that for
every finite family of pairwise disjoint intervals `[b_i, c_i]` (`i ∈ S`; disjoint: `c_i ≤ b_j` or `c_j ≤ b_i` for
`i ≠ j`) of length `c_i − b_i ≥ 1`,
`E_* exp(−p Σ_{i∈S} [t(c_i) − t(b_i)]) ≤ ∏_{i∈S} C_* e^{−λ_a(p') (c_i − b_i)}`. -/
theorem decay_product (hξ : 0 < ξ) (ha : 0 < a) (hG : IsDilationInvariant μG) {p p' : ℝ} (hp' : 0 < p')
    (hpp : p' < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} (S : Finset ι) (b c : ι → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ a ω (c i) - tClock ξ a ω (b i))))
          ∂(palmLaw d a ξ μG) ≤
        ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(lamA a p' * (c i - b i)))) := by
  set ν := lamA a p' / ξ
  have hν : 0 ≤ ν := div_nonneg (lamA_pos ha.le hp').le hξ.le
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_lintegral_fwdY_rpow_le ha hξ hν
  have hK₁ := decayK1_nonneg ha hξ hp' hpp
  set I := ∫⁻ ω, ENNReal.ofReal (yProc ξ a ω 0 ^ ν) ∂(palmLaw d a ξ μG) with hIdef
  have hI : I < ∞ := lintegral_yProc_zero_rpow_palmLaw_lt_top hξ ha (by
    have : 0 < 1 + 2 * a / ξ := by positivity
    linarith)
  refine ⟨max 1 I.toReal * max 1 K₂ * decayK1 a ξ p p', by positivity, ?_⟩
  intro ι S b c hlen hdisj
  classical
  have := isProbabilityMeasure_palmLaw (μG := μG) hξ ha
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp
  obtain ⟨i₀, hi₀S, hmax⟩ := S.exists_max_image b hS
  set S' := S.erase i₀ with hS'def
  have hS' : S = insert i₀ S' := (Finset.insert_erase hi₀S).symm
  have hi₀ : i₀ ∉ S' := Finset.notMem_erase i₀ S
  have hlen₀ : b i₀ + 1 ≤ c i₀ := hlen i₀ hi₀S
  have hcS : ∀ i ∈ S', c i ≤ b i₀ := fun i hi => by
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    rcases hdisj i hiS i₀ hi₀S hne with h | h
    · exact h
    · have := hmax i hiS
      linarith
  have hbS : ∀ i ∈ S', b i ≤ c i := fun i hi => by
    have := hlen i (Finset.mem_of_mem_erase hi); linarith
  have hint := lintegral_durSum_interval_le hξ ha hG hp' hpp hi₀ hlen₀ hbS hcS (μG := μG)
  have hih := lintegral_durSum_mul_yProc_le hξ ha hG hp' hpp hK₂0 hK₂ S' b c
    (fun i hi => hlen i (Finset.mem_of_mem_erase hi))
    (fun i hi j hj hij => hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij) (b i₀) hcS
  -- drop the weight: `1 ≤ 1 + Y^{ν'}`
  have hdrop : ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ a ω (c i) - tClock ξ a ω (b i))))
        ∂(palmLaw d a ξ μG) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * durSum ξ a (insert i₀ S') b c ω)) *
        ENNReal.ofReal (1 + yProc ξ a ω (c i₀) ^ ν) ∂(palmLaw d a ξ μG) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_goodSet_palmLaw] with ω hω
    have hY : 0 ≤ yProc ξ a ω (c i₀) ^ ν := Real.rpow_nonneg (yProc_pos hξ ha hω _).le _
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + yProc ξ a ω (c i₀) ^ ν) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [← hS']
    calc ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ a ω (c i) - tClock ξ a ω (b i))))
        = ENNReal.ofReal (Real.exp (-p * durSum ξ a S b c ω)) * 1 := by rw [mul_one]; rfl
      _ ≤ _ := mul_le_mul' le_rfl h1
  refine hdrop.trans (hint.trans ((mul_le_mul' le_rfl hih).trans ?_))
  rw [hS', Finset.prod_insert hi₀]
  have hIeq : (∫⁻ ω, ENNReal.ofReal (yProc ξ a ω 0 ^ (lamA a p' / ξ)) ∂(palmLaw d a ξ μG)) =
      ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI.ne).symm
  rw [← mul_assoc, hIeq, ← ENNReal.ofReal_mul (mul_nonneg hK₁ (Real.exp_pos _).le)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal ?_)
  · have h1 : I.toReal ≤ max 1 I.toReal := le_max_right _ _
    have h2 : (1 : ℝ) ≤ max 1 K₂ := le_max_left _ _
    have h3 : 0 ≤ I.toReal := ENNReal.toReal_nonneg
    have he := (Real.exp_pos (-(lamA a p' * (c i₀ - b i₀)))).le
    have : decayK1 a ξ p p' * I.toReal ≤ max 1 I.toReal * max 1 K₂ * decayK1 a ξ p p' := by
      have h4 : I.toReal ≤ max 1 I.toReal * max 1 K₂ := by
        have : 0 ≤ max 1 I.toReal := le_trans zero_le_one (le_max_left _ _)
        nlinarith
      nlinarith
    nlinarith
  · have h1 : (1 : ℝ) ≤ max 1 I.toReal := le_max_left _ _
    have h2 : K₂ ≤ max 1 K₂ := le_max_right _ _
    have he := (Real.exp_pos (-(lamA a p' * (c i - b i)))).le
    have : K₂ * decayK1 a ξ p p' ≤ max 1 I.toReal * max 1 K₂ * decayK1 a ξ p p' := by
      have h3 : K₂ ≤ max 1 I.toReal * max 1 K₂ := by
        have : 0 ≤ max 1 K₂ := le_trans zero_le_one (le_max_left _ _)
        nlinarith
      nlinarith
    nlinarith

end Product

end ConformalDimension.Radial
