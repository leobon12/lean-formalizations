import StrongConfluence.CheLevel
import StrongConfluence.CrsMain

/-!
# The chaining, part (e): the lower bound

`Low ξ q ρ D N σ k g`: at the level `r = 2^{-k}`, for every `x` in the cube of radius `N`, every curve from `x` to the outside of `B_{5r}(x)` has `D̃(g)`-length at least `2^{-σk} s_r(x)`.

* `low_of`: deterministic. `x` lies in the cell of a site `z ∈ rℤ^d`, so the curve crosses `z + r·A(1,2)`; the cost is at least `e^{-βk} s_r(z)`, and `h_r(z)` is close to `h_r(x)`.
* `low_tail`: `P[Low k fails] ≤ C e^{-ck²/log(k+2)}`.
* **`exists_low_level`**: the random integer `M₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open NonposCharge.Proofs.S05Mta (bigBox mem_bigBox card_bigBox tl tl_pos tl_add patch absorb)
open StrongConfluence.Tkt StrongConfluence.Noi StrongConfluence.Lem StrongConfluence.Nrm StrongConfluence.Gbd StrongConfluence.Crs
open scoped ENNReal

namespace StrongConfluence.Che
variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- **The lower bound at the level `k`**, on the cube of radius `N` -/
def Low (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (N : ℕ) (σ : ℝ) (k : ℕ) (g : Dist (Space d)) : Prop :=
  ∀ x ∈ cbox (0 : Space d) N, ∀ (P : ℝ → Space d) (u v : ℝ), (nrm ξ ρ D g).toExtMetric.IsCurve P u v → P u = x → P v ∉ obox x (5 * 2⁻¹ ^ k) →
    ENNReal.ofReal ((2 : ℝ) ^ (-(σ * k)) * unit ξ q g (2⁻¹ ^ k) x) ≤ (nrm ξ ρ D g).toExtMetric.len P u v

/-- `x` is in the cell of its site, which is in the big box -/
theorem site_mem_bigBox {N k : ℕ} {x : Space d} (hx : x ∈ cbox (0 : Space d) N) : site (2⁻¹ ^ k) x ∈ bigBox d N k := mem_bigBox fun i => by
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hrk : (2 : ℝ)⁻¹ ^ k * 2 ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have h1 : |x i| ≤ N := by simpa using hx i
  have h3 : |(2 : ℝ)⁻¹ ^ k * (site (2⁻¹ ^ k) x i : ℝ)| ≤ N + 2⁻¹ ^ k := by
    have h4 := abs_le.1 (abs_site hr x i); have h5 := abs_le.1 h1
    change _ ≤ x i - 2⁻¹ ^ k * (site (2⁻¹ ^ k) x i : ℝ) ∧ x i - 2⁻¹ ^ k * (site (2⁻¹ ^ k) x i : ℝ) ≤ _ at h4
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hr] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 h2.le
  rw [mul_right_comm, hrk, one_mul, add_mul, hrk] at h4
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  nlinarith

/-- the deterministic step -/
theorem low_of {N k : ℕ} {σ β τ : ℝ} (hξ : 0 < ξ) {g : Dist (Space d)} (hg : Reg (nrm ξ ρ D g).toExtMetric) (hβ : β + ξ * τ ≤ σ * Real.log 2)
    (h1 : ∀ n ∈ bigBox d N k, ENNReal.ofReal (Real.exp (-(β * k))) ≤ ratio ξ q ρ D (latPt (2⁻¹ ^ k) n) (2⁻¹ ^ k) 1 (1 + 1) g)
    (h2 : ∀ x ∈ cbox (0 : Space d) N, |avg g (2⁻¹ ^ k) (latPt (2⁻¹ ^ k) (site (2⁻¹ ^ k) x)) - avg g (2⁻¹ ^ k) x| ≤ τ * k) : Low ξ q ρ D N σ k g := by
  intro x hx P u v hP hPu hPv
  by_cases hL : (nrm ξ ρ D g).toExtMetric.len P u v = ∞
  · rw [hL]; exact le_top
  set r : ℝ := 2⁻¹ ^ k with hr
  have hr0 : 0 < r := by positivity
  set z : Space d := latPt r (site r x) with hz
  have hs := unit_pos hr0 ξ q g z
  have hin : P u ∈ cbox z (r * 1) := fun i => by rw [hPu]; have := abs_site hr0 x i; linarith
  have hout : P v ∉ obox z (r * (1 + 1)) := fun h => hPv fun i => by
    have h3 := h i; have h4 := abs_site hr0 x i
    have h5 := abs_sub_le (P v i) (z i) (x i)
    rw [abs_sub_comm (z i)] at h5
    linarith
  obtain ⟨s, t, hs1, -, ht1, hc⟩ := exists_shCrossing hg hP hL hr0 one_pos (by norm_num : (1 : ℝ) < 1 + 1) hin hout
  have h3 : ENNReal.ofReal (Real.exp (-(β * k))) * ENNReal.ofReal (unit ξ q g r z) ≤ shCross (nrm ξ ρ D g).toExtMetric z r 1 (1 + 1) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hs).ne') (Or.inl ENNReal.ofReal_ne_top)).1 (h1 _ (site_mem_bigBox hx))
  refine le_trans ?_ (h3.trans (hc.cross_le.trans (eVariationOn.mono _ (Icc_subset_Icc hs1 ht1))))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := (abs_le.1 (h2 x hx)).1
  have h5 := mul_le_mul_of_nonneg_left h4 hξ.le
  have h6 := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) k)
  rw [Nrm.unit, Nrm.unit, Real.rpow_def_of_pos two_pos, mul_left_comm, mul_left_comm (Real.exp (-(β * k))), ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.rpow_nonneg hr0.le _)

/-- the tail of one shell at the threshold `e^{-βk}` -/
theorem shell_tail (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), AllChargeCovariance.IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ) (k : ℕ), 0 < r →
      P {ω | ratio ξ q ρ D z r 1 (1 + 1) (h ω) < ENNReal.ofReal (Real.exp (-(β * k)))} ≤ ENNReal.ofReal (C * tl c k) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := tail_ratio hd hξ hD 2
  obtain ⟨c₁, C₁, hc₁, hC₁, H'⟩ := rate_fixed hc₀ hC₀ one_pos le_rfl
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (Real.exp 1 / β)
  refine ⟨c₁ * β ^ 2, _, by positivity, add_pos hC₁ (Real.exp_pos (c₁ * β ^ 2 * (2 * (k₀ : ℝ) ^ 2))), fun {Ω _} P _ h hh z r k hr => ?_⟩
  refine patch (by positivity) hC₁ k₀ k prob_le_one fun hk => ?_
  have hv : Real.exp 1 ≤ β * k := by
    have h1 := (div_le_iff₀ hβ).1 (hk₀.trans (Nat.cast_le.2 hk)); linarith
  have hv0 : 0 < β * k := (Real.exp_pos _).trans_le hv
  refine (H P h hh z r 1 1 (β * k) hr one_pos one_pos le_rfl (by norm_num) hv0.le).trans (ENNReal.ofReal_le_ofReal ((H' _ hv).trans ?_))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
  have hl : 1 ≤ Real.log (β * k) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hv
  have hl' : Real.log (β * k) ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log hv0 (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : c₁ * (β * k) ^ 2 / Real.log ((k : ℝ) + 2) ≤ c₁ * (β * k) ^ 2 / Real.log (β * k) := div_le_div_of_nonneg_left (by positivity) (by linarith) hl'
  have e1 : -(c₁ * β ^ 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) = -(c₁ * (β * k) ^ 2 / Real.log ((k : ℝ) + 2)) := by ring
  have e2 : -c₁ * (β * k) ^ 2 / Real.log (β * k) = -(c₁ * (β * k) ^ 2 / Real.log (β * k)) := by ring
  rw [e1, e2]; linarith

variable [NeZero d] (K : NoiseKernel d)

/-- **the tail of one level** -/
theorem low_tail (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ), P {ω | ¬ Low ξ q ρ D N σ k (field S ω)} ≤ ENNReal.ofReal (C * tl c k) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set β : ℝ := min (σ * Real.log 2 / 2) 1 with hβ
  have hβ0 : 0 < β := by positivity
  set τ : ℝ := σ * Real.log 2 / 2 / ξ with hτ
  have hτ0 : 0 < τ := by positivity
  have hsum : β + ξ * τ ≤ σ * Real.log 2 := by
    have h1 : ξ * τ = σ * Real.log 2 / 2 := by rw [hτ]; field_simp
    have h2 : β ≤ σ * Real.log 2 / 2 := min_le_left _ _
    linarith
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := shell_tail hd hξ hD hβ0 (min_le_right _ _)
  obtain ⟨C₂, hC₂, H₂⟩ := absorb hc₁ (C := (2 * N + 5) ^ d * C₁) (q := d * Real.log 2) (by positivity) (by positivity)
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ := close_tail K N 1 hτ0
  refine ⟨min (c₁ / 2) c₃, C₂ + C₃, by positivity, by positivity, fun {Ω _ P} S k => ?_⟩
  have := isProb S
  set r : ℝ := 2⁻¹ ^ k with hr
  have hr0 : 0 < r := by positivity
  let E₁ := ⋃ n ∈ bigBox d N k, {ω | ratio ξ q ρ D (latPt r n) r 1 (1 + 1) (field S ω) < ENNReal.ofReal (Real.exp (-(β * k)))}
  have p₁ : P E₁ ≤ ENNReal.ofReal (C₂ * tl (c₁ / 2) k) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => H₁ P (field S) (isWholeSpaceField S) (latPt r n) r k hr0).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (H₂ k))
    calc _ ≤ ((2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k)) * (C₁ * tl c₁ k) := mul_le_mul_of_nonneg_right (card_bigBox d N k) (mul_pos hC₁ (tl_pos _ _)).le
      _ = _ := by rw [tl]; ring
  refine tl_add hC₂ hC₃ k (le_trans (measure_mono_ae ?_) (measure_union_le E₁ _)) p₁ (H₃ S ρ k)
  filter_upwards [nrm_reg hD S] with ω hω
  refine fun hnot : ¬ Low ξ q ρ D N σ k (field S ω) => ?_
  by_contra hn
  refine hnot (low_of hξ hω hsum (fun n hnn => not_lt.1 fun h => hn (Or.inl (mem_iUnion₂.2 ⟨n, hnn, h⟩))) fun x hx => ?_)
  by_contra hgt
  rw [not_le] at hgt
  refine hn (Or.inr ⟨x, hx, latPt r (site r x), fun i => ?_, k, Or.inl rfl, ?_⟩)
  · rw [Polynomial.eval_one, one_mul, abs_sub_comm]
    exact (abs_site hr0 x i).trans (by linarith)
  · rw [avg_pinned S ρ hr0, avg_pinned S ρ hr0, sub_sub_sub_cancel_right]
    exact hgt.trans_le (le_add_of_nonneg_left (abs_nonneg _))

/-- **The chaining, part (e).** For the working box `cbox 0 N` and `σ > 0` there is a measurable `M₀ : Ω → ℕ` with `P[M₀ > m] ≤ C e^{-cm²/log(m+2)}`, `c`, `C` free of the setup, such that almost surely
for all `k ≥ M₀`, `r = 2^{-k}`, and all `x` in the box, every curve from `x` to the outside of `B_{5r}(x)` has length at least `2^{-σk} s_r(x)`. -/
theorem exists_low_level (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ M₀ : Ω → ℕ, Measurable M₀ ∧
      (∀ m : ℕ, P {ω | m < M₀ ω} ≤ ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log (m + 2)))) ∧
      ∀ᵐ ω ∂P, ∀ k, M₀ ω ≤ k → ∀ x ∈ cbox (0 : Space d) N, ∀ (Q : ℝ → Space d) (u v : ℝ), (nrm ξ ρ D (field S ω)).toExtMetric.IsCurve Q u v → Q u = x → Q v ∉ obox x (5 * 2⁻¹ ^ k) →
        ENNReal.ofReal ((2 : ℝ) ^ (-(σ * k)) * unit ξ q (field S ω) (2⁻¹ ^ k) x) ≤ (nrm ξ ρ D (field S ω)).toExtMetric.len Q u v := by
  obtain ⟨c, C, hc, hC, H⟩ := low_tail K hd hξ hD N hσ
  obtain ⟨c', C', hc', hC', H'⟩ := exists_level hc hC
  refine ⟨c', C', hc', hC', fun {Ω _ P} S => ?_⟩
  obtain ⟨M₀, hm, ht, hae⟩ := H' P (fun k => {ω | ¬ Low ξ q ρ D N σ k (field S ω)}) (H S)
  exact ⟨M₀, hm, ht, hae.mono fun ω h k hk => not_not.1 (h k hk)⟩

end StrongConfluence.Che
