import StrongConfluence.ChnDet
import StrongConfluence.CheLevel
import StrongConfluence.AttCurve
import StrongConfluence.GbdMain

/-!
# The chaining, (a) to (d)

`Chained … S R M L L' σ k ω`: the clauses (a) to (d) at the level `k`, `r = 2^{-k}`; working cube `cbox 0 L`, testing cube `cbox 0 L'`.

* **`chaining`**: first `R`, `M` and the polynomial `Π` (`Pol R`), then for all `L < L'` and `σ > 0` constants `c`, `C`, then for every setup a random integer `M₀` with `P(M₀ > m) ≤ C e^{-cm²/log(m+2)}` such that a.s. `Chained` holds for all `k ≥ M₀`.
* `max_levels`: the maximum of two random integers of this kind, for the clause (e).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric StrongConfluence.Noi StrongConfluence.Nrm StrongConfluence.Lem StrongConfluence.Msh StrongConfluence.Usa
open NonposCharge hiding cbox_mono isCompact_cbox
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP.Perc
open AllChargeCovariance hiding intDist
open NonposCharge.Proofs.S05Mta (tl tl_pos tl_add patch)
open scoped ENNReal

namespace StrongConfluence.Chn

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- **The chaining, part (a) to (d) at the level `k`.** `s_r(x) = Nrm.unit ξ q (field S ω) (2⁻¹ ^ k) x`; curves of the metric `D(h) = Nrm.nrm ξ ρ D (field S ω)`. -/
structure Chained (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M L L' σ : ℝ) (k : ℕ) (ω : Ω) : Prop where
  /-- (a): bad `∗`-clusters have at most `k²` vertices, the exterior of the testing cube declared good -/
  clusters_good : Lat.ClusterBound (goodX ξ q ρ D S R M L' k ω) (k ^ 2)
  /-- (a) for the labeling "eligible" -/
  clusters_elig : Lat.ClusterBound (eligX ξ q ρ D S R M L' k ω) (k ^ 2)
  /-- the cubes `cbox x (Π(k) r)`, `x` in the working cube, are in the testing cube -/
  inside : Inside R L L' k
  /-- (b): every point has a representative -/
  exists_rep : ∀ x, ∃ z, IsRep ξ q ρ D S R M L' k ω x z
  /-- (b): representatives are eligible -/
  rep_eligible : ∀ x ∈ cbox (0 : Space d) L, ∀ z, IsRep ξ q ρ D S R M L' k ω x z → z ∈ eligible ξ q ρ D S R M k ω
  /-- (c), the links: any two representatives of `x` at the levels `k`, `k + 1` -/
  link : ∀ x ∈ cbox (0 : Space d) L, ∀ z w, IsRep ξ q ρ D S R M L' k ω x z → IsRep ξ q ρ D S R M L' (k + 1) ω x w → ∃ (γ : ℝ → Space d) (ℓ : ℝ),
    Att.Connects (nrm ξ ρ D (field S ω)).toExtMetric (cbox x (Pol R k * 2⁻¹ ^ k)) (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S (k + 1) w ω) (ENNReal.ofReal ((2 : ℝ) ^ (σ * k) * unit ξ q (field S ω) (2⁻¹ ^ k) x)) γ 0 ℓ
  /-- (d): any two representatives at the level `k` of points at distance `≤ k² r` -/
  join : ∀ x ∈ cbox (0 : Space d) L, ∀ y ∈ cbox x ((k : ℝ) ^ 2 * 2⁻¹ ^ k), ∀ z w, IsRep ξ q ρ D S R M L' k ω x z → IsRep ξ q ρ D S R M L' k ω y w → ∃ (γ : ℝ → Space d) (ℓ : ℝ),
    Att.Connects (nrm ξ ρ D (field S ω)).toExtMetric (cbox x (Pol R k * 2⁻¹ ^ k)) (mpt ξ q ρ D S k z ω) (mpt ξ q ρ D S k w ω) (ENNReal.ofReal ((2 : ℝ) ^ (σ * k) * unit ξ q (field S ω) (2⁻¹ ^ k) x)) γ 0 ℓ

/-! ### The large level -/

theorem tendsto_poly (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ n * a ^ k) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one n (by rwa [abs_of_pos ha])).comp (tendsto_add_atTop_nat 1)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ a]
  field_simp

theorem eventually_inside {R L L' : ℝ} (hR : 0 ≤ R) (hL : L < L') : ∀ᶠ k in atTop, Inside R L L' k := by
  have h := (tendsto_poly 2 (a := 2⁻¹) (by norm_num) (by norm_num)).const_mul (10 + R)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (sub_pos.2 hL))] with k hk
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : Pol R k ≤ (10 + R) * ((k : ℝ) + 1) ^ 2 := by unfold Pol; nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ k)
  unfold Inside; linarith

theorem eventually_cost (A : ℝ) {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ k : ℕ in atTop, 2 * (A * ((k : ℝ) + 1) ^ 4) ≤ (2 : ℝ) ^ (σ / 2 * k) := by
  have ha : (2 : ℝ) ^ (-(σ / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h := (tendsto_poly 4 (Real.rpow_pos_of_pos two_pos _) ha).const_mul (2 * A)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with k hk
  have h1 : ((2 : ℝ) ^ (-(σ / 2))) ^ k * (2 : ℝ) ^ (σ / 2 * k) = 1 := by
    rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos]; ring_nf; exact Real.rpow_zero _
  have h2 := mul_le_mul_of_nonneg_right hk.le (Real.rpow_nonneg two_pos.le (σ / 2 * k))
  calc 2 * (A * ((k : ℝ) + 1) ^ 4) = 2 * A * (((k : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ (-(σ / 2))) ^ k) * (2 : ℝ) ^ (σ / 2 * k) := by linear_combination (-(2 * A * ((k : ℝ) + 1) ^ 4)) * h1
    _ ≤ _ := by rwa [one_mul] at h2

/-! ### The bad events -/

/-- the coarse field near `x` is at most `h_r(x) + τ k` -/
def Close (S : Setup K P) (R L τ : ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∀ x ∈ cbox (0 : Space d) L, ∀ y ∈ cbox x (Pol R k * 2⁻¹ ^ k), H S (2⁻¹ ^ k) ω y ≤ avg (field S ω) (2⁻¹ ^ k) x + τ * k ∧ H S (2⁻¹ ^ (k + 1)) ω y ≤ avg (field S ω) (2⁻¹ ^ k) x + τ * k

variable (K) in
theorem close_prob (R L : ℝ) {τ : ℝ} (hτ : 0 < τ) (ρ : PinDensity (Space d)) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ), P {ω | ¬ Close S R L τ k ω} ≤ ENNReal.ofReal (C * tl c k) := by
  obtain ⟨c, C, hc, hC, h⟩ := Gbd.close_tail K ⌈L⌉₊ (5 * (Polynomial.X + 1) ^ 2 + Polynomial.C (5 + R)) hτ
  refine ⟨c, C, hc, hC, fun {Ω _ P} S k => (measure_mono fun ω hω => ?_).trans (h S ρ k)⟩
  have hr : ∀ j : ℕ, (0 : ℝ) < 2⁻¹ ^ j := fun j => by positivity
  by_contra hcon
  refine hω fun x hx y hy => ?_
  have key : ∀ j, (j = k ∨ j = k + 1) → H S (2⁻¹ ^ j) ω y ≤ avg (field S ω) (2⁻¹ ^ k) x + τ * k := fun j hj => by
    by_contra h1
    refine hcon ⟨x, cbox_mono 0 (Nat.le_ceil L) hx, y, fun i => (hy i).trans_eq ?_, j, hj, ?_⟩
    · simp only [Pol, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]; ring
    · rw [Gbd.Hpin_apply, Gbd.avg_pinned S ρ (hr k) x, sub_sub_sub_cancel_right]
      have h2 := le_abs_self (H S (2⁻¹ ^ j) ω y - avg (field S ω) (2⁻¹ ^ k) x)
      have h3 := abs_nonneg (avg (pinned S ρ ω) (2⁻¹ ^ j) y - (avg (field S ω) (2⁻¹ ^ k) x - field S ω ρ.toFun))
      linarith [not_le.1 h1]
  exact ⟨key k (Or.inl rfl), key (k + 1) (Or.inr rfl)⟩

/-- the good event of the level `k` -/
def Nice (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (S : Setup K P) (R M L L' τ : ℝ) (k : ℕ) (ω : Ω) : Prop :=
  Lat.ClusterBound (goodX ξ q ρ D S R M L' k ω) (k ^ 2) ∧ Lat.ClusterBound (eligX ξ q ρ D S R M L' k ω) (k ^ 2) ∧ Close S R L τ k ω

/-- the form of `Usa.clusterBound_tail` which is used -/
def ClusterTail (K : NoiseKernel d) (ξ q : ℝ) (ρ : PinDensity (Space d)) (D : Dist (Space d) → LSCMetric (Space d)) (R M : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k n : ℕ) (y : Space d) (L : ℝ), 0 ≤ L →
    P {ω | ¬ Lat.ClusterBound (good ξ q ρ D S R M k ω ∪ (boxSites k y L : Set (Zd d))ᶜ) n} ≤ ENNReal.ofReal ((2 * L + 1) ^ d * 2 ^ (d * k) * Real.exp (-1 * (n + 1 : ℕ))) ∧
    P {ω | ¬ Lat.ClusterBound (eligible ξ q ρ D S R M k ω ∪ (boxSites k y L : Set (Zd d))ᶜ) n} ≤ ENNReal.ofReal ((2 * L + 1) ^ d * 2 ^ (d * k) * Real.exp (-1 * (n + 1 : ℕ)))

theorem nice_prob {R M : ℝ} (hT : ClusterTail K ξ q ρ D R M) (L : ℝ) {L' τ : ℝ} (hL' : 0 ≤ L') (hτ : 0 < τ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
    P {ω | ¬ Nice ξ q ρ D S R M L L' τ k ω} ≤ ENNReal.ofReal (C * tl c k) := by
  obtain ⟨c₁, C₁, h1, h2, h3⟩ := close_prob K R L hτ ρ
  obtain ⟨c₂, C₂, h4, h5, h6⟩ := Gbd.exists_tl one_pos (C := (2 * L' + 1) ^ d) (q := d * Real.log 2) (by positivity) (by positivity)
  have h7 : ∀ k : ℕ, (2 * L' + 1) ^ d * 2 ^ (d * k) * Real.exp (-1 * ((k ^ 2 + 1 : ℕ) : ℝ)) ≤ C₂ * tl c₂ k := fun k => by
    refine le_trans ?_ (h6 k)
    have e : (2 : ℝ) ^ (d * k) = Real.exp (d * Real.log 2 * k) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]; push_cast; ring_nf
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    push_cast; linarith
  refine ⟨min (min c₂ c₂) c₁, C₂ + C₂ + C₁, lt_min (lt_min h4 h4) h1, by positivity, fun {Ω _ P} S k => ?_⟩
  have h8 := hT S k (k ^ 2) (0 : Space d) L' hL'
  have h9 := h8.1.trans (ENNReal.ofReal_le_ofReal (h7 k))
  have h10 := h8.2.trans (ENNReal.ofReal_le_ofReal (h7 k))
  refine tl_add (by positivity) h2 k ?_ (tl_add h5 h5 k (measure_union_le _ _) h9 h10) (h3 S k)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra h
  simp only [mem_union, not_or] at h
  exact hω ⟨not_not.1 h.1.1, not_not.1 h.1.2, not_not.1 h.2⟩

/-! ### One realization -/

omit [NeZero d] in
theorem curve_of_lt {E : ExtMetric (Space d)} {V : Set (Space d)} {x y : Space d} {c : ℝ≥0∞} (h : intDist E V x y < c) : ∃ (γ : ℝ → Space d) (ℓ : ℝ), Att.Connects E V x y c γ 0 ℓ := by
  obtain ⟨γ, ℓ, h1, h2, h3, h4⟩ := Tkt.exists_arc_lt h
  exact ⟨γ, ℓ, h1.isCurve, h2, h3, h1.mapsTo, by rw [h1.len]; exact h4.le⟩

/-- the constant of the cost -/
def Cst (d : ℕ) (ξ q M : ℝ) : ℝ := M + Lam d * M * (1 + (2⁻¹ : ℝ) ^ (ξ * q))

omit [NeZero d] in
theorem unit_eq (hξ : 0 < ξ) (g : Dist (Space d)) (σ : ℝ) (k : ℕ) (x : Space d) : ((2⁻¹ : ℝ) ^ k) ^ (ξ * q) * Real.exp (ξ * (avg g (2⁻¹ ^ k) x + σ * Real.log 2 / (2 * ξ) * k)) = (2 : ℝ) ^ (σ / 2 * k) * unit ξ q g (2⁻¹ ^ k) x := by
  rw [Nrm.unit, mul_add, Real.exp_add, Real.rpow_def_of_pos two_pos (σ / 2 * k)]
  have e : ξ * (σ * Real.log 2 / (2 * ξ) * k) = Real.log 2 * (σ / 2 * k) := by field_simp
  rw [e]; ring

theorem half_lt {A σ s : ℝ} {k : ℕ} (hs : 0 < s) (h : 2 * (A * ((k : ℝ) + 1) ^ 4) ≤ (2 : ℝ) ^ (σ / 2 * k)) {b : ℝ} (hb : b ≤ A * ((k : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ (σ / 2 * k) * s)) : ENNReal.ofReal b < ENNReal.ofReal ((2 : ℝ) ^ (σ * k) * s) := by
  have h1 : (0 : ℝ) < 2 ^ (σ / 2 * k) := Real.rpow_pos_of_pos two_pos _
  have h2 : (2 : ℝ) ^ (σ * k) = 2 ^ (σ / 2 * k) * 2 ^ (σ / 2 * k) := by rw [← Real.rpow_add two_pos]; ring_nf
  have h3 : 0 < (2 : ℝ) ^ (σ / 2 * k) * s := by positivity
  rw [h2]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hb.trans_lt ?_)
  nlinarith [mul_le_mul_of_nonneg_right h h3.le, mul_pos h1 h3]

theorem chained_of_nice (hd : 2 ≤ d) (hξ : 0 < ξ) {S : Setup K P} {R M L L' σ : ℝ} (hR : 1 / 10 ≤ R) (hM : 0 ≤ M) {k : ℕ} {ω : Ω} (hc : ∀ k, CostAt ξ q ρ D S k ω) (hI : Inside R L L' k)
    (hk : 2 * (Cst d ξ q M * ((k : ℝ) + 1) ^ 4) ≤ (2 : ℝ) ^ (σ / 2 * k)) (h : Nice ξ q ρ D S R M L L' (σ * Real.log 2 / (2 * ξ)) k ω) (h' : Nice ξ q ρ D S R M L L' (σ * Real.log 2 / (2 * ξ)) (k + 1) ω) :
    Chained ξ q ρ D S R M L L' σ k ω := by
  have hL := Lam_pos (d := d)
  have ha : (0 : ℝ) < 2⁻¹ ^ (ξ * q) := by positivity
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hu := fun x => unit_pos (r := 2⁻¹ ^ k) (by positivity) ξ q (field S ω) x
  have h2 := fun x : Space d => mul_pos (Real.rpow_pos_of_pos two_pos (σ / 2 * k)) (hu x)
  refine ⟨h.1, h.2.1, hI, exists_rep hd h.2.1, fun x hx z hz => rep_eligible (by linarith) hI hx hz, fun x hx z w hz hw => ?_, fun x hx y hy z w hz hw => ?_⟩
  · refine curve_of_lt ((link_det hd hR hM hI h'.1 (hc k) (hc (k + 1)) hx hz hw (h.2.2 x hx)).trans_lt (half_lt (hu x) hk ?_))
    have e : ((2⁻¹ : ℝ) ^ (k + 1)) ^ (ξ * q) = (2⁻¹ ^ k) ^ (ξ * q) * 2⁻¹ ^ (ξ * q) := by rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)]
    rw [e, mul_right_comm ((2⁻¹ ^ k : ℝ) ^ (ξ * q)) (2⁻¹ ^ (ξ * q)), unit_eq hξ]
    have h3 := h2 x
    set B := (2 : ℝ) ^ (σ / 2 * k) * unit ξ q (field S ω) (2⁻¹ ^ k) x
    unfold Cst
    have h4 : B * M ≤ M * ((k : ℝ) + 1) ^ 4 * B := by nlinarith [mul_nonneg h3.le hM]
    have h5 : 0 ≤ Lam d * M * ((k : ℝ) + 1) ^ 4 * B := by positivity
    nlinarith
  · refine curve_of_lt ((join_det hd hR hM hI h.1 (hc k) hx hy hz hw fun p hp => (h.2.2 x hx p hp).1).trans_lt (half_lt (hu x) hk ?_))
    rw [unit_eq hξ]
    have h3 := h2 x
    set B := (2 : ℝ) ^ (σ / 2 * k) * unit ξ q (field S ω) (2⁻¹ ^ k) x
    unfold Cst
    have h4 : 0 ≤ M * ((k : ℝ) + 1) ^ 4 * B := by positivity
    have h5 : 0 ≤ Lam d * M * 2⁻¹ ^ (ξ * q) * ((k : ℝ) + 1) ^ 4 * B := by positivity
    nlinarith

/-! ### The theorem -/

theorem exists_poly (R : ℝ) : ∃ Q : Polynomial ℝ, ∀ k : ℕ, Q.eval (k : ℝ) = Pol R k :=
  ⟨5 * (Polynomial.X + 1) ^ 2 + Polynomial.C (5 + R), fun k => by
    simp only [Pol, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]; ring⟩

variable (K) in
/-- **The chaining, clauses (a) to (d).** `R`, `M` (so the marks, the labelings and the polynomial `Π = Pol R`) depend on the model only; then come the cubes `L < L'` and `σ`; then `c`, `C`, for all setups at once; then the random integer `M₀`. -/
theorem chaining (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) : ∃ R M : ℝ, 4 < R ∧ 1 ≤ M ∧ ∀ {L L' σ : ℝ}, 0 ≤ L → L < L' → 0 < σ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∃ M₀ : Ω → ℕ, Measurable M₀ ∧ (∀ m : ℕ, P {ω | m < M₀ ω} ≤ ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log (m + 2)))) ∧
      ∀ᵐ ω ∂P, ∀ k, M₀ ω ≤ k → Chained ξ q ρ D S R M L L' σ k ω := by
  obtain ⟨R₀, h⟩ := clusterBound_tail (ρ := ρ) K hd hD 1
  obtain ⟨M₁, h⟩ := h (max R₀ 5) (le_max_left _ _)
  have hR : (5 : ℝ) ≤ max R₀ 5 := le_max_right _ _
  have hM : (1 : ℝ) ≤ max M₁ 1 := le_max_right _ _
  have hT : ClusterTail K ξ q ρ D (max R₀ 5) (max M₁ 1) := h _ (le_max_left _ _)
  refine ⟨max R₀ 5, max M₁ 1, by linarith, hM, fun {L L' σ} hL hLL hσ => ?_⟩
  set R := max R₀ 5
  set M := max M₁ 1
  have hτ : 0 < σ * Real.log 2 / (2 * ξ) := by have := Real.log_pos one_lt_two; positivity
  obtain ⟨c, C, hc, hC, h1⟩ := nice_prob hT L (hL.trans hLL.le) hτ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((eventually_inside (R := R) (by linarith) hLL).and (eventually_cost (Cst d ξ q M) hσ))
  obtain ⟨c', C', hc', hC', h2⟩ := Che.exists_level hc (C := C + Real.exp (c * (2 * (k₀ : ℝ) ^ 2))) (by positivity)
  refine ⟨c', C', hc', hC', fun {Ω _ P} S => ?_⟩
  have := isProb S
  obtain ⟨M₀, h3, h4, h5⟩ := h2 P (fun k => {ω | k₀ ≤ k → ¬ Nice ξ q ρ D S R M L L' (σ * Real.log 2 / (2 * ξ)) k ω}) fun k =>
    patch hc hC k₀ k prob_le_one fun hk => (measure_mono fun ω (hω : k₀ ≤ k → ¬ Nice ξ q ρ D S R M L L' (σ * Real.log 2 / (2 * ξ)) k ω) => hω hk).trans (h1 S k)
  refine ⟨M₀, h3, h4, ?_⟩
  filter_upwards [h5, ae_costAt hD hξ.le S] with ω h6 h7 k hk
  have h8 : ∀ j, M₀ ω ≤ j → k₀ ≤ j ∧ Nice ξ q ρ D S R M L L' (σ * Real.log 2 / (2 * ξ)) j ω := fun j hj => by
    have h9 := h6 j hj
    simp only [Classical.not_imp, not_not] at h9
    exact h9
  exact chained_of_nice hd hξ (by linarith) (by linarith) h7 (hk₀ k (h8 k hk).1).1 (hk₀ k (h8 k hk).1).2 (h8 k hk).2 (h8 (k + 1) (by omega)).2

omit [NeZero d] in
/-- **The maximum of two random integers**: for the join of (a) to (d) with (e). -/
theorem max_levels {c₁ C₁ c₂ C₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) {M₁ M₂ : Ω → ℕ} {A₁ A₂ : ℕ → Ω → Prop} (m₁ : Measurable M₁) (m₂ : Measurable M₂) (t₁ : ∀ m : ℕ, P {ω | m < M₁ ω} ≤ ENNReal.ofReal (C₁ * tl c₁ m))
    (t₂ : ∀ m : ℕ, P {ω | m < M₂ ω} ≤ ENNReal.ofReal (C₂ * tl c₂ m)) (a₁ : ∀ᵐ ω ∂P, ∀ k, M₁ ω ≤ k → A₁ k ω) (a₂ : ∀ᵐ ω ∂P, ∀ k, M₂ ω ≤ k → A₂ k ω) :
    ∃ M₀ : Ω → ℕ, Measurable M₀ ∧ (∀ m : ℕ, P {ω | m < M₀ ω} ≤ ENNReal.ofReal ((C₁ + C₂) * tl (min c₁ c₂) m)) ∧ ∀ᵐ ω ∂P, ∀ k, M₀ ω ≤ k → A₁ k ω ∧ A₂ k ω :=
  ⟨fun ω => max (M₁ ω) (M₂ ω), m₁.max m₂, fun m => tl_add h₁ h₂ m ((measure_mono (t := {ω | m < M₁ ω} ∪ {ω | m < M₂ ω}) fun ω (hω : m < max (M₁ ω) (M₂ ω)) => show m < M₁ ω ∨ m < M₂ ω from lt_max_iff.1 hω).trans (measure_union_le _ _)) (t₁ m) (t₂ m),
    by filter_upwards [a₁, a₂] with ω h h' k hk using ⟨h k ((le_max_left _ _).trans hk), h' k ((le_max_right _ _).trans hk)⟩⟩

end StrongConfluence.Chn
