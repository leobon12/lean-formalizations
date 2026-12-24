import ChargeContinuity.B1Num
import ChargeContinuity.B1Mark

/-!
# `StB1`, part 4: the lower tail of displacements

* `ae_weyl`: `D_t^X = e^{tH_k}·D_t^{X_k}` for all `t ∈ T` at once.
* `level_bound`: at the level `k`, off a small probability, every path in `V` of diameter `≥ ρ` has `D_t^X`-length at least `2^{-kχ(t)} e^{-t(C(k+1)+v)} θ`, for all `t ∈ T`.
* **`main_of`**: `StA4 d K → StB1 d K`. The allowance is `pmin d c`, `c` a kernel radius: it depends on `d` and `K` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence Relation
open NonposCharge (Setup IsKernelRadius weylMet)
open NonposCharge.Proofs.S05Mta (bigBox mem_bigBox)
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B1
open Skel (IsFam Low TX Xk msh msh_pos IsPath Off StA4 StB1 IsPar)
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {T : Set ℝ} {θ : ℝ}

theorem ae_weyl (hD : IsFam K χ D) (hT : T.Countable) (h0 : ∀ t ∈ T, 0 < t) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ∈ T, Tkt.Reg (D t (Xk S k ω)).toExtMetric ∧ (D t (S.Hfine ω)).toExtMetric = weylMet (D t (Xk S k ω)).toExtMetric fun x => Real.exp (t * S.H 0 k x ω) := by
  have := Lem.isProb S
  refine (ae_ball_iff hT).2 fun t ht => ?_
  filter_upwards [A7.ae_reg (hD t (h0 t ht)) P _ (A2.isAdmissible_Xk S k), (hD t (h0 t ht)).weyl P _ (A2.isAdmissible_Xk S k)] with ω h1 h2
  refine ⟨h1, ExtMetric.ext fun p => ?_⟩
  have hw : Continuous fun x => Real.exp (t * S.sharp k ω x) := by fun_prop
  refine Eq.trans ?_ (Tkt.weylMet_val h1 hw (fun _ => Real.exp_pos _) p).symm
  have h3 := h2 (S.sharp k ω) p.1 p.2
  rwa [← A2.Hfine_eq S k ω] at h3

theorem level_bound (hd : 2 ≤ d) (hA4 : StA4 d K) {c : ℝ} (hc : IsKernelRadius K c) {V : Set (Space d)} (hV : IsCompact V) {ρ : ℝ} (hρ : 0 < ρ) : ∃ (k₀ : ℕ) (c₁ C₁ : ℝ), 0 < c₁ ∧ 0 < C₁ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsFam K χ D → T.Countable → (∀ t ∈ T, 0 < t) → Low K D T θ (pmin d c) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), k₀ ≤ k → 0 ≤ u →
        Off P (C₁ * Real.exp (C₁ * k) * Real.exp (-c₁ * 2 ^ k) + C₁ * Real.exp (-c₁ * u ^ 2 / (k + 1))) fun ω =>
          ∀ t ∈ T, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (S.Hfine ω)).toExtMetric Q v v' → MapsTo Q (Icc v v') V → ρ ≤ Metric.diam (Q '' Icc v v') →
            ENNReal.ofReal (Real.exp (-(t * (C₁ * (k + 1) + u)))) * ENNReal.ofReal (msh k ^ χ t * θ) ≤ (D t (S.Hfine ω)).toExtMetric.len Q v v' := by
  have hd0 : 0 < d := NeZero.pos d
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨N, hN, -⟩ := Gbd.exists_cbox_of_isBounded hV.isBounded
  obtain ⟨c₂, C₂, hc₂, hC₂, hsup⟩ := A2.H_sup_tail K hV.isBounded
  set δ : ℝ := ρ / (2 * d) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (5 / δ)
  set b : ℝ := Real.log 2 / 4 * (δ / 2) with hb
  have hb0 : 0 < b := by positivity
  set C₁ : ℝ := (2 * N + 5) ^ d * 2 + d * Real.log 2 + C₂ with hC₁
  have hdl : 0 ≤ d * Real.log 2 := by positivity
  have hN5 : (0 : ℝ) < (2 * N + 5) ^ d * 2 := by positivity
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨k₀, min b c₂, C₁, by positivity, hC₁0, fun χ D T θ hD hT h0 hlow {Ω _ P} S k u hk hu => ?_⟩
  have hr := msh_pos k
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hrk : msh k * 2 ^ k = 1 := by rw [msh, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hbig : 5 ≤ δ * 2 ^ k := by
    have h1 : (k₀ : ℝ) ≤ 2 ^ k := by
      have h2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      exact (by exact_mod_cast hk : (k₀ : ℝ) ≤ k).trans h2.le
    have h2 := (div_le_iff₀ hδ0).1 (hk₀.trans h1)
    linarith
  have hrδ : 5 * msh k ≤ δ := by
    have := mul_le_mul_of_nonneg_left hbig hr.le
    have e : msh k * (δ * 2 ^ k) = δ := by rw [mul_left_comm, hrk, mul_one]
    linarith
  set L : ℝ := δ / 2 * 2 ^ k with hL
  have hL0 : 0 < L := by positivity
  have hLr : L * msh k = δ / 2 := by rw [hL, mul_assoc, mul_comm (2 ^ k), hrk, mul_one]
  have p₁ := box_tail hd hA4 hc hD hT h0 hlow S k N hL0
  have p₂ := hsup S k u hu
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans ((add_le_add p₁ p₂).trans ?_))
  · filter_upwards [ae_weyl hD hT h0 S k] with ω hω
    intro hbad
    by_contra hn
    refine hbad fun t ht Q v v' hQ hQV hdiam => ?_
    obtain ⟨hE, he⟩ := hω t ht
    have hH : ∀ x ∈ V, -(C₂ * (k + 1) + u) ≤ S.H 0 k x ω := fun x hx => by
      by_contra hlt
      refine hn (Or.inr ⟨x, hx, ?_⟩)
      have := neg_abs_le (S.H 0 k x ω)
      linarith [not_le.1 hlt]
    obtain ⟨s, hs, s', hs', i, hi⟩ := exists_far hd0 hρ hdiam
    have hw : Continuous fun x => Real.exp (t * S.H 0 k x ω) := (by fun_prop : Continuous fun x => Real.exp (t * S.sharp k ω x))
    obtain ⟨hQ1, hQ2⟩ := hQ
    rw [he] at hQ1 hQ2 ⊢
    refine le_len (N := N) (L := L) (B := bad χ D T θ S k ω) hE hw (fun _ => Real.exp_pos _) hr hrδ (by linarith) (fun x hx j => by simpa using hN hx j) (fun x hx => Real.exp_le_exp.2 ?_)
      (fun z hz => not_lt.1 fun h => hz ⟨t, ht, h⟩) (fun x y hx hxN hxy j => ?_) hQ1 hQ2 hQV hs hs' hi
    · have h1 := mul_le_mul_of_nonneg_left (hH x hx) (h0 t ht).le
      have h2 : C₂ * ((k : ℝ) + 1) ≤ C₁ * (k + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add_left h2 u) (h0 t ht).le
      linarith
    · by_contra hge
      refine hn (Or.inl ⟨x, mem_bigBox fun j => ?_, y, hx, hxy, j, not_lt.1 hge⟩)
      have h3 : |msh k * (x j : ℝ)| ≤ N + msh k := hxN j
      rw [abs_mul, abs_of_pos hr] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 h2k.le
      have e1 : msh k * |(x j : ℝ)| * 2 ^ k = |(x j : ℝ)| := by rw [mul_right_comm, hrk, one_mul]
      have e2 : (N + msh k) * 2 ^ k = N * 2 ^ k + 1 := by rw [add_mul, hrk]
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      rw [e1, e2] at h4; nlinarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
    · refine mul_le_mul (mul_le_mul (by linarith) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) k.cast_nonneg)) (Real.exp_pos _).le hC₁0.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have e : -(Real.log 2 / 4) * L = -(b * 2 ^ k) := by rw [hL, hb]; ring
      rw [e, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) h2k.le)
    · refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC₁0.le
      rw [neg_mul, neg_mul]
      exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg u))) (by positivity)

/-- **`StB1`** from `StA4` -/
theorem main_of (hA4 : StA4 d K) : StB1 d K := by
  intro hd
  obtain ⟨c, hc⟩ := Noi.exists_kernelRadius K
  refine ⟨pmin d c, pmin_pos d c, fun b Λ V ρ hV hρ => ?_⟩
  obtain ⟨k₀, c₁, C₁, hc₁, hC₁, h⟩ := level_bound hd hA4 hc hV hρ
  -- the path costs at least `θ exp(-b'(C₁(k+1) + s) - k log 2 · Λ')`; take `s = u/(2b')`
  set b' : ℝ := max b 1 with hb'
  have hb1 : 1 ≤ b' := le_max_right _ _
  have hb0 : 0 < b' := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := 2 * (b' * C₁ + Real.log 2 * |Λ|) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨c₀, C₀, hc₀, hC₀, hlev⟩ := exists_level k₀ (B := B) (c₁ := min c₁ (c₁ / (2 * b') ^ 2)) (C₁ := C₁) hB0 (by positivity) hC₁
  refine ⟨c₀, C₀, hc₀, hC₀, fun χ D T θ hpar hθ _ hlow {Ω _ P} S u hu => ?_⟩
  have := Lem.isProb S
  rcases hlev u hu with ⟨k, hk, hBk, hle⟩ | h1
  swap
  · exact Skel.off_of_one_le h1 _
  have hs : 0 ≤ u / (2 * b') := by positivity
  refine ((h χ D T θ hpar.fam hpar.countable hpar.pos hlow S k (u / (2 * b')) hk hs).le (le_trans (add_le_add ?_ ?_) hle)).mono fun ω hω t ht Q v v' hQ hQV hdiam => (le_trans ?_ (hω t ht Q v v' hQ hQV hdiam))
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))) hC₁.le
    have e : -c₁ * (u / (2 * b')) ^ 2 = -(c₁ / (2 * b') ^ 2 * u ^ 2) := by rw [div_pow]; ring
    rw [e, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg u))
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : msh k ^ χ t = Real.exp (-(k * Real.log 2) * χ t) := by
      rw [Real.rpow_def_of_pos (msh_pos k), msh, Real.log_pow, Real.log_inv]; ring_nf
    rw [e1, ← mul_assoc, ← Real.exp_add, mul_comm θ]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hθ.le
    have ht0 := hpar.pos t ht
    have htb : t ≤ b' := (hpar.le t ht).trans (le_max_left _ _)
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have h2 : t * (C₁ * (k + 1) + u / (2 * b')) ≤ b' * (C₁ * (k + 1)) + u / 2 := by
      calc _ ≤ b' * (C₁ * (k + 1) + u / (2 * b')) := mul_le_mul_of_nonneg_right htb (by positivity)
        _ = _ := by field_simp
    have h3 : k * Real.log 2 * χ t ≤ (k + 1) * (Real.log 2 * |Λ|) := by
      have h4 : χ t ≤ |Λ| := (le_abs_self _).trans ((hpar.chi t ht).trans (le_abs_self _))
      calc _ ≤ k * Real.log 2 * |Λ| := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ (k + 1) * Real.log 2 * |Λ| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl.le) (abs_nonneg _)
        _ = _ := by ring
    have h5 : B * (k + 1) = 2 * (b' * (C₁ * (k + 1))) + 2 * ((k + 1) * (Real.log 2 * |Λ|)) := by rw [hB]; ring
    linarith

end ChargeContinuity.B1
