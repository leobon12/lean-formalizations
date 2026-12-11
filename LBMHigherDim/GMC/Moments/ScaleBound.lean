import LBMHigherDim.GMC.Moments.PointBound

/-!
# Lemma A.4: the ball bound near the origin, uniform in the scale (blueprint L1, Lemma A.4; GMC-7; slice L3's F3)

For a normalized LGF and `0 < α < √(2d)`, a.s., for every `ε' > 0` there is `C` with
`Ψ_α(h)(B(y,r)) ≤ C s^{√(2d)α − ε'} r^{a_α − ε'}` for all `s ∈ (0,1]`, `r ∈ (0,s]`, `y ∈ B(0,s)`,
`a_α = d + α²/2 − √(2d)α`.

Proof (blueprint, single index `N = k + m`): scaling at `0` by `c_k = 2^{−k}` (Prop 3.10), a grid of mesh `2^{−m}` on
`B̄(0,1)`, Markov at `q* = √(2d)/α` (`ξ(q*) − q* a_α = d`), the Gaussian factor, Borel–Cantelli; the comparable scales
`r ≍ s` from Lemma A.1 (a) at `0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The image of `B(w,ρ)` under `y ↦ c y` is `B(c w, c ρ)` (`c > 0`). -/
theorem image_dilation_ball (w : Rd d) {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    (fun y => (0 : Rd d) + c • (LinearIsometryEquiv.refl ℝ (Rd d)) y) '' ball w ρ = ball (c • w) (c * ρ) := by
  ext y
  simp only [LinearIsometryEquiv.coe_refl, id, zero_add, mem_image, mem_ball]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left hu hc
  · intro hy
    refine ⟨c⁻¹ • y, ?_, ?_⟩
    · rw [dist_eq_norm] at hy ⊢
      have e : c⁻¹ • y - w = c⁻¹ • (y - c • w) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, inv_mul_lt_iff₀ hc]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The dyadic scale `c_j = e^{−j log 2} = 2^{−j}`. -/
noncomputable def dyScale (j : ℝ) : ℝ := Real.exp (-(j * Real.log 2))

theorem dyScale_pos (j : ℝ) : 0 < dyScale j := Real.exp_pos _

theorem dyScale_le_one {j : ℝ} (hj : 0 ≤ j) : dyScale j ≤ 1 :=
  Real.exp_le_one_iff.2 (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith)

theorem dyScale_rpow (j y : ℝ) : dyScale j ^ y = Real.exp (-(j * Real.log 2) * y) := by
  rw [dyScale, ← Real.exp_mul]

theorem dyScale_add (j l : ℝ) : dyScale (j + l) = dyScale j * dyScale l := by
  rw [dyScale, dyScale, dyScale, ← Real.exp_add]; congr 1; ring

theorem two_mul_dyScale (j : ℝ) : 2 * dyScale j = dyScale (j - 1) := by
  rw [dyScale, dyScale]
  have e : Real.exp (-((j - 1) * Real.log 2)) = Real.exp (Real.log 2) * Real.exp (-(j * Real.log 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, Real.exp_log (by norm_num)]

theorem dyScale_nat (j : ℕ) : dyScale j = (1 / 2 : ℝ) ^ j := by
  rw [dyScale, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
  congr 1; ring

/-- The exponent count of the grid step of Lemma A.4 (`ξ − q a_α = d`, `m = N − k`). -/
theorem a4_exponent_le {L q ε dd ξ aα k N m : ℝ} (hm : m = N - k) (hk : 0 ≤ k) (hξ : ξ - q * aα = dd)
    (hpos : 0 ≤ q * L * ε) :
    dd * m * L + -((m - 1) * L * ξ) - q * (2 * k * L * ε - N * L * ε / 2 - (m - 1) * L * (aα - ε)) ≤
      dd * L + L * q * ε - L * q * ε / 2 * N := by
  have hξ' : ξ = q * aα + dd := by linarith
  subst hm; subst hξ'
  nlinarith [mul_nonneg hk hpos]

section A4

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **The double-scale Borel–Cantelli step of Lemma A.4**: for a grid family `S m` (mesh `c_m`, points in `B̄(0,2)`),
a.s. for all large `N`, all `k < N` and `w ∈ S (N − k)`:
`Ψ_α(h)(B(c_k w, c_k ρ_m)) ≤ c_k^{b − ε} (c_k ρ_m)^{a_α − ε}`, `m = N − k`, `ρ_m = 2 c_m`, `b = √(2d)α`. -/
theorem ae_scale_dyadic_le (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α) (hmom : MomGMCFacts d α)
    (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) (hh : IsNormalizedLGF h P) {ε : ℝ} (hε : 0 < ε)
    (S : ℕ → Finset (Rd d)) (hScard : ∀ m : ℕ, ((S m).card : ℝ) ≤ GMCTilings.cGrid d 1 * (dyScale m)⁻¹ ^ d)
    (hSnorm : ∀ m : ℕ, ∀ l ∈ S m, ‖l‖ ≤ 2) :
    ∀ᵐ ω ∂P, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, k < N → ∀ w ∈ S (N - k),
      canonGMC α (h ω) (ball (dyScale k • w) (dyScale k * (2 * dyScale ((N - k : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (dyScale k ^ (Real.sqrt (2 * d) * α - ε) *
          (dyScale k * (2 * dyScale ((N - k : ℕ) : ℝ))) ^ ((d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α - ε)) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L := Real.log 2 with hLdef
  set b := Real.sqrt (2 * d) * α with hbdef
  set a0 : ℝ := (d : ℝ) + α ^ 2 / 2 with ha0
  set aα := a0 - b with haα
  have hd0 : 0 < d := by omega
  set β := α ^ 2 with hβdef
  have hβ : 0 < β := by positivity
  set q := Real.sqrt (2 * d / β) with hqdef
  have hβd : β < 2 * d := by
    calc β = α ^ 2 := rfl
      _ < Real.sqrt (2 * d) ^ 2 := by gcongr
      _ = 2 * d := Real.sq_sqrt (by positivity)
  have hq1 : 1 ≤ q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hβ]; linarith)
  have hq0 : 0 < q := by linarith
  have hqβ : α ^ 2 * q < 2 * d := by
    have h1 : β * q = Real.sqrt (2 * d * β) := by
      rw [show β = Real.sqrt (β ^ 2) by rw [Real.sqrt_sq hβ.le]]
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le]
      congr 1; field_simp
    show β * q < 2 * d
    rw [h1, Real.sqrt_lt' (by positivity)]
    nlinarith
  have hsq : Real.sqrt (2 * d * β) = b := by
    rw [hbdef, hβdef, Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
  set ξ := xiExp d β q with hξ
  have hxi : ξ - q * aα = d := by
    have := xiExp_qstar hβ hd0
    rw [← hqdef, hsq] at this
    simp only [haα, ha0]; linarith
  obtain ⟨K, hK0, hK⟩ := exists_lintegral_canonGMC_ball_rpow_le hmom hh hq1 hqβ 2
  set U := LinearIsometryEquiv.refl ℝ (Rd d)
  set Z : ℕ → Ω → Measure (Rd d) := fun k ω => canonGMC α (simNorm (dyScale k) U 0 (h ω)) with hZdef
  have hscale : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ (w : Rd d) (ρ' : ℝ), canonGMC α (h ω) (ball (dyScale k • w) (dyScale k * ρ')) =
      ENNReal.ofReal (dyScale k ^ a0 * Real.exp (α * sphereAvg (h ω) (dyScale k) 0)) * Z k ω (ball w ρ') := by
    rw [ae_all_iff]; intro k
    filter_upwards [ae_canonGMC_image_sim hin hd hh (dyScale_pos k) U 0] with ω hω w ρ'
    have := hω (ball w ρ') measurableSet_ball
    rwa [image_dilation_ball w (dyScale_pos k)] at this
  have hZmom : ∀ (k : ℕ) (w : Rd d), ‖w‖ ≤ 2 → ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ 1 →
      ∫⁻ ω, Z k ω (ball w ρ') ^ q ∂P ≤ ENNReal.ofReal (K * ρ' ^ ξ) := by
    intro k w hw ρ' hρ' hρ'1
    simp only [hZdef]
    rw [lintegral_canonGMC_simNorm hd hh α (dyScale_pos k) U 0 (F := fun ν => ν (ball w ρ') ^ q)
      ((Measure.measurable_coe measurableSet_ball).pow_const q)]
    exact (hK w hw ρ' hρ' hρ'1).2
  have hZm : ∀ (k : ℕ) (w : Rd d) (ρ' : ℝ), AEMeasurable (fun ω => Z k ω (ball w ρ')) P := fun k w ρ' =>
    ((Measure.measurable_coe measurableSet_ball).comp ((measurable_canonGMC' α).comp
      ((measurable_simNorm _ U 0).comp hh.1.measurable))).aemeasurable
  -- thresholds
  set ρ : ℕ → ℝ := fun m => 2 * dyScale m with hρdef
  set Θ : ℕ → ℕ → ℝ := fun k N => dyScale k ^ (-(2 * ε)) * dyScale N ^ (ε / 2) * ρ (N - k) ^ (aα - ε) with hΘdef
  set G : ℕ → ℝ := fun N => dyScale N ^ (-(ε / 2)) with hGdef
  set p : ℝ := ε / (2 * α ^ 2) with hpdef
  have hp : 0 < p := by positivity
  set V : ℝ := 2 ^ d + 2 * (2 ^ d + Real.log (‖(0 : Rd d)‖ + 2)) + |sphEnergy d| with hVdef
  set BZ : ℕ → ℕ → Set Ω := fun k N =>
    ⋃ w ∈ S (N - k), {ω | ENNReal.ofReal (Θ k N) < Z k ω (ball w (ρ (N - k)))} with hBZ
  set BG : ℕ → ℕ → Set Ω := fun k N =>
    {ω | G N ≤ Real.exp (α * sphereAvg (h ω) (dyScale k) 0)} with hBG
  have hρm : ∀ m : ℕ, 1 ≤ m → ρ m = Real.exp (-(((m : ℝ) - 1) * L)) := fun m hm => by
    simp only [hρdef]; rw [two_mul_dyScale, dyScale]
  have hρpos : ∀ m, 0 < ρ m := fun m => by positivity [dyScale_pos (m : ℝ)]
  have hρ1 : ∀ m : ℕ, 1 ≤ m → ρ m ≤ 1 := fun m hm => by
    rw [hρm m hm]; refine Real.exp_le_one_iff.2 ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hΘpos : ∀ k N, 0 < Θ k N := fun k N => by
    simp only [hΘdef]; have := hρpos (N - k); positivity [dyScale_pos (k : ℝ), dyScale_pos (N : ℝ)]
  set C₁ := GMCTilings.cGrid d 1 * K * Real.exp (d * L + L * q * ε) with hC₁
  have hcG : 0 ≤ GMCTilings.cGrid d 1 := by unfold GMCTilings.cGrid; positivity
  have hBZp : ∀ N k : ℕ, k < N → P (BZ k N) ≤ ENNReal.ofReal (C₁ * Real.exp (-(L * q * ε / 2) * N)) := by
    intro N k hkN
    set m := N - k with hmdef
    have hm1 : 1 ≤ m := by omega
    have hmR : (m : ℝ) = N - k := by rw [hmdef, Nat.cast_sub hkN.le]
    refine (measure_biUnion_finset_le (S m) _).trans ?_
    have hl : ∀ w ∈ S m, P {ω | ENNReal.ofReal (Θ k N) < Z k ω (ball w (ρ m))} ≤
        ENNReal.ofReal (K * ρ m ^ ξ / Θ k N ^ q) := by
      intro w hw
      have hε0 : ENNReal.ofReal (Θ k N) ^ q ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_nonneg (hΘpos k N).le hq0.le]; simp; positivity [hΘpos k N]
      have hεtop : ENNReal.ofReal (Θ k N) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
      calc P {ω | ENNReal.ofReal (Θ k N) < Z k ω (ball w (ρ m))}
          ≤ P {ω | ENNReal.ofReal (Θ k N) ^ q ≤ Z k ω (ball w (ρ m)) ^ q} :=
            measure_mono fun ω h => ENNReal.rpow_le_rpow (le_of_lt h) hq0.le
        _ ≤ (∫⁻ ω, Z k ω (ball w (ρ m)) ^ q ∂P) / ENNReal.ofReal (Θ k N) ^ q :=
            meas_ge_le_lintegral_div ((hZm k w _).pow_const q) hε0 hεtop
        _ ≤ ENNReal.ofReal (K * ρ m ^ ξ) / ENNReal.ofReal (Θ k N) ^ q := by
            gcongr; exact hZmom k w (hSnorm m w hw) _ (hρpos m) (hρ1 m hm1)
        _ = ENNReal.ofReal (K * ρ m ^ ξ / Θ k N ^ q) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (hΘpos k N).le hq0.le,
              ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (hΘpos k N) q)]
    refine (Finset.sum_le_sum hl).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((S m).card : ℝ) ≤ GMCTilings.cGrid d 1 * Real.exp (d * m * L) := by
      refine (hScard m).trans (le_of_eq ?_)
      rw [dyScale, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]; congr 2; ring
    have hθ : K * ρ m ^ ξ / Θ k N ^ q = K * Real.exp (-((m - 1) * L * ξ) -
        q * (2 * k * L * ε - N * L * ε / 2 - (m - 1) * L * (aα - ε))) := by
      simp only [hΘdef]
      rw [hρm m hm1, ← Real.exp_mul, dyScale_rpow, dyScale_rpow, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_mul, mul_div_assoc, ← Real.exp_sub]
      congr 2; ring
    rw [hθ]
    calc ((S m).card : ℝ) * (K * Real.exp (-((m - 1) * L * ξ) -
          q * (2 * k * L * ε - N * L * ε / 2 - (m - 1) * L * (aα - ε))))
        ≤ GMCTilings.cGrid d 1 * Real.exp (d * m * L) * (K * Real.exp (-((m - 1) * L * ξ) -
          q * (2 * k * L * ε - N * L * ε / 2 - (m - 1) * L * (aα - ε)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = GMCTilings.cGrid d 1 * K * Real.exp (d * m * L + -((m - 1) * L * ξ) -
          q * (2 * k * L * ε - N * L * ε / 2 - (m - 1) * L * (aα - ε))) := by
          rw [show d * m * L + -((m - 1) * L * ξ) - q * (2 * k * L * ε - N * L * ε / 2 - (m - 1) * L * (aα - ε)) =
            d * m * L + (-((m - 1) * L * ξ) - q * (2 * k * L * ε - N * L * ε / 2 - (m - 1) * L * (aα - ε)))
            by ring, Real.exp_add]
          ring
      _ ≤ GMCTilings.cGrid d 1 * K * Real.exp (d * L + L * q * ε - L * q * ε / 2 * N) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          exact a4_exponent_le (L := L) (q := q) (ε := ε) (dd := (d : ℝ)) (ξ := ξ) (aα := aα) (k := (k : ℝ))
            (N := (N : ℝ)) (m := (m : ℝ)) hmR (Nat.cast_nonneg k) hxi (by positivity)
      _ = C₁ * Real.exp (-(L * q * ε / 2) * N) := by
          rw [hC₁, show (d : ℝ) * L + L * q * ε - L * q * ε / 2 * N = (d * L + L * q * ε) + (-(L * q * ε / 2) * N)
            by ring, Real.exp_add]
          ring
  set sg : ℝ := (p * α) ^ 2 / 2 with hsg
  have hsg0 : 0 < sg := by positivity
  have hεp : ε * p / 2 = 2 * sg := by simp only [hsg, hpdef]; field_simp
  have hBGp : ∀ N k : ℕ, k ≤ N → P (BG k N) ≤ ENNReal.ofReal (Real.exp (V * sg) * Real.exp (-(L * sg) * N)) := by
    intro N k hkN
    have hG0 : 0 < G N := Real.rpow_pos_of_pos (dyScale_pos _) _
    refine (measure_le_exp_sphereAvg_le hd hh (dyScale_pos k) (dyScale_le_one (Nat.cast_nonneg k)) 0 α hG0 hp).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e1 : Real.log (dyScale k) = -(k * L) := by rw [dyScale, Real.log_exp]
    have e2 : G N ^ p = Real.exp (-(N * L) * -(ε / 2) * p) := by
      simp only [hGdef]; rw [dyScale_rpow, ← Real.exp_mul]
    rw [e1, e2, ← Real.exp_sub, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hk : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have hLs : 0 ≤ L * sg := by positivity
    have : (-(-(↑k * L)) + V) * (p * α) ^ 2 / 2 - -(↑N * L) * -(ε / 2) * p =
        k * (L * sg) + V * sg - 2 * N * (L * sg) := by
      rw [show (p * α) ^ 2 = 2 * sg by rw [hsg]; ring]
      have : -(↑N * L) * -(ε / 2) * p = N * L * (ε * p / 2) := by ring
      rw [this, hεp]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hk hLs]
  set F : ℕ → Set Ω := fun N => ⋃ k ∈ Finset.range N, (BZ k N ∪ BG k N) with hFdef
  set a₁ := L * q * ε / 2
  set a₂ := L * sg
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hF : ∀ N : ℕ, P (F N) ≤ ENNReal.ofReal (N * (C₁ * Real.exp (-a₁ * N) + Real.exp (V * sg) *
      Real.exp (-a₂ * N))) := by
    intro N
    refine (measure_biUnion_finset_le (Finset.range N) _).trans ?_
    calc ∑ k ∈ Finset.range N, P (BZ k N ∪ BG k N)
        ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (C₁ * Real.exp (-a₁ * N) + Real.exp (V * sg) *
          Real.exp (-a₂ * N)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN := Finset.mem_range.1 hk
          refine (measure_union_le _ _).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (hBZp N k hkN) (hBGp N k hkN.le)
      _ = ENNReal.ofReal (N * (C₁ * Real.exp (-a₁ * N) + Real.exp (V * sg) * Real.exp (-a₂ * N))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hgeo : ∀ a : ℝ, 0 < a → Summable fun N : ℕ => (N : ℝ) * Real.exp (-a * N) := fun a ha => by
    have hr : ‖Real.exp (-a)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    refine (summable_pow_mul_geometric_of_norm_lt_one 1 hr).congr fun N => ?_
    rw [pow_one, ← Real.exp_nat_mul]; ring_nf
  have hsum : ∑' N, P (F N) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hF)
    have hs : Summable fun N : ℕ => (N : ℝ) * (C₁ * Real.exp (-a₁ * N) + Real.exp (V * sg) * Real.exp (-a₂ * N)) :=
      (((hgeo a₁ ha₁).mul_left C₁).add ((hgeo a₂ ha₂).mul_left (Real.exp (V * sg)))).congr fun N => by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum, hscale] with ω hω hsc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω
  refine ⟨N₀, fun N hN k hkN w hw => ?_⟩
  have hnot := hN₀ N hN
  simp only [hFdef, mem_iUnion, Finset.mem_range, not_exists, mem_union, not_or] at hnot
  obtain ⟨hZ, hG⟩ := hnot k hkN
  simp only [hBZ, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hZ
  simp only [hBG, mem_ofPred_eq, not_le] at hG
  have hZw := hZ w hw
  have hmρ : ρ (N - k) = 2 * dyScale ((N - k : ℕ) : ℝ) := rfl
  rw [← hmρ, hsc k w (ρ (N - k))]
  have hcka : 0 < dyScale k ^ a0 := Real.rpow_pos_of_pos (dyScale_pos _) _
  calc ENNReal.ofReal (dyScale k ^ a0 * Real.exp (α * sphereAvg (h ω) (dyScale k) 0)) * Z k ω (ball w (ρ (N - k)))
      ≤ ENNReal.ofReal (dyScale k ^ a0 * G N) * ENNReal.ofReal (Θ k N) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG.le hcka.le)) hZw
    _ = ENNReal.ofReal (dyScale k ^ a0 * G N * Θ k N) :=
        (ENNReal.ofReal_mul (by positivity [Real.rpow_pos_of_pos (dyScale_pos (N : ℝ)) (-(ε / 2))])).symm
    _ = ENNReal.ofReal (dyScale k ^ (b - ε) * (dyScale k * ρ (N - k)) ^ (aα - ε)) := by
        congr 1
        simp only [hGdef, hΘdef]
        rw [Real.mul_rpow (dyScale_pos _).le (hρpos _).le, dyScale_rpow, dyScale_rpow, dyScale_rpow, dyScale_rpow,
          dyScale_rpow, dyScale_rpow]
        set R := ρ (N - k) ^ (aα - ε)
        have hsum : -(↑k * L) * a0 + -(↑N * L) * -(ε / 2) + -(↑k * L) * -(2 * ε) + -(↑N * L) * (ε / 2) =
            -(↑k * L) * (b - ε) + -(↑k * L) * (aα - ε) := by rw [haα]; ring
        calc Real.exp (-(↑k * L) * a0) * Real.exp (-(↑N * L) * -(ε / 2)) *
              (Real.exp (-(↑k * L) * -(2 * ε)) * Real.exp (-(↑N * L) * (ε / 2)) * R)
            = Real.exp (-(↑k * L) * a0 + -(↑N * L) * -(ε / 2) + -(↑k * L) * -(2 * ε) + -(↑N * L) * (ε / 2)) * R := by
              rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
          _ = Real.exp (-(↑k * L) * (b - ε) + -(↑k * L) * (aα - ε)) * R := by rw [hsum]
          _ = Real.exp (-(↑k * L) * (b - ε)) * (Real.exp (-(↑k * L) * (aα - ε)) * R) := by
              rw [Real.exp_add]; ring

/-- **Lemma A.4** (GMC-7; blueprint L1, Lemma A.4; slice L3's input F3): for `d ≥ 2`, `0 < α < √(2d)` (given the
`L¹`-phase input when `α² ≥ d`), a.s., for every `ε' > 0` there is `C` with
`Ψ_α(h)(B(y,r)) ≤ C s^{√(2d)α − ε'} r^{a_α − ε'}` for all `s ∈ (0,1]`, `r ∈ (0,s]`, `y ∈ B(0,s)`,
`a_α = d + α²/2 − √(2d)α` (for `r = 0` the ball is empty). -/
theorem ae_canonGMC_ball_le_scale (hd : 2 ≤ d) {α : ℝ} (hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α)
    (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ ε' : ℝ, 0 < ε' → ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) s, ∀ y ∈ ball (0 : Rd d) s,
      canonGMC α (h ω) (ball y r) ≤ ENNReal.ofReal (C * s ^ (Real.sqrt (2 * d) * α - ε') *
        r ^ ((d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α - ε')) := by
  have hin : CanonIsGMCOfInput.{0} d α := canonIsGMCOfInput_of_subcritical hd hL1
  have hmom := momGMCFacts hd hL1
  set b := Real.sqrt (2 * d) * α with hbdef
  set a0 : ℝ := (d : ℝ) + α ^ 2 / 2 with ha0
  set aα := a0 - b with haα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : 0 < b := by positivity
  have haαpos : 0 < aα := by
    have hsq : Real.sqrt (2 * d * α ^ 2) = b := by rw [hbdef, Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
    have hlt : α ^ 2 < 2 * d := by
      have : α ^ 2 < Real.sqrt (2 * d) ^ 2 := by gcongr
      rwa [Real.sq_sqrt (by positivity)] at this
    have : Real.sqrt (2 * d * α ^ 2) < d + α ^ 2 / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [sq_pos_of_pos (show (0 : ℝ) < d - α ^ 2 / 2 by linarith)]
    rw [hsq] at this; simp only [haα, ha0]; linarith
  set εm := min 1 (min b aα) with hεm
  have hεm0 : 0 < εm := lt_min one_pos (lt_min hb haαpos)
  have hgrid := fun m : ℕ => GMCTilings.exists_grid d (dyScale_pos (m : ℝ)) (dyScale_le_one (Nat.cast_nonneg m))
    zero_le_one
  choose S hScard hSnorm hScover using hgrid
  have hSnorm2 : ∀ m : ℕ, ∀ l ∈ S m, ‖l‖ ≤ 2 := fun m l hl =>
    (hSnorm m l hl).trans (by linarith [dyScale_le_one (Nat.cast_nonneg (α := ℝ) m)])
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, k < N → ∀ w ∈ S (N - k),
      canonGMC α (h ω) (ball (dyScale k • w) (dyScale k * (2 * dyScale ((N - k : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (dyScale k ^ (b - εm / (j + 1)) *
          (dyScale k * (2 * dyScale ((N - k : ℕ) : ℝ))) ^ (aα - εm / (j + 1))) := by
    rw [ae_all_iff]; intro j
    exact ae_scale_dyadic_le hd hin hmom hα hα' hh (by positivity) S hScard hSnorm2
  filter_upwards [hall, ae_canonGMC_ball_le_rpow_at_two hd hL1 hα hα' hh 0] with ω hω h0 ε' hε'
  have hlf := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, εm / (j + 1) ≤ ε' := by
    obtain ⟨j, hj⟩ := exists_nat_gt (εm / ε')
    refine ⟨j, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε'] at hj
    nlinarith
  set ε := εm / (j + 1) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεm : ε ≤ εm := div_le_self hεm0.le (by linarith [j.cast_nonneg (α := ℝ)])
  have hε1 : ε ≤ 1 := hεm.trans (min_le_left _ _)
  have hεb : ε ≤ b := hεm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεa : ε ≤ aα := hεm.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₀, hN₀⟩ := hω j
  obtain ⟨C₀, hC₀0, hC₀⟩ := h0 ε hε0 hε1
  set M := (canonGMC α (h ω) (ball 0 2)).toReal
  set lam := dyScale N₀ ^ (b - ε) * dyScale N₀ ^ (aα - ε)
  have hlam : 0 < lam := by positivity [dyScale_pos (N₀ : ℝ)]
  set C := max (2 ^ (b - ε) * 4 ^ (aα - ε)) (max (C₀ * 4 ^ (b - ε) * 4 ^ aα) (M / lam))
  refine ⟨C, fun s hs r hr y hy => ?_⟩
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hr0, hrs⟩ := hr
  have hr1 : r ≤ 1 := hrs.trans hs1
  have hC0 : 0 ≤ C := le_max_of_le_left (by positivity)
  have hsb : 0 ≤ b - ε := by linarith
  have hra : 0 ≤ aα - ε := by linarith
  have hmono : C * s ^ (b - ε) * r ^ (aα - ε) ≤ C * s ^ (b - ε') * r ^ (aα - ε') := by
    have h1 : s ^ (b - ε) ≤ s ^ (b - ε') := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    have h2 : r ^ (aα - ε) ≤ r ^ (aα - ε') := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC0) h2 (by positivity) (by positivity)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hmono)
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hs0 hs1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr0 hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hkn : k ≤ n := by
    have : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2) ^ k := hn1.trans_le (hrs.trans hk2)
    have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1 this
    omega
  have hck : (1 / 2 : ℝ) ^ k < 2 * s := by
    have : (1 / 2 : ℝ) ^ k = 2 * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
    rw [this]; linarith
  have hcn : (1 / 2 : ℝ) ^ n < 2 * r := by
    have : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
    rw [this]; linarith
  have hys : ‖y‖ < s := by simpa using hy
  have hsubR : ∀ ρ : ℝ, r + s ≤ ρ → ball y r ⊆ ball 0 ρ := fun ρ hρ z hz => by
    rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z y
    linarith [norm_sub_rev z y]
  rcases Nat.lt_or_ge k n with hkn' | hkn'
  · by_cases hN : N₀ ≤ n
    · -- the grid case
      set m := n - k with hm
      have hck0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have hw' : ‖((1 / 2 : ℝ) ^ k)⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hck0).le, inv_mul_le_iff₀ hck0, mul_one]
        linarith
      obtain ⟨w, hw, hww⟩ := hScover m _ hw'
      have hb := hN₀ n hN k hkn' w hw
      rw [dyScale_nat] at hb
      have hcm : dyScale ((n - k : ℕ) : ℝ) = (1 / 2 : ℝ) ^ m := by rw [dyScale_nat]
      rw [hcm] at hb
      have hcmn : (1 / 2 : ℝ) ^ k * (1 / 2) ^ m = (1 / 2) ^ n := by rw [← pow_add]; congr 1; omega
      have hsub : ball y r ⊆ ball ((1 / 2 : ℝ) ^ k • w) ((1 / 2 : ℝ) ^ k * (2 * (1 / 2) ^ m)) := by
        intro z hz
        rw [mem_ball] at hz ⊢
        have hyw : dist y ((1 / 2 : ℝ) ^ k • w) ≤ (1 / 2) ^ k * (1 / 2) ^ m := by
          rw [dist_eq_norm]
          have e : y - (1 / 2 : ℝ) ^ k • w = (1 / 2 : ℝ) ^ k • (((1 / 2 : ℝ) ^ k)⁻¹ • y - w) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hck0.ne', one_smul]
          rw [e, norm_smul, Real.norm_of_nonneg hck0.le]
          exact mul_le_mul_of_nonneg_left (hww.trans (le_of_eq (dyScale_nat m))) hck0.le
        calc dist z ((1 / 2 : ℝ) ^ k • w) ≤ dist z y + dist y ((1 / 2 : ℝ) ^ k • w) := dist_triangle _ _ _
          _ < r + (1 / 2) ^ k * (1 / 2) ^ m := by linarith
          _ ≤ (1 / 2) ^ n + (1 / 2) ^ k * (1 / 2) ^ m := by linarith
          _ = (1 / 2) ^ k * (2 * (1 / 2) ^ m) := by rw [hcmn.symm]; ring
      refine (measure_mono hsub).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 : ((1 / 2 : ℝ) ^ k) ^ (b - ε) ≤ (2 * s) ^ (b - ε) := Real.rpow_le_rpow hck0.le hck.le hsb
      have h2 : ((1 / 2 : ℝ) ^ k * (2 * (1 / 2) ^ m)) ^ (aα - ε) ≤ (4 * r) ^ (aα - ε) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hra
        have : (1 / 2 : ℝ) ^ k * (2 * (1 / 2) ^ m) = 2 * (1 / 2) ^ n := by rw [← hcmn]; ring
        rw [this]; linarith
      calc ((1 / 2 : ℝ) ^ k) ^ (b - ε) * ((1 / 2 : ℝ) ^ k * (2 * (1 / 2) ^ m)) ^ (aα - ε)
          ≤ (2 * s) ^ (b - ε) * (4 * r) ^ (aα - ε) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 ^ (b - ε) * 4 ^ (aα - ε) * s ^ (b - ε) * r ^ (aα - ε) := by
            rw [Real.mul_rpow (by norm_num) hs0.le, Real.mul_rpow (by norm_num) hr0.le]; ring
        _ ≤ C * s ^ (b - ε) * r ^ (aα - ε) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              (by positivity)
    · -- finitely many scales
      have hN' : n + 1 ≤ N₀ := by omega
      refine (measure_mono (hsubR 2 (by linarith))).trans ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := canonGMC α (h ω))).ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcN : dyScale N₀ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        rw [dyScale_nat]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hN'
      have hl : lam ≤ s ^ (b - ε) * r ^ (aα - ε) := mul_le_mul
        (Real.rpow_le_rpow (dyScale_pos _).le (by linarith) hsb)
        (Real.rpow_le_rpow (dyScale_pos _).le (by linarith) hra) (by positivity [dyScale_pos (N₀ : ℝ)])
        (by positivity)
      calc M = M / lam * lam := by field_simp
        _ ≤ M / lam * (s ^ (b - ε) * r ^ (aα - ε)) := mul_le_mul_of_nonneg_left hl (by positivity)
        _ ≤ C * s ^ (b - ε) * r ^ (aα - ε) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
              (by positivity)) (by positivity)
  · -- comparable scales `n = k`
    have hnk : n = k := le_antisymm hkn' hkn
    subst hnk
    have hc0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    refine (measure_mono (hsubR (2 * (1 / 2) ^ n) (by linarith))).trans ((hC₀ _ ⟨by positivity, ?_⟩).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hsplit : (2 * (1 / 2 : ℝ) ^ n) ^ (a0 - ε) = (2 * (1 / 2) ^ n) ^ (b - ε) * (2 * (1 / 2) ^ n) ^ aα := by
      rw [← Real.rpow_add (by positivity)]; congr 1; rw [haα]; ring
    have h1 : (2 * (1 / 2 : ℝ) ^ n) ^ (b - ε) ≤ (4 * s) ^ (b - ε) := Real.rpow_le_rpow (by positivity) (by linarith) hsb
    have h2 : (2 * (1 / 2 : ℝ) ^ n) ^ aα ≤ (4 * r) ^ aα := Real.rpow_le_rpow (by positivity) (by linarith) haαpos.le
    have h3 : r ^ aα ≤ r ^ (aα - ε) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    rw [hsplit]
    calc C₀ * ((2 * (1 / 2 : ℝ) ^ n) ^ (b - ε) * (2 * (1 / 2) ^ n) ^ aα)
        ≤ C₀ * ((4 * s) ^ (b - ε) * (4 * r) ^ aα) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hC₀0
      _ = C₀ * 4 ^ (b - ε) * 4 ^ aα * s ^ (b - ε) * r ^ aα := by
          rw [Real.mul_rpow (by norm_num) hs0.le, Real.mul_rpow (by norm_num) hr0.le]; ring
      _ ≤ C₀ * 4 ^ (b - ε) * 4 ^ aα * s ^ (b - ε) * r ^ (aα - ε) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ C * s ^ (b - ε) * r ^ (aα - ε) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact le_max_of_le_right (le_max_left _ _)

end A4

end LBMHigherDim
