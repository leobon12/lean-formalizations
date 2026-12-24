import AlmostSureLFPP.SkelB2

/-!
# Exact statements of the steps B4 (with B4a), B5, B6

All of them have the hypothesis `W.Fam o ψ a D ρ₀ Λ p₀ v`: the package with `Λ, p₀` at all depths in `[vk ρ₀, v]`. `p₀` depends on `d` and the noise kernel only (each statement has its own; take the smallest). All constants depend on `Λ, D` (so on `ψ, q, d`) and the kernel; never on the space, the mollifier, its radius `ρ₀`, the normalizer or `v`. "`v` large" is `v ≥ v₁ · vk ρ₀`.

**Remarks.**
* B4a: solid cubes are connected with probability near one, with the units of finitely many levels as constants. It does not follow from one application of the package (`p₀` is fixed), but from the package at two groups of levels.
* B5 is three statements: (u) polynomial bounds for the units, (l) lower bounds for the length of all curves of diameter `≥ 2^{-j}`, (a) lower bound for arms with probability near one.
* B4: for mixed pairs only the coefficient of the target arm is small. This is what J2 needs. No bound for the ratios is needed.
* B4r, B4j: the tests `root` and `junc`, which J3 and J4 need at many levels. `root` looks at the shell of radius 32, so it needs the package up to depth `v+5`.
* B6 is for ALL curves in `Q_R`, not only geodesics. `StB6r`: fewer than `m/10` of the levels in `[m/4,m]` have `κ ≤ 1/C₂`, and fewer than `m/10` have `κ ≥ C₂`. `StB6n`: limits along a sequence are comparable with `D`, for all weights (`Near`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-- the unit `s^T_j(v) = 2^{-j} a_{v-j}/a_v` of `T_v/a_v` at the scale `2^{-j}`, without the random factor -/
def sT (a : Scale → ℝ) (v : ℝ) (j : ℕ) : ℝ := rad j * (a (dep (v - j)) / a (dep v))

/-- the units multiply: `s_{m+n}(v) = s_m(v) s_n(v-m)` -/
theorem sT_add {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (v : ℝ) (m n : ℕ) : sT a v (m + n) = sT a v m * sT a (v - m) n := by
  have h1 := (ha (dep v)).ne'
  have h2 := (ha (dep (v - m))).ne'
  have h3 : (rad (m + n) : ℝ) = rad m * rad n := by rw [rad_eq, rad_eq, rad_eq, one_mul, one_mul, one_mul, pow_add]
  have h4 : v - ((m + n : ℕ) : ℝ) = v - m - n := by push_cast; ring
  rw [sT, sT, sT, h3, h4]
  field_simp

/-- **B4a (solid sets)**: `U` open connected, `K₀ ⊂ U` compact, `η, p > 0`, `m₀`: there are `n, H, v₁` such that, off probability `p`, any two cubes `Q_η(x), Q_η(y)`, `x, y ∈ K₀`, are joined in `U` at `D`-cost `≤ H` and at `T`-cost `≤ H Σ_{m₀ ≤ j ≤ n} s^T_j(v)`. -/
def StB4a (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ (Λ η p : ℝ) (m₀ : ℕ) (U K₀ : Set (Space d)), 1 ≤ Λ → 0 < η → 0 < p → IsOpen U → IsConnected U → IsCompact K₀ → K₀ ⊆ U →
  ∃ (n : ℕ) (H v₁ : ℝ), m₀ ≤ n ∧ 0 < H ∧ 1 ≤ v₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    P {ω | ¬ ∀ x ∈ K₀, ∀ y ∈ K₀, intSetDist (W.M D ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal H ∧ intSetDist (W.T o ψ a v ω) U (cbox x η) (cbox y η) ≤ ENNReal.ofReal (H * ∑ j ∈ Finset.Icc m₀ n, sT a v j)} ≤ ENNReal.ofReal p

/-! ### B5 -/

/-- **B5 (u), polynomial bounds for the units**: `A₁⁻¹ 2^{-A₁ m} ≤ s^T_m(v) ≤ A₁ 2^{A₁ m}` for `0 ≤ m ≤ v/2`, `v` large. (From the package alone: J18 for the upper bound, B4a for the lower bound of one ratio `s_1`, and `sT_add`.) -/
def StB5u (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ A₁ v₁ : ℝ, 1 ≤ A₁ ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ m : ℕ, 2 * (m : ℝ) ≤ v → A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * m)) ≤ sT a v m ∧ sT a v m ≤ A₁ * (2 : ℝ) ^ (A₁ * m)

/-- all `F`-curves in `Q_R` of diameter `≥ ℓ` have length `≥ s` -/
def LongGE (F : ExtMetric (Space d)) (R ℓ s : ℝ) : Prop := ∀ (Q : ℝ → Space d) (a b : ℝ), FinCurve F (cbox 0 R) Q a b → Wide Q a b ℓ → ENNReal.ofReal s ≤ F.len Q a b

/-- **B5 (l), lower bound for all curves** (Lemma 2.3 of the paper): `∃ A₀, c, C`: for `1 ≤ j ≤ v/4`, off probability `C R^d 2^{-cj}`, every curve in `Q_R` of diameter `≥ 2^{-j}` has length `≥ 2^{-A₀ j}` for `D` and for `T_v/a_v`. -/
def StB5l (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ A₀ c C v₁ : ℝ, 0 < A₀ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ (j : ℕ) (R : ℝ), 1 ≤ j → 4 * (j : ℝ) ≤ v → 1 ≤ R → P {ω | ¬ (LongGE (W.M D ω) R (rad j) ((2 : ℝ) ^ (-(A₀ * j))) ∧ LongGE (W.T o ψ a v ω) R (rad j) ((2 : ℝ) ^ (-(A₀ * j))))} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(c * j)))

/-- **B5 (a), arms**: `∀ p ∃ m > 0`: off probability `p` all curves in `Q_4` of diameter `≥ 1/4` have length `≥ m`, for `D` and `T_v/a_v`. (`StB5l` with a fixed large `j`.) -/
def StB5a (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ p : ℝ, 1 ≤ Λ → 0 < p → ∃ m v₁ : ℝ, 0 < m ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    P {ω | ¬ (LongGE (W.M D ω) 4 (1 / 4) m ∧ LongGE (W.T o ψ a v ω) 4 (1 / 4) m)} ≤ ENNReal.ofReal p

theorem Wide.mono {P : ℝ → Space d} {a b ℓ ℓ' : ℝ} (h : Wide P a b ℓ) (hℓ : ℓ' ≤ ℓ) : Wide P a b ℓ' := by
  obtain ⟨s, hs, t, ht, h⟩ := h
  exact ⟨s, hs, t, ht, fun h' => h fun i => (h' i).trans_le hℓ⟩

/-- **B5 (l) ⇒ B5 (a).** -/
theorem b5a_of [NeZero d] (h : StB5l d) : StB5a d := by
  intro hd k
  obtain ⟨p₀, h0, h⟩ := h hd k
  refine ⟨p₀, h0, fun ψ q D hD Λ p hΛ hp => ?_⟩
  obtain ⟨A₀, c, C, v₁, hA, hc, hC, hv₁, h⟩ := h ψ q D hD Λ hΛ
  have ht : Tendsto (fun j : ℕ => C * 4 ^ d * (2 : ℝ) ^ (-(c * j))) atTop (𝓝 (C * 4 ^ d * 0)) := by
    refine tendsto_const_nhds.mul ?_
    have h1 : Tendsto (fun j : ℕ => c * (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hc
    exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp h1)
  rw [mul_zero] at ht
  obtain ⟨j, hj, hj2⟩ := ((ht.eventually (Iio_mem_nhds hp)).and (eventually_ge_atTop 2)).exists
  refine ⟨(2 : ℝ) ^ (-(A₀ * j)), max v₁ (4 * j), Real.rpow_pos_of_pos two_pos _, hv₁.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv
  have h4 := four_le_vk ρ₀
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have h5 : v₁ * vk ρ₀ ≤ v := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hv
  have h6 : 4 * (j : ℝ) ≤ v := by
    have : 4 * (j : ℝ) * vk ρ₀ ≤ v := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hv
    nlinarith
  have hr : (rad j : ℝ) ≤ 1 / 4 := by
    have : (2⁻¹ : ℝ) ^ j ≤ 2⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj2
    rw [rad_eq]; norm_num at this ⊢; linarith
  refine (measure_mono ?_).trans ((h P W hW o ρ₀ a v hF h5 j 4 (by omega) h6 (by norm_num)).trans (ENNReal.ofReal_le_ofReal hj.le))
  exact fun ω hω h' => hω ⟨fun Q a b h1 h2 => h'.1 Q a b h1 (h2.mono hr), fun Q a b h1 h2 => h'.2 Q a b h1 (h2.mono hr)⟩

/-! ### B4 -/

/-- **B4 (joining at small multiples of the lengths)**: `∀ τ, p ∃ H, v₁`: off probability `p` the test `tau H τ` holds at depth `v`: arms of one metric at cost `H + τ(len+len)`, mixed pairs at cost `H + τ len_G A + H len_F P` with gap `2^{-v/4}`, and the start from the solid cube `Q_{1/8}(e_1/2)`.
(An arm crosses `K` thin shells, so near some point it has length `≤ len/K`; there is a good level below the scale `1/K`; then B4a. `K = 2Λ/τ`.) -/
def StB4 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ τ p : ℝ, 1 ≤ Λ → 0 < τ → 0 < p → ∃ H v₁ : ℝ, 0 < H ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    P (W.badHyp o ψ a D (.tau H τ) 0 v) ≤ ENNReal.ofReal p

/-- **B4r (roots)**: `∀ τ, p ∃ H, v₁`: off probability `p`, at depth `v`: arms of `A_1(0)` have length `≥ 1/H`, and arms of `A_32(0)` are joined at cost `≤ H + τ(len+len)`, both for `D` and `T_v/a_v`. (B5a, and B4 for the zoomed world at depth `v+5`; the ratio of the units is in `H`.) -/
def StB4r (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ τ p : ℝ, 1 ≤ Λ → 0 < τ → 0 < p → ∃ H v₁ : ℝ, 0 < H ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ (v + 5) → v₁ * vk ρ₀ ≤ v →
    P (W.badHyp o ψ a D (.root H τ) 0 v) ≤ ENNReal.ofReal p

/-- **B4j (junctions)**: there is a contact constant `C`, depending on `Λ`, such that `∀ N, p ∃ η, v₁`: off probability `p` around every point of `A_1(0)` there are `N` shells with disjoint buffers in the `1/40`-ball, inner radii `≥ 3η`, and contact with constant `C`, for `D` and `T_v/a_v`. (MANY with a constant number of levels.) -/
def StB4j (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (p : ℝ), 0 < p → ∃ η v₁ : ℝ, 0 < η ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    P (W.badHyp o ψ a D (.junc η C N) 0 v) ≤ ENNReal.ofReal p

/-! ### B6 -/

/-- the levels of the band `[m/4, m]` -/
def band (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter fun j => m ≤ 4 * j

/-- **B6 (comparison with a constant)**: `∃ C₀, γ ∀ R, M ∃ C, m₀, v₁`: let `m ≥ m₀`, `8m ≤ v`, `𝒥` a set of at least `m/10` levels of `[m/4,m]`, and `κ_v(j) ≤ K` on `𝒥`. Then off probability `C 2^{-γm}` every `D`-curve in `Q_R` of length `≤ M` has a `T_v/a_v`-partner with factor `C₀ K` and errors `2^{-m/8}`. The same for `T → D` if `κ_v(j)^{-1} ≤ K` on `𝒥`.
(J2 with MANY for `tau` and `pkg`, B5, `r₀ = 2^{-m}`, start radius `R₀ ≥ 100·2^{-m/4}`…: the errors `10R₀ ≤ 2^{-m/8}`.) -/
def StB6 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₀ γ : ℝ, 1 ≤ C₀ ∧ 0 < γ ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → ∃ (C v₁ : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ (m : ℕ) (J : Finset ℕ) (K : ℝ), m₀ ≤ m → 8 * (m : ℝ) ≤ v → J ⊆ band m → m ≤ 10 * J.card → 0 < K →
      ((∀ j ∈ J, kap ψ q a v j ≤ K) → P {ω | ¬ AllPart (W.M D ω) (W.T o ψ a v ω) R M (C₀ * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))) ∧
      ((∀ j ∈ J, (kap ψ q a v j)⁻¹ ≤ K) → P {ω | ¬ AllPart (W.T o ψ a v ω) (W.M D ω) R M (C₀ * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))))

/-- **B6r (most ratios are bounded)**: `∃ C₂, m₀, v₁`: for `m ≥ m₀`, `8m ≤ v`, fewer than `m/10` of the levels of `[m/4,m]` have `κ_v(j) ≤ 1/C₂`, and fewer than `m/10` have `κ_v(j) ≥ C₂`. A statement about numbers. (A crossing of `A_1(0)` of `D`-length `≤ Λ` would have a `T`-partner of length `≤ C₀Λ/C₂` and diameter `≥ 1/4`: against B5a.) -/
def StB6r (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ (C₂ v₁ : ℝ) (m₀ : ℕ), 1 ≤ C₂ ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ m : ℕ, m₀ ≤ m → 8 * (m : ℝ) ≤ v → 10 * ((band m).filter fun j => kap ψ q a v j ≤ C₂⁻¹).card < m ∧ 10 * ((band m).filter fun j => C₂ ≤ kap ψ q a v j).card < m

/-- **B6b (both directions, a constant factor)**: as B6 with one factor `C₀'` for both directions and no condition on the ratios. -/
def StB6b (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₀ γ : ℝ, 1 ≤ C₀ ∧ 0 < γ ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → ∃ (C v₁ : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v → ∀ m : ℕ, m₀ ≤ m → 8 * (m : ℝ) ≤ v →
      P {ω | ¬ AllPart (W.M D ω) (W.T o ψ a v ω) R M C₀ ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))) ∧
      P {ω | ¬ AllPart (W.T o ψ a v ω) (W.M D ω) R M C₀ ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))

theorem card_band (m : ℕ) (hm : 4 ≤ m) : 7 * m ≤ 10 * (band m).card := by
  have h : Finset.Icc ((m + 3) / 4) m ⊆ band m := fun j hj => by
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
  have := Finset.card_le_card h
  rw [Nat.card_Icc] at this
  omega

/-- **B6, B6r ⇒ B6b.** -/
theorem b6b_of [NeZero d] (h1 : StB6 d) (h2 : StB6r d) : StB6b d := by
  intro hd k
  obtain ⟨p₁, hp₁, h1⟩ := h1 hd k
  obtain ⟨p₂, hp₂, h2⟩ := h2 hd k
  refine ⟨min p₁ p₂, lt_min hp₁ hp₂, fun ψ q D hD Λ hΛ => ?_⟩
  obtain ⟨C₀, γ, hC₀, hγ, h1⟩ := h1 ψ q D hD Λ hΛ
  obtain ⟨C₂, v₂, m₂, hC₂, hv₂, h2⟩ := h2 ψ q D hD Λ hΛ
  refine ⟨C₀ * C₂, γ, one_le_mul_of_one_le_of_one_le hC₀ hC₂, hγ, fun R M hR hM => ?_⟩
  obtain ⟨C, v₁, m₁, hC, hv₁, h1⟩ := h1 R M hR hM
  refine ⟨C, max v₁ v₂, max (max m₁ m₂) 4, hC, hv₁.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ W hW o ρ₀ a v hF hv m hm hmv
  have h4 := four_le_vk ρ₀
  have e1 := h2 P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl (min_le_right _ _) le_rfl) (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hv) m (by omega) hmv
  have e2 := h1 P W hW o ρ₀ a v (hF.mono (by linarith) le_rfl (min_le_left _ _) le_rfl) (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hv) m
    ((band m).filter fun j => ¬ kap ψ q a v j ≤ C₂⁻¹ ∧ ¬ C₂ ≤ kap ψ q a v j) C₂ (by omega) hmv (Finset.filter_subset _ _) ?_ (by linarith)
  · refine ⟨e2.1 fun j hj => ?_, e2.2 fun j hj => ?_⟩
    · exact (not_le.1 (Finset.mem_filter.1 hj).2.2).le
    · have h5 := (not_le.1 (Finset.mem_filter.1 hj).2.1).le
      exact inv_le_of_inv_le₀ (by linarith) h5
  · have h5 := card_band m (by omega)
    have h6 : (band m).card ≤ ((band m).filter fun j => ¬ kap ψ q a v j ≤ C₂⁻¹ ∧ ¬ C₂ ≤ kap ψ q a v j).card + (((band m).filter fun j => kap ψ q a v j ≤ C₂⁻¹).card + ((band m).filter fun j => C₂ ≤ kap ψ q a v j).card) := by
      refine (Finset.card_le_card fun j hj => ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    omega

/-- **B6n (limits are comparable with `D`)**: `∃ C_E`: if the package with `Λ, p₀` holds up to the depths `v_n → ∞` (model, radius and normalizer may depend on `n`, `vk(ρ_n)/v_n → 0`), then `Near` holds with `C_E`, for every family of directions as in J20g. (B6b for each of the weights by the change of measure; curves which leave every cube are joined through the shells of `S_∞`.) (`Lim.main` proves it from B6b and B11; it is used for `d = 2`.) -/
def StB6n (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ f : ℕ → C(Space d, ℝ), GirsDir d k f → ∀ Λ : ℝ, 1 ≤ Λ → ∃ CE : ℝ, 1 ≤ CE ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ), Tendsto v atTop atTop → Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0) → (∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)) →
    Near P ψ CE f (fun ω => D (W.h ω)) fun n => W.φ (o n) ψ (a n) (v n)

end AlmostSureLFPP.Skel
