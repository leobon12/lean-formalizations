import ChargeContinuity.SkelB

/-!
# The exact statements `StB7` to `StB11`

The order of the constants is as in `SkelB`. The derivation of `StB9` is written behind `StB9`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open AllChargeCovariance (IsWholeSpaceField)
open HigherDimLQGMetric (ann)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel

variable {d : ℕ} [NeZero d]

/-! ### `StB7` -/

/-- **`StB7`.** (a) (2.5): `|χ(t) - χ(s)| ≤ √(2d)|t-s|` and `q(t) ≥ 1/t - √(2d)` for all `s, t > 0`. No normalization and no compact interval.
(b) One `β ∈ (0,√(2d))` for all `t ∈ [a,b]`: `q(t) + β ≥ δ > 0` and `R_t(β) < ∞` for every allowance `p₁`.
(c) (3.6): for large `m`, off probability `p'`: for all `t ∈ [a,b]` at once, a chain of points in the ball `B̄(0,R₀)` with steps `≤ C₀2^{-m}` and `|z_0 - z_N| ≥ σ` has `Σ u_m(t,z_i) ≥ e^{-ζm}`. A chain which crosses a slab of width `σ` is such a chain. `m₀` is the same for every noise. -/
def StB7 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D →
  (∀ s t : ℝ, 0 < s → 0 < t → |χ t - χ s| ≤ √(2 * d) * |t - s|) ∧ (∀ t : ℝ, 0 < t → 1 / t - √(2 * d) ≤ chg χ t) ∧
  ∀ a b : ℝ, 0 < a → a ≤ b →
    (∃ β δ : ℝ, 0 < β ∧ β < √(2 * d) ∧ 0 < δ ∧ (∀ t ∈ Icc a b, δ ≤ chg χ t + β) ∧ ∀ t ∈ Icc a b, ∀ p₁ : ℝ, 0 < p₁ → Rq K χ D β p₁ t < ∞) ∧
    ∀ R₀ C₀ σ ζ p' : ℝ, 0 < σ → 0 < ζ → 0 < p' → ∃ m₀ : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), m₀ ≤ m → Off P p' fun ω =>
      ∀ t ∈ Icc a b, ∀ (N : ℕ) (z : ℕ → Space d), (∀ i ≤ N, ‖z i‖ ≤ R₀) → (∀ i < N, ‖z (i + 1) - z i‖ ≤ C₀ * msh m) → σ ≤ ‖z 0 - z N‖ → Real.exp (-ζ * m) ≤ ∑ i ∈ Finset.range (N + 1), uk S χ m t (z i) ω

/-! ### `StB8` -/

/-- **`StB8` (attachment), deterministic.** `D` the source, `E` the target, `Q` a `D`-path on `[v,v']`, `f` a `1`-Lipschitz function (a coordinate, `|z|`, `|z|_∞`) with `|f(Q v') - f(Q v)| ≥ c₀`, and `12·2^{-M₀} ≤ c₀`.
Exits of `Q` from `x = Q(s)` to distance `2^{-k}` cost `≥ e^{-εk}a_k(x)`; `v_k(x)`, `v_{k+1}(x)` are within `ϱ_k` of `x` and `E`-joined in `B̄(x,ϱ_k)` at cost `≤ ℓ_k(x) ≤ Λ_k a_k(x)`; `ϱ_k → 0`, `ϱ_k ≤ r`.
Then for some point `p` of `Q`: `Σ_{k ≥ M₀} ℓ_k(p) ≤ (C/c₀) len_D(Q) Σ_{k ≥ M₀} 2^{-k}e^{εk}Λ_k`, and `v_{M₀}(p)` is `E`-joined to `p` in `B̄(p,r)` at the cost `Σ_{k ≥ M₀} ℓ_k(p)`. `C` is a number. -/
def StB8 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (D E : ExtMetric (Space d)), Tkt.Reg D → Tkt.Reg E → ∀ (Q : ℝ → Space d) (v v' : ℝ) (f : Space d → ℝ) (c₀ ε r : ℝ) (M₀ : ℕ) (a l : ℕ → Space d → ℝ) (Λ ϱ : ℕ → ℝ) (w : ℕ → Space d → Space d),
  IsPath D Q v v' → LipschitzWith 1 f → 0 < c₀ → c₀ ≤ |f (Q v') - f (Q v)| → 12 * msh M₀ ≤ c₀ → 0 ≤ ε →
  (∀ k, Measurable (a k)) → (∀ k, Measurable (l k)) → (∀ k x, 0 ≤ a k x) → (∀ k x, 0 ≤ l k x) → (∀ k, 0 ≤ Λ k) → Tendsto ϱ atTop (𝓝 0) → (∀ k, M₀ ≤ k → ϱ k ≤ r) →
  (∀ k, M₀ ≤ k → ∀ s ∈ Icc v v', ∀ s' ∈ Icc s v', msh k ≤ ‖Q s' - Q s‖ → ENNReal.ofReal (Real.exp (-ε * k) * a k (Q s)) ≤ D.len Q s s') →
  (∀ k, M₀ ≤ k → ∀ s ∈ Icc v v', l k (Q s) ≤ Λ k * a k (Q s) ∧ ‖w k (Q s) - Q s‖ ≤ ϱ k ∧ intDist E (Metric.closedBall (Q s) (ϱ k)) (w k (Q s)) (w (k + 1) (Q s)) ≤ ENNReal.ofReal (l k (Q s))) →
  ∃ s ∈ Icc v v', (∑' k : ℕ, ENNReal.ofReal (l (M₀ + k) (Q s)) ≤ ENNReal.ofReal (C / c₀) * D.len Q v v' * ∑' k : ℕ, ENNReal.ofReal (msh (M₀ + k) * Real.exp (ε * ↑(M₀ + k)) * Λ (M₀ + k))) ∧
    intDist E (Metric.closedBall (Q s) r) (w M₀ (Q s)) (Q s) ≤ ∑' k : ℕ, ENNReal.ofReal (l (M₀ + k) (Q s))

/-! ### `StB9` -/

/-- **The conclusion of `StB9`** for the metrics `E t` with the units `s t`, in the band `b₁ ≤ |x-z|/r ≤ b₂` with the open buffer `b₁' < |x-z|/r < b₂'`: every `t`-arm, `t ∈ T ∪ T'`, costs `≥ b₀ s_t`; a `t`-arm of length `ℓ`, `t ∈ T`, and a `t'`-arm of length `ℓ'`, `t' ∈ T'`, `|t-t'| ≤ c_I`, are joined
at points on them in the buffer at `t'`-cost `≤ s_{t'} R' (ζ(ℓ/s_t + ℓ'/s_{t'}) + B)`. -/
structure BandGood (E : ℝ → ExtMetric (Space d)) (s : ℝ → ℝ) (T T' : Set ℝ) (cI ζ B b₀ R' : ℝ) (σ : Sh) (z : Space d) (r b₁' b₁ b₂ b₂' : ℝ) : Prop where
  arm : ∀ t ∈ T ∪ T', ∀ (Q : ℝ → Space d) (u v : ℝ), IsArm σ (E t) z r b₁ b₂ Q u v → ENNReal.ofReal (b₀ * s t) ≤ (E t).len Q u v
  join : ∀ t ∈ T, ∀ t' ∈ T', |t - t'| ≤ cI → ∀ (Q : ℝ → Space d) (u v : ℝ) (Q' : ℝ → Space d) (u' v' : ℝ), IsArm σ (E t) z r b₁ b₂ Q u v → IsArm σ (E t') z r b₁ b₂ Q' u' v' →
    Join (E t') (oband σ z r b₁' b₂') Q u v Q' u' v' (ENNReal.ofReal (s t' * R') * (ENNReal.ofReal ζ * ((E t).len Q u v / ENNReal.ofReal (s t) + (E t').len Q' u' v' / ENNReal.ofReal (s t')) + ENNReal.ofReal B))

omit [NeZero d] in
/-- the case `s = t` of the text: any two `t`-arms are joined at cost `≤ C_*(ℓ+ℓ')`, `C_* = R'(ζ + B/b₀)` -/
theorem BandGood.same {E : ℝ → ExtMetric (Space d)} {s : ℝ → ℝ} {T T' : Set ℝ} {cI ζ B b₀ R' : ℝ} {σ : Sh} {z : Space d} {r b₁' b₁ b₂ b₂' : ℝ} (h : BandGood E s T T' cI ζ B b₀ R' σ z r b₁' b₁ b₂ b₂') {t : ℝ} (ht : t ∈ T) (ht' : t ∈ T') (hc : 0 ≤ cI) (hs : 0 < s t)
    (hζ : 0 ≤ ζ) (hB : 0 ≤ B) (hb : 0 < b₀) (hR : 0 ≤ R') {Q : ℝ → Space d} {u v : ℝ} {Q' : ℝ → Space d} {u' v' : ℝ} (hQ : IsArm σ (E t) z r b₁ b₂ Q u v) (hQ' : IsArm σ (E t) z r b₁ b₂ Q' u' v') :
    Join (E t) (oband σ z r b₁' b₂') Q u v Q' u' v' (ENNReal.ofReal (R' * (ζ + B / b₀)) * ((E t).len Q u v + (E t).len Q' u' v')) := by
  obtain ⟨x, hx, y, hy, h1⟩ := h.join t ht t ht' (by simpa using hc) Q u v Q' u' v' hQ hQ'
  refine ⟨x, hx, y, hy, h1.trans ?_⟩
  have h2 := h.arm t (Or.inl ht) Q u v hQ
  have hp0 : 0 ≤ ((E t).len Q u v).toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ ((E t).len Q' u' v').toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hQ.finite] at h2 ⊢
  rw [← ENNReal.ofReal_toReal hQ'.finite]
  generalize ((E t).len Q u v).toReal = p at *
  generalize ((E t).len Q' u' v').toReal = q at *
  rw [ENNReal.ofReal_le_ofReal_iff hp0] at h2
  rw [← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hζ, ← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hp0 hq0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : B * s t ≤ B / b₀ * (p + q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left h2 hB, mul_nonneg hB (mul_nonneg hb.le hq0), mul_nonneg hB hq0]
  have h4 : s t * R' * (ζ * (p / s t + q / s t) + B) = R' * (ζ * (p + q) + B * s t) := by field_simp
  rw [h4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hR

/-- the fields of `StB9` and `StB10` at the scale `r`: every whole-space field modulo constants (any pin, any probability space; so also the canonical space of the law), or the field `X` of a noise at a scale `r ≤ 1` -/
def IsFld (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Distr d) (r : ℝ) : Prop := IsWholeSpaceField g P ∨ (r ≤ 1 ∧ ∃ S : Setup K P, g = S.Hfine)

/-- **`StB9` (Lemma 2.3, (8.3)).** The number `c_I > 0` depends on the family and `I = [a,b]` only. The band is round or cubic; `η` is the pin, `V ⊇` buffer `∪ supp η` an open window. Given `ζ, p' ∈ (0,1)` and `θ` there are `B < ∞`, `b₀ > 0`, which do NOT depend on `T, T', R, R'` or the place `(z,r)`: for simultaneous data `(T,θ,R)`, `(T',θ,R')`
the conclusion `BandGood` holds on an event `G` of probability `≥ 1 - p'`, which is an event of the field in `z + rV` modulo constants. Whole-space fields at every place `(z,r)`; the field `X` for `r ≤ 1`, every `z` (it is stationary, so no region is needed).
For the reverse joining exchange `T` and `T'`. The case `t = t'` of the text: `BandGood.same`. -/
def StB9 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b : ℝ), IsFam K χ D → 0 < a → a ≤ b → ∃ cI : ℝ, 0 < cI ∧
  ∀ (σ : Sh) (b₁' b₁ b₂ b₂' : ℝ), 0 < b₁' → b₁' < b₁ → b₁ < b₂ → b₂ < b₂' → ∀ (η : PinDensity (Space d)) (V : Set (Space d)), IsOpen V → oband σ 0 1 b₁' b₂' ⊆ V → tsupport η.toFun ⊆ V →
    ∀ ζ p' θ : ℝ, 0 < ζ → 0 < p' → 0 < θ → θ ≤ 1 → ∃ B b₀ : ℝ, 0 < B ∧ 0 < b₀ ∧
      ∀ (β : ℝ) (T T' : Set ℝ) (R R' : ℝ), 0 ≤ β → β < √(2 * d) → IsSimData K χ D β (Icc a b) T θ R pm pm → IsSimData K χ D β (Icc a b) T' θ R' pm pm →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (z : Space d) (r : ℝ), 0 < r → IsFld K P g r →
          ∃ G : Set Ω, Sep.Loc P (restrictionSigma g (mv z r V)) G ∧ P Gᶜ ≤ ENNReal.ofReal p' ∧
            ∀ᵐ ω ∂P, ω ∈ G → BandGood (fun t => (D t (g ω)).toExtMetric) (fun t => unitS η χ t (g ω) z r) T T' cI ζ B b₀ R' σ z r b₁' b₁ b₂ b₂'

/-!
**Derivation of `StB9`.** `I = [a,b]`; by `StB7`(a) `|χ| ≤ Λ := |χ(a)| + √(2d)(b-a)` on `I`, so all constants of `StB2`, `StB5` are fixed (they come before `D`, and depend on `Λ` and `b`). `pm` = the smaller of those of `StB2` and `StB5`.
1. *Reduction to `g = h`, `(z,r) = (0,1)`.* `BandGood` is invariant under `similarity`, and under `g ↦ g + c` (both sides get the factor `e^{t'c}`, `s_t` gets `e^{tc}`). For a whole-space field `pinF η g z r` has the law of the field pinned by `η` (`A2.isPinnedField_pinO`), and so has `S.h - m`. For `X` and `r = 2^{-k}r'`, `r' ∈ (1/2,1]`:
   `X(z+r·) = X_k(z+r·) + H_k(z+r·)`; `X_k(z + 2^{-k}·)` is the `X` of another noise (`A2.exists_zoom`), `H_k(z+r·) - H_k(z)` is tight on compact sets uniformly in `k`; then `StA2t` for `r'`. A continuous summand `f` with `|f| ≤ M` on the buffer changes costs and units by `e^{±bM}`; `M` depends on `p'` only and goes into `B`, `b₀`, and into `ζ` (take `ζe^{-4bM}` in what follows).
2. *Lower bound for arms.* `StB1` with `V` = the closed band, `ρ = b₂ - b₁`, for `T` and `T'`: `ℓ ≥ θe^{-u}` off `Ce^{-cu²/log(2+u)}`; `b₀ = θe^{-u}·(tightness of the pin)`.
3. *Attachment.* `f = gau σ` is `1`-Lipschitz for both shapes, an arm has `|f(Q v') - f(Q v)| = b₂ - b₁ =: c₀`: no coordinate is needed for the cubic band. `StB8` with source `D_t`, target `D_{t'}`: exits from `StB2`(a) for `T`, `a_k = θu_k(t,·)`; links from `StB5` for `T'` (`A = 8(d+1)`, `R₀ = b₂'√d + 1`),
   `l_k = R'e^{εk}u_k(t',·)`, `ϱ_k = max(A,Λ')(k+1)²2^{-k}`, `w_k(x)` = a chosen representative. By `StA2`(d), `|H_k| ≤ C₀k log 2` on the ball for `k ≥ M₀`, so `u_k(t',x)/u_k(t,x) ≤ e^{C₁|t-t'|k}`, `C₁ = (√(2d) + C₀) log 2`, and `Λ_k = (R'/θ)e^{(ε + C₁|t-t'|)k}`.
   The sum `Σ_{k≥M₀} 2^{-k}e^{(2ε + C₁c_I)k}` converges for `ε = (log 2)/8`, `c_I = (log 2)/(4C₁)`, and is `≤ C2^{-M₀/2}`. So the attachment costs `≤ R'ζℓ` for `M₀ = M₀(ζ,θ,bands)`: **no dependence on `R`, `R'`**. The arm `Q'`: source and target `D_{t'}`, exits from `StB2`(a) for `T'` with the same `θ`.
4. *Middle part.* `w_{M₀}(p)`, `w_{M₀}(q)`: a polygon from `p` to `q` in the open buffer (connected since `d ≥ 2`), `≤ C2^{M₀}` steps `≤ 2^{-M₀}`, `join` of `Linked` at each vertex, balls of radius `ϱ_{M₀} <` half the distance of band and complement of the buffer. Cost `≤ C2^{M₀}R'e^{εM₀} sup u_{M₀}(t',·) ≤ R'B`, `B = B(M₀,Λ,b,p')` by `StA2`(c).
5. *Failure.* `StB2`, `StB5` at all `k ≥ M₀` with this fixed `ε`: `Σ_{k≥M₀} C exp(Ck - cε²k²/log(k+2)) ≤ p'/8` for `M₀` large. `Φ(1/ε) ≤ M₀`.
6. *Local event.* The complement of `BandGood` is `∃` two paths with a Borel relation between the paths, the units and the distances `D_t(·,·;F_n)`, `F_n ↑` buffer compact, `t ∈ T ∪ T'` countable: `StA4`(b) and `StA5`. For the units: `unitS` divided by one of them is a function of `g|_{z+rV}` modulo constants since `supp η ⊆ V`.
**Remarks.** (i) The event lives in a window `V` which contains the support of the pin: in the applications the pin `3.1 < |x| < 3.3` is not in the buffer `5.5 < |x| < 7.5`; (ii) `R` of the source does not occur at all. `StB9` for all `T` at one failure probability needs simultaneous (low), (up), as in `IsSimData`.
-/

/-! ### Derivations -/

omit [NeZero d] in
/-- the places of `StB4` with `ℓ = 8` are the centres of the sites -/
theorem pt_eq_sctr (k : ℕ) (i : HigherDimLFPP.Perc.Zd d) : B4.pt 8 k i = sctr k i := by ext j; simp [B4.pt, sctr, msh, HigherDimLFPP.DGZ.latPt]

theorem child_eq (i : HigherDimLFPP.Perc.Zd d) : B4.child e1 i = child i := rfl

/-- the hypothesis of `StB4` on the eligible sites -/
theorem elig_child {O : ℕ → Set (HigherDimLFPP.Perc.Zd d)} {k : ℕ} {z : HigherDimLFPP.Perc.Zd d} (h : EligSite O k z) : z ∈ O k ∧ B4.child e1 z ∈ O (k + 1) ∧ ∀ w, HigherDimLFPP.Perc.LAdj (B4.child e1 z) w → w ∈ O (k + 1) := h

/-- after `StB7`(a): simultaneous data in `[a,b]` satisfy the hypothesis of `StB1`, `StB2`, `StB5` with one `Λ`, so with uniform constants -/
theorem IsSimData.isPar {K : NoiseKernel d} (h7 : StB7 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b β θ R p₀ p₁ : ℝ} (ha : 0 < a) {T : Set ℝ} (h : IsSimData K χ D β (Icc a b) T θ R p₀ p₁) :
    IsPar K χ D b (|χ a| + √(2 * d) * (b - a)) T := by
  refine ⟨hD, h.countable, fun t ht => ha.trans_le (h.subset ht).1, fun t ht => (h.subset ht).2, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := h.subset ht
  have h3 := (h7 hd χ D hD).1 a t ha (ha.trans_le h1)
  rw [abs_of_nonneg (sub_nonneg.2 h1)] at h3
  have h4 : √(2 * (d : ℝ)) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (χ t) (χ a)]

/-! ### `StB10`, `StB11` -/

/-- **`StB10` (many good scales).** Windows of index `j`: `α r_j < |x-z| < α' r_j`, `r_j = A^{-j}`; sites `Sep.site s A n₂ j x`, `n₂` the finest level. `E z j` is the event which FAILS at `(z,r_j)`, an event of the field in the window modulo constants, `P(E z j) ≤ p`.
The mesh `s` may be as small as one likes, so `|z_j(x) - x| ≤ d s r_j ≤ r_j/1000` can be asked for. `p` depends on `d, K, α, α', s, A, κ, C₁`; only `C`, `n₀` depend on the region.
(i) Whole-space fields, one window `[n₁,n₂]` of indices, `n₂` the finest level: at most `κ·#` failures at every `x`, off probability `C(1+A^{n₂})^d e^{-C₁#}`.
(ii) Whole-space fields and `X`, `n ≥ n₀`, off probability `Ce^{-C₁n}`: for all `x` and all windows `[m₁,m₂] ⊆ [1,2n]` of length `≥ κn` at once at most `κ·#` failures, sites with finest level `2n`.
Large scales `r_i = A^i` about bounded centres: `Sep.frequently_good`, proved. -/
def StB10 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∀ α α' : ℝ, 0 < α → α < α' → ∃ s₀ A₀ : ℝ, 0 < s₀ ∧ 1 < A₀ ∧ ∀ s A : ℝ, 0 < s → s ≤ s₀ → A₀ ≤ A → ∀ κ C₁ : ℝ, 0 < κ → 0 ≤ C₁ → ∃ p : ℝ, 0 < p ∧ ∀ R : ℝ, 0 ≤ R → ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsWholeSpaceField h P → ∀ (n₁ n₂ : ℤ) (E : Space d → ℤ → Set Ω), n₁ ≤ n₂ →
    (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, Sep.Loc P (restrictionSigma h (ann z (α * A ^ (-j)) (α' * A ^ (-j)))) (E z j) ∧ P (E z j) ≤ ENNReal.ofReal p) →
      Off P (C * (1 + A ^ n₂) ^ d * Real.exp (-C₁ * (Finset.Icc n₁ n₂).card)) fun ω => ∀ x : Space d, ‖x‖ ≤ R → (Nat.card {j : ℤ // j ∈ Finset.Icc n₁ n₂ ∧ ω ∈ E (Sep.site s A n₂ j x) j} : ℝ) ≤ κ * (Finset.Icc n₁ n₂).card) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), IsFld K P g 1 → ∀ (n : ℕ) (E : Space d → ℤ → Set Ω), n₀ ≤ n →
    (∀ j ∈ Finset.Icc (1 : ℤ) (2 * n), ∀ z, Sep.Loc P (restrictionSigma g (ann z (α * A ^ (-j)) (α' * A ^ (-j)))) (E z j) ∧ P (E z j) ≤ ENNReal.ofReal p) →
      Off P (C * Real.exp (-C₁ * n)) fun ω => ∀ x : Space d, ‖x‖ ≤ R → ∀ m₁ m₂ : ℤ, 1 ≤ m₁ → m₂ ≤ 2 * n → κ * n ≤ (Finset.Icc m₁ m₂).card →
        (Nat.card {j : ℤ // j ∈ Finset.Icc m₁ m₂ ∧ ω ∈ E (Sep.site s A (2 * n) j x) j} : ℝ) ≤ κ * (Finset.Icc m₁ m₂).card

/-- **`StB11`.** For every `ψ > 0` and every density pin `ρ` the metric at `ψ` is an exponential metric of `StrongConfluence` with the charge `q(ψ)`. The clause `component` (one finite component) needs `StB6`(a), `StB2`(a), `StB8` ((2.7) at the fixed `ψ`), `StA4`.
Its theorems at one fixed parameter may be used from Section 9 on (`StU1`), not in A, B, C. -/
def StB11 (d : ℕ) [NeZero d] (K : NoiseKernel d) : Prop := 2 ≤ d → ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ ψ : ℝ, 0 < ψ → ∀ ρ : PinDensity (Space d), IsExponentialMetric ψ (chg χ ψ) ρ (D ψ)

end ChargeContinuity.Skel
