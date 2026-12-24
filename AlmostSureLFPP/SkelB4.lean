import AlmostSureLFPP.SkelB3

/-!
# Exact statements of the steps B7, B8, B9

**Remarks.**
* B7 is about any fields `φ_n` with `Near`, `C = 1`; so it covers the worlds and the heat kernel.
* B9 has two forms. `StB9` is about medians; `StB9a` is for a known limit, where no median is needed: a partner with factor `k < 1` would give `D ≤ k D`.
* B8: the constants `α, γ` are chosen before the sequence. So for one family the conclusion holds for all large `v` (`rate_of_ch` in `SkelChSeamB`, by contradiction with sequences).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-- **B7 (local match)**: if `Near` holds with `C = 1`, the local match holds in both directions, for all weights bounded by `B` and `B`-Lipschitz at once, with probability `→ 1`. (Compactness of curves and of the weights, J19a, J19b, J16.) -/
def StB7 (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
  ∀ φ : ℕ → Ω → C(Space d, ℝ), Near P ψ 1 f (fun ω => D (h ω)) φ → ∀ B cap η ζ : ℝ, 0 ≤ B → 0 < cap → 0 < η → 0 < ζ → Tendsto (fun n => P {ω | ¬ (Tst.lm cap η ζ).Hyp ψ B 0 (D (h ω)).toExtMetric (φ n ω)}) atTop (𝓝 0)

/-- **B9a (no gain, known limit)**: `Near` with `C = 1` implies `NoGain`. -/
def StB9a (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
  ∀ φ : ℕ → Ω → C(Space d, ℝ), Near P ψ 1 f (fun ω => D (h ω)) φ → NoGain P (fun ω => D (h ω)) fun n ω => pathMet ψ (φ n ω)

/-- **B9 (no gain, medians)**: `D` normalized on the shell `{s ≤ |x| ≤ 2s}`, and the lower median of the crossing cost of this shell for the path metric of `φ_n` is `1` for every `n`. Then `NoGain`. Used for the new families of Part C, whose limits are not known. (Only the continuity D1 and the unique median D2 of `D` are used.) -/
def StB9 (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ s : ℝ, 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
  ∀ φ : ℕ → Ω → C(Space d, ℝ), (∀ n, AEMeasurable (φ n) P) → (∀ n, lowerMed P (fun ω => crossT (lfppDist ψ (φ n ω)) s (2 * s)) = 1) → NoGain P (fun ω => D (h ω)) fun n ω => pathMet ψ (φ n ω)

section
variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the averages over the levels `c v_n ≤ j ≤ c' v_n` of the probability that the local match fails at depth `v_n - j` tend to `0`, for all accuracies and all `0 < c < c' < 1` -/
def World.AvgLm (W : World (d := d) P) (o : ℕ → Option (Mollifier d)) (ψ : ℝ) (a : ℕ → Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) (v : ℕ → ℝ) : Prop :=
  ∀ B cap η ζ : ℝ, 0 ≤ B → 0 < cap → 0 < η → 0 < ζ → ∀ c c' : ℝ, 0 < c → c < c' → c' < 1 →
    Tendsto (fun n => (∑ j ∈ Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊, (P (W.badHyp (o n) ψ (a n) D (.lm cap η ζ) B (v n - j))).toReal) / v n) atTop (𝓝 0)

/-- geodesics (as in `GeoPart`) have partners in both directions with factor `1+u` and errors `δ` -/
def World.badGeo (W : World (d := d) P) (o : Option (Mollifier d)) (ψ : ℝ) (a : Scale → ℝ) (D : Distribution d → LSCMetric (Space d)) (v R M u δ : ℝ) : Set Ω :=
  {ω | ¬ (GeoPart (W.M D ω) (W.T o ψ a v ω) R M (1 + u) δ ∧ GeoPart (W.T o ψ a v ω) (W.M D ω) R M (1 + u) δ)}

end

/-- **B8 (comparison with a factor `1+u`)**: `∃ p₀ ∀ Λ, u ∃ α, γ`: for a sequence of cutoffs of one world with the package `Λ, p₀` up to the depths `v_n → ∞` (model, radius and normalizer may depend on `n`), averaged local match and no gain, for all `R, M` and all large `n`: off probability `2^{-γ v_n}` the geodesics have partners with factor `1+u` and errors `2^{-α v_n}`, in both directions.
Order: `λ` from B4r (`m = 1/H`, `λ = 1/(2H²)`) and `A₁` from the count of radii with B5l; `τ = 1/(4A₁)`; start `C₀'` from B6b; then J5 (`Itr.main`) gives `e, ζ, v, N`; `4C/N₁ ≤ e` with `C` from B4j; `η` from B4j; accuracy `lm 4H η ζ'`; `p₁` from MANY; bands `b_1 > b_2 > …`, `b_{i+1} ≤ b_i/8`. A set of `≥ 1/5` of one band with `κ ≤ (1+v)^{-1}` in `N` bands along infinitely many `n` contradicts `NoGain`.
The levels at which local match fails with probability `> p₁` are `o(v_n)`: they are the set `bad` of `Itr.main`. -/
def StB8 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ Λ u : ℝ, 1 ≤ Λ → 0 < u → ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ), Tendsto v atTop atTop → Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0) → (∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)) →
    W.AvgLm o ψ a D v → NoGain P (fun ω => D (W.h ω)) (fun n => W.T (o n) ψ (a n) (v n)) →
    ∀ R M : ℝ, 1 ≤ R → 0 < M → ∀ᶠ n in atTop, P (W.badGeo (o n) ψ (a n) D (v n) R M u ((2 : ℝ) ^ (-(α * v n)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * v n)))

/-! ### The rate for a known limit -/

/-- **Local match at all large depths ⇒ averages.** -/
theorem avgLm_of [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : World (d := d) P} {o : Option (Mollifier d)} {ψ : ℝ} {a : Scale → ℝ} {D : Distribution d → LSCMetric (Space d)}
    (H : ∀ B cap η ζ : ℝ, 0 ≤ B → 0 < cap → 0 < η → 0 < ζ → ∀ w : ℕ → ℝ, Tendsto w atTop atTop → Tendsto (fun n => P (W.badHyp o ψ a D (.lm cap η ζ) B (w n))) atTop (𝓝 0)) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    W.AvgLm (fun _ => o) ψ (fun _ => a) D v := by
  intro B cap η ζ hB hcap hη hζ c c' hc hcc hc'
  have key : ∀ e > 0, ∃ w₀ : ℝ, ∀ w ≥ w₀, (P (W.badHyp o ψ a D (.lm cap η ζ) B w)).toReal ≤ e := fun e he => by
    by_contra hcon
    push Not at hcon
    choose w hw hbad using fun n : ℕ => hcon n
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (H B cap η ζ hB hcap hη hζ w (tendsto_atTop_mono hw tendsto_natCast_atTop_atTop))
    obtain ⟨n, hn⟩ := (h1.eventually (Iio_mem_nhds (by simpa using he))).exists
    exact absurd hn (not_lt.2 (hbad n).le)
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨w₀, hw₀⟩ := key (e / 4) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually (eventually_ge_atTop (max 1 (w₀ / (1 - c')))))
  refine ⟨N, fun n hn => ?_⟩
  have h1 : 1 ≤ v n := (le_max_left _ _).trans (hN n hn)
  have h2 : w₀ ≤ (1 - c') * v n := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - c')).1 ((le_max_right _ _).trans (hN n hn))
    linarith
  have h3 : (∑ j ∈ Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊, (P (W.badHyp o ψ a D (.lm cap η ζ) B (v n - j))).toReal) ≤ (v n + 1) * (e / 4) := by
    refine (Finset.sum_le_card_nsmul _ _ (e / 4) fun j hj => hw₀ _ ?_).trans ?_
    · have h4 : (j : ℝ) ≤ c' * v n := (Nat.cast_le.2 (Finset.mem_Icc.1 hj).2).trans (Nat.floor_le (by nlinarith))
      change w₀ ≤ v n - j
      linarith
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have h5 : ((Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊).card : ℝ) ≤ (⌊c' * v n⌋₊ : ℝ) + 1 := by rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le _ _
      have h6 : (⌊c' * v n⌋₊ : ℝ) ≤ c' * v n := Nat.floor_le (by nlinarith)
      nlinarith
  have h7 : 0 ≤ ∑ j ∈ Finset.Icc ⌈c * v n⌉₊ ⌊c' * v n⌋₊, (P (W.badHyp o ψ a D (.lm cap η ζ) B (v n - j))).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h7 (by linarith)), div_lt_iff₀ (by linarith)]
  nlinarith

theorem World.Adm.mono [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : World (d := d) P} {o : Option (Mollifier d)} {ρ₀ ρ₁ : ℝ} (h : W.Adm o ρ₀) (hρ : ρ₀ ≤ ρ₁) : W.Adm o ρ₁ := by
  match W, o, h with
  | .field _ _, some _, h => exact Subset.trans h (Metric.closedBall_subset_closedBall hρ)
  | .noise _ _ _ _, none, _ => trivial
  | .noise _ _ _ _, some _, h => exact Subset.trans h (Metric.closedBall_subset_closedBall hρ)

/-- the depths `v_n → ∞` as cutoffs `→ 0` -/
theorem tendsto_dep {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Tendsto (fun n => dep (v n)) atTop Assembly.smallScales := by
  rw [ST.tendsto_smallScales]
  exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp hv)

/-- **J20, B0L, StNear: `Near` with `C = 1` along every sequence of depths**, from convergence in probability. -/
theorem near_of [NeZero d] (h20 : StJ20 d) (h0 : StB0L d) (hN : StNear d) (hd : 2 ≤ d) {k : Option (NoiseKernel d)} {f : ℕ → C(Space d, ℝ)} (hf : GirsDir d k f) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (hW : W.ker = k) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) (H : ConvP P ψ a (W.cut o) fun ω => D (W.h ω))
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Near P ψ 1 f (fun ω => D (W.h ω)) fun n => W.φ o ψ a (v n) := by
  refine hN ψ f hψ P _ _ ?_ fun s hs => ?_
  · filter_upwards [hv.eventually (eventually_ge_atTop 0)] with n hn
    have h1 := (h0 hd P P W W rfl o ρ₀ ho (dep (v n)) (Or.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))).1.snd
    exact h1.sub_const _
  · obtain ⟨t, ht, h2⟩ := (h20 hd k f hf ψ q D hD P W hW o ρ₀ ho a ha).1 H (fun n => dep (v (s n))) (tendsto_dep (hv.comp hs.tendsto_atTop))
    exact ⟨t, ht, h2⟩

end AlmostSureLFPP.Skel
