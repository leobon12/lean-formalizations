import ChargeContinuity.SkelP

/-!
# Derivations between the steps of Section 5

* `test_at_sites`: `StP3` and `P(𝓗(b')) ≥ 1 - p` give the test at every `(z,r)` for the metrics of the field itself (input of `StP5`, and of `StR1`, `StR2`).
* `improve`: the induction step (5.8) for one pair of times: from the coefficient `c₀` and error `e₀` to `c₁`, `e₁`. Its hypothesis `step` is what `StP5` gives.
* `coeff_step`: the numbers `c_j = b' + ε/3 + C₀(1 - c_*/2)^j` fit.
* `improve_of_P5`: the same with the conclusion of `StP5` in its own words (`wlen`, `wdist`).
* `improved_event`, `start_event`: `StP7`(a), `StP7`(b) in the form of the event `𝓖(c')` of (7.3) with a separation `1/Ψ(X)`, `Ψ ∈ 𝒯`, as `StR9` and `StS2` use them; `isPen_annulus`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.PJoin

variable {d : ℕ}

/-! ### `StP3` → `StP5`, `StR1`, `StR2` -/

/-- the test at one site, with the failure probability of the unit test; the ratio of the units is asked inside the event -/
theorem test_at_sites [NeZero d] {K : NoiseKernel d} (h3 : StP3 K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t s M b' p : ℝ} (ht : 0 < t) (hs : 0 < s) (hH : HProb K D t s M b' p)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {g : Ω → Distr d} (hg : IsWorkField S g) (z : Space d) {r : ℝ} (hr : 0 < r) :
    Off μ p fun ω => ∀ κ : ℝ, unitS (pinA d) χ s (g ω) z r ≤ Real.exp κ * unitS (pinA d) χ t (g ω) z r →
      HTestAt (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric z r (M * unitS (pinA d) χ t (g ω) z r) (b' * Real.exp κ) := by
  obtain ⟨-, h2, h1⟩ := h3 χ D hD s t hs ht S g hg z r hr
  refine Off.of_ae (A := fun ω => HTest (D t (pinF (pinA d) (g ω) z r)).toExtMetric (D s (pinF (pinA d) (g ω) z r)).toExtMetric M b') ?_ (h1.mono fun ω h hω κ hκ => h M b' κ hω hκ)
  exact (h2 S M b').trans_le (hH S)

/-! ### The step of the induction in `StP6` -/

/-- **One step of (5.8).** `len q = ` length of the path up to the time `q`; `M q e = M_E(P(q),P(e))`. -/
theorem improve {len : ℝ → ℝ} {M : ℝ → ℝ → ℝ≥0∞} {u v c₀ c₁ b cS e₀ e₁ l₀ γ : ℝ} (huv : u ≤ v) (hmono : MonotoneOn len (Icc u v)) (hcont : ContinuousOn len (Icc u v))
    (hrefl : M u u = 0) (htri : ∀ q r e, M q e ≤ M q r + M r e) (hlsc : LowerSemicontinuousOn (M u) (Icc u v))
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hb : 0 ≤ b) (hbc : b ≤ c₀) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hl₀ : 0 < l₀) (hγ : 0 < γ)
    (hcoef : c₀ - cS * (c₀ - b) + γ ≤ c₁) (herr : 2 * e₀ ≤ γ * l₀)
    (prev : ∀ q e, u ≤ q → q ≤ e → e ≤ v → M q e ≤ ENNReal.ofReal (c₀ * (len e - len q) + e₀))
    (step : ∀ q, u ≤ q → q ≤ v → M q v ≤ ENNReal.ofReal (e₁ / 2) ∨ ∃ q₁ s₁ s₂, q ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ q₁ ∧ q₁ ≤ v ∧ l₀ ≤ len q₁ - len q ∧
      cS * (len q₁ - len q) ≤ len s₂ - len s₁ ∧ M s₁ s₂ ≤ ENNReal.ofReal (b * (len s₂ - len s₁))) :
    M u v ≤ ENNReal.ofReal (c₁ * (len v - len u) + e₁) := by
  have hu : u ∈ Icc u v := left_mem_Icc.2 huv
  have hv : v ∈ Icc u v := right_mem_Icc.2 huv
  let Z : Set ℝ := {q | q ∈ Icc u v ∧ M u q ≤ ENNReal.ofReal (c₁ * (len q - len u) + e₁ / 2)}
  have hZ : IsCompact Z := by
    refine IsSeqCompact.isCompact fun x hx => ?_
    obtain ⟨q, hq, ψ, hψ, hlim⟩ := isCompact_Icc.isSeqCompact fun n => (hx n).1
    refine ⟨q, ⟨hq, ?_⟩, ψ, hψ, hlim⟩
    have hw : Tendsto (x ∘ ψ) atTop (𝓝[Icc u v] q) := tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hx (ψ n)).1⟩
    have h1 : Tendsto (fun n => ENNReal.ofReal (c₁ * (len ((x ∘ ψ) n) - len u) + e₁ / 2)) atTop (𝓝 (ENNReal.ofReal (c₁ * (len q - len u) + e₁ / 2))) :=
      ENNReal.tendsto_ofReal ((((hcont q hq).tendsto.comp hw).sub_const _).const_mul _ |>.add_const _)
    refine le_of_forall_lt fun y hy => ?_
    have h2 := hw.eventually (hlsc q hq y hy)
    exact lt_of_lt_of_le (exists_between hy).choose_spec.1 (ge_of_tendsto h1 ((hw.eventually (hlsc q hq _ (exists_between hy).choose_spec.2)).mono fun n hn => hn.le.trans (hx (ψ n)).2))
  obtain ⟨z, ⟨hz, hzM⟩, hmax⟩ := hZ.exists_isGreatest ⟨u, hu, by rw [hrefl]; exact bot_le⟩
  have h0 : 0 ≤ len z - len u := sub_nonneg.2 (hmono hu hz hz.1)
  rcases step z hz.1 hz.2 with hnear | ⟨q₁, s₁, s₂, h1, h2, h3, h4, hl, hl', hM⟩
  · refine (htri u z v).trans ((add_le_add hzM hnear).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (hmono hz hv hz.2) hc₁
    nlinarith
  · exfalso
    have hs₁ : s₁ ∈ Icc u v := ⟨hz.1.trans h1, h2.trans (h3.trans h4)⟩
    have hs₂ : s₂ ∈ Icc u v := ⟨hs₁.1.trans h2, h3.trans h4⟩
    have hq₁ : q₁ ∈ Icc u v := ⟨hs₂.1.trans h3, h4⟩
    have m1 := hmono hz hs₁ h1
    have m2 := hmono hs₁ hs₂ h2
    have m3 := hmono hs₂ hq₁ h3
    have hlt : z < q₁ := lt_of_not_ge fun h => by linarith [hmono hq₁ hz h]
    refine absurd (hmax ⟨hq₁, ?_⟩) (not_le.2 hlt)
    have p1 := prev z s₁ hz.1 h1 hs₁.2
    have p2 := prev s₂ q₁ hs₂.1 h3 h4
    refine (htri u z q₁).trans ((add_le_add hzM ((htri z s₁ q₁).trans (add_le_add p1 ((htri s₁ s₂ q₁).trans (add_le_add hM p2))))).trans ?_)
    have a1 : 0 ≤ c₀ * (len s₁ - len z) + e₀ := by nlinarith
    have a2 : 0 ≤ b * (len s₂ - len s₁) := by nlinarith
    have a3 : 0 ≤ c₀ * (len q₁ - len s₂) + e₀ := by nlinarith
    rw [← ENNReal.ofReal_add a2 a3, ← ENNReal.ofReal_add a1 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : (c₀ - b) * (cS * (len q₁ - len z)) ≤ (c₀ - b) * (len s₂ - len s₁) := mul_le_mul_of_nonneg_left hl' (sub_nonneg.2 hbc)
    have k2 : γ * l₀ ≤ γ * (len q₁ - len z) := mul_le_mul_of_nonneg_left hl hγ.le
    have k3 : (c₀ - cS * (c₀ - b) + γ) * (len q₁ - len z) ≤ c₁ * (len q₁ - len z) := mul_le_mul_of_nonneg_right hcoef (by linarith)
    nlinarith

/-- **The numbers**: `c_j = b' + ε/3 + C₀(1 - c_*/2)^j` satisfies the condition of `improve` with `b = b' + ε/6`, `γ = c_* ε/6`. -/
theorem coeff_step {b' ε C₀ cS : ℝ} (hC : 0 ≤ C₀) (h0 : 0 ≤ cS) (h1 : cS ≤ 1) (j : ℕ) :
    (b' + ε / 3 + C₀ * (1 - cS / 2) ^ j) - cS * ((b' + ε / 3 + C₀ * (1 - cS / 2) ^ j) - (b' + ε / 6)) + cS * ε / 6 ≤ b' + ε / 3 + C₀ * (1 - cS / 2) ^ (j + 1) := by
  have h : 0 ≤ C₀ * (1 - cS / 2) ^ j := mul_nonneg hC (pow_nonneg (by linarith) _)
  rw [pow_succ]; nlinarith [mul_nonneg h0 h]

/-- **`StP5` → the step of `StP6`**, in the words of `StP5`. `len` is the `w`-length of `P` up to a time; `far` is the conclusion of `StP5` at the depth `m` (`ρ = 4A^{-m}`, `l₀ = e^{-C₁₃m}`); `near` is `StD1`(b) between regular points (`StP4`) at distance `≤ ρ`, with `e₁ = e^{-κm}`. -/
theorem improve_of_P5 {D E : ExtMetric (Space d)} {w : Space d → ℝ} {U : Set (Space d)} {P : ℝ → Space d} {len : ℝ → ℝ} {u v c₀ b' ε cS e₀ e₁ l₀ ρ C₀ : ℝ} {j : ℕ} (huv : u ≤ v)
    (hlen : ∀ q e, u ≤ q → q ≤ e → e ≤ v → len q ≤ len e ∧ wlen D w P q e = ENNReal.ofReal (len e - len q)) (hcont : ContinuousOn len (Icc u v))
    (hrefl : wdist E w U (P u) (P u) = 0) (htri : ∀ x y z, wdist E w U x z ≤ wdist E w U x y + wdist E w U y z) (hlsc : LowerSemicontinuousOn (fun q => wdist E w U (P u) (P q)) (Icc u v))
    (hb' : 1 ≤ b') (hε : 0 < ε) (hC : 0 ≤ C₀) (hcS : 0 < cS) (hcS1 : cS < 1) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hl₀ : 0 < l₀) (hc₀ : c₀ = b' + ε / 3 + C₀ * (1 - cS / 2) ^ j) (herr : 2 * e₀ ≤ cS * ε / 6 * l₀)
    (prev : ∀ q e, u ≤ q → q ≤ e → e ≤ v → wdist E w U (P q) (P e) ≤ ENNReal.ofReal c₀ * wlen D w P q e + ENNReal.ofReal e₀)
    (near : ∀ q, u ≤ q → q ≤ v → ‖P q - P v‖ ≤ ρ → wdist E w U (P q) (P v) ≤ ENNReal.ofReal (e₁ / 2))
    (far : ∀ q e, u ≤ q → q ≤ e → e ≤ v → ρ < ‖P q - P e‖ → ∃ q₁ s₁ s₂, q ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ q₁ ∧ q₁ ≤ e ∧ ENNReal.ofReal l₀ ≤ wlen D w P q q₁ ∧
      ENNReal.ofReal cS * wlen D w P q q₁ ≤ wlen D w P s₁ s₂ ∧ wdist E w U (P s₁) (P s₂) ≤ ENNReal.ofReal (b' + ε / 6) * wlen D w P s₁ s₂) :
    wdist E w U (P u) (P v) ≤ ENNReal.ofReal (b' + ε / 3 + C₀ * (1 - cS / 2) ^ (j + 1)) * wlen D w P u v + ENNReal.ofReal e₁ := by
  have hpow : ∀ i : ℕ, 0 ≤ C₀ * (1 - cS / 2) ^ i := fun i => mul_nonneg hC (pow_nonneg (by linarith) _)
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; linarith [hpow j]
  have hc₁0 : 0 ≤ b' + ε / 3 + C₀ * (1 - cS / 2) ^ (j + 1) := by linarith [hpow (j + 1)]
  have key := improve (len := len) (M := fun q e => wdist E w U (P q) (P e)) (c₀ := c₀) (c₁ := b' + ε / 3 + C₀ * (1 - cS / 2) ^ (j + 1)) (b := b' + ε / 6) (cS := cS) (e₀ := e₀) (e₁ := e₁) (l₀ := l₀) (γ := cS * ε / 6) huv
    (fun q hq e he hqe => (hlen q e hq.1 hqe he.2).1) hcont hrefl (fun q r e => htri _ _ _) hlsc hc₀0 hc₁0 (by linarith) (by rw [hc₀]; linarith [hpow j]) he₀ he₁ hl₀ (by positivity)
    (by rw [hc₀]; exact coeff_step hC hcS.le hcS1.le j) herr (fun q e hq hqe he => ?_) fun q hq hqv => ?_
  · obtain ⟨h1, h2⟩ := hlen u v le_rfl huv le_rfl
    rwa [ENNReal.ofReal_add (mul_nonneg hc₁0 (sub_nonneg.2 h1)) he₁, ENNReal.ofReal_mul hc₁0, ← h2] at key
  · obtain ⟨h1, h2⟩ := hlen q e hq hqe he
    rw [ENNReal.ofReal_add (mul_nonneg hc₀0 (sub_nonneg.2 h1)) he₀, ENNReal.ofReal_mul hc₀0, ← h2]
    exact prev q e hq hqe he
  · rcases le_or_gt ‖P q - P v‖ ρ with h | h
    · exact Or.inl (near q hq hqv h)
    · obtain ⟨q₁, s₁, s₂, h1, h2, h3, h4, hl, hl', hM⟩ := far q v hq hqv le_rfl h
      obtain ⟨m1, w1⟩ := hlen q q₁ hq (h1.trans (h2.trans h3)) h4
      obtain ⟨m2, w2⟩ := hlen s₁ s₂ (hq.trans h1) h2 (h3.trans h4)
      refine Or.inr ⟨q₁, s₁, s₂, h1, h2, h3, h4, ?_, ?_, ?_⟩
      · rw [w1] at hl
        by_contra hcon
        exact absurd hl (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hl₀).2 (not_le.1 hcon)))
      · rw [w1, w2, ← ENNReal.ofReal_mul hcS.le] at hl'
        exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 m2)).1 hl'
      · rwa [ENNReal.ofReal_mul (by linarith), ← w2]

/-! ### `StP7` → the event `𝓖(c')` of (7.3), used in `StR9` and `StS2` -/

/-- **The depth.** One `T ∈ 𝒯`: if `X ≥ 1` bounds `1/δ`, `H + k₀`, the cost cap and `1/e₀`, then every `x ≥ T(X)` serves the failure `q`, the additive error, the cap and the class of end points. -/
theorem exists_large {C c q : ℝ} {Φ : ℝ → ℝ} (hΦ : A1.InT Φ) (hc : 0 < c) (hq : 0 < q) : ∃ T : ℝ → ℝ, A1.InT T ∧ ∀ X δ Y : ℝ, 1 ≤ X → 0 < δ → δ ≤ 1 → 1 / δ ≤ X → Y ≤ X → ∀ x : ℝ, T X ≤ x →
    C * Real.exp (-(c * x)) ≤ q ∧ Real.exp (-(c * δ * x)) ≤ 1 / X ∧ X ≤ Real.exp x ∧ X ≤ Real.exp (c * x) ∧ Y + Φ (1 / δ) ≤ c * δ * x := by
  have h1 : Tendsto (fun x : ℝ => C * Real.exp (-(c * x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (h1.eventually (Iic_mem_nhds hq))
  have hk : (1 : ℝ) ≤ max 1 (1 / c) := le_max_left _ _
  have hkc : 1 ≤ c * max 1 (1 / c) := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1 (1 / c)) hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  refine ⟨fun X => max 1 (1 / c) * (X * (X + Φ X)) + X + max 1 T₀, (((A1.InT.id.mul (A1.InT.id.add hΦ)).const_mul hk).add A1.InT.id).add (A1.InT.const (le_max_left _ _)), fun X δ Y hX hδ hδ1 hδX hY x hx => ?_⟩
  have hd1 : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
  have hΦ1 : Φ (1 / δ) ≤ Φ X := hΦ.le_of_le hd1 hδX
  have hΦX : 0 < Φ X := hΦ.pos hX
  have hprod : 0 ≤ X * (X + Φ X) := by positivity
  have hx1 : X + T₀ ≤ x := by
    have := mul_nonneg (zero_le_one.trans hk) hprod
    have h2 := le_max_right 1 T₀
    linarith
  have hx0 : X ≤ x := by
    have := mul_nonneg (zero_le_one.trans hk) hprod
    have h2 := le_max_left 1 T₀
    linarith
  have hcx : X * (X + Φ X) ≤ c * x := by
    have h2 : max 1 (1 / c) * (X * (X + Φ X)) ≤ x := by
      have := le_max_left 1 T₀
      linarith
    calc X * (X + Φ X) ≤ c * max 1 (1 / c) * (X * (X + Φ X)) := le_mul_of_one_le_left hprod hkc
      _ = c * (max 1 (1 / c) * (X * (X + Φ X))) := by ring
      _ ≤ c * x := mul_le_mul_of_nonneg_left h2 hc.le
  have hdX : 1 ≤ δ * X := by rwa [div_le_iff₀ hδ, mul_comm] at hδX
  have hdx : X + Φ X ≤ c * δ * x := by
    calc X + Φ X ≤ δ * X * (X + Φ X) := le_mul_of_one_le_left (by positivity) hdX
      _ = δ * (X * (X + Φ X)) := by ring
      _ ≤ δ * (c * x) := mul_le_mul_of_nonneg_left hcx hδ.le
      _ = c * δ * x := by ring
  refine ⟨hT₀ x (by linarith), ?_, ?_, ?_, by linarith⟩
  · rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (c * δ * x)])
  · linarith [Real.add_one_le_exp x]
  · have : X ≤ X * (X + Φ X) := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith [Real.add_one_le_exp (c * x)]

/-- **`StP7`(a) as `StR9` uses it**, with the separation in `𝒯`: `C₀`, `U`, `w`, `Kc` and the allowed failure `q` are fixed; then there is `Ψ ∈ 𝒯` such that for `X ≥ 1/ε, 1/δ, H + k₀, cap, 1/e₀` and `|t-s| ≤ 1/Ψ(X)`: for EVERY `b' ∈ [1,C₀]`, `P(𝓗(b')) ≥ 1 - p_*` gives `𝓖(b' + ε)` with probability `≥ 1 - q`. The separation does not depend on `b'`. -/
theorem improved_event [NeZero d] {K : NoiseKernel d} (h7 : StP7a K) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ pS MS b₁ : ℝ, 0 < pS ∧ pS < 1 ∧ 1 ≤ MS ∧ 0 < b₁ ∧
      ∀ (φ : PinDensity (Space d)) (C₀ : ℝ), 1 ≤ C₀ → ∀ (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p → ∀ q : ℝ, 0 < q → ∃ Ψ : ℝ → ℝ, A1.InT Ψ ∧
        ∀ X ε δ H k₀ cap e₀ : ℝ, 1 ≤ X → 0 < ε → ε < 1 / 4 → 1 / ε ≤ X → 0 < δ → δ ≤ 1 → 1 / δ ≤ X → 0 ≤ H → 0 ≤ k₀ → H + k₀ ≤ X → cap ≤ X → 1 / X ≤ e₀ →
          ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ 1 / Ψ X → ∀ b' : ℝ, 1 ≤ b' → b' ≤ C₀ → HProb K D t s MS b' pS →
            ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → Off μ q fun ω =>
              ∀ x ∈ Kc, ∀ y ∈ Kc, RegPt φ (g ω) (chg χ s) δ H k₀ x → RegPt φ (g ω) (chg χ s) δ H k₀ y → wdist (D t (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal cap →
                wdist (D s (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal (b' + ε) * wdist (D t (g ω)).toExtMetric w U x y + ENNReal.ofReal e₀ := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := h7
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ D a b β θ R hW => ?_⟩
  obtain ⟨pS, MS, b₁, h1, h2, h3, h4, h⟩ := h χ D a b β θ R hW
  refine ⟨pS, MS, b₁, h1, h2, h3, h4, fun φ C₀ hC₀ U w p Pl Kc hU hp q hq => ?_⟩
  obtain ⟨Λ, Φ, C, c, hΛ, hΦ, hC, hc, h⟩ := h φ C₀ hC₀ U w p Pl Kc hU hp
  obtain ⟨T, hTT, hT⟩ := exists_large (C := C) hΦ hc hq
  refine ⟨fun X => max 1 (1 / c) * (X * (Λ X * T X + Φ X + 1)), ((A1.InT.id.mul (((hΛ.mul hTT).add hΦ).add (A1.InT.const le_rfl))).const_mul (le_max_left _ _)), ?_⟩
  intro X ε δ H k₀ cap e₀ hX hε hε4 hεX hδ hδ1 hδX hH hk hHk hcapX he t ht s hs hts b' hb hb' hP Ω _ μ S g hg
  have e1 : 1 ≤ 1 / ε := one_le_one_div hε (by linarith)
  have hΛX := hΛ.pos hX
  have hTX := hTT.pos hX
  have hΦX := hΦ.pos hX
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, Λ X * T X + Φ X ≤ n ∧ (n : ℝ) ≤ Λ X * T X + Φ X + 1 := ⟨⌈Λ X * T X + Φ X⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hLT : 0 < Λ X * T X := by positivity
  have hx : T X ≤ n / Λ (1 / ε) := by
    rw [le_div_iff₀ (hΛ.pos e1)]
    calc T X * Λ (1 / ε) ≤ T X * Λ X := mul_le_mul_of_nonneg_left (hΛ.le_of_le e1 hεX) hTX.le
      _ ≤ n := by linarith
  obtain ⟨g1, g2, g3, -, g5⟩ := hT X δ (H + k₀) hX hδ hδ1 hδX hHk _ hx
  have hsep : |t - s| * n ≤ c * ε := by
    have hεX' : 1 ≤ ε * X := by rwa [div_le_iff₀ hε, mul_comm] at hεX
    have hkc : 1 ≤ c * max 1 (1 / c) := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 (1 / c)) hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    have hm : (0 : ℝ) < max 1 (1 / c) := zero_lt_one.trans_le (le_max_left _ _)
    have hpos : 0 < max 1 (1 / c) * (X * (Λ X * T X + Φ X + 1)) := by positivity
    calc |t - s| * n ≤ 1 / (max 1 (1 / c) * (X * (Λ X * T X + Φ X + 1))) * (Λ X * T X + Φ X + 1) := mul_le_mul hts hn2 (Nat.cast_nonneg _) (by positivity)
      _ ≤ c * ε := by
        rw [one_div_mul_eq_div, div_le_iff₀ hpos]
        have h5 : 1 ≤ (c * max 1 (1 / c)) * (ε * X) := one_le_mul_of_one_le_of_one_le hkc hεX'
        calc Λ X * T X + Φ X + 1 ≤ (c * max 1 (1 / c)) * (ε * X) * (Λ X * T X + Φ X + 1) := le_mul_of_one_le_left (by positivity) h5
          _ = _ := by ring
  refine ((h t ht s hs ε b' hε hε4 hb hb' hP n ((hΦ.le_of_le e1 hεX).trans (by linarith)) hsep S g hg).mono fun ω hω x hx y hy hrx hry hcap => ?_).le g1
  exact (hω x hx y hy (hcap.trans (ENNReal.ofReal_le_ofReal (hcapX.trans g3))) δ H k₀ hδ hδ1 hH hk g5 hrx hry).trans (add_le_add_right (ENNReal.ofReal_le_ofReal (g2.trans he)) _)

/-- **`StP7`(b) as `StR9` uses it**: the first event `𝓖(C₀)`, without a hypothesis on `𝓗`, with the separation in `𝒯`. -/
theorem start_event [NeZero d] {K : NoiseKernel d} (h7 : StP7b K) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (a b β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → ∃ b₁ : ℝ, 0 < b₁ ∧
      ∀ (φ : PinDensity (Space d)) (U : Set (Space d)) (w : Space d → ℝ) (p : ℝ) (Pl Kc : Set (Space d)), IsPen U w p Pl Kc → b₁ < p → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ q : ℝ, 0 < q → ∃ Ψ : ℝ → ℝ, A1.InT Ψ ∧
        ∀ X δ H k₀ cap e₀ : ℝ, 1 ≤ X → 0 < δ → δ ≤ 1 → 1 / δ ≤ X → 0 ≤ H → 0 ≤ k₀ → H + k₀ ≤ X → cap ≤ X → 1 / X ≤ e₀ → ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |t - s| ≤ 1 / Ψ X →
          ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) (g : Ω → Distr d), IsWorkField S g → Off μ q fun ω =>
            ∀ x ∈ Kc, ∀ y ∈ Kc, RegPt φ (g ω) (chg χ s) δ H k₀ x → RegPt φ (g ω) (chg χ s) δ H k₀ y → wdist (D t (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal cap →
              wdist (D s (g ω)).toExtMetric w U x y ≤ ENNReal.ofReal C₀ * wdist (D t (g ω)).toExtMetric w U x y + ENNReal.ofReal e₀ := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := h7
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ D a b β θ R hW => ?_⟩
  obtain ⟨b₁, h1, h⟩ := h χ D a b β θ R hW
  refine ⟨b₁, h1, fun φ U w p Pl Kc hU hp => ?_⟩
  obtain ⟨C₀, Φ, C, c, hC₀, hΦ, hC, hc, h⟩ := h φ U w p Pl Kc hU hp
  refine ⟨C₀, hC₀, fun q hq => ?_⟩
  obtain ⟨T, hTT, hT⟩ := exists_large (C := C) hΦ hc hq
  refine ⟨fun X => max 1 (1 / c) * (T X + 1), (hTT.add (A1.InT.const le_rfl)).const_mul (le_max_left _ _), ?_⟩
  intro X δ H k₀ cap e₀ hX hδ hδ1 hδX hH hk hHk hcapX he t ht s hs hts Ω _ μ S g hg
  have hTX := hTT.pos hX
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, T X ≤ n ∧ (n : ℝ) ≤ T X + 1 := ⟨⌈T X⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hTX.le).le⟩
  obtain ⟨g1, g2, -, g4, g5⟩ := hT X δ (H + k₀) hX hδ hδ1 hδX hHk _ hn1
  have hsep : |t - s| * n ≤ c := by
    have hkc : 1 ≤ c * max 1 (1 / c) := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 (1 / c)) hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    have hm : (0 : ℝ) < max 1 (1 / c) := zero_lt_one.trans_le (le_max_left _ _)
    calc |t - s| * n ≤ 1 / (max 1 (1 / c) * (T X + 1)) * (T X + 1) := mul_le_mul hts hn2 (Nat.cast_nonneg _) (by positivity)
      _ ≤ c := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        calc T X + 1 ≤ c * max 1 (1 / c) * (T X + 1) := le_mul_of_one_le_left (by positivity) hkc
          _ = _ := by ring
  refine ((h t ht s hs n hsep S g hg).mono fun ω hω x hx y hy hrx hry hcap => ?_).le g1
  exact (hω x hx y hy (hcap.trans (ENNReal.ofReal_le_ofReal (hcapX.trans g4))) δ H k₀ hδ hδ1 hH hk g5 hrx hry).trans (add_le_add_right (ENNReal.ofReal_le_ofReal (g2.trans he)) _)

/-- the annulus `𝒜` of Section 7 is allowed as `U`, with the closed collar region `0.9 ≤ |z| ≤ 2.1` as `Kc` -/
theorem isPen_annulus {w₀ : Space d → ℝ} {p : ℝ} {Pl : Set (Space d)} (h : IsBdyWeight (oband .round 0 1 (1 / 4) 4) w₀ p Pl) :
    IsPen (oband .round 0 1 (1 / 4) 4) w₀ p Pl {z : Space d | 9 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 21 / 10} where
  dom := Or.inr ⟨0, 1, 1 / 4, 4, one_pos, by norm_num, by norm_num, rfl⟩
  weight := h
  compact := (isCompact_closedBall (0 : Space d) (21 / 10)).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  subset := fun z hz => by
    simp only [oband, gau, mem_ofPred_eq, sub_zero, one_mul]
    constructor <;> linarith [hz.1, hz.2]

end ChargeContinuity.Skel.PJoin
