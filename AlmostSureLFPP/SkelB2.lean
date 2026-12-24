import AlmostSureLFPP.SkelB1
import AlmostSureLFPP.SkelJ3

/-!
# Exact statements of the steps B2 and B3; the induction of B3

**Remarks.**
* B2: the order is `∀ p' ∃ C₁ ∀ δ ∃ n₀` (with `C₁` before `p'` it would be false). The hypothesis is `Near`.
* `StKap`: bounded ratios of the units follow from `Near` alone: `|log κ| ≤ 2 log C_E + 1`; no medians.
* B3 is split: `StB3s` is the induction step, with a gain (`2Λ, 2p` at the depths `v-1, …, v-J` give `Λ/2, p/2` at the depth `v`). Because of the gain it can also be used along the first failing depth of C3, and for the heat kernel in the plane, which is replaced at depth `v` by a kernel of compact support and radius `O(v)`.
  `StB3b` is the start of the induction: the package on a bounded interval of depths.
* `StNrm`: a normalizer with `T_ε/a_ε → D` in probability is bounded above and below on `[V₀, V]` for some `V₀`; below `V₀` nothing is known. This costs nothing: enlarge `ρ₀` until `vk ρ₀ ≥ V₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Hypothesis `Near` from convergence in probability -/

/-- **NEAR for a known limit**: if every subsequence of the depths has a further subsequence along which, almost surely, `e^{ψ f_i}T_n → e^{ψ f_i}·D` for all `i`, then `Near` holds with `C = 1`. -/
def StNear (d : ℕ) : Prop := ∀ (ψ : ℝ) (f : ℕ → C(Space d, ℝ)), 0 < ψ → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → LSCMetric (Space d)) (φ : ℕ → Ω → C(Space d, ℝ)), (∀ᶠ n in atTop, AEMeasurable (φ n) P) →
  (∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P, ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (φ (s (t n)) ω + f i) p) (expWeight ψ (f i) (D ω))) → Near P ψ 1 f D φ

/-! ### B2 -/

/-- **B2 (contact in the limit)**: `∀ p' ∃ C₁ ∀ δ`: if `Near` holds with the constant `C_E` for the path metrics `T_n` of `φ_n`, then for `n` large, off probability `p'`, the scale-free package `NearPkg D T_n C₁ δ` holds. `C₁` depends on `p', C_E, D` and not on `δ`, the space, `h` or the sequence.
(Long arms are joined through small cubes, at a cost `H(δ)`; if the arms are shorter than `H(δ)/C₁`, limits of curves (J19b), contact for `D` (`Suc.exists_const`), recovery (J19a), and J16.) This form, for every real `q`, is used and proved for `d = 2` (`Bct.main_two`); in general `q` has to be the charge: `StB2c`. -/
def StB2 (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ CE p' : ℝ, 1 ≤ CE → 0 < p' → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ φ : ℕ → Ω → C(Space d, ℝ), Near P ψ CE f (fun ω => D (h ω)) φ →
    ∀ᶠ n in atTop, P {ω | ¬ NearPkg (D (h ω)).toExtMetric (pathMet ψ (φ n ω)) C₁ δ} ≤ ENNReal.ofReal p'

/-- **KAP (ratios of the units)**: `v_n → ∞`, the model, the radius and the normalizer may depend on `n`, `vk(ρ_n)/v_n → 0`; `Near` with constant `C_E` at the depths `v_n` and at the depths `v_n - j`. Then `|log κ_{v_n}(j)| ≤ 2 log C_E + 1` for `n` large. (By B0 the metric at depth `v_n` near `0` at the scale `2^{-j}` is `κ_{v_n}(j)` times the one at depth `v_n - j`, in the units of `D`.) -/
def StKap (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ CE : ℝ, 1 ≤ CE →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ) (j : ℕ), (∀ n, W.Adm (o n) (ρ n)) → (∀ n ε, 0 < a n ε) → Tendsto v atTop atTop → Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0) →
  Near P ψ CE f (fun ω => D (W.h ω)) (fun n => W.φ (o n) ψ (a n) (v n)) → Near P ψ CE f (fun ω => D (W.h ω)) (fun n => W.φ (o n) ψ (a n) (v n - j)) → ∀ᶠ n in atTop, |Real.log (kap ψ q (a n) (v n) j)| ≤ 2 * Real.log CE + 1

/-! ### B3 -/

/-- **B3, induction step**: `∃ p₀ ∀ p ≤ p₀ ∀ C₁, B ∃ J, δ₁, Λ₀, v₀`: let `v ≥ v₀ vk ρ₀`, `Λ ≥ Λ₀`, the ratios at the levels `≤ J` in `[e^{-B}, e^{B}]`, `NearPkg` with `C₁, δ₁` off probability `p/8` at depth `v`, and the package with `2Λ, 2p` at the depths `v-1, …, v-J`. Then the package holds with `Λ/2, p/2` at depth `v`.
Order: `N = 64(1+C₁)e^{B+b}`, then `J` with `C 2^{-AJ} ≤ p/8` (MANY with `R = 3`) and `≥ 2N+3` good levels in `[J/4,J]`, then `δ₁ = 2^{-J-10}`, `Λ₀ = 8C₁`. Cost of a join: `C₁ + 2(2Λe^{b+B}/N)(1+C₁) ≤ Λ/2`. The gap at the level `j` is `2^{-j} gap(v-j) ≤ gap v` (`gap_level`). -/
def StB3s (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ p C₁ B : ℝ, 0 < p → p ≤ p₀ → 1 ≤ C₁ → 0 ≤ B → ∃ (J : ℕ) (δ₁ Λ₀ v₀ : ℝ), 1 ≤ J ∧ 0 < δ₁ ∧ 1 ≤ Λ₀ ∧ 1 ≤ v₀ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ Λ v : ℝ, Λ₀ ≤ Λ → v₀ * vk ρ₀ ≤ v → RatB ψ q a B J v →
    P {ω | ¬ NearPkg (W.M D ω) (W.T o ψ a v ω) C₁ δ₁} ≤ ENNReal.ofReal (p / 8) → (∀ j : ℕ, 1 ≤ j → j ≤ J → W.Pkg o ψ a D (2 * Λ) (2 * p) (v - j)) → W.Pkg o ψ a D (Λ / 2) (p / 2) v

/-- `a` is bounded above and below on the depths `[V₀,V]`, for every `V` -/
def NrmOn (a : Scale → ℝ) (V₀ : ℝ) : Prop := ∀ V : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Icc V₀ V, C⁻¹ ≤ a (dep v) ∧ a (dep v) ≤ C

/-- **B3, start**: for one world, one cutoff and a normalizer which is bounded on `[V₀,V]`, `V₀ ≥ 0`, the package holds on `[V₀,V]` with some `Λ`, for every `p > 0`. (The fields are bounded and equicontinuous in probability, uniformly in `v ≤ V`; the gap is `≥ 2^{-V/2}`; for `D` contact with a constant holds with probability `→ 1`.) This form, for every real `q`, is used and proved for `d = 2` (`Bdi.main_two`); in general `q` has to be the charge: `StB3bc`. -/
def StB3b (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ V₀ V p : ℝ, 0 ≤ V₀ → NrmOn a V₀ → 0 < p → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ v ∈ Icc V₀ V, W.Pkg o ψ a D Λ p v

/-- **B3 (the package at all depths)**: `∃ p₀ ∀ p ≤ p₀`: if `Near` holds with one constant along every sequence of depths `→ ∞`, and the normalizer is bounded on bounded intervals of depths `≥ vk ρ₀`, there is `Λ` such that the package `Pkg_v(Λ,p)` holds for all `v ≥ vk ρ₀`. This form, for every real `q`, is used and proved for `d = 2` (`b3_of`); in general `q` has to be the charge: `StB3c`. -/
def StB3 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ p CE : ℝ, 0 < p → p ≤ p₀ → 1 ≤ CE →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → NrmOn a (vk ρ₀) →
  (∀ v : ℕ → ℝ, Tendsto v atTop atTop → Near P ψ CE f (fun ω => D (W.h ω)) fun n => W.φ o ψ a (v n)) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ v, W.Fam o ψ a D ρ₀ Λ p v

/-- **B2, KAP, step, start ⇒ B3** (the induction on the depth). -/
theorem b3_of [NeZero d] (h2 : StB2 d) (hκ : StKap d) (hs : StB3s d) (hb : StB3b d) : StB3 d := by
  intro hd k
  obtain ⟨p₀, h0, h1, hs⟩ := hs hd k
  refine ⟨p₀, h0, h1, fun ψ q D hD f hf p CE hp hpp hCE Ω _ P _ W hW o ρ₀ ho a ha hN hE => ?_⟩
  obtain ⟨C₁, hC₁, h2⟩ := h2 hd ψ q D hD f hf CE (p / 8) hCE (by linarith)
  have hB : 0 ≤ 2 * Real.log CE + 1 := by have := Real.log_nonneg hCE; linarith
  obtain ⟨J, δ₁, Λ₀, v₀, hJ, hδ, hΛ₀, hv₀, hs⟩ := hs ψ q D hD p C₁ _ hp hpp hC₁ hB
  have hvk : (0 : ℝ) < vk ρ₀ := by linarith [four_le_vk ρ₀]
  -- all hypotheses of the step hold for large depths
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : ℝ, ∀ v ≥ v₁, RatB ψ q a (2 * Real.log CE + 1) J v ∧ P {ω | ¬ NearPkg (W.M D ω) (W.T o ψ a v ω) C₁ δ₁} ≤ ENNReal.ofReal (p / 8) := by
    by_contra hcon
    push Not at hcon
    choose v hv hbad using fun n : ℕ => hcon n
    have ht : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
    have e1 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (J + 1), |Real.log (kap ψ q a (v n) j)| ≤ 2 * Real.log CE + 1 := (Finset.eventually_all _).2 fun j _ =>
      hκ hd ψ q D hD f hf CE hCE P W (fun _ => o) (fun _ => ρ₀) (fun _ => a) v j (fun _ => ho) (fun _ => ha) ht (tendsto_const_nhds.div_atTop ht) (hE v ht) (hE _ (tendsto_atTop_add_const_right _ _ ht))
    have hh : IsNormalizedLGF W.h P := W.isNormalizedLGF
    obtain ⟨n, h3, h4⟩ := (e1.and (h2 δ₁ hδ P W.h hh _ (hE v ht))).exists
    exact absurd h4 (not_le.2 (hbad n fun j hj _ => h3 j (Finset.mem_range.2 (by omega))))
  set v₂ := max v₁ (max (v₀ * vk ρ₀) (vk ρ₀ + J)) with hv₂
  obtain ⟨Λ₁, hΛ₁, hb⟩ := hb hd ψ q D hD P W o ρ₀ ho a ha (vk ρ₀) v₂ p hvk.le hN hp
  have hΛ : 1 ≤ max Λ₀ Λ₁ := hΛ₀.trans (le_max_left _ _)
  have key : ∀ (n : ℕ) (v : ℝ), vk ρ₀ ≤ v → v ≤ v₂ + n → W.Pkg o ψ a D (max Λ₀ Λ₁) p v := fun n => by
    induction n with
    | zero => exact fun v h3 h4 => (hb v ⟨h3, by simpa using h4⟩).mono (by linarith) (le_max_right _ _) le_rfl
    | succ n ih =>
      intro v h3 h4
      push_cast at h4
      by_cases h5 : v ≤ v₂
      · exact (hb v ⟨h3, h5⟩).mono (by linarith) (le_max_right _ _) le_rfl
      push Not at h5
      have h6 : v₁ ≤ v := (le_max_left _ _).trans h5.le
      have h7 : v₀ * vk ρ₀ ≤ v := ((le_max_left _ _).trans (le_max_right _ _)).trans h5.le
      have h8 : vk ρ₀ + J ≤ v := ((le_max_right _ _).trans (le_max_right _ _)).trans h5.le
      refine (hs P W hW o ρ₀ ho a ha _ v (le_max_left Λ₀ Λ₁) h7 (hv₁ v h6).1 (hv₁ v h6).2 fun j hj1 hj2 => ?_).mono (by linarith) (by linarith) (by linarith)
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hj2' : (j : ℝ) ≤ J := by exact_mod_cast hj2
      exact (ih (v - j) (by linarith) (by linarith)).mono (by linarith) (by linarith) (by linarith)
  refine ⟨_, hΛ, fun v => ⟨ho, ha, fun w hw => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (w - v₂)
  exact key n w hw.1 (by linarith)

/-! ### The case of a known limit -/

/-- **a normalizer is bounded on bounded intervals of large depths**: if `T_ε/a_ε → D(h)` in probability, there is `V₀ ≥ 0` with `NrmOn a V₀`. (`a_ε` is comparable with the median crossing cost for small `ε`, and the medians are locally bounded.) -/
def StNrm (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ConvP P ψ a (W.cut o) (fun ω => D (W.h ω)) → ∃ V₀ : ℝ, 0 ≤ V₀ ∧ NrmOn a V₀

end AlmostSureLFPP.Skel
