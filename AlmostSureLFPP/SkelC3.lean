import AlmostSureLFPP.SkelC2
import AlmostSureLFPP.SkelB2

/-!
# Part C: exact statements of C1, C2 (RIGID), C3 (PERTURB), CU (units), C4 (UPPER), C5 (LOWER)

The derivation of C5' from them is `c5p_of_ch` (`SkelChSeamC.lean`). C1 and C2 are derived there from the steps in `SkelC6.lean`, `SkelC7.lean`: `c1_of_ch`, `c2_of_ch`.
The statement of C5 for `d ≥ 3` is `StC5ac` (`SkelChC.lean`): `q` is the charge.

**Remarks.**
* C1, C2: the unit is the median in the hypothesis and in the conclusion; `StC0u` is the change from another normalizer. The radii `ρ_n` of the supports may grow, `log ρ_n / v_n → 0`.
* C4 and C5 compare the convolution with `D` in two different units. So they are stated for EVERY unit `b`: C4 for `b` not much smaller than the unit of its comparison family (`UpRow`), C5 for `b` not much larger than the unit of its family (`LowRow`). The step CU says that the two units are comparable, so one `b` serves both.
* `C` does not depend on the weights `f`, which are arbitrary bounded continuous functions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### C1, C2 -/

/-- **RIGID**: `∃ p₀` (depending on `d` and the noise kernel): if the members `o n` of a sequence, with their medians as units, have the package `Pkg(Λ,p₀)` at all depths `≤ v n → ∞`, with one `Λ`, then their metrics at the depth `v n`, divided by their medians, tend to `D` in probability; `D` is normalized for the same shell.
(With weights `f`: J20. For the constant sequence this is `ConvP`: `convP_of_seq`.) -/
def Rig (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → (d = 2 ∨ q ≤ 0) → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D →
  ∀ Λ : ℝ, 1 ≤ Λ → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (ρ v : ℕ → ℝ), W.Seq o ψ (fun n => W.med (o n) ψ s) D Λ p₀ ρ v →
    ConvSeq P ψ (fun n => W.φ (o n) ψ (W.med (o n) ψ s) (v n)) fun ω => D (W.h ω)

/-- **C1 (RIGID-3)**: `d ≥ 3`, `q ≤ 0`, both models. (C10.) -/
def StC1 (d : ℕ) [NeZero d] : Prop := 3 ≤ d → Rig d

/-- **C2 (RIGID-2)**: `d = 2`, every charge; only the field model occurs. (C14.) -/
def StC2 : Prop := Rig 2

theorem rig_of [NeZero d] (h1 : StC1 d) (h2 : StC2) : Rig d := fun hd => by
  rcases hd.eq_or_lt with rfl | h
  · exact h2 hd
  · exact h1 h hd

/-! ### Facts about the units -/

/-- **C0 (units)**: the median of the shell crossing is positive, and bounded above and below on bounded sets of depths. (For the convolution the positivity is `Nzr`; the law of the cutoff field depends continuously on `ε`, so upper and lower medians are locally bounded.) -/
def StC0 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ s : ℝ), 0 < s → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → (∀ ε, 0 < W.med o ψ s ε) ∧ NrmOn (W.med o ψ s) 0

/-- **C0u (change of the unit)**: `∃ p₀ ∀ p ≤ p₀, Λ ∃ Λ'`: the hypothesis `W.Seq` for any normalizers `a n` implies the same for the medians, with `Λ'` and larger radii `ρ'` (they are only bounds). Proof: the package bounds the crossing of `A_1(0)`; B4a and B5a give bounds for the shell `{s ≤ |x| ≤ 2s}` at the depths `≥ v₁ vk(ρ n)`; so median and normalizer are comparable there; `ρ'` with `vk ρ' = v₁ vk ρ`. -/
def StC0u (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → ∀ p Λ : ℝ, 0 < p → p ≤ p₀ → 1 ≤ Λ → ∃ Λ' : ℝ, 1 ≤ Λ' ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ), W.Seq o ψ a D Λ p ρ v → ∃ ρ' : ℕ → ℝ, W.Seq o ψ (fun n => W.med (o n) ψ s) D Λ' p ρ' v

/-! ### C3 -/

/-- the conclusion of C3 for one member `o` of the family: the package at all depths with the constants `Λ`, `p`, and convergence to `D` in probability; for every world with the kernel `k` -/
def GoodFam (ψ s : ℝ) (D : Distribution d → LSCMetric (Space d)) [NeZero d] (k : Option (NoiseKernel d)) (o : Option (Mollifier d)) (Λ p : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → (∀ v : ℝ, 0 ≤ v → W.Pkg o ψ (W.med o ψ s) D Λ p v) ∧ ConvP P ψ (W.med o ψ s) (W.cut o) fun ω => D (W.h ω)

/-- **C3 (PERTURB), `d ≥ 3`, `q ≤ 0`**: the family `h_v ∗ ϱ_{2^{-v-k}}` (`= W.cut (some (resc k ϱ))`, `field_resc`) for `k ≥ k₀`, with one `Λ` for all these `k`, for every `p > 0`.
Proof: `Λ` from B2, B3 for the sharp cutoff; J12(a) gives the package for depths `≤ V(k) → ∞`; at the first depth where it fails RIGID applies along `k → ∞`, and the induction step of B3 gives a contradiction. Order: `p`, base family, `C₁` (B2 with `C_E = 1`), `Λ`, then `k₀`. -/
def StC3a (d : ℕ) [NeZero d] : Prop := 3 ≤ d → ∀ (K : NoiseKernel d) (ϱ : Mollifier d) (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D →
  ∀ p : ℝ, 0 < p → ∃ (Λ : ℝ) (k₀ : ℕ), 1 ≤ Λ ∧ ∀ k : ℕ, k₀ ≤ k → GoodFam ψ s D (some K) (some (resc k ϱ)) Λ p

/-- **C3 (PERTURB), `d = 2`**, for every sequence of kernels near the heat kernel. The base family is the heat kernel; it is not a world, its package comes from closed curves. Here `V(k) ≥ k` is used, so the radius `C₀(k+1)` is `≤ C₀(v_k + 1)` at the first failing depth `v_k`. -/
def StC3b : Prop := ∀ κ : ℕ → Mollifier 2, NearHeat κ → ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (s : ℝ), 0 < ψ → IsCh 2 ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √(2 : ℕ)) → IsNormalized s D →
  ∀ p : ℝ, 0 < p → ∃ (Λ : ℝ) (k₀ : ℕ), 1 ≤ Λ ∧ ∀ k : ℕ, k₀ ≤ k → GoodFam ψ s D none (some (κ k)) Λ p

/-! ### CU: a perturbation at the smallest scale does not change the unit -/

/-- **CU, deterministic**: `F`, `G` the metrics of `e^{ψφ}`, `e^{ψ(φ+U)}`. `X_1 ⊇ … ⊇ X_Q ⊇ X_{Q+1} = ∅`, `{|U| > 1} ⊆ X_1`; finite sets of radii `ℛ_1 < … < ℛ_Q`, ratios `≥ 100`, all `≤ r_m`. Every `x ∈ X_q ∖ X_{q+1}` near `Q_R` has `N_q` radii `r ∈ ℛ_q` with centres `z`, `|z-x| ≤ r/20`, with contact for `F` and with no point of `X_q` in
`{r/4 ≤ |y-z| ≤ 7r}`. Then curves in `Q_R` have partners in both directions, factor `e^ψ ∏_q (1 + 2(Λ+1)/N_q)`, errors `10 r_m`. Only contact of `F` is used, no unit, no geodesic. (Curves whose ends are closer than `20 r_m`: the constant curve at the midpoint.) Proof: maximal separated sets of good shells, coloured by the number of their ancestors. -/
def StCUa (d : ℕ) : Prop := ∀ (ψ Λ R rm : ℝ), 0 < ψ → 0 ≤ Λ → 0 < rm → ∀ (φ U : C(Space d, ℝ)) (Q : ℕ) (X : ℕ → Set (Space d)) (Rad : ℕ → Finset ℝ) (N : ℕ → ℕ),
  (∀ q, X (q + 1) ⊆ X q) → {x | 1 < |U x|} ⊆ X 1 → X (Q + 1) = ∅ → (∀ q, ∀ r ∈ Rad q, 0 < r ∧ r ≤ rm ∧ ∀ q', q ≤ q' → ∀ r' ∈ Rad q', (q < q' ∨ r < r') → 100 * r ≤ r') → (∀ q, 0 < N q) →
  (∀ q ∈ Finset.Icc 1 Q, ∀ x ∈ cbox 0 (R + 8 * rm), x ∈ X q → x ∉ X (q + 1) → ∃ S ⊆ Rad q, N q ≤ S.card ∧ ∀ r ∈ S, ∃ z ∈ cbox x (r / 20), Contact (pathMet ψ φ) z r Λ ∧ ∀ y ∈ X q, y ∈ cbox z (7 * r) → y ∈ obox z (r / 4)) →
  let C := Real.exp ψ * ∏ q ∈ Finset.Icc 1 Q, (1 + 2 * (Λ + 1) / N q)
  ∀ M : ℝ, AllPart (pathMet ψ φ) (pathMet ψ (φ + U)) R M C (10 * rm) ∧ AllPart (pathMet ψ (φ + U)) (pathMet ψ φ) R M C (10 * rm)

/-- **CU, probabilistic**: `∃ p₁, m₀` (depending on `d` and the kernel) `∀ ψ, Λ ∃ C ∀ ρ₀, R ∃ C'`: if `W.cut o` has the package `Pkg(Λ,p₁)` at all depths `≤ v`, and on each cube of size `ε = 2^{-v}` the field `W.cut o'` differs from `W.cut o` by more than `1/2` with probability `≤ p₁ ρ₀^{-m₀}` only, then off probability `C' 2^{-v}` all curves in `Q_R` have
partners in both directions with the factor `C` and errors `10·2^{-v/2}`, for the metrics in ONE unit. `C` does not depend on the radius `ρ₀` of the mollifiers.
Proof: `ι₀ = C + C log₂ ρ₀`, windows `ι_q = 4^q ι₀` of levels, `N_q ≥ c ι_q`, `X_{q+1}` = cells of `X_q` with fewer than `N_q` good levels in the window `q`; J6, J7 with `A = 320 d`; `∑ 1/N_q ≤ C/ι₀`. -/
def StCUb (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ (p₁ : ℝ) (m₀ : ℕ), 0 < p₁ ∧ ∀ ψ Λ : ℝ, 0 < ψ → 1 ≤ Λ → ∃ C : ℝ, 0 < C ∧ ∀ ρ₀ R : ℝ, 1 ≤ ρ₀ → 1 ≤ R → ∃ C' : ℝ, 0 < C' ∧
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o o' : Option (Mollifier d)) (a : Scale → ℝ) (v : ℝ), 0 ≤ v →
    W.Fam o ψ a D ρ₀ Λ p₁ v → W.Adm o' ρ₀ → (∀ y : Space d, P {ω | ∃ x ∈ cbox y ((2 : ℝ) ^ (-v)), 1 / 2 < |W.cut o' (dep v) ω x - W.cut o (dep v) ω x|} ≤ ENNReal.ofReal (p₁ * ρ₀⁻¹ ^ m₀)) →
    P {ω | ¬ ∀ M : ℝ, AllPart (W.T o ψ a v ω) (W.T o' ψ a v ω) R M C (10 * gap v) ∧ AllPart (W.T o' ψ a v ω) (W.T o ψ a v ω) R M C (10 * gap v)} ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ (-v))

/-- the units of the cutoffs `o` and `o'` differ by a bounded factor at all depths `v ≥ 0` -/
def UnitsComp [NeZero d] (ψ s : ℝ) (k : Option (NoiseKernel d)) (o o' : Option (Mollifier d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ v : ℝ, 0 ≤ v → W.med o ψ s (dep v) ≤ C * W.med o' ψ s (dep v) ∧ W.med o' ψ s (dep v) ≤ C * W.med o ψ s (dep v)

/-- **CU, `d ≥ 3`, `q ≤ 0`**: `a^{(k)}_v ≍ a^♯_v` for `k ≥ k₁`, `a^{(k)}` the unit of `h_v ∗ ϱ_{2^{-v-k}}`, `a^♯` the unit of the sharp cutoff.
Proof: CUb with `o = none` (package: B2, B3 from Theorem A of the library), `U = h_v ∗ ϱ_{2^{-v-k}} - h_v`, `P(sup_cell |U| > 1/2) ≤ p₁ρ₀^{-m₀}` for `k ≥ k₁` by J12(a) (`ρ₀` is the radius for `k = 0`). A partner of a crossing of `{s ≤ |x| ≤ 2s}` crosses `{s+δ ≤ |x| ≤ 2s-δ}`, `δ → 0`; `F/a^F → D` and the
costs of slightly smaller and larger shells for `D` are in `(0,∞)`, so the medians are comparable; `v ≤ v₀`: C0. -/
def StCU3 (d : ℕ) [NeZero d] : Prop := 3 ≤ d → ∀ (K : NoiseKernel d) (ϱ : Mollifier d) (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D →
  ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → UnitsComp ψ s (some K) (some (resc k ϱ)) none

/-- **CU, `d = 2`**: for two sequences near the heat kernel the units are comparable for `k ≥ k₁`. Proof: CUb with `o = some (κ' k)`, whose package has constants independent of `k` (C3), `ρ₀ = C₀(k+1)`, and `NearHeat.cell` with `η = 1/4` for both: `2C e^{-c(k+1)²/16} ≤ p₁ (C₀(k+1))^{-m₀}` for large `k`. -/
def StCU2 : Prop := ∀ κ κ' : ℕ → Mollifier 2, NearHeat κ → NearHeat κ' → ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (s : ℝ), 0 < ψ → IsCh 2 ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √(2 : ℕ)) → IsNormalized s D →
  ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → UnitsComp ψ s none (some (κ k)) (some (κ' k))

/-! ### C4, C5 -/

section Rows
variable [NeZero d] {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}

/-- the conclusion of C4: for the convolution of a field `h` (any probability space) at the depths `v_n → ∞`, in any units `b_n` with `B b_n ≥` the unit of the family `(W', o')` at the depth `v_n - k`: every limit is `≤ C e^{ψf}·D`. `C` depends on `B`, not on `b`, `v`, `f`. -/
def UpRow (ψ s : ℝ) (D : Distribution d → LSCMetric (Space d)) (ϱ : Mollifier d) (W' : World (d := d) P') (o' : Option (Mollifier d)) (k : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ (v b : ℕ → ℝ), Tendsto v atTop atTop → (∀ n, 0 < b n) → (∀ᶠ n in atTop, W'.med o' ψ s (dep (v n - k)) ≤ B * b n) →
    ∀ f : ℕ → C(Space d, ℝ), BddAll f → NearTo P ψ (KUp d C) f (fun ω => D (h ω)) fun n ω => nfld ψ (b n) (mollifiedField ϱ (dep (v n)) (h ω))

/-- the conclusion of C5: the same in units `b_n ≤ B ·` (unit of `(W', o')` at the depth `v_n + k`): every limit is `≥ C⁻¹ e^{ψf}·D` -/
def LowRow (ψ s : ℝ) (D : Distribution d → LSCMetric (Space d)) (ϱ : Mollifier d) (W' : World (d := d) P') (o' : Option (Mollifier d)) (k : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ (v b : ℕ → ℝ), Tendsto v atTop atTop → (∀ n, 0 < b n) → (∀ᶠ n in atTop, b n ≤ B * W'.med o' ψ s (dep (v n + k))) →
    ∀ f : ℕ → C(Space d, ℝ), BddAll f → NearTo P ψ (KLow d C) f (fun ω => D (h ω)) fun n ω => nfld ψ (b n) (mollifiedField ϱ (dep (v n)) (h ω))

end Rows

/-- **C4 (UPPER), `d ≥ 3`**: comparison family `M = h_{v-k} ∗ ϱ_{2^{-v}}` for a `k` for which it converges to `D`. `h ∗ ϱ_ε = M + V` with `V` independent of `M` up to constants, variance `≤ C(k)`, range `≤ C 2^{-(v-k)}`. A near-minimal `M`-curve `P` is independent of `V`, has no micro-atoms (J11(b)), so its length for `M + V` is `≤ C(k)` times its length (J10). -/
def StC4a (d : ℕ) [NeZero d] : Prop := 3 ≤ d → ∀ (K : NoiseKernel d) (ϱ : Mollifier d) (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ (k : ℕ) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := d) P'),
  W'.ker = some K → ConvP P' ψ (W'.med (some (resc k ϱ)) ψ s) (W'.cut (some (resc k ϱ))) (fun ω => D (W'.h ω)) → UpRow ψ s D ϱ W' (some (resc k ϱ)) k

/-- **C4 (UPPER), `d = 2`**: `M = h ∗ κ_{2^{-(v-k)}}` with `|κ̂(2^k t)| ≤ |ϱ̂(t)|`; `V` from J8, its spectral density is `c|ζ|^{-2}(ϱ̂(εζ)² - κ̂(2^kεζ)²) ≥ 0`. -/
def StC4b : Prop := ∀ (ϱ κ : Mollifier 2) (k : ℕ), (∀ t : Space 2, |cosT κ.1 ((2 : ℝ) ^ k • t)| ≤ |cosT ϱ.1 t|) → ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (s : ℝ), 0 < ψ → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √(2 : ℕ)) → IsNormalized s D → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := 2) P'),
  W'.ker = none → ConvP P' ψ (W'.med (some κ) ψ s) (W'.cut (some κ)) (fun ω => D (W'.h ω)) → UpRow ψ s D ϱ W' (some κ) k

/-- **C5 (LOWER), `d = 2`**: `Z = h ∗ κ_{2^{-(v+L)}}` with `|ϱ̂(t)| ≤ κ̂(2^{-L}t)`; here `S = 0` and `N` has finite range. -/
def StC5b : Prop := ∀ (ϱ κ : Mollifier 2) (L : ℕ), (∀ t : Space 2, |cosT ϱ.1 t| ≤ cosT κ.1 (((2 : ℝ) ^ L)⁻¹ • t)) → ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (s : ℝ), 0 < ψ → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √(2 : ℕ)) → IsNormalized s D → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := 2) P'),
  W'.ker = none → ConvP P' ψ (W'.med (some κ) ψ s) (W'.cut (some κ)) (fun ω => D (W'.h ω)) → LowRow ψ s D ϱ W' (some κ) L

end AlmostSureLFPP.Skel
