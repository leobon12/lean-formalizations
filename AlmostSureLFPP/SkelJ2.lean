import AlmostSureLFPP.SkelVocC

/-!
# Exact statements of the steps J7, J13, J14, J16, J18 (probability tools)

**Remarks.**
* J7: the region of the noise of the event at `(z,j)` is `{(u,y) : 0 < u ≤ 2^{-j-l}, α 2^{-j} ≤ |y-z| ≤ β 2^{-j}}`; `l` is fixed after `p₀`, before `B`. With `l = 0` the kernel would reach over the centre and the regions of different levels would not be disjoint.
* J16 with the hypothesis `P*(A_n) ≥ p` would be false for outer measures (`A_n = ⋃_{k ≥ n} B_k`, where `B_k` is a partition of `[0,1]` for which all tails have outer measure 1: then `⋂` is empty). The hypothesis has to be `P*(complement) ≤ 1-p`; so it is stated.
* J17: convergence of medians and of the units is in `SkelD1` (`med_tendsto`, `unit_tendsto`); the criterion for a unique median is `Med.crit`.
* J18: stationarity, finite range and the Gaussian law enter only through three facts, which are the hypotheses here: independence of the events at separated shells, a uniform bound of their probabilities, and the Gaussian tail of the infimum of the coarse field over one cube.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### J7 -/

/-- the coarse field seen from `(z, 2^{-j})`: `x ↦ h_{j+l}(z + 2^{-j}x) - h_{j+l}(z)`, where `h_t` keeps the scales `u ≥ 2^{-t}` -/
def coarse [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (l : ℕ) (z : Space d) (j : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  ⟨fun x => S.ht (j + l : ℕ) ω (z + (rad j : ℝ) • x) - S.ht (j + l : ℕ) ω z, by fun_prop⟩

/-- the region of the noise which belongs to the level `j` at `z` -/
def noiseReg (α β : ℝ) (l : ℕ) (z : Space d) (j : ℕ) : Set (ℝ × Space d) := {p | 0 < p.1 ∧ p.1 ≤ (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) ∧ p.2 ∈ cbox z (β * rad j) ∧ p.2 ∉ obox z (α * rad j)}

/-- **J7 (many good scales, noise model)**: `∀ α<β, δ, c_*, A ∃ p₀ ∀ l ∃ B, C`: if the event `E z j` is determined by the noise in `noiseReg α β l z j` and has probability `≥ 1-p₀`, for all `j ∈ 𝒥 ⊆ {0,…,m}`, `|𝒥| ≥ c_* m`, then off probability `C R^d 2^{-Am}`, at every point `z` of the mesh `(2^{-m}/100)ℤ^d` in `Q_R`, at all but `δ|𝒥|` levels `E z j` holds and
the coarse field is in `Wgt d B` (bounded by `B` and `B`-Lipschitz on `Q_80`). The events may depend on `m` and on the depth. -/
def StJ7 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (K : NoiseKernel d) (α β δ cs A : ℝ), 0 < α → α < β → 0 < δ → 0 < cs → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ l : ℕ, ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (R : ℝ) (m : ℕ) (J : Finset ℕ) (E : Space d → ℕ → Set Ω), 1 ≤ R → (∀ j ∈ J, j ≤ m) → cs * m ≤ J.card →
  (∀ z, ∀ j ∈ J, DeterminedBy P (noiseBlockSigma P S.W (noiseReg α β l z j)) (E z j) ∧ P (E z j)ᶜ ≤ ENNReal.ofReal p₀) →
  P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (ω ∈ E z j ∧ coarse S l z j ω ∈ Wgt d B)}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m)))

/-! ### J13, J14: oscillation between consecutive cutoffs `n^{-α}` -/

/-- almost surely, for every `R`: `sup |W.cut_ε - W.cut_ε'|` over `Q_R` and `ε, ε' ∈ [(n+1)^{-α}, n^{-α}]` tends to `0` -/
def GridOsc [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (o : Option (Mollifier d)) (α : ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ ε ε' : Scale, ε.1 ∈ Icc ((n + 1 : ℝ) ^ (-α)) ((n : ℝ) ^ (-α)) → ε'.1 ∈ Icc ((n + 1 : ℝ) ^ (-α)) ((n : ℝ) ^ (-α)) → ∀ x ∈ cbox (0 : Space d) R, |W.cut o ε ω x - W.cut o ε' ω x| ≤ η

/-- **J13**: `GridOsc` for `h ∗ κ_ε`, `d ≥ 2`, every pinned field, every mollifier and every exponent `α > 0`. -/
def StJ13 (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (κ : Mollifier d) (α : ℝ), 0 < α → GridOsc (.field h hh) (some κ) α

/-- **J13, continuity**: `(ε,x) ↦ (g ∗ κ_ε)(x)` is continuous on `(0,∞) × ℝ^d` for EVERY distribution `g`. -/
def StJ13c (d : ℕ) : Prop := ∀ (κ : Mollifier d) (g : Distribution d), Continuous fun p : Scale × Space d => mollifiedField κ p.1 g p.2

/-- **J14**: `GridOsc` for the noise model with a jointly continuous sharp field, for the sharp cutoff and for `(scales ≥ ε) ∗ κ_ε`. (The variance of `H_t - H_{t'}` for the depths `t, t'` of one interval is `O(1/n)`, the number of cells is polynomial in `n`.) -/
def StJ14 (d : ℕ) [NeZero d] : Prop := ∀ (hd : 3 ≤ d) (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setup K P) (hS : HasJointSharpField S) (o : Option (Mollifier d)) (α : ℝ), 0 < α → GridOsc (.noise hd K S hS) o α

/-- J13, J14 ⇒ `GridOsc` for every admissible model. -/
theorem gridOsc [NeZero d] (h13 : StJ13 d) (h14 : StJ14 d) (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) {ρ₀ α : ℝ} (ho : W.Adm o ρ₀) (hα : 0 < α) : GridOsc W o α := by
  match W, o, ho with
  | .field h hh, some κ, _ => exact h13 hd P h hh κ α hα
  | .noise h3 K S hS, o, _ => exact h14 h3 K P S hS o α hα

/-! ### J16 -/

/-- **J16 (events which happen infinitely often)**: `A n J` decreasing in `J`, and for every `J` the complement of `A n J` has outer measure `≤ q` for `n ≥ n(J)`. Then the complement of `⋂_J limsup_n A n J` has outer measure `≤ q`. -/
def StJ16 : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → ℕ → Set Ω) (q : ℝ≥0∞), (∀ n, Antitone (A n)) → (∀ J, ∀ᶠ n in atTop, P (A n J)ᶜ ≤ q) → P {ω | ∀ J, ∃ᶠ n in atTop, ω ∈ A n J}ᶜ ≤ q

/-! ### J18 -/

/-- the crossing cost of `A_{2^{-m}}(z)` for the density `e^{ψF}` is `≥ s` -/
def CrossGE (ψ : ℝ) (F : C(Space d, ℝ)) (m : ℕ) (z : Space d) (s : ℝ) : Prop := ENNReal.ofReal s ≤ intSetDist (pathMet ψ F) (shl z (rad m)) (lsph z (rad m)) (lsph z (2 * rad m))

/-- **J18 (lower tail by percolation)**: `d ≥ 2`, `∃ p₁(d, ρ) > 0`: `G` coarse, `F` fine field at the scale `2^{-m}`. Let the events `CrossGE ψ F m z s` be independent for centres at mutual distances `≥ ρ 2^{-m}` and of probability `≥ 1-p₁`, and `P(inf_{Q_{2^{-m}}(z)} G < -u) ≤ C₀ e^{-u²/(C₀(m+1))}`. No independence of `F` and `G` is needed.
Then for `B ≥ 0`, `k ≤ m`, off probability `C R^d (2^{dm} e^{-c 2^{m-k}} + 2^{(d - cB²)m})`, every curve in `Q_R` of diameter `≥ 2^{-k}` has length `≥ c 2^{-Bm} s` for the density `e^{ψ(G+F)}`. -/
def StJ18 (d : ℕ) : Prop := 2 ≤ d → ∀ ρ : ℝ, 0 < ρ → ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ ψ C₀ : ℝ, 0 < ψ → 0 < C₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G F : Ω → C(Space d, ℝ)) (k m : ℕ) (s R B : ℝ), k ≤ m → 0 < s → 1 ≤ R → 0 ≤ B →
  (∀ z ∈ cbox 0 (R + 4), P {ω | ¬ CrossGE ψ (F ω) m z s} ≤ ENNReal.ofReal p₁) →
  (∀ Z : Finset (Space d), (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → w ∉ obox z (ρ * rad m)) → iIndepSet (fun z : Z => {ω | CrossGE ψ (F ω) m z s}) P) →
  (∀ z ∈ cbox 0 (R + 4), ∀ u : ℝ, 0 < u → P {ω | ∃ x ∈ cbox z (rad m), G ω x < -u} ≤ ENNReal.ofReal (C₀ * Real.exp (-(u ^ 2 / (C₀ * (m + 1)))))) →
    P {ω | ∃ (Q : ℝ → Space d) (a b : ℝ), FinCurve (pathMet ψ (G ω + F ω)) (cbox 0 R) Q a b ∧ Wide Q a b (rad k) ∧ (pathMet ψ (G ω + F ω)).len Q a b < ENNReal.ofReal (c * (2 : ℝ) ^ (-(B * m)) * s)} ≤
      ENNReal.ofReal (C * R ^ d * ((2 : ℝ) ^ (d * m) * Real.exp (-(c * 2 ^ (m - k))) + (2 : ℝ) ^ ((d - c * B ^ 2) * m)))

end AlmostSureLFPP.Skel
