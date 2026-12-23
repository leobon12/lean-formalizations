import NonposCharge.Defs.S10

/-!
# Definitions for Section 11, first part: windows, marks, near-extremal paths

| text | Lean |
|---|---|
| `e^{ξg} · X`, `X^g`; `X_f = e^{-ξf} · X` | `tiltMet ξ g X`; `discMet ξ f X` |
| window of type `(b,ω)`, Definition 11.2 | a point `p = (c, (W,D°,E°))` with the law `V.windowLaw b`, for a version `V : A.Field K ω` of the fields |
| `η_ℓ = c + H_ℓ`; `D = e^{ξc} · D°`, `E = e^{ξc} · E°` | `V.winEta p ℓ`; `V.winD ξ p`, `V.winE ξ p` |
| `𝗌_j(z)`; `η^{z,j}`; `X̂^{z,j}` of a window | `V.subUnit ξ p z j`; `labelEta (V.winEta p) z j`; `labelMet ξ (A.kD · ω) (V.winEta p) X z j` |
| the sub-label `(z,j)` is `Λ`-certified | `V.SubCertified ξ L p z j` |
| the constant `C_7` of Lemma 11.3(d) | any `C₇` with `IsWindowExponent K ξ A Pi C₇` |
| (11.1) | `IsUnequal A Pi` |
| `U` contains an `E`-path `J` with `len_E(J) < ∞`, `len_D(J) > len_E(J)` | `HasMark D E U` |
| `D`-path on `[0,l]` parametrized by `D`-length | `IsLengthParam D Q l` |
| `T_j` in Lemma 11.15 | `visitSpan Q l z r`, `z = z_j(x)`, `r = 8·2^{-j}` |
| the constants of Lemma 11.15; property in Lemma 11.16 | `ExtremalBound`; `DiscreteBound` |
| the event `𝒬_{δ,A}` | `NearExtremal δ A D E` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-! ### Weights -/

/-- `X^g = e^{ξg} · X`. The function `g` is continuous in all statements. -/
def tiltMet (ξ : ℝ) (g : Space d → ℝ) (X : ExtMetric (Space d)) : ExtMetric (Space d) :=
  weylMet X fun x => Real.exp (ξ * g x)

/-- `X_f = e^{-ξf} · X`, **Definition 11.6** (`def:adm`). -/
def discMet (ξ : ℝ) (f : Space d → ℝ) (X : ExtMetric (Space d)) : ExtMetric (Space d) :=
  weylMet X fun x => Real.exp (-ξ * f x)

/-! ### Marks and paths -/

/-- "`U` contains an `E`-path `J` with `len_E(J) < ∞` and `len_D(J) > len_E(J)`" (Lemma 11.4, (R3) of Definition 11.9). `J` need not be a `D`-path, and `len_D(J) = ∞` is allowed: `ExtMetric.len` is defined
for all maps. -/
def HasMark (D E : ExtMetric (Space d)) (U : Set (Space d)) : Prop :=
  ∃ (J : ℝ → Space d) (a b : ℝ), E.IsCurve J a b ∧ MapsTo J (Icc a b) U ∧ E.len J a b < ∞ ∧ E.len J a b < D.len J a b

/-- `Q : [0,l] → ℝ^d` is a `D`-path parametrized by `D`-length (Lemma 9.2(a)). `0 ≤ l` is part of `IsCurve`. -/
def IsLengthParam (D : ExtMetric (Space d)) (Q : ℝ → Space d) (l : ℝ) : Prop :=
  D.IsCurve Q 0 l ∧ ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ l → D.len Q s s' = ENNReal.ofReal (s' - s)

/-- The length of the smallest interval which contains all `s ∈ [0,l]` with `Q(s) ∈ C_r(z)`. In Lemma 11.15 this set contains the time `t` with `Q(t) = x`, because `|z_j(x) - x|_∞ ≤ 2^{-10-j}`, and it is bounded; so
the supremum and the infimum are not default values. -/
def visitSpan (Q : ℝ → Space d) (l : ℝ) (z : Space d) (r : ℝ) : ℝ :=
  sSup {s | s ∈ Icc 0 l ∧ Q s ∈ cbox z r} - sInf {s | s ∈ Icc 0 l ∧ Q s ∈ cbox z r}

/-- The event `𝒬_{δ,A}` (Section 11.6) for one pair `(D,E)`: there is a `D`-path `Q ⊂ 𝐑` of finite length from a point of `∂C_4` to a point of `∂C_8` with `len_D(Q) ≤ A` and `E(x,y;𝖴) ≥ len_D(Q) - δ`, where `x, y` are
the endpoints. (The reversal of a path from `∂C_8` to `∂C_4` has the same properties.) -/
def NearExtremal (δ A : ℝ) (D E : ExtMetric (Space d)) : Prop :=
  ∃ (Q : ℝ → Space d) (a b : ℝ), D.IsCurve Q a b ∧ MapsTo Q (Icc a b) ringR ∧ Q a ∈ lsph 0 4 ∧ Q b ∈ lsph 0 8 ∧
    D.len Q a b ≤ ENNReal.ofReal A ∧ D.len Q a b ≤ intDist E ringU (Q a) (Q b) + ENNReal.ofReal δ

/-- (11.1) (`eq:neq`): `P_ω[D ≠ E] > 0` for `Π`-almost every `ω`. The text assumes it in all of Section 11 to derive a contradiction. It is a hypothesis of the statements whose proofs use it, directly or
through another statement: Lemma 11.4, Propositions 11.14 and 11.17, Corollary 11.18. -/
def IsUnequal {O : Type*} [MeasurableSpace O] (A : ScaleData d O) (Pi : Measure O) : Prop :=
  ∀ᵐ ω ∂Pi, 0 < A.law ω {p | p.2.1 ≠ p.2.2}

/-! ### Windows -/

variable [NeZero d] {O : Type*} {A : ScaleData d O} {K : NoiseKernel d} {ω : O}

namespace ScaleData.Field

/-- The random function `x ↦ H_b(2^{-b}x) - H_b(0)` under `P_ω`. -/
def coarseC (V : A.Field K ω) (b : ℕ) (p : Triple d) : C(Space d, ℝ) :=
  (V.1.sharp b p).comp ⟨fun x => (2 : ℝ) ^ (-(b : ℝ)) • x, continuous_const_smul _⟩ - ContinuousMap.const _ (V.1.sharp b p 0)

theorem coarseC_apply (V : A.Field K ω) (b : ℕ) (p : Triple d) (x : Space d) :
    V.coarseC b p x = V.1.H 0 b ((2 : ℝ) ^ (-(b : ℝ)) • x) p - V.1.H 0 b 0 p := rfl

/-- **Definition 11.2** (`def:window`): the law of a window `(c, (W,D°,E°))` of type `(b,ω)`. The random function `c` is independent of `(W,D°,E°)`, which has the law `P_ω`; `c` has the law of `x ↦ H_b(2^{-b}x) - H_b(0)`.
This is a law of a Gaussian field which depends on `K` and `b` only; it is realized here with the noise under `P_ω`. "A window of type `(b,ω)` satisfies … with probability …" is a statement on this law. -/
def windowLaw (V : A.Field K ω) (b : ℕ) : Measure (C(Space d, ℝ) × Triple d) :=
  ((A.law ω).map (V.coarseC b)).prod (A.law ω)

/-- `η_ℓ = c + H_ℓ`, where `H_ℓ` is computed from `W`. -/
def winEta (V : A.Field K ω) (p : C(Space d, ℝ) × Triple d) : ℕ → Space d → ℝ := fun l x => p.1 x + V.1.levels p.2 l x

/-- `D = e^{ξc} · D°`. -/
def winD (_V : A.Field K ω) (ξ : ℝ) (p : C(Space d, ℝ) × Triple d) : ExtMetric (Space d) := tiltMet ξ p.1 p.2.2.1

/-- `E = e^{ξc} · E°`. -/
def winE (_V : A.Field K ω) (ξ : ℝ) (p : C(Space d, ℝ) × Triple d) : ExtMetric (Space d) := tiltMet ξ p.1 p.2.2.2

/-- `𝗌_j(z) = 2^{-j} κ_j(ω) e^{ξη_j(z)}`. -/
def subUnit (V : A.Field K ω) (ξ : ℝ) (p : C(Space d, ℝ) × Triple d) (z : Space d) (j : ℕ) : PosReal :=
  unitAt ξ (A.kD · ω) (V.winEta p) z j

/-- The triple `((η_ℓ)_ℓ, D, E)` of a window. -/
def winTriple (V : A.Field K ω) (ξ : ℝ) (p : C(Space d, ℝ) × Triple d) :
    (ℕ → Space d → ℝ) × ExtMetric (Space d) × ExtMetric (Space d) := (V.winEta p, V.winD ξ p, V.winE ξ p)

/-- The data `(η^{z,j}, D̂^{z,j}, Ê^{z,j})` of the sub-label `(z,j)`: `η^{z,j}_ℓ(x) = η_{j+ℓ}(z + 2^{-j}x) - η_j(z)` and `X̂^{z,j}(x,y) = 𝗌_j(z)^{-1} X(z + 2^{-j}x, z + 2^{-j}y)` for `X ∈ {D,E}`. These are the formulas of
Definition 9.8 with `η` in place of `H`; both metrics have the unit `𝗌_j(z)`, with the numbers `κ_j(ω)`. -/
def subTriple (V : A.Field K ω) (ξ : ℝ) (p : C(Space d, ℝ) × Triple d) (z : Space d) (j : ℕ) :
    (ℕ → Space d → ℝ) × ExtMetric (Space d) × ExtMetric (Space d) :=
  (labelEta (V.winEta p) z j, labelMet ξ (A.kD · ω) (V.winEta p) (V.winD ξ p) z j,
    labelMet ξ (A.kD · ω) (V.winEta p) (V.winE ξ p) z j)

/-- The data `(Ĥ^{z,b}, D̂^{z,b}, Ê^{z,b})` of the label `(z,b)` under `P_ω` (Definition 9.8). -/
def labelTriple (V : A.Field K ω) (ξ : ℝ) (p : Triple d) (z : Space d) (b : ℕ) :
    (ℕ → Space d → ℝ) × ExtMetric (Space d) × ExtMetric (Space d) :=
  (labelEta (V.1.levels p) z b, labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 z b,
    labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 z b)

/-- The sub-label `(z,j)` is `Λ`-certified (**Definition 11.2**): `(η^{z,j}, D̂^{z,j}, Ê^{z,j})` is. -/
def SubCertified (V : A.Field K ω) (ξ : ℝ) (L : ℕ) (p : C(Space d, ℝ) × Triple d) (z : Space d) (j : ℕ) : Prop :=
  LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kD · ω) (V.winEta p) (V.winD ξ p) (V.winE ξ p) L ⊤ z j

theorem subCertified_iff (V : A.Field K ω) (ξ : ℝ) (L : ℕ) (p : C(Space d, ℝ) × Triple d) (z : Space d) (j : ℕ) :
    V.SubCertified ξ L p z j ↔
      Certified ξ (charge K ξ) L ⊤ (V.subTriple ξ p z j).1 (V.subTriple ξ p z j).2.1 (V.subTriple ξ p z j).2.2 := Iff.rfl

end ScaleData.Field

/-! ### Constants which are named in one statement and used in later ones -/

variable [MeasurableSpace O]

/-- The property of the constant `C_7` in **Lemma 11.3(d)** (`lem:windows`). `𝔊` is a set of full measure, the same for all `B`; `J_B` does not depend on `b` and `ω`. In the statements which use `C_7`
(`γ = C_7 √B` in Lemmas 11.15, 11.16 and Proposition 11.17) it is a variable with this property. -/
def IsWindowExponent (K : NoiseKernel d) (ξ : ℝ) (A : ScaleData d O) (Pi : Measure O) (C₇ : ℝ) : Prop :=
  1 ≤ C₇ ∧ ∃ 𝔊 ∈ ae Pi, ∀ B : ℝ, 1 ≤ B → ∃ JB : ℕ, ∀ J : ℕ, JB ≤ J → ∀ ω ∈ 𝔊, ∀ (V : A.Field K ω) (b : ℕ),
    V.windowLaw b {p | ¬ ∀ l : ℕ, J ≤ l → ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
      ENNReal.ofReal ((2 : ℝ) ^ (-(C₇ * √B * l))) ≤ V.winD ξ p (x, y) ∧
        ENNReal.ofReal ((2 : ℝ) ^ (-(C₇ * √B * l))) ≤ V.winE ξ p (x, y)} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((B + 2) * J)))

/-- The property of one window in **Lemma 11.15** (`lem:extremal`), with `γ = C_7 √B`. The path `Q : [0,l] → 𝖴` is parametrized by `D`-length, `x = Q(t)`, and `T_j` is `visitSpan Q l (z_j(x)) (8·2^{-j})`. "For all but `⌊m/25⌋` of the
integers `j ∈ [m,2m]`" is a bound for the number of exceptions; `m / 25` is the division of natural numbers. -/
def ScaleData.Field.ExtremalPaths {ω : O} (V : A.Field K ω) (ξ γ AQ : ℝ) (L : ℕ) (Ac θ₁ b₂ : ℝ) (m : ℕ) (p : C(Space d, ℝ) × Triple d) : Prop :=
  ∀ (Q : ℝ → Space d) (l : ℝ), IsLengthParam (V.winD ξ p) Q l → MapsTo Q (Icc 0 l) ringU → l ≤ AQ →
    ENNReal.ofReal (l - (2 : ℝ) ^ (-(6 * γ * m))) ≤ intDist (V.winE ξ p) ringU (Q 0) (Q l) →
    ∀ t ∈ Ioo 0 l, Q t ∈ cbox 0 7.6 → Q t ∉ obox 0 4.4 → Q 0 ∉ obox (Q t) ((2 : ℝ) ^ (4 - (m : ℝ))) →
      Q l ∉ obox (Q t) ((2 : ℝ) ^ (4 - (m : ℝ))) →
      let T : ℕ → ℝ := fun j => visitSpan Q l (centerAt j (Q t)) (8 * (2 : ℝ) ^ (-(j : ℝ)))
      Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ (V.SubCertified ξ L p (centerAt j (Q t)) j ∧
          b₂ * (V.subUnit ξ p (centerAt j (Q t)) j : ℝ) ≤ T j ∧ T j ≤ Ac * (V.subUnit ξ p (centerAt j (Q t)) j : ℝ))} ≤ m / 25 ∧
        (∀ j : ℕ, 3 * m ≤ 2 * j → j ≤ 2 * m → T j ≤ (2 : ℝ) ^ (-(θ₁ * m))) ∧
        ∀ j : ℕ, m ≤ j → j ≤ 2 * m + 3 → (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ T j

/-- `Λ, A_c, θ_1, b_2, m_0` have the properties of the constants in **Lemma 11.15** (`lem:extremal`) for `B` and `A_Q`, with `γ = C_7 √B`. -/
def ExtremalBound (K : NoiseKernel d) (ξ : ℝ) (A : ScaleData d O) (Pi : Measure O) (C₇ B AQ : ℝ) (L : ℕ) (Ac θ₁ b₂ : ℝ) (m₀ : ℕ) : Prop :=
  1 ≤ L ∧ 1 ≤ Ac ∧ θ₁ ∈ Ioo (0 : ℝ) 1 ∧ b₂ ∈ Ioo (0 : ℝ) 1 ∧
    ∀ᵐ ω ∂Pi, ∀ (V : A.Field K ω) (b m : ℕ), m₀ ≤ m →
      V.windowLaw b {p | ¬ V.ExtremalPaths ξ (C₇ * √B) AQ L Ac θ₁ b₂ m p} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((B + 1) * m)))

/-- The property of one window in **Lemma 11.16** (`lem:discrete`), with `γ = C_7 √B`. The dyadic cubes `B_1, B_2` of side `2^{-5m}` are `gridCube (5m) v₁`, `gridCube (5m) v₂`. -/
def ScaleData.Field.DiscretePaths {ω : O} (V : A.Field K ω) (ξ γ AQ θ₁ : ℝ) (m : ℕ) (p : C(Space d, ℝ) × Triple d) : Prop :=
  ∀ (Q : ℝ → Space d) (l : ℝ), IsLengthParam (V.winD ξ p) Q l → MapsTo Q (Icc 0 l) ringR → Q 0 ∈ lsph 0 4 → Q l ∈ lsph 0 8 →
    l ≤ AQ → ENNReal.ofReal (l - (2 : ℝ) ^ (-(6 * γ * m))) ≤ intDist (V.winE ξ p) ringU (Q 0) (Q l) →
    ∃ v₁ v₂ : Zd d, gridCube (5 * m) v₁ ⊆ cbox (0 : Space d) 4.6 \ obox 0 4.4 ∧ gridCube (5 * m) v₂ ⊆ cbox (0 : Space d) 7.6 \ obox 0 7.4 ∧
      intSetDist (V.winD ξ p) ringU (gridCube (5 * m) v₁) (gridCube (5 * m) v₂) ≤ ENNReal.ofReal AQ ∧
      intSetDist (V.winD ξ p) ringU (gridCube (5 * m) v₁) (gridCube (5 * m) v₂) ≤
        intSetDist (V.winE ξ p) ringU (gridCube (5 * m) v₁) (gridCube (5 * m) v₂) + ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 * θ₁ * m)))

/-- The assertion of **Lemma 11.16** (`lem:discrete`) for the numbers `θ_1` and `m_0'`. -/
def DiscreteBound (K : NoiseKernel d) (ξ : ℝ) (A : ScaleData d O) (Pi : Measure O) (C₇ B AQ θ₁ : ℝ) (m₀' : ℕ) : Prop :=
  ∀ᵐ ω ∂Pi, ∀ (V : A.Field K ω) (b m : ℕ), m₀' ≤ m →
    V.windowLaw b {p | ¬ V.DiscretePaths ξ (C₇ * √B) AQ θ₁ m p} ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((B + 1) * m)))

end NonposCharge
