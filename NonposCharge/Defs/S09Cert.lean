import NonposCharge.Defs.S09

/-!
# Definitions for Section 9, second part: certificates, labels, centers

| text | Lean |
|---|---|
| `𝐀 = C_16 \ C°_{1/16}` | `annA` |
| `{x : dist_∞(x,𝖲) ≤ r}`, `𝖲^{[ℓ]}` | `supNhd T r`, `supNhd T (2^{-ℓ/2})` |
| `u_ℓ[η]`, `g_ℓ[η]`, (9.3) (level `n`) | `uFun ξ q η ℓ`, `gFun ξ q η n ℓ` |
| `(η,D,E)` is `Λ`-certified up to level `n` (with margins), Definition 9.5 | `Certified ξ q Λ n η D E` (`CertifiedM`) |
| the path, `φ`, `I` and `x(τ)` in Lemma 9.7; length of the part of `P` in `V` | `IsLevelPath X φ P a b α β x ℓ`; `lenIn X P hP hL V` |
| `s_j(z)`, `Ĥ^{z,j}`, `D̂^{z,j}`, Definition 9.8 | `unitAt ξ κ f z j`, `labelEta f z j`, `labelMet ξ κ f D z j`, `f j = H_j` |
| the label `(z,j)` is `Λ`-certified for `(D,E)` | `LabelCertified`, `LabelCertifiedM` |
| `d_t = a_t^{-1} D_{H_t}`; `κ_j = a_{t-j}/a_t` | `S.dMet ξ t`; `S.kap ξ t j` |
| (9.6) for one `ℓ`, with `c = C_♯ √K` | `FieldReg ξ c η ℓ` |
| `b₀` with `R_K 2^{-b₀} ≤ 2^{-9}` | `IsBaseShift K b₀` |
| `N_j`, `g_j`, `‖g‖_*`, Lemma 9.10 | `labelRegion b₀ z j`, `S.coarseIncr b z j`, `starNorm g` |
| "determined by" a `σ`-algebra | `DeterminedBy` |
| `z_j(x)`, Definition 9.11 | `centerAt j x` |

`|x-y|_∞ ≥ r` is written `y ∉ obox x r`, and `|x-y|_∞ > r` is written `y ∉ cbox x r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- `𝐀 = C_16 \ C°_{1/16}`. -/
def annA : Set (Space d) := cbox 0 16 \ obox 0 (1 / 16)

/-- `{x : dist_∞(x,T) ≤ r}`. It is written with a nearest point, so it is this set if `T` is compact; the text uses it for finite unions of closed cubes. -/
def supNhd (T : Set (Space d)) (r : ℝ) : Set (Space d) := {x | ∃ y ∈ T, x ∈ cbox y r}

/-- `T` is a finite union of cubes `v + [0,2^{-ℓ}]^d`, `v ∈ 2^{-ℓ}ℤ^d`. -/
def IsCubeUnion (l : ℕ) (T : Set (Space d)) : Prop := ∃ F : Finset (Zd d), T = ⋃ v ∈ F, gridCube (l : ℝ) v

/-- `u_ℓ(x) = 2^{-(ξq + 1/40)ℓ} e^{ξ η_ℓ(x)}`, (9.3). -/
def uFun (ξ q : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) (x : Space d) : ℝ :=
  (2 : ℝ) ^ (-(ξ * q + 1 / 40) * (l : ℝ)) * Real.exp (ξ * η l x)

open Classical in
/-- `g_ℓ(x) = Σ_{i ≥ ℓ} 2^{(-ξq + 1/20)i} e^{ξ η_i(x)} ∈ (0,∞]`, (9.3); for the level `n` the sum is over `ℓ ≤ i ≤ n` (Definition 9.5), and `n = ∞` gives (9.3). -/
def gFun (ξ q : ℝ) (η : ℕ → Space d → ℝ) (n : ℕ∞) (l : ℕ) (x : Space d) : ℝ≥0∞ :=
  ∑' i : ℕ, if l ≤ i ∧ (i : ℕ∞) ≤ n then
    ENNReal.ofReal ((2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * Real.exp (ξ * η i x)) else 0

/-- **Definition 9.5** (`def:cert`): `(η,D,E)` is `Λ`-certified up to level `n ∈ ℕ ∪ {∞}`. That `D, E` are locally regular and that the `η_ℓ` are continuous are hypotheses of the
statements. (C1) does not depend on `n`, as in the text; for `n < Λ` the other conditions are empty. In (C3)-(C5) `ℓ` and `j` are integers with `Λ ≤ ℓ ≤ j ≤ n`. -/
structure Certified (ξ q : ℝ) (L : ℕ) (n : ℕ∞) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) : Prop where
  /-- `Λ ∈ ℕ` is positive -/
  one_le : 1 ≤ L
  /-- (C1) -/
  bound : ∀ i : ℕ, L ≤ i → ∀ x ∈ annA, |η i x| ≤ L * i
  /-- (C2) -/
  lower : ∀ l : ℕ, L ≤ l → (l : ℕ∞) ≤ n → ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ x ∈ annA, ∀ y ∈ annA,
    y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) → ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q η l x) ≤ intDist X annA x y
  /-- (C3) -/
  connect : ∀ l : ℕ, L ≤ l → (l : ℕ∞) ≤ n → ∀ T : Set (Space d), IsCubeUnion l T → IsConnected T →
    supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA → ∀ x ∈ T, ∀ y ∈ T,
      intDist E (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) x y ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q η n l x + gFun ξ q η n l y)
  /-- (C4) -/
  cubes : ∀ l j : ℕ, L ≤ l → l ≤ j → (j : ℕ∞) ≤ n → ∀ (r : ℝ) (v : Space d), (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ r →
    cbox v (r + (2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA → ∀ x ∈ cbox v r, ∀ y ∈ cbox v r, ∃ x' ∈ cbox v r, ∃ y' ∈ cbox v r,
      intDist E (cbox x ((2 : ℝ) ^ (-(j : ℝ) / 2))) x x' ≤ L * gFun ξ q η n j x ∧
      intDist E (cbox y ((2 : ℝ) ^ (-(j : ℝ) / 2))) y y' ≤ L * gFun ξ q η n j y ∧
      intDist E (cbox v (r - (2 : ℝ) ^ (5 - (j : ℝ)))) x' y' ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q η n l x + gFun ξ q η n l y)
  /-- (C5) -/
  coarse : ∀ l : ℕ, L ≤ l → (l : ℕ∞) ≤ n → ∀ T : Set (Space d), IsCubeUnion l T → IsConnected T →
    supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA → ∀ x ∈ T, ∀ y ∈ T,
      intSetDist E (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) (cbox x ((2 : ℝ) ^ (-(l : ℝ) / 2)))
        (cbox y ((2 : ℝ) ^ (-(l : ℝ) / 2))) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l))

/-- **Definition 9.5** (`def:cert`), the certificate with margins: (C1) on `C_17`; (C2) for `X(x,y)`, `x ∈ C_17`, `y ∈ ℝ^d`, `|x-y|_∞ ≥ 3·2^{-ℓ}`; (C3) and (C5) for `x, y` within distance
`2^{-ℓ}` of `𝖲`, in the neighborhood of half the radius, and in (C5) for cubes of half the radius; (C4) for `x, y ∈ C_{r+2^{-j}}(v)`, with cubes of half the radius and `C_{r-2^{6-j}}(v)`. The
conditions on `𝖲` and on `r, v` are those of `Certified`. It implies `Certified` (`CertifiedM.certified` in `Checks/S09.lean`). -/
structure CertifiedM (ξ q : ℝ) (L : ℕ) (n : ℕ∞) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) : Prop where
  one_le : 1 ≤ L
  bound : ∀ i : ℕ, L ≤ i → ∀ x ∈ cbox (0 : Space d) 17, |η i x| ≤ L * i
  lower : ∀ l : ℕ, L ≤ l → (l : ℕ∞) ≤ n → ∀ X : ExtMetric (Space d), X = D ∨ X = E → ∀ x ∈ cbox (0 : Space d) 17, ∀ y,
    y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) → ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q η l x) ≤ X (x, y)
  connect : ∀ l : ℕ, L ≤ l → (l : ℕ∞) ≤ n → ∀ T : Set (Space d), IsCubeUnion l T → IsConnected T →
    supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA →
    ∀ x ∈ supNhd T ((2 : ℝ) ^ (-(l : ℝ))), ∀ y ∈ supNhd T ((2 : ℝ) ^ (-(l : ℝ))),
      intDist E (supNhd T (1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2))) x y ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q η n l x + gFun ξ q η n l y)
  cubes : ∀ l j : ℕ, L ≤ l → l ≤ j → (j : ℕ∞) ≤ n → ∀ (r : ℝ) (v : Space d), (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ r →
    cbox v (r + (2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA →
    ∀ x ∈ cbox v (r + (2 : ℝ) ^ (-(j : ℝ))), ∀ y ∈ cbox v (r + (2 : ℝ) ^ (-(j : ℝ))), ∃ x' ∈ cbox v r, ∃ y' ∈ cbox v r,
      intDist E (cbox x (1 / 2 * (2 : ℝ) ^ (-(j : ℝ) / 2))) x x' ≤ L * gFun ξ q η n j x ∧
      intDist E (cbox y (1 / 2 * (2 : ℝ) ^ (-(j : ℝ) / 2))) y y' ≤ L * gFun ξ q η n j y ∧
      intDist E (cbox v (r - (2 : ℝ) ^ (6 - (j : ℝ)))) x' y' ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (gFun ξ q η n l x + gFun ξ q η n l y)
  coarse : ∀ l : ℕ, L ≤ l → (l : ℕ∞) ≤ n → ∀ T : Set (Space d), IsCubeUnion l T → IsConnected T →
    supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA →
    ∀ x ∈ supNhd T ((2 : ℝ) ^ (-(l : ℝ))), ∀ y ∈ supNhd T ((2 : ℝ) ^ (-(l : ℝ))),
      intSetDist E (supNhd T (1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2))) (cbox x (1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2)))
        (cbox y (1 / 2 * (2 : ℝ) ^ (-(l : ℝ) / 2))) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l))

/-- The assumptions of **Lemma 9.7** (`lem:certcons`) on the path `P` (on the parameter interval `[a,b]`), the function `φ`, the interval `I = [α,β]` and the first points `x(τ)`: `P` is an
`X`-path in `𝐀` of finite length, `|φ(x) - φ(y)| ≤ |x-y|_∞`, `I ⊂ φ(P)`, `|I| ≥ 2^{5-ℓ}`, and for `τ ∈ I` the point `x(τ)` is the first point of `P` with `φ(x(τ)) = τ`. -/
structure IsLevelPath (X : ExtMetric (Space d)) (φ : Space d → ℝ) (P : ℝ → Space d) (a b α β : ℝ) (x : ℝ → Space d)
    (l : ℕ) : Prop where
  lip : ∀ (y z : Space d) (r : ℝ), z ∈ cbox y r → |φ y - φ z| ≤ r
  curve : X.IsCurve P a b
  mem : MapsTo P (Icc a b) annA
  finite : X.len P a b ≠ ∞
  sub : Icc α β ⊆ φ '' (P '' Icc a b)
  long : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ β - α
  first : ∀ τ ∈ Icc α β, ∃ s ∈ Icc a b, φ (P s) = τ ∧ x τ = P s ∧ ∀ s' ∈ Ico a s, φ (P s') ≠ τ

/-- The `X`-length of the part of `P` in the Borel set `V`: the measure of `V` for the length measure of `P`. -/
def lenIn (X : ExtMetric (Space d)) (P : ℝ → Space d) {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞)
    (V : Set (Space d)) : ℝ≥0∞ := arcIntegral X (V.indicator fun _ => 1) P hP hL

/-! ### Labels -/

/-- `e^x` as an element of `(0,∞)`. -/
def expPos (x : ℝ) : PosReal := ⟨Real.exp x, Real.exp_pos x⟩

/-- `s_j(z) = 2^{-j} κ_j e^{ξ H_j(z)}`, **Definition 9.8** (`def:label`), with `f j = H_j`. -/
def unitAt (ξ : ℝ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (z : Space d) (j : ℕ) : PosReal :=
  twoPow (-(j : ℝ)) * κ j * expPos (ξ * f j z)

/-- `Ĥ_ℓ^{z,j}(x) = H_{j+ℓ}(z + 2^{-j}x) - H_j(z)`, **Definition 9.8** (`def:label`), with `f j = H_j`. -/
def labelEta (f : ℕ → Space d → ℝ) (z : Space d) (j : ℕ) : ℕ → Space d → ℝ :=
  fun l x => f (j + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - f j z

/-- `D̂^{z,j}(x,y) = s_j(z)^{-1} D(z + 2^{-j}x, z + 2^{-j}y)`, **Definition 9.8** (`def:label`). -/
def labelMet (ξ : ℝ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D : ExtMetric (Space d)) (z : Space d) (j : ℕ) :
    ExtMetric (Space d) := affMet (unitAt ξ κ f z j)⁻¹ (twoPow (-(j : ℝ))) z D

theorem labelMet_apply (ξ : ℝ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D : ExtMetric (Space d)) (z : Space d) (j : ℕ)
    (x y : Space d) : labelMet ξ κ f D z j (x, y) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ)) * κ j * Real.exp (ξ * f j z))⁻¹ *
        D (z + (2 : ℝ) ^ (-(j : ℝ)) • x, z + (2 : ℝ) ^ (-(j : ℝ)) • y) := rfl

/-- The label `(z,j)` is `Λ`-certified up to level `n` for `(D,E)`, with the sequences `κ` for `D` and `κ'` for `E`; **Definition 9.8** (`def:label`). -/
def LabelCertified (ξ q : ℝ) (κ κ' : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (L : ℕ) (n : ℕ∞)
    (z : Space d) (j : ℕ) : Prop :=
  Certified ξ q L n (labelEta f z j) (labelMet ξ κ f D z j) (labelMet ξ κ' f E z j)

/-- The same with margins. -/
def LabelCertifiedM (ξ q : ℝ) (κ κ' : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (L : ℕ) (n : ℕ∞)
    (z : Space d) (j : ℕ) : Prop :=
  CertifiedM ξ q L n (labelEta f z j) (labelMet ξ κ f D z j) (labelMet ξ κ' f E z j)

/-- The three bounds (9.6) (`eq:fieldreg`) for one integer `ℓ`, with `c = C_♯ √K` and `δ₂ = log 2/(400(1+ξ))`; the suprema are bounds for all points. -/
def FieldReg (ξ c : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) : Prop :=
  (∀ x ∈ cbox (0 : Space d) 17, |η l x| ≤ c * l) ∧
  (∀ x ∈ cbox (0 : Space d) 17, ∀ y ∈ cbox (0 : Space d) 17, y ∈ cbox x ((2 : ℝ) ^ (-(l : ℝ))) →
    |η l x - η l y| ≤ Real.log 2 / (400 * (1 + ξ)) * l) ∧
  ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ x ∈ cbox (0 : Space d) 17, |η (l + i) x - η l x| ≤ Real.log 2 / (400 * (1 + ξ)) * l

/-- `b₀` is an integer with `R_K 2^{-b₀} ≤ 2^{-9}` (Section 9.3). As `R_K ≥ 1`, it is at least `9`. -/
def IsBaseShift (K : NoiseKernel d) (b₀ : ℕ) : Prop :=
  ∃ R : ℝ, IsKernelRadius K R ∧ R * (2 : ℝ) ^ (-(b₀ : ℝ)) ≤ (2 : ℝ) ^ (-(9 : ℝ))

/-- `N_j = {y : 2^{-5}2^{-j} < |y - z|_∞ < 17·2^{-j}} × (0, 2^{-j-b₀}]` of Lemma 9.10, with the scale as first coordinate. -/
def labelRegion (b₀ : ℕ) (z : Space d) (j : ℕ) : Set (ℝ × Space d) :=
  Ioc 0 ((2 : ℝ) ^ (-(j : ℝ) - b₀)) ×ˢ
    (obox z (17 * (2 : ℝ) ^ (-(j : ℝ))) \ cbox z ((2 : ℝ) ^ (-(5 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ))))

/-- `‖g‖_* = sup_{C_17} max{|g|, |∇g|}` of Lemma 9.10, in `[0,∞]`, for a `C¹` function `g`; the norm of `fderiv` is the Euclidean norm of the gradient. The functions `g` of the text
are defined and smooth on `ℝ^d`, so the derivative at the boundary of `C_17` is the usual one. -/
def starNorm (g : Space d → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ cbox (0 : Space d) 17, max (ENNReal.ofReal |g x|) (ENNReal.ofReal ‖fderiv ℝ g x‖)

/-- "The event `B` is determined by `m`": up to a null set, `B` belongs to the `σ`-algebra `m` (probabilities refer to completed measures, Convention 9.4). -/
def DeterminedBy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω) (B : Set Ω) : Prop :=
  ∃ B' : Set Ω, MeasurableSet[m] B' ∧ B =ᵐ[P] B'

/-- **Definition 9.11** (`def:centers`): `z_j(x)`, the point of `2^{-j-9}ℤ^d` nearest to `x`, the lexicographically smallest one if there are several. The coordinate `i` is the integer
`⌈2^{j+9} x_i - 1/2⌉` in units of `2^{-j-9}`: the nearest integer, and the smaller one if there are two. (Checks: `centerAt_nearest`, `centerAt_near`.) -/
def centerAt (j : ℤ) (x : Space d) : Space d :=
  latPt ((2 : ℝ) ^ (-(j : ℝ) - 9)) fun i => ⌈(2 : ℝ) ^ ((j : ℝ) + 9) * x i - 1 / 2⌉

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The fields `H_j`, `j ∈ ℕ₀`, at one outcome. -/
def levels (S : Setup K P) (ω : Ω) : ℕ → Space d → ℝ := fun j x => S.H 0 j x ω

/-- `d_t = a_t^{-1} D_{H_t}` as an extended metric; `a_t > 0` (`a_pos`), see `dMet_apply`. -/
def dMet (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : ExtMetric (Space d) :=
  smulMet (toPos (S.a ξ t))⁻¹ (pathMet ξ (S.sharp t ω))

theorem dMet_apply (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) (ω : Ω) (x y : Space d) :
    S.dMet ξ t ω (x, y) = ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.sharp t ω) univ x y := by
  rw [dMet, smulMet_apply, pathMet_apply]
  congr 2
  change ((toPos (S.a ξ t) : PosReal) : ℝ)⁻¹ = _
  rw [coe_toPos (S.a_pos hξ t)]

/-- The constants `κ_j = a_{t-j}/a_t`, `0 ≤ j ≤ t`, which belong to `d_t`. For `j > t` this is `a_0/a_t = a_{(t-j)^+}/a_t`, the convention of (10.3). -/
def kap (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (j : ℕ) : PosReal := toPos (S.a ξ (t - j)) * (toPos (S.a ξ t))⁻¹

theorem coe_kap (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) (j : ℕ) :
    (S.kap ξ t j : ℝ) = S.a ξ (t - j) / S.a ξ t := by
  change ((toPos (S.a ξ (t - j)) : PosReal) : ℝ) * ((toPos (S.a ξ t) : PosReal) : ℝ)⁻¹ = _
  rw [coe_toPos (S.a_pos hξ _), coe_toPos (S.a_pos hξ _), div_eq_mul_inv]

/-- `g_j(x) = H_{j-b}(z_j + 2^{-j}x) - H_{j-b}(z_j)` of Lemma 9.10, for `j ≥ b` and `z = z_j`. -/
def coarseIncr (S : Setup K P) (b : ℕ) (z : Space d) (j : ℕ) (ω : Ω) (x : Space d) : ℝ :=
  S.H 0 ((j - b : ℕ) : ℝ) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω - S.H 0 ((j - b : ℕ) : ℝ) z ω

end Setup
end NonposCharge
