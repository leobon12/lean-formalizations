import NonposCharge.Defs.S11

/-!
# Definitions for Section 11, second part: bumps, admissible paths, regular triples, profiles, contracts

| text | Lean |
|---|---|
| bump; `f`-admissible `X`-path `P : [0,T] → ℝ^d`, Definition 11.6 | `IsBump f`; `IsAdmissible ξ f X P T` |
| regular triple, Definition 11.9, with the numbers `Λ_5, J_5` of (R2) | `IsRegularTriple ξ q C₇ κ η D E Λ₅ J₅` |
| finite point | `IsFinitePt ξ q η y` |
| cubical set | `cubeUnion T`, `T` a finite set of dyadic cubes |
| the data `(A,A⁺,V,V⁺,λ,μ)` in Lemma 11.11; its conclusion for `v` | `IsProfileData`; `IsProfile K ξ b₀ … v` |
| the enumeration `v_1, v_2, …` | any `v : ℕ → TestNoise d` with `IsProfileList K ξ b₀ v` |
| `(c,b,ε)`-binding; `(T,P) ∈ 𝒦(D,A_P)`; `M`-contracted, Definition 11.12 | `IsBinding`; `InLevelClass`; `IsContracted` |
| the constant `ℓ_0(Λ)` | any `ℓ₀` with `IsCrossConst ξ q Λ ℓ₀` |
| `𝔹_a`, with the extension `g(x) = g(πx)` | `IsCoarseFn a g` |
| `Λ ≥ Λ(Λ_1,a) = Λ'(Λ_1,1,a)` of Lemma 9.6 | `IsStableLevel ξ q Λ₁ a Λ` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-! ### Bumps, admissible paths, regular triples -/

/-- **Definition 11.6** (`def:adm`): a bump is a continuous function `f ≥ 0` on `ℝ^d` which vanishes outside `{4.5 < |x|_∞ < 6.5}`. -/
structure IsBump (f : Space d → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  zero_off : ∀ x, ¬ (x ∉ cbox 0 4.5 ∧ x ∈ obox 0 6.5) → f x = 0

/-- **Definition 11.6** (`def:adm`): an `f`-admissible `X`-path is a Euclidean continuous map `P : [0,T] → ℝ^d` with `P(0), P(T) ∉ C_8` which meets `C_{6.5}`, such that `P([s,s']) ⊂ C_16 \ C°_1` implies that `P` on `[s,s']` is an
`X`-path with `len_{X_f}` equal to `s' - s`. Nothing is assumed on the other parts of the path. -/
structure IsAdmissible (ξ : ℝ) (f : Space d → ℝ) (X : ExtMetric (Space d)) (P : ℝ → Space d) (T : ℝ) : Prop where
  continuousOn : ContinuousOn P (Icc 0 T)
  start : P 0 ∉ cbox 0 8
  stop : P T ∉ cbox 0 8
  meets : ∃ s ∈ Icc 0 T, P s ∈ cbox 0 6.5
  param : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ T → MapsTo P (Icc s s') (cbox 0 16 \ obox 0 1) →
    X.IsCurve P s s' ∧ (discMet ξ f X).len P s s' = ENNReal.ofReal (s' - s)

/-- **Definition 11.9** (`def:regout`): `(η,D,E)` is regular, where the `η_ℓ` are continuous, `κ_0 = 1`, `D, E` are locally regular and `E ≤ D`; these conditions are part of the structure. The sub-labels are those of Definition 11.2
for `η`, `κ`, `D`, `E`. The numbers `Λ_5, J_5` of (R2) are parameters, because Lemma 11.10 uses them; "regular" means that there are `Λ_5, J_5`. `J_5 ≥ 1`, as `J_5 ∈ ℕ` in the text. `C₇` is the constant of Lemma 11.3(d). -/
structure IsRegularTriple (ξ q C₇ : ℝ) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) (L₅ J₅ : ℕ) : Prop where
  continuous : ∀ l, Continuous (η l)
  kappa_zero : κ 0 = 1
  regular_D : IsLocallyRegular D
  regular_E : IsLocallyRegular E
  le : ∀ p, E p ≤ D p
  one_le : 1 ≤ J₅
  /-- (R1) -/
  lower : ∃ l₁ : ℕ, ∀ l : ℕ, l₁ ≤ l → ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
    ENNReal.ofReal ((2 : ℝ) ^ (-((C₇ + 1) * l))) ≤ D (x, y) ∧ ENNReal.ofReal ((2 : ℝ) ^ (-((C₇ + 1) * l))) ≤ E (x, y)
  /-- (R2) -/
  certified : ∀ J : ℕ, J₅ ≤ J → ∀ x ∈ cbox (0 : Space d) 12,
    3 / 4 * (J : ℝ) ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ LabelCertified ξ q κ κ η D E L₅ ⊤ (centerAt j x) j}
  /-- (R3) -/
  marks : ∀ U : Set (Space d), IsOpen U → U.Nonempty → U ⊆ cbox 0 12 → HasMark D E U

/-- **Definition 11.9** (`def:regout`): the point `y` is finite if `g_0[η](y) < ∞`. -/
def IsFinitePt (ξ q : ℝ) (η : ℕ → Space d → ℝ) (y : Space d) : Prop := gFun ξ q η ⊤ 0 y < ∞

/-! ### Profiles -/

/-- The assumptions on the data in **Lemma 11.11** (`lem:profile`): `A ⊂ int A⁺` and `V ⊂ int V⁺` are cubical sets (finite unions of closed dyadic cubes) with `A⁺ ∪ V⁺ ⊂ {4.6 < |x|_∞ < 6.4}`, and `0 < λ < μ < 1`. -/
structure IsProfileData (A Ap V Vp : Set (Space d)) (lam mu : ℝ) : Prop where
  cubical : ∀ B ∈ ({A, Ap, V, Vp} : Set (Set (Space d))), ∃ T : Finset (ℤ × Zd d), B = cubeUnion T
  core : A ⊆ interior Ap
  mark : V ⊆ interior Vp
  shell : Ap ∪ Vp ⊆ obox 0 6.4 \ cbox 0 4.6
  pos : 0 < lam
  lt : lam < mu
  lt_one : mu < 1

/-- The conclusion of **Lemma 11.11** (`lem:profile`) for `v ∈ C_c^∞(ℝ^d × (0,2^{-b₀}))`, `f = Tv` and `θ = e^{-ξf}`. The scale is the first coordinate. -/
structure IsProfile (K : NoiseKernel d) (ξ : ℝ) (b₀ : ℕ) (A Ap V Vp : Set (Space d)) (lam mu : ℝ) (v : TestNoise d) : Prop where
  support : tsupport v.toFun ⊆ Ioo 0 ((2 : ℝ) ^ (-(b₀ : ℝ))) ×ˢ (cbox 0 7 \ obox 0 4)
  bump : IsBump (v.T K)
  lower : ∀ x, lam ≤ Real.exp (-ξ * v.T K x)
  upper : ∀ x, Real.exp (-ξ * v.T K x) ≤ 1
  on_core : ∀ x ∈ A, Real.exp (-ξ * v.T K x) = lam
  on_mark : ∀ x ∈ V, Real.exp (-ξ * v.T K x) ≤ mu
  off_core : ∀ x ∉ Ap, mu ≤ Real.exp (-ξ * v.T K x)
  off : ∀ x ∉ Ap ∪ Vp, Real.exp (-ξ * v.T K x) = 1

/-- The enumeration `v_1, v_2, …` after **Lemma 11.11**: for all data with rational `λ, μ` one of the `v_i` has the properties in the lemma, and every `v_i` has them for some data of this kind. `f_i = T v_i` is the profile with index
`i`. The text chooses one such enumeration; the statements are made for all of them. The indices start at `0` instead of `1`, which has no effect on "there is an index" and "there is `M`". -/
def IsProfileList (K : NoiseKernel d) (ξ : ℝ) (b₀ : ℕ) (v : ℕ → TestNoise d) : Prop :=
  (∀ (A Ap V Vp : Set (Space d)) (lam mu : ℚ), IsProfileData A Ap V Vp lam mu → ∃ i, IsProfile K ξ b₀ A Ap V Vp lam mu (v i)) ∧
  ∀ i, ∃ (A Ap V Vp : Set (Space d)) (lam mu : ℚ), IsProfileData A Ap V Vp lam mu ∧ IsProfile K ξ b₀ A Ap V Vp lam mu (v i)

/-! ### Contracts -/

/-- **Definition 11.12(a)** (`def:contract`): the bump `f` is `(c,b,ε)`-binding for `(D,E)`, `c ∈ (0,1)`, `b, ε > 0`. `t⁻` and `t⁺` are the first and the last time of `P` in the (closed) support of `f`; they exist if and only if `P` meets the
support. The first alternative is (act), the second one is (byp). -/
structure IsBinding (ξ : ℝ) (f : Space d → ℝ) (c b ε : ℝ) (D E : ExtMetric (Space d)) : Prop where
  c_mem : c ∈ Ioo (0 : ℝ) 1
  b_pos : 0 < b
  eps_pos : 0 < ε
  bump : IsBump f
  alt : ∀ (P : ℝ → Space d) (T : ℝ), IsAdmissible ξ f D P T → ∀ tm tp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ tsupport f} tm →
    IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ tsupport f} tp →
    (∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ T ∧ P s₁ ∈ ringR ∧ P s₂ ∈ ringR ∧
      intDist (discMet ξ f E) ringR (P s₁) (P s₂) ≤ ENNReal.ofReal (c * (s₂ - s₁)) ∧
      ENNReal.ofReal b ≤ volume {s | s ∈ Icc s₁ s₂ ∧ P s ∈ ringR}) ∨
    ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ tm ∧ tp ≤ s₂ ∧ s₂ ≤ T ∧ P s₁ ∈ ringR ∧ P s₂ ∈ ringR ∧
      intDist E ringR (P s₁) (P s₂) ≤ ENNReal.ofReal ε

/-- `(T,P) ∈ 𝒦(D,A_P)`, **Definition 11.12(b)** (`def:contract`). Only the values of `P` on `[0,T]` matter. -/
structure InLevelClass (D : ExtMetric (Space d)) (AP T : ℝ) (P : ℝ → Space d) : Prop where
  pos : 0 < T
  le : T ≤ AP
  curve : D.IsCurve P 0 T
  mapsTo : MapsTo P (Icc 0 T) (cbox 0 6 \ obox 0 5)
  start : P 0 ∈ lsph 0 5
  stop : P T ∈ lsph 0 6
  len_le : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ T → D.len P s s' ≤ ENNReal.ofReal (s' - s)

/-- **Definition 11.12(b)** (`def:contract`): `(D,E)` is `M`-contracted with parameters `A_P, ℓ_0, ε_0`, for the profiles `f_i = T v_i`. As `c = 1 - 1/M` must be in `(0,1)`, this is possible for `M ≥ 2` only (if `𝒦(D,A_P)` is not empty).
The integrand in (11.10) is continuous on `[0,T]`. -/
def IsContracted (K : NoiseKernel d) (ξ : ℝ) (v : ℕ → TestNoise d) (AP ℓ₀ ε₀ : ℝ) (M : ℕ) (D E : ExtMetric (Space d)) : Prop :=
  ∀ (T : ℝ) (P : ℝ → Space d), InLevelClass D AP T P → ∃ i ≤ M,
    IsBinding ξ ((v i).T K) (1 - 1 / (M : ℝ)) (1 / (M : ℝ)) ε₀ D E ∧
    1 / 2 * ℓ₀ ≤ ∫ s in (0 : ℝ)..T, (1 - Real.exp (-ξ * (v i).T K (P s)))

/-- The constant `ℓ_0(Λ) ∈ (0,1)` after **Definition 11.12**: if `(η,D,E)` is `Λ`-certified, then `T ≥ ℓ_0(Λ)` for all `(T,P) ∈ 𝒦(D,A_P)`. It exists by Lemma 9.7(b) (`exists_crossConst` in `Proofs/S11CntAE.lean`). -/
def IsCrossConst (d : ℕ) (ξ q : ℝ) (L : ℕ) (ℓ₀ : ℝ) : Prop :=
  ℓ₀ ∈ Ioo (0 : ℝ) 1 ∧ ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D →
    IsLocallyRegular E → Certified ξ q L ⊤ η D E → ∀ (AP T : ℝ) (P : ℝ → Space d), InLevelClass D AP T P → ℓ₀ ≤ T

/-- The nearest point projection `π` to `C_r`, the truncation of the coordinates. -/
def cubeProj (r : ℝ) (x : Space d) : Space d := WithLp.toLp 2 fun i => max (-r) (min r (x i))

/-- `g ∈ 𝔹_a` (before Proposition 11.14), as a function on `ℝ^d`: `|g| ≤ a` and `|g(x) - g(y)| ≤ d a |x-y|_∞` on `C_17`, and `g(x) = g(πx)` for all `x`. -/
def IsCoarseFn (a : ℝ) (g : Space d → ℝ) : Prop :=
  (∀ x ∈ cbox (0 : Space d) 17, |g x| ≤ a) ∧
  (∀ x ∈ cbox (0 : Space d) 17, ∀ y ∈ cbox (0 : Space d) 17, ∀ r : ℝ, y ∈ cbox x r → |g x - g y| ≤ d * a * r) ∧
  ∀ x, g x = g (cubeProj 17 x)

/-- `Λ ≥ Λ(Λ_1,a)`, where `Λ(Λ_1,a) = Λ'(Λ_1,1,a)` is the number of **Lemma 9.6** (`lem:certstable`) for the constants `c = c' = 1` and `|g| ≤ a`: `Λ_1`-certified triples become `Λ`-certified by a weight `e^{ξg}` with `|g| ≤ a` on `𝐀`. By Lemma 9.6
all large `Λ` have this property (`exists_stableLevel` in `Proofs/S11CntAE.lean`), and it is the property which is used. -/
def IsStableLevel (d : ℕ) (ξ q : ℝ) (L₁ : ℕ) (a : ℝ) (L : ℕ) : Prop :=
  ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D → IsLocallyRegular E →
    ∀ g : Space d → ℝ, Continuous g → (∀ x ∈ annA, |g x| ≤ a) → Certified ξ q L₁ ⊤ η D E →
      Certified ξ q L ⊤ (fun l x => η l x + g x) (tiltMet ξ g D) (tiltMet ξ g E)

end NonposCharge
