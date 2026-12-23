import NonposCharge.Defs.S09Cert

/-!
# Definitions for Section 10, first part: noise laws, test functions, scale families and scale systems

| text | Lean |
|---|---|
| a noise `W` (one outcome) | `Noise d = (WhiteNoiseIndex d → ℝ)`, the values `W(v)`, `v ∈ L²` |
| law of `(W, X)`, `X` in a space `E`; convergence in law of `(W, X_n)` | `NoiseLaw d E` with its topology |
| the law of `(W, X)` for the noise of a setup | `S.lawWith X` |
| `v ∈ C_c^∞(ℝ^d × (0,∞))`; `Tv`, (10.1); `W + v` | `v : TestNoise d`; `v.T K`; `shiftNoise v.toL2 w` |
| `(W,D,E)` | a point of `Triple d` |
| `W\|_{u ≤ 1}`; `(W^{z,j}, D^{z,j}, E^{z,j})` | `lowNoise w`; `scaledTriple ξ κ κ' f z j` with `f = H_j` |
| `(𝔒, θ, κ, κ', (P_ω))` | `A : ScaleData d O`: `A.shift`, `A.kD`, `A.kE`, `A.law` |
| versions of the fields `H_{s,t}` under `P_ω` | `V : A.Field K ω`, a setup whose noise is the first coordinate |
| scale family, scale system, normalized (Definition 10.2) | `IsScaleFamily K ξ A`, `IsScaleSystem K ξ A Pi`, `IsNormalized A Pi` |
| `E ≤ c D` | `LeMul c p`, `p = (W,D,E)` |
| `C_*(ω)`, Definition 10.7 | `A.Cstar ω ∈ [0,∞]` |
| `𝐑`, `𝖴`, `𝖳_X` | `ringR`, `ringU`, `shellDist X` |
| sets of pairs `𝓑` in Lemma 10.10; the event `𝓢_δ(z,j)` in Proposition 10.11 | `annPair`; `NoSaving` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace NonposCharge

variable {d : ℕ}

/-! ### Laws of the noise together with another random element -/

/-- One outcome of the noise: the values `W(v)`, `v ∈ L²(ℝ × ℝ^d)`, with the product `σ`-algebra. The text uses the Polish space `𝒲` of Theorem 2.4; only the law of the noise and
measurable functions of it occur in the statements, and they are the same for both descriptions. -/
abbrev Noise (d : ℕ) := WhiteNoiseIndex d → ℝ

/-- A measure on the space of pairs `(W, X)`. This is a type of its own because it has a topology (see below); Mathlib's topology on `ProbabilityMeasure` would need a topology on the noises. -/
@[ext] structure NoiseLaw (d : ℕ) (E : Type*) [MeasurableSpace E] where
  toMeasure : Measure (Noise d × E)

/-- Convergence in law of `(W, X_n)` to `(W, X)` "with the same `W`": convergence of `E[Φ(W(v₁),…,W(v_m),X_n)]` for all `v₁,…,v_m ∈ L²` and all bounded continuous `Φ`. If `W` has the same law for all `n`,
this is weak convergence on `𝒲 × E`, for every Polish topology of `𝒲` with the same Borel sets. A limit of laws of white noises with other random elements is a probability measure whose first
marginal is the law of white noise: this holds because `Φ = 1` and `Φ = Φ(W(v))` are allowed. -/
instance {E : Type*} [TopologicalSpace E] [MeasurableSpace E] : TopologicalSpace (NoiseLaw d E) :=
  ⨅ (m : ℕ) (v : Fin m → WhiteNoiseIndex d) (Φ : (Fin m → ℝ) × E →ᵇ ℝ),
    TopologicalSpace.induced (fun μ => ∫ p, Φ (fun i => p.1 (v i), p.2) ∂μ.toMeasure) inferInstance

/-- The Borel sets of the space of laws. -/
instance {E : Type*} [TopologicalSpace E] [MeasurableSpace E] : MeasurableSpace (NoiseLaw d E) := borel _

instance {E : Type*} [TopologicalSpace E] [MeasurableSpace E] : BorelSpace (NoiseLaw d E) := ⟨rfl⟩

theorem noiseLaw_tendsto_iff {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] {l : Filter ι} {μ : ι → NoiseLaw d E}
    {ν : NoiseLaw d E} : Tendsto μ l (𝓝 ν) ↔ ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d) (Φ : (Fin m → ℝ) × E →ᵇ ℝ),
      Tendsto (fun n => ∫ p, Φ (fun i => p.1 (v i), p.2) ∂(μ n).toMeasure) l
        (𝓝 (∫ p, Φ (fun i => p.1 (v i), p.2) ∂ν.toMeasure)) := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- The law of `(W, X)`, where `W` is the noise of the setup and `X` is a random element on the same probability space. `X` is (almost everywhere) measurable in all statements; the
default value `0` of `Measure.map` cannot be a law or a limit of laws of pairs, since its total mass is `0`. -/
def Setup.lawWith [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {E : Type*} [MeasurableSpace E] (X : Ω → E) : NoiseLaw d E := ⟨P.map fun ω => (fun v => S.W v ω, X ω)⟩

/-! ### Smooth shifts of the noise -/

/-- `v ∈ C_c^∞(ℝ^d × (0,∞))`, with the scale as first coordinate: a smooth function on `ℝ × ℝ^d` whose support is compact and contained in `{u > 0}`. -/
structure TestNoise (d : ℕ) where
  toFun : ℝ × Space d → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  compact : HasCompactSupport toFun
  support : tsupport toFun ⊆ Ioi 0 ×ˢ univ

/-- `v` as an element of `L²`. -/
def TestNoise.toL2 (v : TestNoise d) : WhiteNoiseIndex d :=
  (v.smooth.continuous.memLp_of_hasCompactSupport v.compact).toLp v.toFun

/-- `Tv(x) = ∫_0^1 ∫ u^{-(d+1)/2} K((x-y)/u) v(y,u) dy du`, (10.1). The integrand is continuous with compact support for fixed `x`, up to the indicator of `0 < u < 1`. -/
def TestNoise.T (v : TestNoise d) (K : NoiseKernel d) (x : Space d) : ℝ :=
  ∫ p, HigherDimLFPP.bandKernel K.1 0 1 x p * v.toFun p

/-- `W + v`: the value at `w` is `W(w) + ⟨v,w⟩`. -/
def shiftNoise (v : WhiteNoiseIndex d) (w : Noise d) : Noise d := fun u => w u + ⟪v, u⟫

/-- The density `exp(W(v) - ½‖v‖²)`. -/
def cmDensity (v : WhiteNoiseIndex d) (w : Noise d) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (w v - ‖v‖ ^ 2 / 2))

/-! ### Triples and rescaled triples -/

/-- The space of the triples `(W,D,E)`; the metrics carry the `σ`-algebra of Convention 9.4. -/
abbrev Triple (d : ℕ) := Noise d × ExtMetric (Space d) × ExtMetric (Space d)

/-- The noise at the scales `0 < u ≤ 1`, given by the values `W(v)` for `v` with support in `(0,1] × ℝ^d`. -/
abbrev LowNoise (d : ℕ) := supportedNoiseVectors (d := d) (Ioc (0 : ℝ) 1 ×ˢ univ) → ℝ

/-- `W|_{u ≤ 1}`. -/
def lowNoise (w : Noise d) : LowNoise d := fun v => w v

/-- `W^{z,j}`, the image of `W|_{u ≤ 2^{-j}}` under `(y,u) ↦ (2^j(y-z), 2^j u)`: `W^{z,j}(v) = W(v°)`, with `v°(y,u) = 2^{j(d+1)/2} v(2^j(y-z),2^j u)`. By Lemma 2.18 the field `H_{0,ℓ}` computed
from it is `x ↦ H_{j,j+ℓ}(z + 2^{-j}x)`. -/
def zoomNoise (z : Space d) (j : ℕ) (w : Noise d) : LowNoise d :=
  fun v => w (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v)

/-- `D^{z,j}(x,y) = 2^j κ_j^{-1} (e^{-ξH_j} · D)(z + 2^{-j}x, z + 2^{-j}y)`, (S3) of **Definition 10.2** (`def:system`), with `c = κ_j` and `f = H_j`. -/
def zoomMet (ξ : ℝ) (c : PosReal) (f : Space d → ℝ) (z : Space d) (j : ℕ) (D : ExtMetric (Space d)) : ExtMetric (Space d) :=
  affMet (twoPow (j : ℝ) * c⁻¹) (twoPow (-(j : ℝ))) z (weylMet D fun x => Real.exp (-ξ * f x))

/-! ### Scale families -/

/-- The data of a scale family, **Definition 10.2** (`def:system`): the set `𝔒 = O`, the map `θ`, the functions `κ_j`, `κ'_j` and the laws `P_ω` of `(W,D,E)`. -/
structure ScaleData (d : ℕ) (O : Type*) where
  /-- `θ` -/
  shift : O → O
  /-- `κ_j(ω)` -/
  kD : ℕ → O → PosReal
  /-- `κ'_j(ω)` -/
  kE : ℕ → O → PosReal
  /-- `P_ω` -/
  law : O → Measure (Triple d)

/-- Versions of the fields for the noise `W` under `P_ω`. They exist by `Setup.exists_setup`, and two of them agree almost surely; statements are made for all of them. -/
def ScaleData.Field [NeZero d] {O : Type*} (A : ScaleData d O) (K : NoiseKernel d) (ω : O) :=
  {S : Setup K (A.law ω) // S.W = fun v p => p.1 v}

/-- `E ≤ c D`: `E(x,y) ≤ c D(x,y)` for all `x, y ∈ ℝ^d`, for `c ≥ 0`. (`0 · ∞ = 0` occurs for `c ≤ 0` only, and then the condition fails for every metric `E`.) -/
def LeMul (c : ℝ) (p : Triple d) : Prop := ∀ x y : Space d, p.2.2 (x, y) ≤ ENNReal.ofReal c * p.2.1 (x, y)

/-- A point `z ∈ 2^{-k}ℤ^d` for some `k`. -/
def IsDyadic (z : Space d) : Prop := ∃ (k : ℕ) (n : Zd d), z = latPt ((2 : ℝ) ^ (-(k : ℝ))) n

variable [NeZero d]

/-- **Definition 10.2** (`def:system`), scale family: (S1)-(S6). The constants in (S1), (S5) and (S6) are chosen before `ω`. `W` is `p.1`, `D` is `p.2.1`, `E` is `p.2.2`. The versions `V` of the fields are
arbitrary. The noise at `u ≤ 0`, which does not exist in the text, is left out of the regions in (S3) and (S4). In (S6) the constant `C_♯` is chosen before `K'` (called `K` in the text). -/
structure IsScaleFamily {O : Type*} (K : NoiseKernel d) (ξ : ℝ) (A : ScaleData d O) : Prop where
  /-- under `P_ω` the first component is white noise; in particular `P_ω` is a probability measure -/
  noise : ∀ ω, IsWhiteNoise (A.law ω) fun v p => p.1 v
  /-- the metrics are locally regular almost surely -/
  regular : ∀ ω, ∀ᵐ p ∂A.law ω, IsLocallyRegular p.2.1 ∧ IsLocallyRegular p.2.2
  /-- (S1) -/
  cocycle : ∀ k : ℕ → O → PosReal, k = A.kD ∨ k = A.kE →
    (∀ ω, k 0 ω = 1) ∧ (∀ (i j : ℕ) (ω : O), k (i + j) ω = k i ω * k j (A.shift^[i] ω)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (ω : O),
      C⁻¹ * (2 : ℝ) ^ ((chi K ξ - δ) * j) ≤ k j ω ∧ (k j ω : ℝ) ≤ C * (2 : ℝ) ^ ((chi K ξ + δ) * j)
  /-- (S2) -/
  cameronMartin : ∀ (ω : O) (v : TestNoise d),
    (A.law ω).map (fun p => (shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x),
      weylMet p.2.2 fun x => Real.exp (ξ * v.T K x))) = (A.law ω).withDensity fun p => cmDensity v.toL2 p.1
  /-- (S3) -/
  scaling : ∀ (ω : O) (V : A.Field K ω) (j : ℕ) (z : Space d), IsDyadic z →
    let X : Triple d → LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) := fun p =>
      (zoomNoise z j p.1, zoomMet ξ (A.kD j ω) (fun x => V.1.H 0 j x p) z j p.2.1,
        zoomMet ξ (A.kE j ω) (fun x => V.1.H 0 j x p) z j p.2.2)
    IndepFun X (fullNoiseRestriction V.1.W (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) (A.law ω) ∧
      (A.law ω).map X = (A.law (A.shift^[j] ω)).map fun p => (lowNoise p.1, p.2)
  /-- (S4) -/
  local_indep : ∀ (ω : O) (V : A.Field K ω) (R : ℝ), IsKernelRadius K R → ∀ (m : ℕ) (U : Fin m → Set (Space d)) (j : Fin m → ℕ),
    (∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i)) →
    Pairwise (fun i i' => Disjoint (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))))
      (noiseBox (U i') (R * (2 : ℝ) ^ (-(j i' : ℝ))) 0 ((2 : ℝ) ^ (-(j i' : ℝ))))) →
    iIndep (fun o : Option (Fin m) => o.elim
      (noiseBlockSigma (A.law ω) V.1.W ((Ioi (0 : ℝ) ×ˢ univ) \
        ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))))
      fun i => noiseBlockSigma (A.law ω) V.1.W (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))) ⊔
        ⨆ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U i),
          MeasurableSpace.comap (fun p => (weylMet p.2.1 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) inferInstance ⊔
          MeasurableSpace.comap (fun p => (weylMet p.2.2 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) inferInstance)
      (A.law ω)
  /-- (S5) -/
  certified : ∀ p₀ : ℝ, 0 < p₀ → ∃ L : ℕ, ∀ (ω : O) (V : A.Field K ω) (b : ℕ),
    A.law ω {p | ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ 0 b} ≤ ENNReal.ofReal p₀
  /-- (S6) -/
  bounds : ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ (ω : O) (V : A.Field K ω) (b J : ℕ), 1 ≤ J →
    A.law ω {p | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (V.1.levels p) 0 b) l ∧
      ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤
            labelMet ξ (A.kD · ω) (V.1.levels p) p.2.1 0 b (x, y) ∧
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤
            labelMet ξ (A.kE · ω) (V.1.levels p) p.2.2 0 b (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J)))

/-- **Definition 10.2** (`def:system`), scale system: a scale family with a `θ`-invariant probability measure `Π`; `𝔒` is a standard Borel space, that is, isomorphic to a Borel subset of a compact
metrizable space, and all data are Borel functions of `ω`. -/
structure IsScaleSystem {O : Type*} [MeasurableSpace O] (K : NoiseKernel d) (ξ : ℝ) (A : ScaleData d O) (Pi : Measure O) :
    Prop extends IsScaleFamily K ξ A where
  borel : StandardBorelSpace O
  measurable_kD : ∀ j, Measurable (A.kD j)
  measurable_kE : ∀ j, Measurable (A.kE j)
  measurable_law : Measurable A.law
  probability : IsProbabilityMeasure Pi
  invariant : MeasurePreserving A.shift Pi Pi

omit [NeZero d] in
/-- **Definition 10.2** (`def:system`), normalized: for `Π`-almost every `ω`, `κ'_j = κ_j` for all `j`, `P_ω[E ≤ D] = 1` and `P_ω[E ≤ cD] < 1` for every `c < 1`. -/
def IsNormalized {O : Type*} [MeasurableSpace O] (A : ScaleData d O) (Pi : Measure O) : Prop :=
  ∀ᵐ ω ∂Pi, (∀ j, A.kE j ω = A.kD j ω) ∧ (∀ᵐ p ∂A.law ω, LeMul 1 p) ∧ ∀ c : ℝ, c < 1 → ¬ ∀ᵐ p ∂A.law ω, LeMul c p

omit [NeZero d] in
/-- **Definition 10.7** (`def:optimal`): `C_*(ω) = inf {c ∈ ℚ ∩ (0,∞) : P_ω[E ≤ cD] = 1} ∈ [0,∞]`, with `inf ∅ = ∞`. -/
def ScaleData.Cstar {O : Type*} (A : ScaleData d O) (ω : O) : ℝ≥0∞ :=
  ⨅ (c : ℚ) (_ : 0 < c) (_ : ∀ᵐ p ∂A.law ω, LeMul c p), ENNReal.ofReal c

omit [NeZero d] in
/-- The scale data in **Lemma 10.8** (`lem:normalize`): `𝔒` is replaced by a subset `O'` with `θ(O') ⊂ O'`, `E` by `C_*(ω)^{-1} E` and `κ'` by `κ`. It is used if `0 < C_*(ω) < ∞` on `O'`; then `toReal` and `toPos` have
no effect on the value. -/
def ScaleData.normalize {O : Type*} (A : ScaleData d O) (O' : Set O) (h : MapsTo A.shift O' O') : ScaleData d O' where
  shift := h.restrict
  kD j ω := A.kD j ω
  kE j ω := A.kD j ω
  law ω := (A.law ω).map fun p => (p.1, p.2.1, smulMet (toPos (A.Cstar ω).toReal)⁻¹ p.2.2)

omit [NeZero d]

/-- `𝐑 = C_8 \ C°_4`. -/
def ringR : Set (Space d) := cbox 0 8 \ obox 0 4

/-- `𝖴 = C_9 \ C°_3`. -/
def ringU : Set (Space d) := cbox 0 9 \ obox 0 3

/-- `𝖳_X = X(∂C_1, ∂C_2; C_2 \ C°_1)`, Proposition 10.5(b). -/
def shellDist (X : ExtMetric (Space d)) : ℝ≥0∞ := intSetDist X (cbox 0 2 \ obox 0 1) (lsph 0 1) (lsph 0 2)

/-- The internal metrics `D(·,·;F)`, `E(·,·;F)` of a pair of metrics for the polycubes `F ⊂ 𝐀`. In Lemma 10.10 a set `𝓑` of pairs "such that membership depends only on these internal metrics" is
`{(D,E) : annPair D E ∈ T}` for a set `T` of families. -/
def annPair (D E : ExtMetric (Space d)) (F : {F : Polycube d // (F : Set (Space d)) ⊆ annA}) :
    LSCOn F.1.1 × LSCOn F.1.1 := (D.fam F.1, E.fam F.1)

/-- Universally measurable sets (Convention 9.4): measurable for the completion of every finite measure. -/
def IsUniversallyMeasurable {α : Type*} [MeasurableSpace α] (T : Set α) : Prop :=
  ∀ (μ : Measure α) [IsFiniteMeasure μ], NullMeasurableSet T μ

/-- The event `𝓢_δ` of **Proposition 10.11** (`prop:saving`) for one pair `(D,E) = (D̂^{z,j}, Ê^{z,j})`, with `ϱ = R_j` and `A = A_Q`: there is a `D`-path `Q` in `𝐑` which joins `∂C_4` to `∂C_8` with
`len_D(Q) ≤ A`, such that `ϱ E(p,p';𝖴) > c₀ len_D(Q_{pp'}) - δ` for all subpaths. The inequality is written without subtraction in `[0,∞]`; `len_D(Q_{pp'})` is finite. -/
def NoSaving (A ϱ c₀ δ : ℝ) (D E : ExtMetric (Space d)) : Prop :=
  ∃ (Q : ℝ → Space d) (a b : ℝ), D.IsCurve Q a b ∧ MapsTo Q (Icc a b) ringR ∧ Q a ∈ lsph 0 4 ∧ Q b ∈ lsph 0 8 ∧
    D.len Q a b ≤ ENNReal.ofReal A ∧ ∀ s s' : ℝ, a ≤ s → s ≤ s' → s' ≤ b →
      ENNReal.ofReal c₀ * D.len Q s s' < ENNReal.ofReal ϱ * intDist E ringU (Q s) (Q s') + ENNReal.ofReal δ

end NonposCharge
