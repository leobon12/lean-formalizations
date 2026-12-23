import NonposCharge.Defs.Axioms
import NonposCharge.Defs.S12b
import PositiveQMetric.S01.MollifierSmooth
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Definitions for Section 13: the projection of `h_t`, the good sequence, the map `η ↦ D_η`

| text | Lean |
|---|---|
| `K̂(ζ) = ∫ K(y) e^{-iy·ζ} dy`, `K` radial | `cosHat K.1 ζ`; `K̂(v) = cosHat K.1 (v e₁)` |
| `κ_K`; `Ψ̂(ζ)` | `kapK K`; `residHat K ‖ζ‖` |
| `Ψ` of Lemma 13.1(a) | `Ψ : ResidKernel K` |
| `Ψ_t(x) = 2^{td} Ψ(2^t x)` | `Ψ.dil t x` |
| `Ψ_t * h` | `Y t` for any `Y` with `IsResidField S Ψ Y` |
| `η*_t = h_t - Ψ_t * h` | `S.ht t ω - Y t ω` |
| the constant `C_3` | any `C₃` with `IsTailGap K C₃` |
| `𝔇`, the polynomials with rational coefficients | `polyFun g`, `g : MvPolynomial (Fin d) ℚ` |
| `(t_n)`, (13.2) (`eq:tn`) | any `t` with `IsGoodSeq K ξ Dinf C₃ t`; the index starts with `0` |
| `d_n^F = c_n D_{u_n}(·,·;F)`; `(M_*^F)_F`; `D^♯` | `seqFam ξ c u n`; `lowerLim (seqFam ξ c u)`; `dSharp (lowerLim (seqFam ξ c u))` |
| `Φ₀`, `(e_n)` of Proposition 13.4 | any `Φ₀, e` with `IsLimitData K ξ Dinf t Φ₀ e` |
| `ϑ₀` | any `θ : Test d` with `IsCutoff θ` |
| `ψ_n`, `S_n η` | `Ψ.cut θ t`, `smoothC (Ψ.cut θ t) η` with `t = t_n` |
| `t_n, a_{t_n}^{-1}, e_n, Ψ, ϑ₀` together; `(d_n^F[η])_F`; `η ↦ D_η` | `A : EtaData K`; `A.fam ξ η n`; `A.map ξ` |
| the map of Theorem 13.8, as it is used in Section 14 | any `D` with `IsLimitMetric K ξ D` |

As in the main theorem the probability spaces are in `Type`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge

variable {d : ℕ}

/-! ### The kernel `Ψ` -/

/-- `∫ f(y) cos(y·ζ) dy`. For a radial integrable `f` this is the Fourier transform `∫ f(y) e^{-iy·ζ} dy` of the text, which is real. (Mathlib's Fourier transform has another normalization.) -/
def cosHat (f : Space d → ℝ) (ζ : Space d) : ℝ := ∫ y, f y * Real.cos ⟪y, ζ⟫

section Kernel

variable [NeZero d]

/-- `κ_K = ∫_0^∞ v^{d-1} K̂(v)² dv`. The text says that it is in `(0,∞)`; `ResidKernel.kapK_ne_zero` in `Checks/S13.lean`. -/
def kapK (K : NoiseKernel d) : ℝ := ∫ v in Ioi (0 : ℝ), v ^ (d - 1) * cosHat K.1 (v • e₁ d) ^ 2

/-- `Ψ̂(ζ) = κ_K^{-1} ∫_{|ζ|}^∞ v^{d-1} K̂(v)² dv`, as a function of `r = |ζ|`. -/
def residHat (K : NoiseKernel d) (r : ℝ) : ℝ := (kapK K)⁻¹ * ∫ v in Ioi r, v ^ (d - 1) * cosHat K.1 (v • e₁ d) ^ 2

/-- A function `Ψ` with the properties in **Lemma 13.1(a)** (`lem:residual`): real, radial, smooth, `∫ Ψ = 1`, `|∂^α Ψ(x)| ≤ C_α (1+|x|)^{-d-1}` for all `α`, with Fourier transform `Ψ̂`. There is only one such function; that
there is one is Lemma 13.1(a). -/
structure ResidKernel (K : NoiseKernel d) where
  toFun : Space d → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  radial : ∀ x y, ‖x‖ = ‖y‖ → toFun x = toFun y
  decay : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n toFun x‖ ≤ C * (1 + ‖x‖) ^ (-((d : ℝ) + 1))
  integral_eq_one : ∫ x, toFun x = 1
  fourier : ∀ ζ, cosHat toFun ζ = residHat K ‖ζ‖

namespace ResidKernel

variable {K : NoiseKernel d} (Ψ : ResidKernel K)

/-- `Ψ_t(x) = 2^{td} Ψ(2^t x)`. -/
def dil (t : ℝ) (x : Space d) : ℝ := (2 : ℝ) ^ (t * d) * Ψ.toFun ((2 : ℝ) ^ t • x)

omit [NeZero d] in
theorem contDiff_dil (t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ.dil t) :=
  contDiff_const.mul (Ψ.smooth.comp (contDiff_const_smul _))

/-- The test function `y ↦ χ(2^{-N}y) Ψ_t(x-y)`. It is used for `χ ∈ C_c^∞` with `χ = 1` near `0` and `N → ∞`, to define `Ψ_t * h`. -/
def cutTest (t : ℝ) (χ : Test d) (N : ℕ) (x : Space d) : Test d where
  toFun y := χ ((2 : ℝ) ^ (-(N : ℝ)) • y) * Ψ.dil t (x - y)
  contDiff' := (χ.contDiff.comp (contDiff_const_smul _)).mul ((Ψ.contDiff_dil t).comp (contDiff_const.sub contDiff_id))
  hasCompactSupport' := (χ.hasCompactSupport.comp_smul (Real.rpow_pos_of_pos (by norm_num) _).ne').mul_right
  tsupport_subset' := subset_univ _

/-- `ψ(x) = ϑ₀(x/r) Ψ_t(x)` with `r = 2^{-t/2}`, Section 13.2; `ψ_n` is the case `t = t_n`. -/
def cut (θ : Test d) (t : ℝ) : Test d where
  toFun x := θ ((2 : ℝ) ^ (t / 2) • x) * Ψ.dil t x
  contDiff' := (θ.contDiff.comp (contDiff_const_smul _)).mul (Ψ.contDiff_dil t)
  hasCompactSupport' := (θ.hasCompactSupport.comp_smul (Real.rpow_pos_of_pos (by norm_num) _).ne').mul_right
  tsupport_subset' := subset_univ _

end ResidKernel

/-- `Y t = Ψ_t * h` for all `t ≥ 0`: a random continuous function which is, for every cutoff `χ` as above, almost surely and for all `x` simultaneously the limit of `h(χ(2^{-N}·)Ψ_t(x-·))` as `N → ∞`. This determines `Y t` up to a null
set. The text writes the same limit with a partition of unity. `Ψ_t` has no compact support, so for a general distribution the convolution is not defined. -/
structure IsResidField {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (Ψ : ResidKernel K) (Y : ℝ≥0 → Ω → C(Space d, ℝ)) : Prop where
  measurable : ∀ t, Measurable (Y t)
  ae_lim : ∀ (t : ℝ≥0) (χ : Test d), (∀ᶠ y in 𝓝 (0 : Space d), χ y = 1) → ∀ᵐ ω ∂P, ∀ x : Space d,
    Tendsto (fun N : ℕ => S.h ω (Ψ.cutTest t χ N x)) atTop (𝓝 (Y t ω x))

/-- `C_3` is a constant as in **Lemma 13.1(c)** (`lem:residual`): if `t_{n+1} ≥ t_n + C_3` for all `n`, then the `σ`-algebra `⋂_m σ(η*_{t_n} : n ≥ m)` is trivial. -/
def IsTailGap (K : NoiseKernel d) (C₃ : ℝ≥0) : Prop :=
  ∀ (Ψ : ResidKernel K) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Y : ℝ≥0 → Ω → C(Space d, ℝ)),
    IsResidField S Ψ Y → ∀ t : ℕ → ℝ≥0, (∀ n, t n + C₃ ≤ t (n + 1)) → ∀ A : Set Ω,
      MeasurableSet[⨅ m : ℕ, ⨆ (n : ℕ) (_ : m ≤ n), MeasurableSpace.comap (fun ω => S.ht (t n) ω - Y (t n) ω) inferInstance] A →
        P A = 0 ∨ P A = 1

end Kernel

/-! ### The sequence `t_n` and the data of Proposition 13.4 -/

/-- The function on `ℝ^d` of a polynomial with rational coefficients; these functions are the set `𝔇`. -/
def polyFun (g : MvPolynomial (Fin d) ℚ) (x : Space d) : ℝ := MvPolynomial.aeval (fun i => x i) g

/-- `ρ(((e^{ξg}·D_n)^F)_F, 𝒦(e^{ξg}·D)) → 0` for all `g ∈ 𝔇`, as in (13.2). `𝒦(·)` is compact and not empty and `ρ` is a metric for the topology of `∏_F LSC(F)`, so this is convergence to the filter of neighborhoods of the set `𝒦(·)`; no
metric `ρ` has to be chosen. -/
def TendstoSandwich (ξ : ℝ) (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d)) : Prop :=
  ∀ g : MvPolynomial (Fin d) ℚ, Tendsto (fun n => (weylMet (Dn n) fun x => Real.exp (ξ * polyFun g x)).fam) atTop
    (𝓝ˢ (sandwichSet (weylMet D fun x => Real.exp (ξ * polyFun g x))))

/-- The sequence fixed in Section 13.1: `t_1 ≥ 1`, `t_{n+1} ≥ t_n + C_3 + 1`, and almost surely (13.2). The first member has the index `0`, so `t n ≥ n + 1`. The sequence is deterministic and (13.2) depends only on the law of the noise, so
the condition is stated for all setups. -/
structure IsGoodSeq [NeZero d] (K : NoiseKernel d) (ξ : ℝ) (Dinf : Noise d → ExtMetric (Space d)) (C₃ : ℝ≥0) (t : ℕ → ℝ≥0) :
    Prop where
  one_le : 1 ≤ t 0
  gap : ∀ n, t n + C₃ + 1 ≤ t (n + 1)
  ae_tendsto : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    ∀ᵐ ω ∂P, TendstoSandwich ξ (fun n => S.dTilde ξ (t n) ω) (S.metD ξ Dinf ω)

/-- The conclusion of **Proposition 13.4** (`prop:hmeas`) for a function `Φ₀` of distributions and a deterministic sequence `(e_n)` of smooth functions: `Φ₀` is Borel, with values in `LSC`; `𝖣 = Φ₀(h)` almost surely; and (13.2) holds with
`a_{t_n}^{-1} D_{Ψ_{t_n}*h+e_n}` in place of `d̃_{t_n}`. `Φ₀` and `(e_n)` do not depend on the setup. -/
structure IsLimitData [NeZero d] (K : NoiseKernel d) (ξ : ℝ) (Dinf : Noise d → ExtMetric (Space d)) (t : ℕ → ℝ≥0)
    (Φ₀ : Distribution d → LSC d) (e : ℕ → C(Space d, ℝ)) : Prop where
  measurable : @Measurable _ _ _ (borel (LSC d)) Φ₀
  smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e n)
  ae_eq : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    ∀ᵐ ω ∂P, ∀ p, S.metD ξ Dinf ω p = Φ₀ (S.h ω) p
  ae_tendsto : ∀ (Ψ : ResidKernel K) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (Y : ℝ≥0 → Ω → C(Space d, ℝ)), IsResidField S Ψ Y → ∀ᵐ ω ∂P,
      TendstoSandwich ξ (fun n => smulMet (toPos (S.a ξ (t n)))⁻¹ (pathMet ξ (Y (t n) ω + e n))) (S.metD ξ Dinf ω)

/-! ### The lower limit of a sequence of path metrics -/

/-- **Definition 13.2** (`def:sharp`): `(d_n^F)_F`, `d_n^F = c_n D_{u_n}(·,·;F)`. -/
def seqFam (ξ : ℝ) (c : ℕ → PosReal) (u : ℕ → C(Space d, ℝ)) (n : ℕ) : FamLSC d := (smulMet (c n) (pathMet ξ (u n))).fam

/-- **Definition 13.2** (`def:sharp`): `D^♯(x,y) = lim_{r ↓ 0} inf_F inf {M^F(x',y') : x', y' ∈ F, |x'-x|_∞, |y'-y|_∞ < r}`, for a family `M = (M^F)_F`; the text has `M = (M_*^F)_F`. The expression increases as `r` decreases, so the
limit is the supremum over `r > 0`. By `dSharp_isGreatest` in `Checks/S13.lean` it is the largest lsc function below `inf_F M^F` (`famInf M`). -/
def dSharp (M : FamLSC d) : LSC d :=
  ⟨fun p => ⨆ (r : ℝ) (_ : 0 < r), ⨅ F : Polycube d, nearInf (F : Set (Space d)) (M F) p r, by
    intro p c hc
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 hc
    obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
    have hmem : ∀ x : Space d, x ∈ obox x (r / 2) := fun x i => by simpa using half_pos hr0
    filter_upwards [continuous_fst.continuousAt.eventually_mem ((HigherDimLFPP.DGZ.isOpen_obox p.1 (r / 2)).mem_nhds (hmem _)),
      continuous_snd.continuousAt.eventually_mem ((HigherDimLFPP.DGZ.isOpen_obox p.2 (r / 2)).mem_nhds (hmem _))] with q hq1 hq2
    exact hr.trans_le (le_trans (iInf_mono fun F => nearInf_le_nearInf _ (obox_half_subset hq1) (obox_half_subset hq2))
      (le_iSup₂_of_le (r / 2) (half_pos hr0) le_rfl))⟩

/-! ### Local smoothing and the map `η ↦ D_η` -/

/-- The conditions on `ϑ₀` in Section 13.2: radial, values in `[0,1]`, `1` on `B(0,1/2)`, `0` outside `B(0,1)`. -/
structure IsCutoff (θ : Test d) : Prop where
  radial : ∀ x y, ‖x‖ = ‖y‖ → θ x = θ y
  mem_Icc : ∀ x, θ x ∈ Icc (0 : ℝ) 1
  one : ∀ x, ‖x‖ ≤ 1 / 2 → θ x = 1
  zero : ∀ x, 1 < ‖x‖ → θ x = 0

/-- `z ↦ ψ(-z)`. -/
def reflTest (ψ : Test d) : Test d where
  toFun z := ψ (-z)
  contDiff' := ψ.contDiff.comp contDiff_neg
  hasCompactSupport' := ψ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  tsupport_subset' := subset_univ _

/-- `ψ * η`, that is `x ↦ η(ψ(x-·))`, for a test function `ψ` and a distribution `η` on `ℝ^d` (`transTest_reflTest` in `Checks/S13.lean`: the test function below is `y ↦ ψ(x-y)`). It is a smooth function
(`contDiff_smoothC`). -/
def smoothC (ψ : Test d) (η : Distribution d) : C(Space d, ℝ) :=
  ⟨fun x => η (transTest (reflTest ψ) x), η.continuous.comp (continuous_transTest _)⟩

/-- The Euclidean metric as an lsc extended metric. -/
def euclidLSC : LSCMetric (Space d) :=
  ⟨fun p => edist p.1 p.2, ⟨fun _ => edist_self _, fun _ _ h => edist_eq_zero.1 h, fun _ _ => edist_comm _ _, fun _ _ _ => edist_triangle _ _ _⟩,
    continuous_edist.lowerSemicontinuous⟩

variable [NeZero d]

/-- The data which enter the definition of `η ↦ D_η`: `t_n`, `c_n = a_{t_n}^{-1}`, `e_n`, `Ψ`, `ϑ₀`. The conditions on them are `EtaData.Good`. -/
structure EtaData (K : NoiseKernel d) where
  t : ℕ → ℝ≥0
  c : ℕ → PosReal
  e : ℕ → C(Space d, ℝ)
  Ψ : ResidKernel K
  θ : Test d

namespace EtaData

variable {K : NoiseKernel d} (A : EtaData K)

/-- `(d_n^F[η])_F`, `d_n^F[η] = a_{t_n}^{-1} D_{S_nη+e_n}(·,·;F)`, **Definition 13.6** (`def:Deta`). -/
def fam (ξ : ℝ) (η : Distribution d) : ℕ → FamLSC d := seqFam ξ A.c fun n => smoothC (A.Ψ.cut A.θ (A.t n)) η + A.e n

open Classical in
/-- **Definition 13.6** (`def:Deta`): `D_η = D^♯_η` if this is an lsc extended metric, and otherwise `D_η` is the Euclidean metric. This case distinction is part of the text. -/
def map (ξ : ℝ) (η : Distribution d) : LSCMetric (Space d) :=
  if h : SupercriticalLQGUniqueness.IsExtMetric (dSharp (lowerLim (A.fam ξ η)) : Space d × Space d → ℝ≥0∞) then
    ⟨dSharp (lowerLim (A.fam ξ η)), h, (dSharp (lowerLim (A.fam ξ η))).2⟩ else euclidLSC

/-- The choices of Section 13: `(t_n)` is the fixed sequence, `c_n = a_{t_n}^{-1}`, `(e_n)` is a sequence as in Proposition 13.4 with a function `Φ₀`, and `ϑ₀` is a cutoff. -/
structure Good (ξ : ℝ) (Dinf : Noise d → ExtMetric (Space d)) (C₃ : ℝ≥0) (Φ₀ : Distribution d → LSC d) : Prop where
  seq : IsGoodSeq K ξ Dinf C₃ A.t
  norm : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ), (A.c n : ℝ) = (S.a ξ (A.t n))⁻¹
  data : IsLimitData K ξ Dinf A.t Φ₀ A.e
  cutoff : IsCutoff A.θ

end EtaData

/-- `D` is a strong exponential metric with parameters `(ξ,q)`, `q = q(ξ)`, and `a_t^{-1}D_{h_t} → D_h` in probability in `LSC`. This is what Section 14 uses of "the strong exponential metric of Theorem 13.8" (`thm:exist`). -/
def IsLimitMetric (K : NoiseKernel d) (ξ : ℝ) (D : Distribution d → LSCMetric (Space d)) : Prop :=
  IsStrongExpMetric ξ (charge K ξ) D ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop (fun ω => (D (S.h ω)).toEpigraph)

end NonposCharge
