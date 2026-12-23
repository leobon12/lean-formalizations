import NonposCharge.Defs.S10

/-!
# Definitions for Section 10, second part: local limits and the canonical scale family

| text | Lean |
|---|---|
| `(d_t^F)_F`, `d_t^F = a_t^{-1} D_{H_t}(·,·;F)` | `(S.dMet ξ t ω).fam` |
| `inf_F M^F(x,y)` over the polycubes containing `x, y` | `famInf M (x,y)`; as an extended metric `famMet M` |
| (10.2) for `D` and `(M^F)_F` | `IsOuterLimit D M` |
| elements of `𝔛` | `Env d`, with `κ_j = e.1 j`, `κ'_j = e.2.1 j`, `𝐏_j = e.2.2 j` |
| `ω^{t,s}`, (10.3) | `S.env ξ t s` |
| `θ` on `𝔛` | `envShift` |
| `𝔒_*` | `S.limitSet ξ` |
| the canonical scale family | `S.canon ξ : ScaleData d (S.limitSet ξ)` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- `inf_F M^F(x,y)`, the infimum over all polycubes which contain `x` and `y`, Theorem 10.1. -/
def famInf (M : FamLSC d) (p : Space d × Space d) : ℝ≥0∞ :=
  ⨅ (F : Polycube d) (h₁ : p.1 ∈ F.1) (h₂ : p.2 ∈ F.1), M F (⟨p.1, h₁⟩, ⟨p.2, h₂⟩)

open Classical in
/-- `D = inf_F M^F` as an extended metric. If `famInf M` is not an extended metric the value is a default metric (the Euclidean one). Theorem 10.1(a) says that this case has probability zero for the local
limits, the only case of the text; the statement `local_limits` contains this assertion for `famInf` itself. -/
def famMet (M : FamLSC d) : ExtMetric (Space d) :=
  if h : SupercriticalLQGUniqueness.IsExtMetric (famInf M) then ⟨famInf M, h⟩ else pathMet 1 0

theorem famMet_apply {M : FamLSC d} (h : SupercriticalLQGUniqueness.IsExtMetric (famInf M)) (p : Space d × Space d) :
    famMet M p = famInf M p := by
  rw [famMet, dite_eq_left h]

/-- (10.2): `D(x,y;F) = sup_{F' ⋑ F} M^{F'}(x,y)` for all polycubes `F` and `x, y ∈ F`. -/
def IsOuterLimit (D : ExtMetric (Space d)) (M : FamLSC d) : Prop :=
  ∀ (F : Polycube d) (p : F.1 × F.1), intDist D F p.1 p.2 =
    ⨆ (F' : Polycube d) (h : F.Inside F'), M F' (⟨p.1, interior_subset (h p.1.2)⟩, ⟨p.2, interior_subset (h p.2.2)⟩)

/-- Short cuts for Lean's instance search. -/
instance : TopologicalSpace (NoiseLaw d (FamLSC d × FamLSC d)) := inferInstance

instance : TopologicalSpace (ℕ → NoiseLaw d (FamLSC d × FamLSC d)) := Pi.topologicalSpace

instance : TopologicalSpace (C(Space d, ℝ) × FamLSC d × FamLSC d) := instTopologicalSpaceProd

instance {k : ℕ} : TopologicalSpace (NoiseLaw d (Fin k → C(Space d, ℝ) × FamLSC d × FamLSC d)) :=
  have : TopologicalSpace (Fin k → C(Space d, ℝ) × FamLSC d × FamLSC d) := Pi.topologicalSpace
  instTopologicalSpaceNoiseLaw

/-- The space which contains `𝔛` of Section 10.2: two sequences of positive numbers, and a sequence of laws of `(W, (M^F)_F, (N^F)_F)`. The text restricts to compact intervals for the
numbers and to laws whose first marginal is the law of `W`; all elements of `𝔒_*` satisfy these restrictions, so they are not part of the type. -/
abbrev Env (d : ℕ) := (ℕ → PosReal) × (ℕ → PosReal) × (ℕ → NoiseLaw d (FamLSC d × FamLSC d))

/-- The product of the Borel `σ`-algebras. On `𝔒_*`, which is contained in a second countable part of this space, it is the Borel `σ`-algebra. -/
instance : MeasurableSpace (Env d) :=
  have : MeasurableSpace (ℕ → NoiseLaw d (FamLSC d × FamLSC d)) := @MeasurableSpace.pi _ _ fun _ => borel _
  Prod.instMeasurableSpace

/-- `θω`: the coordinates are `κ_{j+1}/κ_1`, `κ'_{j+1}/κ'_1`, `𝐏_{j+1}`. -/
def envShift (e : Env d) : Env d :=
  (fun j => e.1 (j + 1) * (e.1 1)⁻¹, fun j => e.2.1 (j + 1) * (e.2.1 1)⁻¹, fun j => e.2.2 (j + 1))

theorem continuous_envShift : Continuous (envShift : Env d → Env d) := by
  have h : Continuous fun (k : ℕ → PosReal) (j : ℕ) => k (j + 1) * (k 1)⁻¹ := continuous_pi fun j =>
    Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_apply (j + 1))).mul
      ((continuous_subtype_val.comp (continuous_apply 1)).inv₀ fun k => (k 1).2.ne')) _
  have h' : Continuous fun (k : ℕ → NoiseLaw d (FamLSC d × FamLSC d)) (j : ℕ) => k (j + 1) :=
    continuous_pi fun j => continuous_apply (j + 1)
  exact h.prodMap (h.prodMap h')

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `ω^{t,s}`, (10.3). The number `(t-j)^+` is the subtraction of `ℝ≥0`. -/
def env (S : Setup K P) (ξ : ℝ) (t s : ℝ≥0) : Env d :=
  (S.kap ξ t, S.kap ξ s, fun j => S.lawWith fun ω => ((S.dMet ξ (t - j) ω).fam, (S.dMet ξ (s - j) ω).fam))

/-- `𝔒_*`, the set of all limits of sequences `ω^{t_n,s_n}` with `t_n, s_n → ∞`. -/
def limitSet (S : Setup K P) (ξ : ℝ) : Set (Env d) :=
  {e | ∃ t s : ℕ → ℝ≥0, Tendsto t atTop atTop ∧ Tendsto s atTop atTop ∧
    Tendsto (fun n => S.env ξ (t n) (s n)) atTop (𝓝 e)}

theorem kap_shift (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (j : ℕ) :
    S.kap ξ (t - 1) j = S.kap ξ t (j + 1) * (S.kap ξ t 1)⁻¹ := by
  have h : t - 1 - (j : ℝ≥0) = t - ((j + 1 : ℕ) : ℝ≥0) := by rw [tsub_tsub]; push_cast; rw [add_comm]
  simp only [kap, h, Nat.cast_one]
  group

/-- `ω^{t-1,s-1} = θ ω^{t,s}`. -/
theorem env_shift (S : Setup K P) (ξ : ℝ) (t s : ℝ≥0) : S.env ξ (t - 1) (s - 1) = envShift (S.env ξ t s) := by
  have h : ∀ (t : ℝ≥0) (j : ℕ), t - 1 - (j : ℝ≥0) = t - ((j + 1 : ℕ) : ℝ≥0) := fun t j => by
    rw [tsub_tsub]; push_cast; rw [add_comm]
  refine Prod.ext (funext fun j => S.kap_shift ξ t j) (Prod.ext (funext fun j => S.kap_shift ξ s j) (funext fun j => ?_))
  simp only [env, envShift, h]

/-- "So `θ : 𝔒_* → 𝔒_*`." -/
theorem mapsTo_envShift (S : Setup K P) (ξ : ℝ) : MapsTo envShift (S.limitSet ξ) (S.limitSet ξ) := by
  rintro e ⟨t, s, ht, hs, h⟩
  have h1 : Tendsto (fun x : ℝ≥0 => x - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun a ha => le_tsub_of_add_le_right ha⟩
  refine ⟨fun n => t n - 1, fun n => s n - 1, h1.comp ht, h1.comp hs, ?_⟩
  simp only [env_shift]
  exact (continuous_envShift.tendsto e).comp h

/-- The canonical scale family on `𝔒_*`: `θ`, `κ_j`, `κ'_j` are the restrictions of the maps on `𝔛`, and `P_ω` is the law of `(W, inf_F M^F, inf_F N^F)`, where `(W,(M^F)_F,(N^F)_F)` has the law
`𝐏_0(ω)`. It depends on the setup only through the law of the noise and the normalizers. -/
def canon (S : Setup K P) (ξ : ℝ) : ScaleData d (S.limitSet ξ) where
  shift := (S.mapsTo_envShift ξ).restrict
  kD j ω := ω.1.1 j
  kE j ω := ω.1.2.1 j
  law ω := (ω.1.2.2 0).toMeasure.map fun p => (p.1, famMet p.2.1, famMet p.2.2)

end Setup
end NonposCharge
