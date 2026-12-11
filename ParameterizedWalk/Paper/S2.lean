import ParameterizedWalk.Revised.S2Walk
import ParameterizedWalk.Revised.S2Subgraph

/-!
# §2 of the revised paper: every numbered entry (packet PW2-S2)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §2 "Energy Minimizing Functions and
Discrete PDEs", PDF pp. 7–16: 21 entries, one declaration each (ruling W31), named `ParameterizedWalk.Paper.<kind>_2_<n>`.

The standing settings are stated in `Revised/S2Setting.lean` and `Revised/S2Walk.lean`:
* `GraphSetting` (§2: a locally finite, connected graph `G = (V, E)` with conductances `a : E → (0, ∞)`, encoded as a
  `ReflectedWalk.ConductanceGraph`; `ofEdgeWeights` builds it from a simple graph and `a`);
* `Setting21` (§2.1: a non-empty boundary `∂V`, `b : V → [0, ∞)` with `∑_{∂V} b < ∞`; the energy (2.1) `Setting21.energy` as
  a sum over the edge set; `H₀` and (2.2) with `Setting21.H0_isHilbert`);
* `WalkSetting`, `Setting22` (§§2.2, 2.4: finite connected `G_n ↑ G`, the walk reflected off of `∞` of [GS25, §3]);
* §2.3 (finite `G`): `[Finite V]` with `Setting21`.

Encodings shared by all entries: a boundary datum `φ : ∂V → ℝ` is a total function of which only `φ|_{∂V}` is used;
"`u` minimises `F` among the functions equal to `φ` on `B`" is read as in Prop 2.1 (`IsMinimizerOn`: `u` is admissible,
`F(u) < ∞`, and `F(u) ≤ F(f)` for all admissible `f`); the walk lives on the samples `ω : ℕ → ℕ → V` of the coupled level
paths ([GS25, Lemma 3.4], the measure `WalkSetting.P x` at the base level `n_x`), on which `Ξ` is the set of realised addresses
and `X_ξ = Yxi`; the walk and its killing marks need a measurable space on `V` with measurable singletons (on a countable `V`
this is the discrete σ-algebra) and `[Nontrivial V]` (the transition probabilities `a(v, w)/π(v)` need `π(v) > 0`, which on a
connected graph means at least two vertices).
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk.Paper

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain ParameterizedWalk ParameterizedWalk.Revised.S2

variable {V : Type*}

/-! ### §2.1 Existence, uniqueness and basic properties of energy minimizing functions -/

/-- **Proposition 2.1** (Existence and Uniqueness of Energy Minimizing Functions). Revised paper, PDF p. 7.
Printed: for a bounded `φ : ∂V → ℝ` and `I = {u : V → ℝ : E(u) < ∞, u|_{∂V} ≡ φ}`, if `I` is non-empty there is a unique
`u* ∈ I` with `E(u*) = inf_{u ∈ I} E(u)`.
Lean: literal, in the §2.1 setting (`Setting21`; `E` is (2.1) summed over the edge set, `Setting21.energy`; `I` is
`Setting21.admissible`; the printed boundedness of `φ` is a hypothesis, not needed by the proof). The setup's claim that `H₀` is a Hilbert space for (2.2) is `Setting21.H0_isHilbert`.
Proof: `existsUnique_isKilledMinimizer` (which needs neither boundedness of `φ` nor local finiteness), via
`Setting21.isMinimizer_iff`. -/
theorem proposition_2_1 (S : Setting21 V) (φ : V → ℝ) (_hφ : BddAbove ((fun v => |φ v|) '' S.bdry))
    (hI : (S.admissible φ).Nonempty) :
    ∃! u, u ∈ S.admissible φ ∧ S.energy u = ⨅ f ∈ S.admissible φ, S.energy f := by
  obtain ⟨f, hf⟩ := hI
  have hI' : ∃ f : V → ℝ, EqOn f φ S.bdry ∧ killedEnergy S.G S.b S.bdry f < ⊤ :=
    ⟨f, hf.2, by rw [← S.energy_eq_killedEnergy]; exact hf.1⟩
  obtain ⟨u, hu, huniq⟩ := existsUnique_isKilledMinimizer S.connected S.bdry_nonempty hI'
  exact ⟨u, (S.isMinimizer_iff).2 hu, fun u' hu' => huniq u' ((S.isMinimizer_iff).1 hu')⟩

/-- **Notation 2.2** (the discrete Laplacian). Revised paper, PDF p. 8.
Printed: `Δ^G_a f(v) := ∑_{w ∼ v} a(w, v) (f(w) - f(v))`.
Lean: literal, a sum over the neighbours `w ∼ v` (`a(w, v) = G.c w v` on the edges). It is the library's `graphLaplacian`
(`notation_2_2_eq`). -/
noncomputable def notation_2_2 (G : ConductanceGraph V) (f : V → ℝ) (v : V) : ℝ :=
  ∑' w : {w : V // G.Adj w v}, G.c w v * (f w - f v)

/-- Notation 2.2 is the library's `graphLaplacian`. -/
theorem notation_2_2_eq (G : ConductanceGraph V) (f : V → ℝ) (v : V) : notation_2_2 G f v = graphLaplacian G f v :=
  laplacian_eq_graphLaplacian G f v

/-- **Proposition 2.3** (Energy Minimizers Satisfy Discrete PDE). Revised paper, PDF p. 8.
Printed: the minimiser `u` of `E` with `u = φ` on `∂V` satisfies `-Δ^G_a u(v) + b(v) u(v) = 0` for all `v ∈ V̇` (2.7).
Lean: literal, in `Setting21` with the standing `φ` (bounded) and `u` (Prop 2.1's minimiser).
Proof: `IsKilledMinimizer.neg_laplacian_add_eq_zero`. -/
theorem proposition_2_3 (S : Setting21 V) {φ u : V → ℝ} (_hφ : BddAbove ((fun v => |φ v|) '' S.bdry))
    (hu : S.IsMinimizer φ u) : ∀ v ∈ S.interior, -notation_2_2 S.G u v + S.b v * u v = 0 := by
  intro v hv
  rw [notation_2_2_eq]
  exact ((S.isMinimizer_iff).1 hu).neg_laplacian_add_eq_zero hv

/-- **Proposition 2.4** (Maximum Principle). Revised paper, PDF p. 8.
Printed: for all `v ∈ V`, `|u(v)| ≤ sup_{v ∈ ∂V} |φ(v)|`.
Lean: literal (the supremum is the real `⨆` over `∂V`, which is the least upper bound since `∂V ≠ ∅` and `φ` is bounded).
Proof: `IsKilledMinimizer.abs_le`. -/
theorem proposition_2_4 (S : Setting21 V) {φ u : V → ℝ} (hφ : BddAbove ((fun v => |φ v|) '' S.bdry))
    (hu : S.IsMinimizer φ u) : ∀ v, |u v| ≤ ⨆ w : S.bdry, |φ w| := by
  intro v
  have hbdd : BddAbove (range fun w : S.bdry => |φ w|) := by
    obtain ⟨M, hM⟩ := hφ
    exact ⟨M, by rintro _ ⟨w, rfl⟩; exact hM ⟨w, w.2, rfl⟩⟩
  exact ((S.isMinimizer_iff).1 hu).abs_le S.connected S.bdry_nonempty
    (fun x hx => le_ciSup hbdd (⟨x, hx⟩ : S.bdry)) v

/-- **Proposition 2.5** (Approximation Result). Revised paper, PDF p. 8.
Printed: let `A_n` be non-empty subsets of `∂V` increasing to `∂V`, `(V_n, E_n)` connected subgraphs of `G` increasing to `G`
with `A_n ⊆ V_n ∩ ∂V`, and `W_n ⊆ V_n` increasing to `V`; let `u_n : V_n → ℝ` minimise
`∑_{e ∈ E_n} a(e) |∇f(e)|² + ∑_{v ∈ W_n} b(v) f(v)²` (2.9) among the `f : V_n → ℝ` with `f = φ` on `A_n`. If `φ` is bounded,
`u_n → u` pointwise.
Lean: encoding (Mathlib subgraphs `H n` with `verts = V_n` and edge set `E_n`; "increases to `G`" is `Monotone H` and
`⨆ n, H n = ⊤`; the energy (2.9) is `subgraphEnergy`, a sum over `E_n` with the conductances of `G`; "minimise" as in Prop 2.1;
`u_n` is extended by `0` off `V_n` (`zeroExtend`), and every `x` lies in `V_n` for large `n`). Proof: `IsKilledMinimizer.tendsto_of_subgraphs` through `tendsto_of_subgraphs_printed` (`subgraphCG`,
`subgraphEnergy_eq`). -/
theorem proposition_2_5 (S : Setting21 V) {φ u : V → ℝ} (hφ : BddAbove ((fun v => |φ v|) '' S.bdry))
    (hu : S.IsMinimizer φ u) (A : ℕ → Set V) (hAne : ∀ n, (A n).Nonempty) (hAmono : Monotone A)
    (_hAB : ∀ n, A n ⊆ S.bdry) (hAcov : ⋃ n, A n = S.bdry) (H : ℕ → S.G.toSimpleGraph.Subgraph)
    (hHconn : ∀ n, (H n).Connected) (hHmono : Monotone H) (hHcov : ⨆ n, H n = ⊤)
    (hAH : ∀ n, A n ⊆ (H n).verts ∩ S.bdry) (W : ℕ → Set V) (hWH : ∀ n, W n ⊆ (H n).verts) (hWmono : Monotone W)
    (hWcov : ⋃ n, W n = univ) (U : ∀ n, (H n).verts → ℝ)
    (hU : ∀ n, IsMinimizerOn (subgraphEnergy (H n) S.b (W n)) (Subtype.val ⁻¹' A n) (fun v => φ v) (U n)) :
    ∀ x, Tendsto (fun n => zeroExtend (U n) x) atTop (𝓝 (u x)) := by
  intro x
  obtain ⟨M, hM⟩ := S.exists_abs_le_of_bddAbove hφ
  exact tendsto_of_subgraphs_printed S.connected S.bdry_nonempty S.summable_b ((S.isMinimizer_iff).1 hu) hM hAne
    hAmono hAcov hHconn hHmono hHcov hAH hWH hWmono hWcov hU x

/-- The minimisers `u_n` presupposed by Proposition 2.5 exist and are unique: for a connected subgraph `H = (V_n, E_n)`, a
non-empty `A_n ⊆ V_n ∩ ∂V` and `W_n ⊆ V_n`, (2.9) has exactly one minimiser among the `f : V_n → ℝ` with `f = φ` on `A_n`.
Proof: `IsKilledMinimizer.existsUnique_subgraph` (`existsUnique_subgraphEnergy`). -/
theorem proposition_2_5_exists (S : Setting21 V) {φ u : V → ℝ} (hφ : BddAbove ((fun v => |φ v|) '' S.bdry))
    (hu : S.IsMinimizer φ u) (H : S.G.toSimpleGraph.Subgraph) (hH : H.Connected) (A : Set V) (hAne : A.Nonempty)
    (hAH : A ⊆ H.verts ∩ S.bdry) (W : Set V) (hWH : W ⊆ H.verts) :
    ∃! U : H.verts → ℝ, IsMinimizerOn (subgraphEnergy H S.b W) (Subtype.val ⁻¹' A) (fun v => φ v) U := by
  obtain ⟨M, hM⟩ := S.exists_abs_le_of_bddAbove hφ
  exact existsUnique_subgraphEnergy ((S.isMinimizer_iff).1 hu) (tsum_indicator_lt_top_of_bdd S.summable_b hM) hH hAne
    hAH hWH

/-! ### §2.2 Discrete Feynman–Kac formula for energy minimizing functions -/

/-- **Notation 2.6** (`Ξ_A` and `τ_A`). Revised paper, PDF p. 9.
Printed: for `A ⊆ V`, `Ξ_A = {ξ ∈ Ξ : X_ζ ∉ A for all ζ ≤ ξ}` (2.12); for finite non-empty `A`,
`τ_A := inf{ξ ∈ Ξ : X_ξ ∈ A}` (2.13), and then `Ξ_A = {ξ ∈ Ξ : ξ < τ_A}`.
Lean: encoding (on a sample `ω` of the level paths built from `Gs`, `Ξ` is the set of realised addresses with the
lexicographic order and `X_ξ = Yxi Gs ω ξ`, [GS25, (3.13)]); with it the definition is literal; this is the library's `xiBefore` (`notation_2_6_eq`). `τ_A` is
`notation_2_6_tau` (`xiTau`), and the claim (a.s. `τ_A` is the least element of `{ξ : X_ξ ∈ A}`, and `Ξ_A = {ξ < τ_A}`) is
`notation_2_6_claim`. Proof: `isFirstHit_addr_hitIndex`, `IsFirstHit.mem_xiBefore_iff`. -/
def notation_2_6 (Gs : ℕ → Set V) (ω : ℕ → ℕ → V) (A : Set V) : Set (ℕ →₀ ℕ) :=
  {ξ | Realized Gs ω ξ ∧ ∀ ζ, Realized Gs ω ζ → toLex ζ ≤ toLex ξ → Yxi Gs ω ζ ∉ A}

/-- Notation 2.6 is the library's `xiBefore`. -/
theorem notation_2_6_eq (Gs : ℕ → Set V) (ω : ℕ → ℕ → V) (A : Set V) : notation_2_6 Gs ω A = xiBefore Gs ω A := rfl

/-- `τ_A` of (2.13): the first element of `Ξ` at which the walk is in `A` (`xiTau`, with a junk value `0` if there is none). -/
noncomputable def notation_2_6_tau (Gs : ℕ → Set V) (ω : ℕ → ℕ → V) (A : Set V) : ℕ →₀ ℕ := xiTau Gs ω A

/-- The claim of Notation 2.6: for finite non-empty `A`, a.s. `τ_A` is the first hit of `A` (so it is
`inf{ξ ∈ Ξ : X_ξ ∈ A}`), and `Ξ_A = {ξ ∈ Ξ : ξ < τ_A}`. -/
theorem notation_2_6_claim [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V)
    {A : Finset V} (hA : A.Nonempty) (x : V) :
    ∀ᵐ ω ∂W.P x, IsFirstHit (W.levels x) ω ↑A (notation_2_6_tau (W.levels x) ω ↑A) ∧
      notation_2_6 (W.levels x) ω ↑A =
        {ξ | Realized (W.levels x) ω ξ ∧ toLex ξ < toLex (notation_2_6_tau (W.levels x) ω ↑A)} :=
  W.ae_isFirstHit_xiTau hA x

open Classical in
/-- **Definition 2.7** (the discrete-time random walk reflected off of `∞` killed at rate `b`). Revised paper, PDF p. 9.
Printed: `Y_ξ = X_ξ` if `Z_ξ = 1` and `Y_ξ = Cemetery` if `Z_ξ = 0` (2.14), where `Z_ξ = 1(R_ζ = 1 for all ζ < ξ)` and, given
`{X_ξ}`, the `R_ξ` are conditionally independent Bernoulli with parameters `π(X_ξ)/(π(X_ξ) + b(X_ξ))`.
Lean: encoding (on a sample `(ω, e)` of `WalkSetting.Pm`, walk and marks; the cemetery is `none`). The marks are encoded as
`R_ζ = 1{e_ζ > log(1 + b/π)(X_ζ)}` with `e` i.i.d. `Exp(1)` independent of the walk; their conditional law given the walk is
the printed one (`definition_2_7_marks`). It is the library's `killedWalk` (`definition_2_7_eq`). -/
noncomputable def definition_2_7 (G : ConductanceGraph V) (b : V → ℝ≥0) (Gs : ℕ → Set V) (ω : ℕ → ℕ → V)
    (e : (ℕ →₀ ℕ) → ℝ) (ξ : ℕ →₀ ℕ) : Option V :=
  if ∀ ζ, Realized Gs ω ζ → toLex ζ < toLex ξ → killThreshold G b (Yxi Gs ω ζ) < e ζ then some (Yxi Gs ω ξ) else none

/-- Definition 2.7 is the library's `killedWalk`. -/
theorem definition_2_7_eq (G : ConductanceGraph V) (b : V → ℝ≥0) (Gs : ℕ → Set V) (ω : ℕ → ℕ → V)
    (e : (ℕ →₀ ℕ) → ℝ) (ξ : ℕ →₀ ℕ) : definition_2_7 G b Gs ω e ξ = killedWalk G b Gs ω e ξ := rfl

/-- The marks of Definition 2.7: under the joint law the marks `e` are independent of the walk with law `expFamily`, and
given any sample `ω` of the walk, `P(R_ζ = 1 for all ζ ∈ F) = ∏_{ζ ∈ F} π(X_ζ)/(π(X_ζ) + b(X_ζ))` for every finite `F`: the
`R_ζ` are conditionally independent Bernoulli(`π(X_ζ)/(π(X_ζ) + b(X_ζ))`). -/
theorem definition_2_7_marks [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V)
    (b : V → ℝ≥0) (x : V) (Gs : ℕ → Set V) (ω : ℕ → ℕ → V) (F : Finset (ℕ →₀ ℕ)) :
    W.Pm x = (W.P x).prod expFamily ∧
    expFamily.real {e : (ℕ →₀ ℕ) → ℝ | ∀ ζ ∈ F, killThreshold W.G b (Yxi Gs ω ζ) < e ζ} =
      ∏ ζ ∈ F, W.G.pi (Yxi Gs ω ζ) / (W.G.pi (Yxi Gs ω ζ) + b (Yxi Gs ω ζ)) :=
  ⟨rfl, expFamily_real_marks W.G W.connected b Gs ω F⟩

/-- **Definition 2.8** (harmonic measure). Revised paper, PDF p. 9.
Printed: for a non-empty finite `A ⊆ V` and `y ∈ A`, `h^y : V → ℝ` minimises `∑_{e ∈ E} a(e) ∇u(e)²` subject to
`u(v) = 1(y = v)` for `v ∈ A`, and `hm^x_A(y) := h^y(x)` (2.15). (It is followed by the convention `h(Cemetery) = 0`, which is
`Revised.S2.cemeteryExt`.)
Lean: encoding (the library's `harmonicMeasure`, [GS25, Def 1.5], `h^y = energyMin A 1_y`, for the graph of `GraphSetting`); the
printed characterisation is `definition_2_8_spec` (`x ↦ hm^x_A(y)` is a minimiser, and equals every minimiser `h^y`).
Proof: `isKilledMinimizer_energyMin`, `IsKilledMinimizer.unique`. -/
noncomputable def definition_2_8 (S : GraphSetting V) (A : Finset V) (x y : V) : ℝ :=
  S.G.harmonicMeasure S.connected A x y

open Classical in
/-- The printed characterisation of Definition 2.8: `x ↦ hm^x_A(y)` minimises the Dirichlet energy subject to
`u(v) = 1(y = v)` on `A`, and `hm^x_A(y) = h^y(x)` for every such minimiser `h^y`. -/
theorem definition_2_8_spec (S : GraphSetting V) {A : Finset V} (hA : A.Nonempty) {y : V} (_hy : y ∈ A) :
    IsMinimizerOn (edgeEnergy S.G) ↑A (fun v => if y = v then 1 else 0) (fun x => definition_2_8 S A x y) ∧
    ∀ h : V → ℝ, IsMinimizerOn (edgeEnergy S.G) ↑A (fun v => if y = v then 1 else 0) h →
      ∀ x, definition_2_8 S A x y = h x := by
  classical
  have heq : EqOn (S.G.indic y) (fun v => if y = v then 1 else 0) ↑A := fun v _ => by
    simp only [ConductanceGraph.indic]
    by_cases hv : v = y
    · simp [hv]
    · simp [hv, Ne.symm hv]
  have hmin : IsKilledMinimizer S.G (fun _ => 0) ↑A (fun v => if y = v then 1 else 0)
      (fun x => definition_2_8 S A x y) :=
    (isKilledMinimizer_congr heq).1 (isKilledMinimizer_energyMin S.connected hA (S.G.indic y))
  refine ⟨isMinimizerOn_edgeEnergy_iff.2 hmin, fun h hh x => ?_⟩
  have := hmin.unique S.connected (Finset.coe_nonempty.2 hA) (isMinimizerOn_edgeEnergy_iff.1 hh)
  exact congrFun this x

/-- **Proposition 2.9**. Revised paper, PDF p. 9.
Printed: for an increasing sequence of non-empty finite subsets `A_n` of `∂V` increasing to `∂V`,
`u(v) = lim_{n → ∞} E_v[φ(Y_{τ_{A_n}})]` (2.16) (with `φ(Cemetery) = 0`).
Lean: literal, in `Setting22` (`Y` = Definition 2.7 under `Pm v`, `τ_{A_n}` = `notation_2_6_tau`); the expectations are
genuine (the integrands are integrable). Proof: `IsKilledMinimizer.eq_integral_killedWalk` for each `A_n` and
`IsKilledMinimizer.tendsto_of_exhaustion` (`tendsto_integral_cemeteryExt_killedWalk`). -/
theorem proposition_2_9 [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (S : Setting22 V)
    {φ u : V → ℝ} (hφ : BddAbove ((fun v => |φ v|) '' S.bdry)) (hu : S.IsMinimizer φ u) (A : ℕ → Finset V)
    (hAmono : Monotone A) (hAne : ∀ n, (A n).Nonempty) (hAB : ∀ n, (↑(A n) : Set V) ⊆ S.bdry)
    (hAcov : ⋃ n, (↑(A n) : Set V) = S.bdry) (v : V) :
    (∀ n, Integrable (fun p => cemeteryExt φ
      (definition_2_7 S.G S.b (S.levels v) p.1 p.2 (notation_2_6_tau (S.levels v) p.1 ↑(A n)))) (S.Pm v)) ∧
    Tendsto (fun n => ∫ p, cemeteryExt φ
      (definition_2_7 S.G S.b (S.levels v) p.1 p.2 (notation_2_6_tau (S.levels v) p.1 ↑(A n))) ∂S.Pm v)
      atTop (𝓝 (u v)) := by
  obtain ⟨M, hM⟩ := S.exists_abs_le_of_bddAbove hφ
  refine ⟨fun n => S.integrable_cemeteryExt_killedWalk S.b (hAne n) φ v, ?_⟩
  refine S.tendsto_integral_cemeteryExt_killedWalk S.b ((S.isMinimizer_iff).1 hu) hM
    (tsum_indicator_lt_top_of_bdd S.summable_b hM) hAB hAne (fun x hx => ?_) v
  have hx' : x ∈ ⋃ n, (↑(A n) : Set V) := by rw [hAcov]; exact hx
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact hAmono hn hn₀

/-- **Lemma 2.10**. Revised paper, PDF pp. 9–11.
Printed: if `∂V` is finite and `u` minimises `∑_{e ∈ E} a(e) |∇^G f(e)|² + ∑_{v ∈ V} b(v) f(v)²` among the `f` equal to `φ`
on `∂V`, then with `τ = τ_{∂V}`: `u(x) = E_x[φ(Y_τ)] = E_x[φ(X_τ) ∏_{ξ < τ} π(X_ξ)/(π(X_ξ) + b(X_ξ))]` (2.17).
Lean: literal, in `Setting22` (`fullEnergy` kills on all of `V`); `X_τ` is `xiHit`, and `∏_{ξ < τ}` is the product over
`Ξ_{∂V} = {ξ < τ}` (`xiProd`, the limit of the finite subproducts); both expectations are under the joint law `Pm x` and the
integrands are integrable. Proof: `IsKilledMinimizer.eq_integral_killedWalk`, `IsKilledMinimizer.eq_integral_xiProd`. -/
theorem lemma_2_10 [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (S : Setting22 V)
    (hfin : S.bdry.Finite) {φ u : V → ℝ} (hu : IsMinimizerOn (fullEnergy S.G S.b) S.bdry φ u) (x : V) :
    Integrable (fun p => cemeteryExt φ
      (definition_2_7 S.G S.b (S.levels x) p.1 p.2 (notation_2_6_tau (S.levels x) p.1 S.bdry))) (S.Pm x) ∧
    Integrable (fun p => φ (xiHit (S.levels x) p.1 S.bdry) * xiProd (S.levels x) p.1 S.bdry (killFactor S.G S.b))
      (S.Pm x) ∧
    u x = ∫ p, cemeteryExt φ
      (definition_2_7 S.G S.b (S.levels x) p.1 p.2 (notation_2_6_tau (S.levels x) p.1 S.bdry)) ∂S.Pm x ∧
    ∫ p, cemeteryExt φ (definition_2_7 S.G S.b (S.levels x) p.1 p.2 (notation_2_6_tau (S.levels x) p.1 S.bdry))
      ∂S.Pm x =
      ∫ p, φ (xiHit (S.levels x) p.1 S.bdry) * xiProd (S.levels x) p.1 S.bdry (killFactor S.G S.b) ∂S.Pm x := by
  have := S.toWalkSetting.countable
  set B : Finset V := hfin.toFinset with hBdef
  have hB : (↑B : Set V) = S.bdry := Set.Finite.coe_toFinset hfin
  have hBne : B.Nonempty := by rw [← Finset.coe_nonempty, hB]; exact S.bdry_nonempty
  have hu' : IsKilledMinimizer S.G S.b S.bdry φ u :=
    (isMinimizerOn_fullEnergy_iff (tsum_indicator_lt_top_of_finite hfin φ)).1 hu
  rw [← hB] at hu' ⊢
  have h1 := S.integrable_cemeteryExt_killedWalk S.b hBne φ x
  have h2 := S.integrable_xiHit_mul_xiProd S.b hBne φ x
  have hY := hu'.eq_integral_killedWalk S.connected S.E hBne (S.E.nz x) x
  have hX := hu'.eq_integral_xiProd S.connected S.E hBne (S.E.nz x) x
  refine ⟨h1, h2.comp_fst expFamily, hY, ?_⟩
  rw [S.integral_fst_Pm (fun ω => φ (xiHit (S.levels x) ω ↑B) * xiProd (S.levels x) ω ↑B (killFactor S.G S.b)) x]
  exact hY.symm.trans hX

/-! ### §2.3 Integration by parts and Feynman–Kac formula on finite graphs -/

/-- **Definition 2.11** (vector fields and divergence). Revised paper, PDF p. 11.
Printed: `Ē` is the set of directed edges of `G`; a vector field is a map `θ : Ē → ℝ` with `θ(v, w) = -θ(w, v)` for all adjacent
`v, w`; its divergence is `div^G(θ)(v) = ∑_{w ∼ v} θ(w, v)` (2.25).
Lean: literal: `Ē` is the set of darts of `G.toSimpleGraph`, vector fields are `Revised.S2.VectorField G` (a function on the
darts with the antisymmetry), and this declaration is the divergence. It is the library's `vectorFieldDiv` of the extension of
`θ` by `0` (`definition_2_11_eq`). -/
noncomputable def definition_2_11 (G : ConductanceGraph V) (θ : VectorField G) (v : V) : ℝ :=
  ∑' w : {w : V // G.Adj w v}, θ.apply w.2

/-- Definition 2.11 is the library's `vectorFieldDiv`. -/
theorem definition_2_11_eq (G : ConductanceGraph V) (θ : VectorField G) (v : V) :
    definition_2_11 G θ v = vectorFieldDiv θ.extend v :=
  θ.div_eq_vectorFieldDiv v

/-- **Notation 2.12** (gradients). Revised paper, PDF p. 11.
Printed: for a directed edge `e = (w, v)`, `∇^G u(e) := u(w) - u(v)` (2.26) and `∇^G_a u(e) := a(w, v)(u(w) - u(v))` (2.27);
"`∇^G u`, `∇^G_a u` are vector fields and `Δ^G_a u = div^G(∇^G_a u)`" (2.28).
Lean: literal: the pair `(∇^G u, ∇^G_a u)` of vector fields (the antisymmetry is proved in their construction,
`Revised.S2.grad`, `Revised.S2.gradA`); values `notation_2_12_apply`; (2.28) is `notation_2_12_div`. -/
def notation_2_12 (G : ConductanceGraph V) (u : V → ℝ) : VectorField G × VectorField G := (grad G u, gradA G u)

/-- The values of Notation 2.12 on a directed edge `(w, v)`. -/
theorem notation_2_12_apply (G : ConductanceGraph V) (u : V → ℝ) {w v : V} (h : G.Adj w v) :
    (notation_2_12 G u).1.apply h = u w - u v ∧ (notation_2_12 G u).2.apply h = G.c w v * (u w - u v) :=
  ⟨rfl, rfl⟩

/-- **(2.28)**: `Δ^G_a u = div^G(∇^G_a u)`. -/
theorem notation_2_12_div (G : ConductanceGraph V) (u : V → ℝ) (v : V) :
    notation_2_2 G u v = definition_2_11 G (notation_2_12 G u).2 v := rfl

/-- **Notation 2.13** (the product of vector fields on an undirected edge). Revised paper, PDF p. 11.
Printed: for an undirected edge `e = {v, w} ∈ E` and vector fields `θ, θ̃`, the product
`θ(e) θ̃(e) := θ(v, w) θ̃(v, w) = θ(w, v) θ̃(w, v)` (2.29) is well defined.
Lean: literal, through `Sym2.lift` (the well-definedness is the symmetry proved there); `notation_2_13_spec`. -/
noncomputable def notation_2_13 (G : ConductanceGraph V) (θ θ' : VectorField G) (e : G.toSimpleGraph.edgeSet) : ℝ :=
  edgeMul G θ θ' e

/-- The claim of Notation 2.13: `θ(e) θ̃(e) = θ(v, w) θ̃(v, w) = θ(w, v) θ̃(w, v)` for `e = {v, w}`. -/
theorem notation_2_13_spec (G : ConductanceGraph V) (θ θ' : VectorField G) {v w : V} (h : G.Adj v w) :
    notation_2_13 G θ θ' ⟨s(v, w), (SimpleGraph.mem_edgeSet _).2 h⟩ = θ.apply h * θ'.apply h ∧
      notation_2_13 G θ θ' ⟨s(v, w), (SimpleGraph.mem_edgeSet _).2 h⟩ =
        θ.apply (G.adj_symm h) * θ'.apply (G.adj_symm h) :=
  edgeMul_mk G θ θ' h

/-- **Lemma 2.14** (discrete integration by parts). Revised paper, PDF p. 11.
Printed: suppose `G` is finite and `θ : Ē → ℝ` is a vector field; for `u, ũ : V → ℝ` with `ũ|_{∂V} = 0`,
`-∑_{v ∈ V̇} div^G(θ)(v) ũ(v) = ∑_{e ∈ E} θ(e) ∇^G ũ(e)` (2.30) and
`-∑_{v ∈ V̇} Δ^G_a u(v) ũ(v) = ∑_{e ∈ E} a(e) ∇^G u(e) ∇^G ũ(e)` (2.31).
Lean: literal, in `Setting21` with `[Finite V]`; the products on edges are those of Notation 2.13, `a(e)` is `edgeWeight`.
Proof: the library's `neg_sum_vectorFieldDiv_mul` (= [BRG25, Lemma 2.1]) and double counting over unordered pairs
(`neg_tsum_div_mul_eq`); (2.31) from (2.30) and (2.28), as printed (`neg_tsum_laplacian_mul_eq`). -/
theorem lemma_2_14 [Finite V] (S : Setting21 V) (θ : VectorField S.G) (u ũ : V → ℝ) (hũ : EqOn ũ 0 S.bdry) :
    -∑' v : S.interior, definition_2_11 S.G θ v * ũ v =
        ∑' e : S.G.toSimpleGraph.edgeSet, notation_2_13 S.G θ (notation_2_12 S.G ũ).1 e ∧
      -∑' v : S.interior, notation_2_2 S.G u v * ũ v =
        ∑' e : S.G.toSimpleGraph.edgeSet,
          edgeWeight S.G e * notation_2_13 S.G (notation_2_12 S.G u).1 (notation_2_12 S.G ũ).1 e :=
  ⟨neg_tsum_div_mul_eq S.G S.bdry θ hũ, neg_tsum_laplacian_mul_eq S.G S.bdry u hũ⟩

/-- **Proposition 2.15** (Finite Graph Feynman–Kac Formula). Revised paper, PDF p. 12.
Printed: suppose `G` is finite; let `(X_n)` be the random walk weighted by `a`, `(Y_n)` the walk obtained by killing `(X_n)`
with probability `b(v)/(π(v) + b(v))` when at `v`, `f : V → ℝ` any function and `τ = inf{n ≥ 0 : X_n ∈ ∂V}`. Then the problem
`-Δ^G_a u + bu = f` in `V̇`, `u = φ` on `∂V` (2.32) has a unique solution, given by
`u(v) = E_v[φ(Y_τ)] + E_v[∑_{j = 0}^{τ - 1} f(Y_j)/(π(X_j) + b(X_j))]` (2.33), with `f(Cemetery) = 0`.
Lean: encoding (the killing by i.i.d. `Exp(1)` marks), in `Setting21` with `[Finite V]`: the walk weighted by `a` is the chain of
`rwKernel` (`p(v, w) = a(v, w)/π(v)`),
the killing is `killedRW` with i.i.d. `Exp(1)` marks independent of the walk under `killedRWLaw` (each visit to `v` survives
with conditional probability `π(v)/(π(v) + b(v))`, `expMarks_real_survive`), `τ` is `hitTime ∂V` (a.s. finite) and `φ(Y_τ)`,
`f(Y_j)` use the cemetery convention. The statement: existence and uniqueness, and every solution satisfies (2.33), with
`τ < ∞` a.s. and both integrands integrable. "Killing when at `v`" is read as in Def 2.7 (`Z_ξ = 1(R_ζ = 1 for all ζ < ξ)`):
the visit at time `j` kills after it, so `Y_0 = X_0`; this is the reading under which `u₁|_{∂V} ≡ φ`, as the printed proof
states (with killing at arrival the formula fails whenever `b > 0` somewhere on `∂V`).
Proof: `existsUnique_solvesKilledPoisson`; for (2.33), `feynmanKac_killed` (stopped first-step functionals `Ψ_n`,
`E_v[τ] < ∞` from `chainLaw_tsum_before_hit_le`, dominated convergence, and Fubini over the marks). -/
theorem proposition_2_15 [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (S : Setting21 V)
    (f φ : V → ℝ) :
    (∃! u : V → ℝ, (∀ v ∈ S.interior, -notation_2_2 S.G u v + S.b v * u v = f v) ∧ EqOn u φ S.bdry) ∧
    ∀ u : V → ℝ, (∀ v ∈ S.interior, -notation_2_2 S.G u v + S.b v * u v = f v) → EqOn u φ S.bdry → ∀ v : V,
      (∀ᵐ ω ∂killedRWLaw S.G S.connected v, hitTime S.bdry ω.1 ≠ ⊤) ∧
      Integrable (fun ω => cemeteryExt φ (killedRW S.G S.b ω (hitIndex S.bdry ω.1))) (killedRWLaw S.G S.connected v) ∧
      Integrable (fun ω => ∑ j ∈ Finset.range (hitIndex S.bdry ω.1),
        cemeteryExt f (killedRW S.G S.b ω j) / (S.G.pi (ω.1 j) + S.b (ω.1 j))) (killedRWLaw S.G S.connected v) ∧
      u v = (∫ ω, cemeteryExt φ (killedRW S.G S.b ω (hitIndex S.bdry ω.1)) ∂killedRWLaw S.G S.connected v) +
        ∫ ω, ∑ j ∈ Finset.range (hitIndex S.bdry ω.1),
          cemeteryExt f (killedRW S.G S.b ω j) / (S.G.pi (ω.1 j) + S.b (ω.1 j)) ∂killedRWLaw S.G S.connected v := by
  have hsolve : ∀ u : V → ℝ, ((∀ v ∈ S.interior, -notation_2_2 S.G u v + S.b v * u v = f v) ∧ EqOn u φ S.bdry) ↔
      SolvesKilledPoisson S.G S.b S.bdry f φ u := by
    intro u
    simp only [notation_2_2_eq]
    exact ⟨fun h => ⟨fun v hv => h.1 v hv, h.2⟩, fun h => ⟨fun v hv => h.eq v hv, h.eqOn⟩⟩
  refine ⟨?_, fun u hu huB v => ?_⟩
  · obtain ⟨u, hu, huniq⟩ := existsUnique_solvesKilledPoisson (b := S.b) S.connected S.bdry_nonempty f φ
    exact ⟨u, (hsolve u).2 hu, fun u' hu' => huniq u' ((hsolve u').1 hu')⟩
  · set A : Finset V := (Set.toFinite S.bdry).toFinset with hAdef
    have hA : (↑A : Set V) = S.bdry := Set.Finite.coe_toFinset _
    have hAne : A.Nonempty := by rw [← Finset.coe_nonempty, hA]; exact S.bdry_nonempty
    have hpde : ∀ w, w ∉ A → -graphLaplacian S.G u w + S.b w * u w = f w := by
      intro w hw
      have hw' : w ∈ S.interior := fun h => hw (by rw [← Finset.mem_coe, hA]; exact h)
      rw [← notation_2_2_eq]
      exact hu w hw'
    have hbd : ∀ w ∈ A, u w = φ w := fun w hw => huB (by rw [← hA]; exact Finset.mem_coe.2 hw)
    obtain ⟨h1, h2, h3, h4⟩ := feynmanKac_killed S.G S.connected S.b hAne hpde hbd v
    have e1 : fkTerm₁ S.G S.b A φ = fun ω => cemeteryExt φ (killedRW S.G S.b ω (hitIndex S.bdry ω.1)) := by
      funext ω
      simp only [fkTerm₁, hA]
    have e2 : fkTerm₂ S.G S.b A f = fun ω => ∑ j ∈ Finset.range (hitIndex S.bdry ω.1),
        cemeteryExt f (killedRW S.G S.b ω j) / (S.G.pi (ω.1 j) + S.b (ω.1 j)) := by
      funext ω
      simp only [fkTerm₂, hA]
    rw [hA] at h1
    rw [e1] at h2 h4
    rw [e2] at h3 h4
    exact ⟨h1, h2, h3, h4⟩

/-! ### §2.4 Lemmas for random walk reflected off of `∞` -/

/-- **Definition 2.16** (the Green's function for random walk reflected off of `∞` killed when hitting `A`). Revised paper,
PDF p. 12. Printed: for `A ⊆ V`, `G^A(v, w) := E_v[#{ξ ∈ Ξ_A : X_ξ = w}]` (2.37).
Lean: literal, in `WalkSetting` (the count is the cardinality in `ℕ∞`, the expectation the `[0, ∞]`-valued integral under
`P_v`). It is the library's `greenFn` (`definition_2_16_eq`). -/
noncomputable def definition_2_16 [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V)
    (A : Set V) (v w : V) : ℝ≥0∞ :=
  ∫⁻ ω, (({ξ | ξ ∈ notation_2_6 (W.levels v) ω A ∧ Yxi (W.levels v) ω ξ = w} : Set (ℕ →₀ ℕ)).encard : ℝ≥0∞) ∂W.P v

/-- Definition 2.16 is the library's `greenFn` at the base level `n_v`. -/
theorem definition_2_16_eq [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V)
    (A : Set V) (v w : V) :
    definition_2_16 W A v w = (haveI := W.countable; greenFn W.connected W.E (W.E.nz v) A v w) :=
  W.greenCount_eq A v w

/-- **Proposition 2.17**. Revised paper, PDF p. 13.
Printed: for `m : V → (0, ∞)` with `∑_v π(v)/m(v) < ∞`, the continuous-time random walk reflected off of `∞` on `G` with rate
function `m` can be defined (as in [GS25, Thm 1.6]); in particular for every non-empty finite `A ⊆ V` and `v ∈ V`,
`∑_w G^A(v, w)/m(w) = E_v[∑_{ξ ∈ Ξ_A} 1/m(X_ξ)] < ∞` (2.38).
Lean: encoding ("can be defined": a process with properties (i)–(vi) of [GS25, Thm 1.6], `IsReflectedWalk`, with rate `m`
exists and is unique in law), in `WalkSetting`; (2.38) holds in `[0, ∞]`. Proof: `exists_isReflectedWalk_of_summable`, `identDistrib_of_isReflectedWalk`,
`tsum_mul_greenFn_eq`, `lintegral_xiSum_lt_top` (the paper's proof uses an unproved symmetry of `G^A`; the library proves the
bound by the Green identity). -/
theorem proposition_2_17 [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V)
    (m : V → ℝ) (hm : ∀ v, 0 < m v) (hsum : Summable fun v => W.G.pi v / m v) :
    (∃ 𝓧 : ProcessFamily V, IsReflectedWalk W.G m (energyMinimizerOf W.G W.connected) 𝓧) ∧
    (∀ 𝓧 𝓧' : ProcessFamily V, IsReflectedWalk W.G m (energyMinimizerOf W.G W.connected) 𝓧 →
      IsReflectedWalk W.G m (energyMinimizerOf W.G W.connected) 𝓧' →
        ∀ z, IdentDistrib 𝓧'.trajectory 𝓧.trajectory (𝓧'.P z) (𝓧.P z)) ∧
    ∀ A : Finset V, A.Nonempty → ∀ v : V,
      ∑' w, definition_2_16 W ↑A v w / ENNReal.ofReal (m w) =
        ∫⁻ ω, ∑' ξ : notation_2_6 (W.levels v) ω ↑A, ENNReal.ofReal (1 / m (Yxi (W.levels v) ω ξ)) ∂W.P v ∧
      ∫⁻ ω, ∑' ξ : notation_2_6 (W.levels v) ω ↑A, ENNReal.ofReal (1 / m (Yxi (W.levels v) ω ξ)) ∂W.P v < ⊤ :=
  W.prop217 m hm hsum

/-- **Lemma 2.18**. Revised paper, PDF pp. 13–14.
Printed: assume `∑_{v ∈ V} b(v) < ∞` and `b(v) > 0` for all `v`; let `λ ≥ 0` and let `u` minimise
`∑_{e ∈ E} a(e) |∇^G f(e)|² + ∑_{v ∈ V} λ b(v) f(v)²` among the functions with `f ≡ g` on `∂V` (2.40); let `(X_t)` be the
continuous-time random walk reflected off of `∞` with rate function `π(v)/b(v)` and `T = inf{t ≥ 0 : X_t ∈ ∂V}`. If `∂V` is
finite, `u(v) = E_v[g(X_T) e^{-λT}]` (2.41); if `g ≡ 1` (`∂V` possibly infinite), `u(v) = E_v[e^{-λT}]` (2.42).
Lean: literal, in `Setting21`, for every process `𝓧` with properties (i)–(vi) of [GS25, Thm 1.6] for the rate `π/b`
(with any energy-minimiser bundle); `T = hitT ∂V`, `g(X_T) e^{-λT}` is `hitFunctional`, with `e^{-λ·∞} = 0`; the integrands are
integrable. Proof: `eq_integral_hitFunctional_of_killing`, `eq_integral_laplaceTop_hitT_of_killing`. -/
theorem lemma_2_18 [Nontrivial V] (S : Setting21 V) (hbsum : Summable fun v => (S.b v : ℝ))
    (hbpos : ∀ v, 0 < S.b v) (lam : ℝ≥0) {g u : V → ℝ}
    (hu : IsMinimizerOn (fullEnergy S.G fun v => lam * S.b v) S.bdry g u) {hmin : S.G.EnergyMinimizer}
    {𝓧 : ProcessFamily V} (h𝓧 : IsReflectedWalk S.G (fun v => S.G.pi v / S.b v) hmin 𝓧) :
    (S.bdry.Finite → ∀ v, Integrable (fun ω => hitFunctional S.bdry g lam (𝓧.trajectory ω)) (𝓧.P v) ∧
        u v = ∫ ω, hitFunctional S.bdry g lam (𝓧.trajectory ω) ∂𝓧.P v) ∧
    ((∀ v ∈ S.bdry, g v = 1) → ∀ v, Integrable (fun ω => laplaceTop lam (hitT S.bdry (𝓧.trajectory ω))) (𝓧.P v) ∧
        u v = ∫ ω, laplaceTop lam (hitT S.bdry (𝓧.trajectory ω)) ∂𝓧.P v) := by
  have := S.toGraphSetting.countable
  refine ⟨fun hfin v => ?_, fun hg1 v => ?_⟩
  · set B : Finset V := hfin.toFinset with hBdef
    have hB : (↑B : Set V) = S.bdry := Set.Finite.coe_toFinset hfin
    have hBne : B.Nonempty := by rw [← Finset.coe_nonempty, hB]; exact S.bdry_nonempty
    have hu' : IsKilledMinimizer S.G (fun v => lam * S.b v) S.bdry g u :=
      (isMinimizerOn_fullEnergy_iff (tsum_indicator_lt_top_of_finite hfin g)).1 hu
    rw [← hB] at hu' ⊢
    exact ⟨integrable_hitFunctional h𝓧 hBne g lam.coe_nonneg v,
      eq_integral_hitFunctional_of_killing S.connected hbpos hbsum h𝓧 lam hBne hu' v⟩
  · have hsumB : Summable fun v : S.bdry => ((lam * S.b v : ℝ≥0) : ℝ) := by
      refine ((hbsum.mul_left (lam : ℝ)).comp_injective Subtype.val_injective).congr fun v => ?_
      simp
    have hgM : ∀ x ∈ S.bdry, |g x| ≤ 1 := fun x hx => by rw [hg1 x hx, abs_one]
    have hbt := tsum_indicator_lt_top_of_bdd (b := fun v => lam * S.b v) (B := S.bdry) hsumB hgM
    have hu' : IsKilledMinimizer S.G (fun v => lam * S.b v) S.bdry g u :=
      (isMinimizerOn_fullEnergy_iff (G := S.G) (b := fun v => lam * S.b v) (B := S.bdry) (φ := g) (u := u) hbt).1 hu
    have hu'' : IsKilledMinimizer S.G (fun v => lam * S.b v) S.bdry (fun _ => 1) u :=
      (isKilledMinimizer_congr fun x hx => hg1 x hx).1 hu'
    exact ⟨integrable_laplaceTop_hitT h𝓧 S.bdry_nonempty lam.coe_nonneg v,
      eq_integral_laplaceTop_hitT_of_killing S.connected hbpos hbsum h𝓧 lam S.bdry_nonempty hu'' v⟩

/-- **Lemma 2.19**. Revised paper, PDF p. 14.
Printed: if `u^φ` minimises `∑_e a(e) ∇f(e)² + ∑_{v ∈ V} b(v) f(v)²` subject to `f = φ` on `∂V` and `h^φ` minimises
`∑_e a(e) ∇f(e)²` subject to `f = φ` on `∂V`, then `|u^φ(v) - h^φ(v)| ≤ ‖φ‖_{∞, ∂V} E_v[∑_{ξ ∈ Ξ_{∂V}} b(X_ξ)/π(X_ξ)]` (2.45).
Lean: encoding (an inequality in `[0, ∞]`: the expectation may be infinite, and it is the lower integral, which equals the
expectation whenever the sum is measurable), in `Setting22` with the standing bounded `φ`. Proof:
`ofReal_abs_sub_le_lintegral_xiSum` (which assumes `b = 0` on `∂V`; the minimisers and the sum only see `b` off `∂V`, so it
applies to `b 𝟏_{V̇}`: `ofReal_abs_sub_le_lintegral_xiSum'`). -/
theorem lemma_2_19 [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (S : Setting22 V)
    {φ uφ hφ' : V → ℝ} (hφ : BddAbove ((fun v => |φ v|) '' S.bdry))
    (hu : IsMinimizerOn (fullEnergy S.G S.b) S.bdry φ uφ) (hh : IsMinimizerOn (edgeEnergy S.G) S.bdry φ hφ')
    (v : V) :
    ENNReal.ofReal |uφ v - hφ' v| ≤ ENNReal.ofReal (⨆ w : S.bdry, |φ w|) *
      ∫⁻ ω, ∑' ξ : notation_2_6 (S.levels v) ω S.bdry,
        ENNReal.ofReal ((S.b (Yxi (S.levels v) ω ξ) : ℝ) / S.G.pi (Yxi (S.levels v) ω ξ)) ∂S.P v := by
  have hbdd : BddAbove (range fun w : S.bdry => |φ w|) := by
    obtain ⟨M, hM⟩ := hφ
    exact ⟨M, by rintro _ ⟨w, rfl⟩; exact hM ⟨w, w.2, rfl⟩⟩
  have hM : ∀ x ∈ S.bdry, |φ x| ≤ ⨆ w : S.bdry, |φ w| := fun x hx => le_ciSup hbdd (⟨x, hx⟩ : S.bdry)
  have hu' : IsKilledMinimizer S.G S.b S.bdry φ uφ :=
    (isMinimizerOn_fullEnergy_iff (tsum_indicator_lt_top_of_bdd S.summable_b hM)).1 hu
  have hh' : IsKilledMinimizer S.G (fun _ => 0) S.bdry φ hφ' := isMinimizerOn_edgeEnergy_iff.1 hh
  have h := S.ofReal_abs_sub_le_lintegral_xiSum' S.b S.bdry_nonempty hM hu' hh' v
  simp only [← WalkSetting.ofReal_div_pi_eq_killRatio] at h
  exact h

/-- **Lemma 2.20**. Revised paper, PDF p. 15.
Printed: let `A, B` be disjoint with `A` finite and non-empty; let `u` minimise `E₀(f) = ∑_e a(e) ∇f(e)²` subject to `f = 1`
on `A` and `f = 0` on `B`; with `τ_A = inf{ξ ∈ Ξ : X_ξ ∈ A}`: `P_v[Ξ_A ⊆ Ξ_B] = P_v[X_ξ ∉ B for all ξ < τ_A] = u(v)` (2.49).
Lean: literal, in `WalkSetting` (the constraint is `f = 𝟏_A` on `A ∪ B`; "minimise" as in Prop 2.1). Proof: `coupling_xiBefore_subset_real_eq`, and the
two events agree a.s. (`real_xiBefore_subset_eq_real_before_tau`). -/
theorem lemma_2_20 [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V)
    {A : Finset V} {B : Set V} (hd : Disjoint (↑A : Set V) B) (hA : A.Nonempty) {u : V → ℝ}
    (hu : IsMinimizerOn (edgeEnergy W.G) ((↑A : Set V) ∪ B) ((↑A : Set V).indicator fun _ => 1) u) (v : V) :
    (W.P v).real {ω | notation_2_6 (W.levels v) ω ↑A ⊆ notation_2_6 (W.levels v) ω B} =
      (W.P v).real {ω | ∀ ξ, Realized (W.levels v) ω ξ →
        toLex ξ < toLex (notation_2_6_tau (W.levels v) ω ↑A) → Yxi (W.levels v) ω ξ ∉ B} ∧
    (W.P v).real {ω | notation_2_6 (W.levels v) ω ↑A ⊆ notation_2_6 (W.levels v) ω B} = u v := by
  have := W.countable
  refine ⟨W.real_xiBefore_subset_eq_real_before_tau hA B v, ?_⟩
  have hφA : ∀ y ∈ A, ((↑A : Set V).indicator (fun _ => (1 : ℝ))) y = 1 := fun y hy =>
    indicator_of_mem (Finset.mem_coe.2 hy) _
  have hφB : ∀ y ∈ B, ((↑A : Set V).indicator (fun _ => (1 : ℝ))) y = 0 := fun y hy =>
    indicator_of_notMem (fun h => Set.disjoint_left.1 hd h hy) _
  exact coupling_xiBefore_subset_real_eq W.connected W.E hA hd hφA hφB (isMinimizerOn_edgeEnergy_iff.1 hu)
    (W.E.nz v) v

/-- The events of Lemma 2.21 are measurable: `{Ξ_A ⊆ Ξ_B}` is the countable intersection, over the addresses `a`, of the
events `{a ∉ Ξ_A} ∪ {a ∈ Ξ_B}`, each measurable by `measurableSet_mem_xiBefore`, and `{Ξ_A = Ξ_B}` is the intersection of two
such events. So the probabilities `1` in `lemma_2_21` say that the events hold almost surely. -/
theorem lemma_2_21_measurableSet [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V)
    (A B : Set V) (v : V) :
    MeasurableSet {ω | notation_2_6 (W.levels v) ω A ⊆ notation_2_6 (W.levels v) ω B} ∧
      MeasurableSet {ω | notation_2_6 (W.levels v) ω A = notation_2_6 (W.levels v) ω B} := by
  have := W.countable
  have hsub : ∀ A B : Set V,
      MeasurableSet {ω | notation_2_6 (W.levels v) ω A ⊆ notation_2_6 (W.levels v) ω B} := by
    intro A B
    have h : {ω | notation_2_6 (W.levels v) ω A ⊆ notation_2_6 (W.levels v) ω B} =
        ⋂ a : ℕ →₀ ℕ, ({ω | a ∈ xiBefore (W.levels v) ω A}ᶜ ∪ {ω | a ∈ xiBefore (W.levels v) ω B}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, Set.subset_def, notation_2_6_eq]
      exact forall_congr' fun a => imp_iff_not_or
    rw [h]
    exact MeasurableSet.iInter fun a =>
      (measurableSet_mem_xiBefore A a).compl.union (measurableSet_mem_xiBefore B a)
  refine ⟨hsub A B, ?_⟩
  have h : {ω | notation_2_6 (W.levels v) ω A = notation_2_6 (W.levels v) ω B} =
      {ω | notation_2_6 (W.levels v) ω A ⊆ notation_2_6 (W.levels v) ω B} ∩
        {ω | notation_2_6 (W.levels v) ω B ⊆ notation_2_6 (W.levels v) ω A} := by
    ext ω
    exact Set.Subset.antisymm_iff
  rw [h]
  exact (hsub A B).inter (hsub B A)

/-- **Lemma 2.21**. Revised paper, PDF pp. 15–16.
Printed: if `A, B ⊆ V` and `v ∈ V` are such that any path in `G` from `v` to `B` hits `A` before or at the same time as `B`,
then `P_v[Ξ_A ⊆ Ξ_B] = 1` (2.51); in particular, for any `A` and `v ∈ A`, `P_v[Ξ_{V \ A} = Ξ_{∂A}] = 1` (2.52), `∂A` as in (1.5).
Lean: encoding, in `WalkSetting`: the events are measurable (`lemma_2_21_measurableSet`), so `W.P v {…} = 1` is "almost
surely", as printed; the hypothesis is `HitsBefore` (along every walk from `v`, a visit to `B` is preceded or accompanied by a
visit to `A`), and `∂A = B₁A \ A` with `B₁A` of (1.5) (`ball1`). Proof: `coupling_ae_xiBefore_subset_of_separates`,
`coupling_ae_xiBefore_compl_eq`. -/
theorem lemma_2_21 [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (W : WalkSetting V) :
    (∀ (A B : Set V) (v : V), HitsBefore W.G A B v →
      W.P v {ω | notation_2_6 (W.levels v) ω A ⊆ notation_2_6 (W.levels v) ω B} = 1) ∧
    (∀ (A : Set V) (v : V), v ∈ A →
      W.P v {ω | notation_2_6 (W.levels v) ω (univ \ A) = notation_2_6 (W.levels v) ω (ball1 W.G A \ A)} = 1) := by
  have := W.countable
  have hone : ∀ (v : V) (p : (ℕ → ℕ → V) → Prop), (∀ᵐ ω ∂W.P v, p ω) → W.P v {ω | p ω} = 1 := by
    intro v p hp
    have h0 : W.P v {ω | p ω}ᶜ = 0 := by
      rw [Set.compl_ofPred]
      exact ae_iff.1 hp
    rw [measure_congr (ae_eq_univ.2 h0), measure_univ]
  refine ⟨fun A B v hAB => hone v _ ?_, fun A v hv => hone v _ ?_⟩
  · exact coupling_ae_xiBefore_subset_of_separates W.connected W.E (hAB.separates W.G) (W.E.nz v)
  · have h := coupling_ae_xiBefore_compl_eq W.connected W.E hv (W.E.nz v)
    rw [← ball1_diff_eq_outerBoundary] at h
    rw [← compl_eq_univ_sdiff]
    exact h

end ParameterizedWalk.Paper
